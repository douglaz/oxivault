//! Reads the basic pieces of Bitcoin's transaction format from the front of a byte string.

use crate::Refusal;

pub(crate) struct Reader<'a> {
    rest: &'a [u8],
}

impl<'a> Reader<'a> {
    pub(crate) fn new(bytes: &'a [u8]) -> Self {
        Reader { rest: bytes }
    }

    /// Everything that was not read yet.
    pub(crate) fn rest(&self) -> &'a [u8] {
        self.rest
    }

    /// What was read since everything that was not read yet was `start`.
    pub(crate) fn since(&self, start: &'a [u8]) -> &'a [u8] {
        &start[..start.len() - self.rest.len()]
    }

    /// The next `count` bytes.
    pub(crate) fn take(&mut self, count: u64) -> Result<&'a [u8], Refusal> {
        if count > self.rest.len() as u64 {
            return Err(Refusal::Truncated);
        }
        let (taken, rest) = self.rest.split_at(count as usize);
        self.rest = rest;
        Ok(taken)
    }

    fn u8(&mut self) -> Result<u8, Refusal> {
        let b = self.take(1)?;
        Ok(b[0])
    }

    fn u16(&mut self) -> Result<u16, Refusal> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    pub(crate) fn u32(&mut self) -> Result<u32, Refusal> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    pub(crate) fn u64(&mut self) -> Result<u64, Refusal> {
        let b = self.take(8)?;
        Ok(u64::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        ]))
    }

    /// A transaction ID, in the byte order of the transaction format.
    pub(crate) fn txid(&mut self) -> Result<[u8; 32], Refusal> {
        let mut txid = [0; 32];
        txid.copy_from_slice(self.take(32)?);
        Ok(txid)
    }

    /// Bitcoin's variable-length number. Only the shortest form is allowed.
    // Map scans read three lengths per pair. Inline the common one-byte case.
    #[inline(always)]
    pub(crate) fn compact_size(&mut self) -> Result<u64, Refusal> {
        let first = self.u8()?;
        let (value, smallest) = match first {
            0xff => (self.u64()?, 0x1_0000_0000),
            0xfe => (self.u32()? as u64, 0x1_0000),
            0xfd => (self.u16()? as u64, 0xfd),
            _ => (first as u64, 0),
        };
        if value < smallest {
            return Err(Refusal::NonMinimalCompactSize);
        }
        Ok(value)
    }

    /// A script: its length, then its bytes.
    #[inline(always)]
    pub(crate) fn script(&mut self) -> Result<&'a [u8], Refusal> {
        let length = self.compact_size()?;
        self.take(length)
    }

    /// Steps over the two bytes that announce witness data (BIP-144), if they come next.
    pub(crate) fn witness_marker(&mut self) -> bool {
        let found = self.rest.len() >= 2 && self.rest[0] == 0 && self.rest[1] == 1;
        if found {
            self.rest = &self.rest[2..];
        }
        found
    }

    /// Refuses if any byte is left.
    pub(crate) fn finish(&self) -> Result<(), Refusal> {
        if !self.rest.is_empty() {
            return Err(Refusal::TrailingBytes);
        }
        Ok(())
    }
}
