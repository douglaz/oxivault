//! Transaction fields distributed over the maps of a BIP-370 file.

use crate::psbt::find;
use crate::wire::Reader;
use crate::{Input, Output, Refusal, MAX_INPUTS, MAX_OUTPUTS};

fn required(map: &[u8], kind: u64) -> Result<&[u8], Refusal> {
    match find(map, kind)? {
        Some(value) => Ok(value),
        None => Err(Refusal::MissingField),
    }
}

fn number(value: &[u8]) -> Result<u32, Refusal> {
    let mut reader = Reader::new(value);
    let n = reader.u32()?;
    reader.finish()?;
    Ok(n)
}

fn amount(value: &[u8]) -> Result<u64, Refusal> {
    let mut reader = Reader::new(value);
    let n = reader.u64()?;
    reader.finish()?;
    Ok(n)
}

fn optional(map: &[u8], kind: u64, fallback: u32) -> Result<u32, Refusal> {
    match find(map, kind)? {
        Some(value) => number(value),
        None => Ok(fallback),
    }
}

fn byte(value: &[u8]) -> Result<u8, Refusal> {
    if value.len() != 1 {
        return Err(Refusal::FieldLength);
    }
    Ok(value[0])
}

// Every supported count is a one-byte CompactSize.
fn count(
    map: &[u8],
    kind: u64,
    limit: usize,
    empty: Refusal,
    large: Refusal,
) -> Result<usize, Refusal> {
    let n = byte(required(map, kind)?)? as usize;
    if n == 0 {
        return Err(empty);
    }
    if n > limit {
        return Err(large);
    }
    Ok(n)
}

pub(crate) struct Header {
    pub(crate) version: u32,
    pub(crate) fallback: u32,
    pub(crate) inputs: usize,
    pub(crate) outputs: usize,
}

pub(crate) fn header(map: &[u8]) -> Result<Header, Refusal> {
    if !find(map, 0)?.is_none() {
        return Err(Refusal::MixedVersions);
    }
    let version = number(required(map, 0x02)?)?;
    let fallback = optional(map, 0x03, 0)?;
    let inputs = count(
        map,
        0x04,
        MAX_INPUTS,
        Refusal::NoInputs,
        Refusal::TooManyInputs,
    )?;
    let outputs = count(
        map,
        0x05,
        MAX_OUTPUTS,
        Refusal::NoOutputs,
        Refusal::TooManyOutputs,
    )?;
    // ALL and DEFAULT commit to all inputs and outputs. Only accept files
    // whose flags can remain unchanged after signing.
    if let Some(flags) = find(map, 0x06)? {
        if byte(flags)? % 4 != 0 {
            return Err(Refusal::Modifiable);
        }
    }
    Ok(Header {
        version,
        fallback,
        inputs,
        outputs,
    })
}

pub(crate) fn input(map: &[u8]) -> Result<Input, Refusal> {
    let mut reader = Reader::new(required(map, 0x0e)?);
    let txid = reader.txid()?;
    reader.finish()?;
    let vout = number(required(map, 0x0f)?)?;
    let sequence = optional(map, 0x10, 0xffff_ffff)?;
    Ok(Input {
        txid,
        vout,
        sequence,
    })
}

pub(crate) fn output(map: &[u8]) -> Result<Output<'_>, Refusal> {
    let amount = amount(required(map, 0x03)?)?;
    let script = required(map, 0x04)?;
    Ok(Output { amount, script })
}

// Zero denotes absence. Neither type of requirement can be zero.
fn limit(map: &[u8], kind: u64, low: u32, high: u32) -> Result<u32, Refusal> {
    match find(map, kind)? {
        None => Ok(0),
        Some(value) => {
            let n = number(value)?;
            if n < low || n > high {
                return Err(Refusal::InvalidLock);
            }
            Ok(n)
        }
    }
}

pub(crate) struct Locks {
    height: u32,
    time: u32,
    height_only: bool,
    time_only: bool,
}

impl Locks {
    pub(crate) fn new() -> Self {
        Self {
            height: 0,
            time: 0,
            height_only: false,
            time_only: false,
        }
    }

    pub(crate) fn add(&mut self, map: &[u8]) -> Result<(), Refusal> {
        let height = limit(map, 0x12, 1, 499_999_999)?;
        let time = limit(map, 0x11, 500_000_000, 0xffff_ffff)?;
        if height > self.height {
            self.height = height;
        }
        if time > self.time {
            self.time = time;
        }
        self.height_only = self.height_only || (height != 0 && time == 0);
        self.time_only = self.time_only || (time != 0 && height == 0);
        Ok(())
    }

    /// Both kinds are possible if every constrained input allows both.
    /// BIP-370 breaks the tie in favor of height.
    pub(crate) fn choose(self, fallback: u32) -> Result<u32, Refusal> {
        if self.time_only {
            if self.height_only {
                return Err(Refusal::InvalidLock);
            }
            return Ok(self.time);
        }
        if self.height == 0 {
            return Ok(fallback);
        }
        Ok(self.height)
    }
}
