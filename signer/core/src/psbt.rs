//! Partially signed transactions, versions 0 and 2 (BIP-174 and BIP-370), read in place.

use crate::unsigned::UnsignedTransaction;
use crate::wire::Reader;
use crate::{fields_v2, Refusal};

/// "psbt" and 0xff.
const MAGIC: [u8; 5] = [0x70, 0x73, 0x62, 0x74, 0xff];

/// The most fields that a map may have. The format has no such limit. Without one, a file of tiny fields would
/// keep the signer busy for minutes, because each key is compared with all others of its map. Only operations on
/// the curve feed the watchdog, and there are none meanwhile, so this must take much less than it waits.
const MAX_FIELDS: usize = 40;

// Key types of the global map.
const UNSIGNED_TX: u64 = 0x00;
const VERSION: u64 = 0xfb;

/// A file with one meaning. Only [`Psbt::parse`] makes one.
#[derive(Clone, Copy)]
pub struct Psbt<'a> {
    /// The bytes before the inputs' maps.
    pub(crate) head: &'a [u8],
    transaction: UnsignedTransaction<'a>,
    /// The bytes of the inputs' maps, and no others.
    inputs: &'a [u8],
    /// The bytes of the outputs' maps, and no others.
    pub(crate) outputs: &'a [u8],
}

impl<'a> Psbt<'a> {
    /// Reads a file. All of it must be used. Fields that this crate does not know are allowed.
    pub fn parse(file: &'a [u8]) -> Result<Self, Refusal> {
        let mut reader = Reader::new(file);
        read_magic(&mut reader)?;
        let global = reader.rest();
        read_map(&mut reader)?;
        let version = find(global, VERSION)?;
        if is_v2(version) {
            return read_v2(reader.since(file), global, reader);
        }
        check_version(version)?;
        let transaction = match find(global, UNSIGNED_TX)? {
            Some(bytes) => UnsignedTransaction::parse(bytes)?,
            None => return Err(Refusal::NoUnsignedTransaction),
        };
        let head = reader.since(file);
        let inputs = reader.rest();
        read_maps(&mut reader, transaction.input_count())?;
        let inputs = reader.since(inputs);
        let outputs = reader.rest();
        read_maps(&mut reader, transaction.output_count())?;
        reader.finish()?;
        // BIP-370 reserves these types for version 2, even with extra key data.
        check_v0(global, 1, 0x02, 0x06)?;
        check_v0(inputs, transaction.input_count(), 0x0e, 0x12)?;
        check_v0(outputs, transaction.output_count(), 0x03, 0x04)?;
        Ok(Psbt {
            head,
            transaction,
            inputs,
            outputs,
        })
    }

    /// The transaction to sign.
    pub fn transaction(self) -> UnsignedTransaction<'a> {
        self.transaction
    }

    /// The bytes from the map of input `i` on.
    pub(crate) fn input_map(self, i: usize) -> Result<&'a [u8], Refusal> {
        if i >= self.transaction.input_count() {
            return Err(Refusal::OutOfRange);
        }
        skip_maps(self.inputs, i)
    }

    /// The bytes from the map of output `i` on.
    pub(crate) fn output_map(self, i: usize) -> Result<&'a [u8], Refusal> {
        if i >= self.transaction.output_count() {
            return Err(Refusal::OutOfRange);
        }
        skip_maps(self.outputs, i)
    }
}

/// The global count fixes the boundary between the two lists of maps.
/// Check map framing and uniqueness before looking up any transaction fields.
fn read_v2<'a>(head: &'a [u8], global: &[u8], mut reader: Reader<'a>) -> Result<Psbt<'a>, Refusal> {
    let header = fields_v2::header(global)?;
    let inputs = reader.rest();
    read_maps(&mut reader, header.inputs)?;
    let inputs = reader.since(inputs);
    let outputs = reader.rest();
    read_maps(&mut reader, header.outputs)?;
    reader.finish()?;
    let lock_time = check_inputs(inputs, header.inputs, header.fallback)?;
    check_outputs(outputs, header.outputs)?;
    let transaction = UnsignedTransaction::from_maps(header, inputs, outputs, lock_time);
    Ok(Psbt {
        head,
        transaction,
        inputs,
        outputs,
    })
}

fn check_inputs(maps: &[u8], count: usize, fallback: u32) -> Result<u32, Refusal> {
    let mut reader = Reader::new(maps);
    let mut locks = fields_v2::Locks::new();
    for _ in 0..count {
        fields_v2::input(reader.rest())?;
        locks.add(reader.rest())?;
        skip_map(&mut reader)?;
    }
    locks.choose(fallback)
}

fn check_outputs(maps: &[u8], count: usize) -> Result<(), Refusal> {
    let mut reader = Reader::new(maps);
    for _ in 0..count {
        check_output(reader.rest())?;
        skip_map(&mut reader)?;
    }
    Ok(())
}

fn check_output(map: &[u8]) -> Result<(), Refusal> {
    fields_v2::output(map)?;
    Ok(())
}

fn is_v2(version: Option<&[u8]>) -> bool {
    match version {
        Some(value) => value == [2, 0, 0, 0].as_slice(),
        None => false,
    }
}

/// No map in this part of the file may contain a type in the given range.
fn check_v0(maps: &[u8], count: usize, first: u64, last: u64) -> Result<(), Refusal> {
    let mut reader = Reader::new(maps);
    for _ in 0..count {
        check_v0_map(&mut reader, first, last)?;
    }
    Ok(())
}

fn check_v0_map(reader: &mut Reader<'_>, first: u64, last: u64) -> Result<(), Refusal> {
    while let Some(pair) = read_pair(reader)? {
        if first <= pair.kind && pair.kind <= last {
            return Err(Refusal::MixedVersions);
        }
    }
    Ok(())
}

fn read_magic(reader: &mut Reader<'_>) -> Result<(), Refusal> {
    if reader.take(5)? != MAGIC.as_slice() {
        return Err(Refusal::NotAPsbt);
    }
    Ok(())
}

/// No version field means version 0.
fn check_version(version: Option<&[u8]>) -> Result<(), Refusal> {
    match version {
        None => Ok(()),
        Some(value) => {
            let mut reader = Reader::new(value);
            let version = reader.u32()?;
            reader.finish()?;
            match version {
                0 => Ok(()),
                2 => Err(Refusal::MixedVersions),
                _ => Err(Refusal::UnknownPsbtVersion),
            }
        }
    }
}

/// One field of a map. Its key is a type and, for some types, more data.
pub(crate) struct Pair<'a> {
    pub(crate) key: &'a [u8],
    pub(crate) kind: u64,
    pub(crate) data: &'a [u8],
    pub(crate) value: &'a [u8],
}

/// The next field, or nothing at the end of the map.
// Callers stepping over known maps can discard the pair without copying it.
#[inline(always)]
pub(crate) fn read_pair<'a>(reader: &mut Reader<'a>) -> Result<Option<Pair<'a>>, Refusal> {
    let key = reader.script()?;
    if key.is_empty() {
        return Ok(None);
    }
    let mut inside = Reader::new(key);
    let kind = inside.compact_size()?;
    let data = inside.rest();
    let value = reader.script()?;
    Ok(Some(Pair {
        key,
        kind,
        data,
        value,
    }))
}

/// Reads a whole map. Every key may occur once.
fn read_map(reader: &mut Reader<'_>) -> Result<(), Refusal> {
    let map = reader.rest();
    skip_map(reader)?;
    refuse_double_keys(map)
}

/// Reads a whole map, whatever its keys are.
// The translation has no model of `is_some`.
#[allow(clippy::redundant_pattern_matching)]
fn skip_map(reader: &mut Reader<'_>) -> Result<(), Refusal> {
    let mut count = 0;
    while let Some(_) = read_pair(reader)? {
        if count == MAX_FIELDS {
            return Err(Refusal::TooManyFields);
        }
        count += 1;
    }
    Ok(())
}

/// There is a slot for the partial signature the shared signer will add.
#[allow(clippy::redundant_pattern_matching)]
pub(crate) fn check_signature_room(map: &[u8]) -> Result<(), Refusal> {
    let mut reader = Reader::new(map);
    let mut count = 0;
    while let Some(_) = read_pair(&mut reader)? {
        count += 1;
        if count == MAX_FIELDS {
            return Err(Refusal::TooManyFields);
        }
    }
    Ok(())
}

fn refuse_double_keys(map: &[u8]) -> Result<(), Refusal> {
    let mut reader = Reader::new(map);
    while let Some(pair) = read_pair(&mut reader)? {
        if has_key(reader.rest(), pair.key)? {
            return Err(Refusal::DuplicateKey);
        }
    }
    Ok(())
}

/// Whether the rest of a map has a field with this key.
pub(crate) fn has_key(map: &[u8], key: &[u8]) -> Result<bool, Refusal> {
    let mut reader = Reader::new(map);
    while let Some(pair) = read_pair(&mut reader)? {
        if pair.key == key {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The bytes of the map at the start of `map`, without its end.
pub(crate) fn fields(map: &[u8]) -> Result<&[u8], Refusal> {
    let mut reader = Reader::new(map);
    skip_map(&mut reader)?;
    let whole = reader.since(map);
    Ok(&whole[..whole.len() - 1])
}

fn read_maps(reader: &mut Reader<'_>, count: usize) -> Result<(), Refusal> {
    for _ in 0..count {
        read_map(reader)?;
    }
    Ok(())
}

/// What follows the first `count` maps. [`Psbt::parse`] has compared their keys.
pub(crate) fn skip_maps(maps: &[u8], count: usize) -> Result<&[u8], Refusal> {
    let mut reader = Reader::new(maps);
    skip_map_list(&mut reader, count)?;
    Ok(reader.rest())
}

fn skip_map_list(reader: &mut Reader<'_>, count: usize) -> Result<(), Refusal> {
    for _ in 0..count {
        skip_map(reader)?;
    }
    Ok(())
}

/// The value of the field of type `kind`, in the map at the start of `map`. The type must be one
/// that is defined without key data, and refuses the file if it has some.
pub(crate) fn find(map: &[u8], kind: u64) -> Result<Option<&[u8]>, Refusal> {
    refuse_key_data(map, kind)?;
    let mut reader = Reader::new(map);
    while let Some(pair) = read_pair(&mut reader)? {
        if pair.kind == kind {
            return Ok(Some(pair.value));
        }
    }
    Ok(None)
}

fn refuse_key_data(map: &[u8], kind: u64) -> Result<(), Refusal> {
    let mut reader = Reader::new(map);
    while let Some(pair) = read_pair(&mut reader)? {
        if pair.kind == kind && !pair.data.is_empty() {
            return Err(Refusal::UnexpectedKeyData);
        }
    }
    Ok(())
}
