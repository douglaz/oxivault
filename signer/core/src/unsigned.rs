//! The transaction to sign, read in place: nothing of it is copied.

use crate::transactions::{read_input, read_output, skip_input_list, skip_outputs};
use crate::wire::Reader;
use crate::{fields_v2, psbt::skip_maps};

use crate::{Input, Output, Refusal, MAX_INPUTS, MAX_OUTPUTS};

/// An unsigned transaction. Only [`Psbt::parse`](crate::Psbt::parse) makes one.
#[derive(Clone, Copy)]
pub struct UnsignedTransaction<'a> {
    version: u32,
    input_count: usize,
    inputs: &'a [u8],
    output_count: usize,
    pub(crate) outputs: &'a [u8],
    lock_time: u32,
    /// Version 2 stores the inputs and outputs in PSBT maps.
    pub(crate) maps: bool,
}

impl<'a> UnsignedTransaction<'a> {
    /// Reads a transaction without witness data and without input scripts. All of `bytes` must be
    /// used.
    pub(crate) fn parse(bytes: &'a [u8]) -> Result<Self, Refusal> {
        let mut reader = Reader::new(bytes);
        let version = reader.u32()?;
        let input_count = read_count(&mut reader, MAX_INPUTS, Refusal::TooManyInputs)?;
        if input_count == 0 {
            return Err(Refusal::NoInputs);
        }
        let inputs = reader.rest();
        skip_unsigned_inputs(&mut reader, input_count)?;
        let inputs = reader.since(inputs);
        let output_count = read_count(&mut reader, MAX_OUTPUTS, Refusal::TooManyOutputs)?;
        let outputs = reader.rest();
        skip_outputs(&mut reader, output_count as u64)?;
        let outputs = reader.since(outputs);
        let lock_time = reader.u32()?;
        reader.finish()?;
        Ok(UnsignedTransaction {
            version,
            input_count,
            inputs,
            output_count,
            outputs,
            lock_time,
            maps: false,
        })
    }

    pub fn version(self) -> u32 {
        self.version
    }

    pub fn input_count(self) -> usize {
        self.input_count
    }

    pub fn output_count(self) -> usize {
        self.output_count
    }

    pub fn lock_time(self) -> u32 {
        self.lock_time
    }

    pub(crate) fn from_maps(
        header: fields_v2::Header,
        inputs: &'a [u8],
        outputs: &'a [u8],
        lock_time: u32,
    ) -> Self {
        Self {
            version: header.version,
            input_count: header.inputs,
            inputs,
            output_count: header.outputs,
            outputs,
            lock_time,
            maps: true,
        }
    }

    /// The input at position `i`, counted from 0.
    pub fn input(self, i: usize) -> Result<Input, Refusal> {
        if i >= self.input_count {
            return Err(Refusal::OutOfRange);
        }
        if self.maps {
            return fields_v2::input(skip_maps(self.inputs, i)?);
        }
        let mut reader = Reader::new(self.inputs);
        skip_input_list(&mut reader, i as u64)?;
        let (input, _) = read_input(&mut reader)?;
        Ok(input)
    }

    /// The output at position `i`, counted from 0.
    pub fn output(self, i: usize) -> Result<Output<'a>, Refusal> {
        if i >= self.output_count {
            return Err(Refusal::OutOfRange);
        }
        if self.maps {
            return fields_v2::output(skip_maps(self.outputs, i)?);
        }
        let mut reader = Reader::new(self.outputs);
        skip_outputs(&mut reader, i as u64)?;
        read_output(&mut reader)
    }
}

/// A count that is at most `limit`.
fn read_count(reader: &mut Reader<'_>, limit: usize, reason: Refusal) -> Result<usize, Refusal> {
    let count = reader.compact_size()?;
    if count > limit as u64 {
        return Err(reason);
    }
    Ok(count as usize)
}

fn skip_unsigned_inputs(reader: &mut Reader<'_>, count: usize) -> Result<(), Refusal> {
    for _ in 0..count {
        let (_, script) = read_input(reader)?;
        if !script.is_empty() {
            return Err(Refusal::InputScriptNotEmpty);
        }
    }
    Ok(())
}
