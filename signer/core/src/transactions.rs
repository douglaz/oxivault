//! Transactions: the one to sign, and the previous ones whose outputs it spends.

use crate::hash::Hasher;
use crate::sha256::Sha256;
use crate::wire::Reader;
use crate::Refusal;

/// The most inputs a transaction to sign may have.
pub const MAX_INPUTS: usize = 64;
/// The most outputs a transaction to sign may have.
pub const MAX_OUTPUTS: usize = 64;

/// An input: which output it spends, and its sequence number.
#[derive(Clone, Copy)]
pub struct Input {
    /// ID of the previous transaction, in the byte order of the transaction format.
    pub txid: [u8; 32],
    /// Index of the spent output in that transaction.
    pub vout: u32,
    pub sequence: u32,
}

/// An output: an amount in satoshis and the script that can spend it.
#[derive(Clone, Copy)]
pub struct Output<'a> {
    pub amount: u64,
    pub script: &'a [u8],
}

/// One input and its script.
pub(crate) fn read_input<'a>(reader: &mut Reader<'a>) -> Result<(Input, &'a [u8]), Refusal> {
    let txid = reader.txid()?;
    let vout = reader.u32()?;
    let script = reader.script()?;
    let sequence = reader.u32()?;
    let input = Input {
        txid,
        vout,
        sequence,
    };
    Ok((input, script))
}

pub(crate) fn read_output<'a>(reader: &mut Reader<'a>) -> Result<Output<'a>, Refusal> {
    let amount = reader.u64()?;
    let script = reader.script()?;
    Ok(Output { amount, script })
}

/// Reads a whole previous transaction and returns its ID and its output `wanted`. It may be of any
/// size, its inputs may carry scripts, and it may come with witness data or without.
pub(crate) fn previous_output(
    bytes: &[u8],
    wanted: u32,
) -> Result<([u8; 32], Output<'_>), Refusal> {
    let mut reader = Reader::new(bytes);
    let version = reader.take(4)?;
    let has_witness = reader.witness_marker();
    let start = reader.rest();
    let inputs = skip_inputs(&mut reader)?;
    let output = pick_output(&mut reader, wanted as u64)?;
    let body = reader.since(start);
    let lock_time = read_end(&mut reader, has_witness, inputs)?;
    Ok((txid(version, body, lock_time), output))
}

/// The ID leaves the witness data out: it is made from what the format without them would hold.
fn txid(version: &[u8], body: &[u8], lock_time: &[u8]) -> [u8; 32] {
    let mut hasher = Hasher::new(Sha256::new());
    hasher.update(version);
    hasher.update(body);
    hasher.update(lock_time);
    hasher.finish_twice()
}

/// Reads what follows the outputs: the witness data, if announced, and the lock time. Returns the lock time.
fn read_end<'a>(
    reader: &mut Reader<'a>,
    has_witness: bool,
    inputs: u64,
) -> Result<&'a [u8], Refusal> {
    if has_witness {
        skip_witnesses(reader, inputs)?;
    }
    let lock_time = reader.take(4)?;
    reader.finish()?;
    Ok(lock_time)
}

/// Reads all inputs and returns how many there are.
fn skip_inputs(reader: &mut Reader<'_>) -> Result<u64, Refusal> {
    let count = reader.compact_size()?;
    if count == 0 {
        return Err(Refusal::NoInputs);
    }
    skip_input_list(reader, count)?;
    Ok(count)
}

pub(crate) fn skip_input_list(reader: &mut Reader<'_>, count: u64) -> Result<(), Refusal> {
    for _ in 0..count {
        read_input(reader)?;
    }
    Ok(())
}

/// Reads the witness data of `inputs` inputs. If none has any, the format is not allowed.
fn skip_witnesses(reader: &mut Reader<'_>, inputs: u64) -> Result<(), Refusal> {
    if !find_witness(reader, inputs)? {
        return Err(Refusal::EmptyWitness);
    }
    Ok(())
}

/// Reads the witness data of `inputs` inputs, and says whether any of them has some.
fn find_witness(reader: &mut Reader<'_>, inputs: u64) -> Result<bool, Refusal> {
    let mut found = false;
    for _ in 0..inputs {
        let items = reader.compact_size()?;
        skip_items(reader, items)?;
        found = found || items > 0;
    }
    Ok(found)
}

/// Reads `count` pieces of witness data, each after its length.
fn skip_items(reader: &mut Reader<'_>, count: u64) -> Result<(), Refusal> {
    for _ in 0..count {
        reader.script()?;
    }
    Ok(())
}

/// Reads all outputs and returns the one at index `wanted`.
fn pick_output<'a>(reader: &mut Reader<'a>, wanted: u64) -> Result<Output<'a>, Refusal> {
    let count = reader.compact_size()?;
    if wanted >= count {
        return Err(Refusal::PreviousOutputMissing);
    }
    skip_outputs(reader, wanted)?;
    let output = read_output(reader)?;
    skip_outputs(reader, count - wanted - 1)?;
    Ok(output)
}

pub(crate) fn skip_outputs(reader: &mut Reader<'_>, count: u64) -> Result<(), Refusal> {
    for _ in 0..count {
        read_output(reader)?;
    }
    Ok(())
}
