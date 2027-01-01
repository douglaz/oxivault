//! Encode the same payment for both the comparison and the payment fuzzer.
use super::Map;
use bitcoin::{consensus::serialize, Transaction};

pub fn encode(tx: &Transaction, maps: &mut [Map]) {
    maps[0] = vec![
        (vec![0xfb], serialize(&2u32)),
        (vec![2], serialize(&tx.version)),
        (vec![3], serialize(&tx.lock_time)),
        (vec![4], vec![tx.input.len() as u8]),
        (vec![5], vec![tx.output.len() as u8]),
        (vec![6], vec![0]),
    ];
    let (inputs, outputs) = maps[1..].split_at_mut(tx.input.len());
    for (i, m) in tx.input.iter().zip(inputs) {
        m.push((vec![14], serialize(&i.previous_output.txid)));
        m.push((vec![15], serialize(&i.previous_output.vout)));
        m.push((vec![16], serialize(&i.sequence)));
    }
    for (o, m) in tx.output.iter().zip(outputs) {
        m.push((vec![3], serialize(&o.value.to_sat())));
        m.push((vec![4], o.script_pubkey.to_bytes()));
    }
}
