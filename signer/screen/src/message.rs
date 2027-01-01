//! The PSBTv0 that Sparrow 2.5.7 exports by card and BBQr for BIP-322 simple.
//! Match its entire encoding. No transaction bytes reach the signing operation.

use crate::{reason, wipe_stack, AddressPage, Line};
use oxivault_signer_core::{
    hash160, message_digest, Curve, Key, KeyPath, Master, MessageAnswer, MessagePage,
    MessageSession, Refusal, WalletKey, COLUMNS, MAX_MESSAGE, ROWS,
};

const BAD: &str = "Export a new BIP-322 simple request for one SegWit or Taproot key.";
const TEXT: &str = "Use 1 to 240 printable ASCII bytes. Use LF for line ends.";
pub const SHARED_MESSAGE: &str = "Close the shared wallet. A message needs a single key.";

/// The input and output have no other fields. In particular, there are no signatures.
#[inline(never)]
fn open<'a, C: Curve>(
    curve: &C,
    master: &'a Master,
    file: &[u8],
    text: &'a [u8],
) -> Result<MessageSession<'a>, &'static str> {
    if text.is_empty() || text.len() > MAX_MESSAGE {
        return Err(TEXT);
    }
    let rest = file.strip_prefix(b"psbt\xff\x01\x00\x3d").ok_or(BAD)?;
    let (tx, rest) = rest.split_first_chunk::<61>().ok_or(BAD)?;
    let rest = rest
        .strip_prefix(&[1, 9, text.len() as u8])
        .and_then(|r| r.strip_prefix(text))
        .and_then(|r| r.strip_prefix(&[0, 1, 1]))
        .ok_or(BAD)?;
    let (size, rest) = rest.split_first().ok_or(BAD)?;
    let (coin, rest) = rest.split_at_checked(*size as usize).ok_or(BAD)?;
    // PSBT_IN_SIGHASH_TYPE, four little-endian bytes for ALL.
    let rest = rest.strip_prefix(&[1, 3, 4, 1, 0, 0, 0]).ok_or(BAD)?;
    let (taproot, origin, rest) = if let Some(rest) = rest.strip_prefix(&[33, 0x16]) {
        let (x, rest) = rest.split_first_chunk::<32>().ok_or(BAD)?;
        (true, &x[..], rest.strip_prefix(&[25, 0]).ok_or(BAD)?)
    } else {
        let (pk, rest) = rest
            .strip_prefix(&[34, 6])
            .and_then(|r| r.split_first_chunk::<33>())
            .ok_or(BAD)?;
        (false, &pk[..], rest.strip_prefix(&[24]).ok_or(BAD)?)
    };
    let (path, rest) = rest.split_first_chunk::<24>().ok_or(BAD)?;
    if path[..4] != master.fingerprint() {
        return Err(reason(Refusal::InputNotOurs));
    }
    let mut steps = path[4..]
        .as_chunks::<4>()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word));
    let purpose = if taproot { 86 } else { 84 };
    if steps.next() != Some((1 << 31) + purpose) || steps.next() != Some((1 << 31) + 1) {
        return Err(BAD);
    }
    let account = steps
        .next()
        .and_then(|n| n.checked_sub(1 << 31))
        .ok_or(BAD)?;
    let change = match steps.next() {
        Some(0) => false,
        Some(1) => true,
        _ => return Err(BAD),
    };
    let path = KeyPath {
        account,
        change,
        index: steps.next().ok_or(BAD)?,
        taproot,
    };
    let session = MessageSession::new(curve, master, path, text).map_err(|e| match e {
        Refusal::OutOfRange => TEXT,
        _ => reason(e),
    })?;
    let key = session.key();
    let matched = if taproot {
        origin == &key.public_key[1..]
            && coin.strip_prefix(&[0, 0, 0, 0, 0, 0, 0, 0, 34]) == Some(&key.tap_script[..])
            && rest
                .strip_prefix(&[1, 0x17, 32])
                .and_then(|r| r.strip_prefix(origin))
                == Some(&[0, 0][..])
    } else {
        origin == key.public_key
            && coin.strip_prefix(&[0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 20])
                == Some(&hash160(&key.public_key)[..])
            && rest == [0, 0]
    };
    // Version, single input, virtual outpoint, empty script, sequence,
    // single zero-value OP_RETURN output and lock time.
    let (id, _) = message_digest(text, &key);
    if !matched
        || tx[..5] != [0, 0, 0, 0, 1]
        || tx[5..37] != id
        || tx[37..46] != [0; 9]
        || tx[46] != 1
        || tx[47..55] != [0; 8]
        || tx[55..] != [1, 0x6a, 0, 0, 0, 0]
    {
        return Err(BAD);
    }
    Ok(session)
}

pub struct MessageScreen {
    pub title: &'static [u8],
    pub rows: [Line<COLUMNS>; ROWS],
}

impl MessageScreen {
    fn page(page: MessagePage<'_>) -> Self {
        let mut rows = [Line::new(); ROWS];
        let title: &[u8] = match page {
            MessagePage::Notice => {
                for (row, text) in rows.iter_mut().zip([
                    &b"No payment."[..],
                    b"This proves control",
                    b"of one address.",
                    b"Box = space",
                    b"\\n = line end",
                    b"\\\\ = one backslash",
                ]) {
                    *row = Line::of(&[text]).unwrap_or_default();
                }
                b"Sign a message"
            }
            MessagePage::Address(address, path) => {
                rows = AddressPage {
                    address,
                    path,
                    shared: false,
                }
                .rows();
                b"Message address"
            }
            MessagePage::Body(text) => {
                for (row, part) in rows.iter_mut().zip(text.chunks(10)) {
                    for &byte in part {
                        match byte {
                            b' ' => row.push(crate::oled::VISIBLE_SPACE),
                            b'\n' => {
                                row.push(b'\\');
                                row.push(b'n')
                            }
                            b'\\' => {
                                row.push(b'\\');
                                row.push(b'\\')
                            }
                            other => row.push(other),
                        };
                    }
                }
                b"Message text"
            }
            MessagePage::Question => {
                rows[0] = Line::of(&[b"No payment."]).unwrap_or_default();
                b"Sign this message?"
            }
        };
        Self { title, rows }
    }
}

/// Approval and writing use the same immutable file. Write nothing on cancellation.
pub fn sign_message<C: Curve, E>(
    curve: &C,
    master: &Master,
    file: &[u8],
    text: &[u8],
    out: &mut [u8],
    stack: usize,
    mut read: impl FnMut(&MessageScreen, usize, usize) -> Result<Key, E>,
) -> Result<Result<usize, &'static str>, E> {
    let opened = open(curve, master, file, text);
    wipe_stack(stack);
    let mut session = match opened {
        Ok(s) => s,
        Err(e) => return Ok(Err(e)),
    };
    let key = session.key();
    let request = loop {
        let page = MessageScreen::page(session.page());
        let pressed = read(&page, session.position() + 1, session.page_count())?;
        session = match session.press(pressed) {
            MessageAnswer::Reading(s) => s,
            MessageAnswer::Approved(request) => break request,
            MessageAnswer::Cancelled => return Ok(Err(reason(Refusal::Rejected))),
        };
    };
    let signed = request.sign(curve);
    wipe_stack(stack);
    Ok(signed
        .map_err(reason)
        .and_then(|(signature, n)| write(file, &key, &signature[..n], out)))
}

/// Insert the partial signature before the two final map terminators.
fn write(file: &[u8], key: &WalletKey, sig: &[u8], out: &mut [u8]) -> Result<usize, &'static str> {
    let mut pos = 0;
    let mut put = |part: &[u8]| {
        let end = pos + part.len();
        out.get_mut(pos..end)
            .ok_or(reason(Refusal::OutputTooSmall))?
            .copy_from_slice(part);
        pos = end;
        Ok::<_, &'static str>(())
    };
    put(file.strip_suffix(&[0, 0]).ok_or(BAD)?)?;
    if key.path.taproot {
        put(&[1, 0x13])?;
    } else {
        put(&[34, 2])?;
        put(&key.public_key)?;
    }
    put(&[sig.len() as u8 + 1])?;
    put(sig)?;
    put(&[1, 0, 0])?;
    Ok(pos)
}
