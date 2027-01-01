//! The list of a shared wallet: how a computer writes it, damaged or not, what `miniscript` reads in it, and what the
//! signer has to show of it. The target gives the core such a list, its saved approval and a payment. The whole program
//! gets them from [`program`](crate::program).

use crate::input::Input;
use crate::payment::{build, check, cut, words, Page};
use crate::wallet::{Key, HARDENED, WALLET};
use bitcoin::bip32::{ChildNumber, DerivationPath, Fingerprint, Xpriv, Xpub};
use bitcoin::hashes::{sha512, Hash, HashEngine, Hmac, HmacEngine};
use bitcoin::NetworkKind;
use miniscript::descriptor::{checksum::Engine, DescriptorPublicKey, Wildcard, WshInner};
use miniscript::Descriptor;
use oxivault_signer_core::{
    self as core, save_approval, KeyPath, OpenApproval, RegisteredAnswer, RegisteredSession,
    SharedWallet, WalletAnswer, WalletPage, WalletSession,
};
use oxivault_signer_screen::reason;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

type Field = (Vec<u8>, Vec<u8>);
/// Our key at a place of the wallet, and what names the keys of the others there.
type Place = (Key, Vec<Field>);

struct Signer {
    ours: bool,
    fingerprint: Fingerprint,
    /// As the text has it.
    path: String,
    tpub: String,
    origin: DerivationPath,
    key: Xpub,
}

/// A list with our wallet in it.
pub struct List {
    /// Without the checksum.
    body: String,
    pub threshold: (usize, usize),
    signers: Vec<Signer>,
    account: u32,
    branches: Vec<Descriptor<DescriptorPublicKey>>,
    keys: RefCell<HashMap<(bool, u32), Place>>,
}

/// The start of a saved approval.
pub const MAGIC: &[u8] = b"OXIVW1\n";

fn checksummed(body: &str) -> String {
    let mut engine = Engine::new();
    // A letter that no descriptor has. The signer must notice it.
    let check = engine
        .input(body)
        .map_or("qqqqqqqq".into(), |()| engine.checksum());
    format!("{body}#{check}")
}

impl List {
    /// Nothing, if no wallet of ours may open with this text. The same few lists come again and again, and their keys
    /// take long.
    pub fn read(text: &[u8]) -> Option<Rc<Self>> {
        thread_local!(static KNOWN: RefCell<HashMap<Vec<u8>, Option<Rc<List>>>> = RefCell::default());
        KNOWN.with_borrow_mut(|known| {
            if known.len() == 1000 {
                known.clear();
            }
            let new = || Self::read_new(text).map(Rc::new);
            known.entry(text.to_vec()).or_insert_with(new).clone()
        })
    }

    fn read_new(text: &[u8]) -> Option<Self> {
        let text = std::str::from_utf8(text).ok()?;
        let (body, _) = text.rsplit_once('#')?;
        let whole: Descriptor<DescriptorPublicKey> = text.parse().ok()?;
        let Descriptor::Wsh(script) = &whole else {
            return None;
        };
        let WshInner::SortedMulti(multi) = script.as_inner() else {
            return None;
        };
        let mut signers = vec![];
        for (key, text) in multi.pks().iter().zip(body.split('[').skip(1)) {
            let DescriptorPublicKey::MultiXPub(key) = key else {
                return None;
            };
            let (fingerprint, origin) = key.origin.clone()?;
            let (path, rest) = text.split_once(']')?;
            let tpub = rest.split('/').next()?;
            let last = origin.as_ref().last().copied();
            let branches = [0, 1].map(|n| vec![ChildNumber::Normal { index: n }].into());
            let good = *key.derivation_paths.paths() == branches
                && key.wildcard == Wildcard::Unhardened
                && key.xkey.network == NetworkKind::Test
                && key.xkey.depth as usize == origin.len()
                && key.xkey.child_number == last.unwrap_or(ChildNumber::from(0))
                && key.xkey.to_string() == tpub;
            signers.push(good.then(|| Signer {
                ours: fingerprint.to_bytes() == WALLET.fingerprint,
                fingerprint,
                path: path[8..].into(),
                tpub: tpub.into(),
                origin,
                key: key.xkey,
            })?);
        }
        let points: BTreeSet<_> = signers.iter().map(|s| s.key.public_key).collect();
        let threshold = (multi.k(), multi.n());
        let mut ours = signers.iter().filter(|signer| signer.ours);
        let (own, None) = (ours.next()?, ours.next()) else {
            return None;
        };
        let steps: Vec<u32> = own.origin.into_iter().map(|n| u32::from(*n)).collect();
        let account = steps.get(2)?.checked_sub(HARDENED)?;
        let our_key = Xpub::from_priv(&WALLET.library, &WALLET.child(own.origin.as_ref()));
        let good = steps == [48, 1, account, 2].map(|n| n + HARDENED)
            && (our_key.public_key, our_key.chain_code) == (own.key.public_key, own.key.chain_code)
            && points.len() == multi.n()
            && (2..=5).contains(&multi.n())
            && multi.k() >= 2;
        let branches = whole.clone().into_single_descriptors().ok()?;
        good.then(|| List {
            body: body.into(),
            threshold,
            signers,
            account,
            branches,
            keys: RefCell::default(),
        })
    }

    pub fn text(&self) -> String {
        checksummed(&self.body)
    }

    /// The same list, but with another signer in the place of one.
    pub fn with_a_stranger(&self) -> Rc<List> {
        let one = self.signers.iter().find(|signer| !signer.ours).unwrap();
        let body = self.body.replace(&one.tpub, &tpub(99, &one.origin));
        List::read(checksummed(&body).as_bytes()).unwrap()
    }

    fn steps(&self, path: KeyPath) -> Vec<ChildNumber> {
        let account = [48, 1, self.account, 2].map(|n| n + HARDENED);
        let steps = account.into_iter().chain([path.change as u32, path.index]);
        steps.map(ChildNumber::from).collect()
    }

    fn at(&self, path: KeyPath) -> Place {
        let mut known = self.keys.borrow_mut();
        let new = || {
            let path = KeyPath {
                taproot: false,
                account: self.account,
                ..path
            };
            let steps = self.steps(path);
            let secret = WALLET.child(&steps).private_key;
            let public = secret.public_key(&WALLET.library).serialize();
            let branch = &self.branches[path.change as usize];
            let witness = branch.at_derivation_index(path.index).unwrap();
            let witness = witness.explicit_script().unwrap();
            assert!(witness.as_bytes().windows(33).any(|key| key == public));
            let mut others = vec![];
            for signer in self.signers.iter().filter(|signer| !signer.ours) {
                let child = signer.key.derive_pub(&WALLET.library, &&steps[4..]);
                let origin = signer.origin.extend(&steps[4..]);
                let name = child.unwrap().public_key.serialize().to_vec();
                others.push((
                    name,
                    claim_of(signer.fingerprint.to_bytes(), origin.as_ref()),
                ));
            }
            let key = Key {
                path,
                secret,
                public,
                script: witness.to_p2wsh(),
                witness: Some(witness),
            };
            (key, others)
        };
        known
            .entry((path.change, path.index))
            .or_insert_with(new)
            .clone()
    }

    /// Our key there. The branch and the index of the path are enough.
    pub fn key(&self, path: KeyPath) -> Key {
        self.at(path).0
    }

    /// The fields for an input or output with this key of ours, as an honest computer writes them.
    pub fn claim(&self, input: bool, key: &Key) -> Vec<Field> {
        let named = |name: &[u8]| [&[if input { 6 } else { 2 }], name].concat();
        let ours = claim_of(WALLET.fingerprint, &self.steps(key.path));
        let mut fields = vec![(named(&key.public), ours)];
        let others = self.at(key.path).1.into_iter();
        fields.extend(others.map(|(name, origin)| (named(&name), origin)));
        let witness = key.witness.as_ref().unwrap().to_bytes();
        fields.push((vec![if input { 5 } else { 1 }], witness));
        fields
    }

    /// Our key that this map is about. The outer `None` means that the file must be refused.
    pub fn owner(
        &self,
        map: &[Field],
        input: bool,
        script: &bitcoin::Script,
    ) -> Option<Option<Key>> {
        let (kind, tap, witness) = if input { (6, 0x16, 5) } else { (2, 7, 1) };
        let mut claims = map.iter().filter(|(key, value)| {
            let origin = match key[0] {
                first if first == kind => &value[..],
                first if first == tap => value.get(1..).unwrap_or_default(),
                _ => &[],
            };
            origin.starts_with(&WALLET.fingerprint)
        });
        let Some((name, origin)) = claims.next() else {
            return Some(None);
        };
        let numbers = origin.get(origin.len().checked_sub(8)?..)?;
        let [change, index] = [0, 4].map(|at| {
            let number = numbers[at..at + 4].try_into().unwrap();
            u32::from_le_bytes(number)
        });
        if claims.next().is_some() || change > 1 || index >= HARDENED {
            return None;
        }
        let key = self.key(KeyPath {
            taproot: false,
            account: self.account,
            change: change == 1,
            index,
        });
        let inside = crate::payment::plain(map, witness)?;
        let good = *name == [&[kind], &key.public[..]].concat()
            && *origin == claim_of(WALLET.fingerprint, &self.steps(key.path))
            && *script == *key.script
            && inside.map_or(!input, |inside| {
                inside[..] == *key.witness.as_ref().unwrap().as_bytes()
            });
        good.then_some(Some(key))
    }

    /// Everything that the user must see before the list is approved, with the number of each page. A signer has
    /// several pages with one number.
    pub fn pages(&self) -> BTreeSet<(usize, Page)> {
        let (required, count) = self.threshold;
        let first = [&format!("{required} of {count}"), "Compare every signer."];
        let mut pages = vec![("Shared wallet".to_string(), words(&first))];
        let mut numbers = vec![1];
        for (i, signer) in self.signers.iter().enumerate() {
            let what = if signer.ours { "(this device)" } else { "path" };
            let path = cut(&signer.path, 21);
            for at in 0..path.len().div_ceil(5).max(1) {
                let mut rows = vec![format!("Fingerprint {}", signer.fingerprint)];
                rows.extend(path.iter().skip(5 * at).take(5).cloned());
                pages.push((format!("Signer {} {what}", i + 1), rows));
            }
            let groups = cut(&signer.tpub, 12).into_iter().enumerate();
            let groups =
                groups.map(|(i, row)| format!("{:02} {}", 3 * i + 1, cut(&row, 4).join(" ")));
            for rows in groups.collect::<Vec<_>>().chunks(6) {
                pages.push((format!("Signer {} tpub groups", i + 1), rows.to_vec()));
            }
            numbers.resize(pages.len(), i + 2);
        }
        if required == count {
            let rows = [
                "Every signer is",
                "required to spend.",
                "Lose one signer and",
                "you lose the coins.",
            ];
            pages.push(("Warning: all signers".into(), words(&rows)));
            numbers.push(count + 2);
        }
        let rows = ["Is this the list", "you agreed to use?"];
        pages.push(("Approve shared wallet".into(), words(&rows)));
        numbers.push(numbers[numbers.len() - 1] + 1);
        numbers.into_iter().zip(pages).collect()
    }

    /// The one page of a saved approval with this name.
    pub fn saved_page(&self, name: &str) -> BTreeSet<(usize, Page)> {
        let (required, count) = self.threshold;
        let all: Vec<_> = self
            .signers
            .iter()
            .map(|s| s.fingerprint.to_string())
            .collect();
        let mut rows = words(&[name.trim_end(), &format!("{required} of {count}")]);
        rows.extend(all.chunks(2).map(|two| two.join(" ")));
        rows.push("Open this wallet?".into());
        rows.retain(|row| !row.is_empty());
        BTreeSet::from([(1, ("Saved approval".into(), rows))])
    }

    /// The file that saves the approval, by the rules in `docs/shared-wallets.md`.
    pub fn approval(&self, name: &[u8]) -> Vec<u8> {
        let key = WALLET.child(&[ChildNumber::from(u32::MAX)]).private_key;
        let mut code = HmacEngine::<sha512::Hash>::new(&key.secret_bytes());
        let label = &b"Oxivault shared wallet approval v1"[..];
        for part in [label, &[name.len() as u8], name, self.body.as_bytes()] {
            code.input(part);
        }
        let code = Hmac::from_engine(code).to_byte_array();
        let text = self.text();
        [MAGIC, &[name.len() as u8], name, &code, text.as_bytes()].concat()
    }

    /// The list and the name in a file, if our wallet has made it and nobody has changed it.
    pub fn saved(file: &[u8]) -> Option<(Rc<List>, String)> {
        let (length, rest) = file.strip_prefix(MAGIC)?.split_first()?;
        let name = rest.get(..*length as usize)?;
        let list = List::read(rest.get(name.len() + 64..)?)?;
        let printable =
            (1..=20).contains(&name.len()) && name.iter().all(|b| (32..127).contains(b));
        let same = printable && list.approval(name) == file;
        same.then(|| (list, String::from_utf8(name.to_vec()).unwrap()))
    }

    pub fn same_as(&self, other: &List) -> bool {
        self.body == other.body
    }
}

fn claim_of(fingerprint: [u8; 4], steps: &[ChildNumber]) -> Vec<u8> {
    let numbers = steps.iter().flat_map(|n| u32::from(*n).to_le_bytes());
    fingerprint.into_iter().chain(numbers).collect()
}

// ---- Building ----

fn root(signer: u8) -> Xpriv {
    match signer {
        0 => WALLET.child(&[]),
        _ => Xpriv::new_master(NetworkKind::Test, &[signer; 32]).unwrap(),
    }
}

/// The key of a signer at this path. 0 is our wallet.
fn tpub(signer: u8, path: &DerivationPath) -> String {
    type Known = HashMap<(u8, DerivationPath), String>;
    thread_local!(static KNOWN: RefCell<Known> = RefCell::default());
    let new = || {
        let key = root(signer).derive_priv(&WALLET.library, path).unwrap();
        Xpub::from_priv(&WALLET.library, &key).to_string()
    };
    KNOWN.with_borrow_mut(|known| {
        let known = known.entry((signer, path.clone()));
        known.or_insert_with(new).clone()
    })
}

/// A list as text, and whether the signer has to take it. Half of them have nothing wrong.
pub fn a_list(input: &mut Input) -> (Vec<u8>, bool) {
    let (shape, style, damage) = (input.byte(), input.byte(), input.below(16));
    let mut count = 2 + (shape & 3);
    let mut required = 2 + (shape >> 2 & 3) % (count - 1);
    let own = (shape >> 4) % count;
    match damage {
        8 => required = [1, count + 1][(shape >> 7) as usize],
        9 => count = 6,
        _ => {}
    }
    let account = [0, 0, 1, 0x7fff_ffff][style as usize & 3];
    let usual = format!("48h/1h/{account}h/2h");
    let mut signers = vec![];
    for i in 0..count {
        // Who it is, whose fingerprint stands there, and where the key is said to be and is.
        let who = if i == own { 0 } else { i + 1 };
        let path = match style >> 2 & 3 {
            _ if i == own => usual.clone(),
            2 => String::new(),
            3 => vec!["7"; 40].join("/"),
            _ => usual.clone(),
        };
        signers.push((who, who, path.clone(), path));
    }
    let next = (own + 1) as usize % count as usize;
    let own = own as usize;
    match damage {
        10 => signers[next].1 = 0,
        11 => (signers[own].0, signers[own].1) = (77, [77, 0][(shape >> 7) as usize]),
        12 => signers[next].0 = 0,
        13 => signers[own].2 = format!("48h/1h/{}h/2h", account ^ 1),
        14 => signers[own].3 = format!("48h/1h/{}h/2h", account ^ 1),
        _ => {}
    }
    let mut keys = String::new();
    for (who, named, said, path) in signers {
        let mut fingerprint = root(named).fingerprint(&WALLET.library).to_string();
        if style & 0x10 != 0 {
            fingerprint = fingerprint.to_uppercase();
        }
        let slash = if said.is_empty() { "" } else { "/" };
        let mark = if style & 0x20 != 0 { "'" } else { "h" };
        let said = said.replace('h', mark);
        let key = tpub(who, &path.parse().unwrap());
        keys += &format!(",[{fingerprint}{slash}{said}]{key}/<0;1>/*");
    }
    let body = format!("wsh(sortedmulti({required}{keys}))");
    if damage != 15 {
        return (checksummed(&body).into_bytes(), damage < 8);
    }
    // Anything at up to four places, mostly with a checksum that fits.
    let mut bytes = body.into_bytes();
    let fits = input.below(8) != 0;
    for _ in 0..1 + input.below(4) {
        let at = input.half() as usize % bytes.len();
        bytes[at] = b' ' + input.byte() % 95;
    }
    let body = String::from_utf8(bytes).unwrap();
    let text = if fits { checksummed(&body) } else { body };
    (text.into_bytes(), false)
}

// ---- The core ----

/// Goes through all pages of the core. They must say what this reading says.
pub fn approve<'a>(mut session: WalletSession<'a>, list: &List) -> SharedWallet<'a> {
    let signers = &mut list.signers.iter();
    for number in 1.. {
        let last = number == session.page_count();
        match session.page().ok().unwrap() {
            WalletPage::Threshold { required, signers } => {
                assert_eq!((required as usize, signers), list.threshold);
            }
            WalletPage::Signer {
                this_device,
                fingerprint,
                path,
                tpub,
                ..
            } => {
                let signer = signers.next().unwrap();
                assert!(this_device == signer.ours && path == signer.path.as_bytes());
                assert!(
                    fingerprint == signer.fingerprint.to_bytes() && tpub == signer.tpub.as_bytes()
                );
            }
            WalletPage::AllSignersRequired => assert_eq!(list.threshold.0, list.threshold.1),
            WalletPage::Approve => assert!(last && signers.next().is_none()),
        }
        let key = if last {
            core::Key::Approve
        } else {
            core::Key::Next
        };
        session = match session.press(key) {
            WalletAnswer::Approved(wallet) if last => return wallet,
            WalletAnswer::Reading(next) if !last => next,
            _ => break,
        };
    }
    panic!("the pages of the list have ended early")
}

/// The approval that the core saves is the one that this reading makes, and opens the wallet. A changed one does not.
fn check_approval(input: &mut Input, wallet: &SharedWallet, list: &List) {
    let name = [&b"A "[..], input.bytes(18)].concat();
    let mut file = vec![0; 20_000];
    let Ok(length) = save_approval(&WALLET.curve, wallet, &name, &mut file) else {
        return assert!(!name.iter().all(|byte| (32..127).contains(byte)));
    };
    file.truncate(length);
    assert!(file == list.approval(&name), "another approval");
    let at = input.half() as usize % file.len();
    file[at] ^= input.byte();
    let confirmed = match RegisteredSession::open(&WALLET.curve, &WALLET.core, &file) {
        Ok(OpenApproval::Confirm(session)) => {
            matches!(
                session.press(core::Key::Approve),
                RegisteredAnswer::Approved(_)
            )
        }
        _ => false,
    };
    assert_eq!(
        confirmed,
        List::saved(&file).is_some(),
        "a changed approval"
    );
}

pub fn run(bytes: &[u8]) {
    let mut input = Input::new(bytes);
    let (text, good) = a_list(&mut input);
    let session = WalletSession::new(&WALLET.curve, &WALLET.core, &text);
    let session = match session {
        Ok(session) => session,
        Err(refusal) => {
            let list = String::from_utf8_lossy(&text);
            return assert!(!good, "a good list is refused: {}\n{list}", reason(refusal));
        }
    };
    let list = List::read(&text).expect("the signer takes a list that it must refuse");
    let wallet = approve(session, &list);
    if input.below(8) == 1 {
        return check_approval(&mut input, &wallet, &list);
    }
    let (file, good) = build(&mut input, Some(&list));
    check(&file, good, Some((&list, &wallet)));
}
