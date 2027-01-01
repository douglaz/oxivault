//! There is no way to a [`SigningRequest`](crate::SigningRequest) around the user. The proofs take
//! this from Rust's privacy rules, so it is checked here: each program below must be refused by
//! the compiler with the given error.
//!
//! The only way, which leads there after the last page:
//!
//! ```
//! # use oxivault_signer_core::*;
//! fn sign(session: Session) -> Option<SigningRequest> {
//!     match session.press(Key::Approve) {
//!         Answer::Approved(request) => Some(request),
//!         _ => None,
//!     }
//! }
//! ```
//!
//! Approving a review that nobody has read:
//!
//! ```compile_fail,E0624
//! # use oxivault_signer_core::*;
//! fn hurry(review: Review) {
//!     let _ = review.decide(todo!());
//! }
//! ```
//!
//! Making the values by hand:
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn forge(review: Review<'_>) -> Review<'_> {
//!     Review { fee: 0, ..review }
//! }
//! ```
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn forge<'a>(request: SigningRequest<'a>, file: Psbt<'a>) -> SigningRequest<'a> {
//!     SigningRequest { file, ..request }
//! }
//! ```
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn forge<'a>(psbt: Psbt<'a>, inputs: &'a [u8]) -> Psbt<'a> {
//!     Psbt { inputs, ..psbt }
//! }
//! ```
//!
//! Changing them, or taking the file out of a review:
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn cheapen(review: &mut Review) {
//!     review.fee = 0;
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn swap<'a>(request: &mut SigningRequest<'a>, other: Psbt<'a>) {
//!     request.file = other;
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn swap<'a>(psbt: &mut Psbt<'a>, inputs: &'a [u8]) {
//!     psbt.inputs = inputs;
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn peek(review: Review<'_>) -> Psbt<'_> {
//!     review.file
//! }
//! ```
//!
//! Changing the bytes of the file, or the wallet's keys, after the review:
//!
//! ```compile_fail,E0506
//! # use oxivault_signer_core::*;
//! fn change_file<C: Curve>(
//!     curve: &C,
//!     master: &Master,
//!     file: &mut [u8],
//!     space: &mut [WalletKey],
//! ) -> Option<()> {
//!     let review = Review::new(curve, master, Psbt::parse(file).ok()?, space).ok()?;
//!     file[100] = 0;
//!     Session::new(review).ok()?.press(Key::Approve);
//!     Some(())
//! }
//! ```
//!
//! ```compile_fail,E0506
//! # use oxivault_signer_core::*;
//! fn change_key<C: Curve>(
//!     curve: &C,
//!     master: &Master,
//!     psbt: Psbt<'_>,
//!     space: &mut [WalletKey],
//! ) -> Option<()> {
//!     let review = Review::new(curve, master, psbt, space).ok()?;
//!     space[0].public_key = [2; 33];
//!     Session::new(review).ok()?.press(Key::Approve);
//!     Some(())
//! }
//! ```
//!
//! Making a wallet without words, or reading its secret:
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn forge(key: PrivateKey) -> Master {
//!     Master { key, fingerprint: [0; 4] }
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn leak(key: PrivateKey) -> [u8; 32] {
//!     key.secret
//! }
//! ```
//!
//! Making a signature, which only signing does:
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn forge(encoded: [u8; 72]) -> Signature {
//!     Signature { encoded, length: 72 }
//! }
//! ```
//!
//! Reading one review in two sessions, also after a copy, or starting from nothing:
//!
//! ```compile_fail,E0382
//! # use oxivault_signer_core::*;
//! fn insist(review: Review) {
//!     let _ = Session::new(review);
//!     let _ = Session::new(review);
//! }
//! ```
//!
//! ```compile_fail,E0277
//! # use oxivault_signer_core::*;
//! fn needs_clone<T: Clone>() {}
//! needs_clone::<Review>();
//! ```
//!
//! ```compile_fail,E0277
//! # use oxivault_signer_core::*;
//! fn needs_default<T: Default>() {}
//! needs_default::<SigningRequest>();
//! ```
//!
//! Going to another page of a session without a key, or using it again after a key:
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn skip(session: &mut Session) {
//!     session.position = 9;
//! }
//! ```
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn skip(session: Session<'_>) -> Session<'_> {
//!     Session { position: 9, ..session }
//! }
//! ```
//!
//! ```compile_fail,E0382
//! # use oxivault_signer_core::*;
//! fn insist(session: Session) {
//!     let _ = session.press(Key::Cancel);
//!     let _ = session.press(Key::Approve);
//! }
//! ```
//!
//! Only a checked wallet session can make the approval token.
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn swap(wallet: SharedWallet<'_>) -> SharedWallet<'_> {
//!     SharedWallet { account: 1, ..wallet }
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn skip(session: &mut WalletSession<'_>) {
//!     session.position = 9;
//! }
//! ```
//!
//! The saved code is not an approval. The checked session must take the user's answer.
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn skip(session: RegisteredSession<'_>) -> SharedWallet<'_> {
//!     session.wallet
//! }
//! ```
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn rename<'a>(session: RegisteredSession<'a>, name: &'a [u8]) -> RegisteredSession<'a> {
//!     RegisteredSession { name, ..session }
//! }
//! ```
//!
//! A parsed descriptor cannot open a payment review.
//!
//! ```compile_fail,E0308
//! # use oxivault_signer_core::*;
//! fn pay<'a, C: Curve>(curve: &C, list: &'a Descriptor<'a>, file: Psbt<'a>, keys: &'a mut [WalletKey]) {
//!     let _ = SharedReview::new(curve, list, file, keys);
//! }
//! ```
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn skip(review: SharedReview<'_>) -> SharedSigningRequest<'_> {
//!     SharedSigningRequest { review }
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn hurry(session: &mut SharedPaymentSession<'_>) {
//!     session.position = 9;
//! }
//! ```
//!
//! A message approval cannot be made, repurposed, skipped to or reused.
//!
//! ```compile_fail,E0451
//! # use oxivault_signer_core::*;
//! fn forge<'a>(master: &'a Master, key: WalletKey, text: &'a [u8]) -> MessageRequest<'a> {
//!     MessageRequest { master, key, text }
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn change<'a>(request: &mut MessageRequest<'a>, other: &'a [u8]) {
//!     request.text = other;
//! }
//! ```
//!
//! ```compile_fail,E0616
//! # use oxivault_signer_core::*;
//! fn skip(session: &mut MessageSession) {
//!     session.position = 3;
//! }
//! ```
//!
//! ```compile_fail,E0382
//! # use oxivault_signer_core::*;
//! fn again<C: Curve>(request: MessageRequest, curve: &C) {
//!     let _ = request.sign(curve);
//!     let _ = request.sign(curve);
//! }
//! ```
