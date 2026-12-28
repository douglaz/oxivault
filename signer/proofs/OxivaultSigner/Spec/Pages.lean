import OxivaultSigner.Spec.Review
import OxivaultSigner.Spec.Texts

/-!
# The pages that the user reads

Everything that a review tells, as pages of a title and at most six rows. The user goes through all of
them before approving. This text is our own: no standard says how a signer should put it.
-/

namespace Spec

structure Page where
  title : List UInt8
  rows : List (List UInt8)

/-- As many pages as these rows need, six on each, all with the same title. No rows, no page. -/
def pagesOf (title : List UInt8) (rows : List (List UInt8)) : List Page :=
  (cut 6 rows).map fun rows => { title, rows }

/-- What a review tells: what each output is worth and where it goes, the sums, the
effective lock and the longest delay in blocks. -/
structure Told where
  outputs : List (Nat × Destination)
  /-- what somebody else receives, and what is attached to data -/
  others : Nat
  /-- what our own addresses receive that are not change -/
  ourselves : Nat
  fee : Nat
  lockHeight : Nat
  delay : Nat

/-! ## The outputs -/

/-- One word for where an output goes. -/
def Destination.word : Destination → List UInt8
  | .change _ => ascii "change"
  | .own _ _ => ascii "yourself"
  | .address _ => ascii "payment"
  | .data _ => ascii "data"

/-- An address has 16 characters in a row, in groups of four, and a path has 20. -/
def addressRows (address : List UInt8) : List (List UInt8) := (cut 16 address).map spaced
def pathRows (path : KeyPath) : List (List UInt8) := cut 20 (pathText path)
/-- Eight bytes in a row, which are 16 digits. -/
def dataRows (bytes : List UInt8) : List (List UInt8) := (cut 8 bytes).map fun b => spaced (hex b)

/-- Where an output goes, in full. -/
def Destination.rows : Destination → List (List UInt8)
  | .change path => ascii "comes back to you at" :: pathRows path
  | .own path text => addressRows text ++ pathRows path
  | .address text => addressRows text
  | .data bytes => ascii "is lost, with data" :: dataRows bytes

/-- For example "Output 1 of 3: payment". -/
def outputTitle (number count : Nat) (destination : Destination) : List UInt8 :=
  ascii "Output " ++ decimal number ++ ascii " of " ++ decimal count ++ ascii ": " ++ destination.word

/-- The outputs are numbered from 1. -/
def Told.outputPages (told : Told) : List Page :=
  told.outputs.zipIdx.flatMap fun ((amount, destination), i) =>
    pagesOf (outputTitle (i + 1) told.outputs.length destination)
      (amountText amount :: destination.rows)

/-! ## The sums, the warnings and the question -/

def Told.sums (told : Told) : List Page :=
  pagesOf (ascii "Totals")
    [ascii "To others", amountText told.others,
      ascii "To you besides change", amountText told.ourselves,
      ascii "Fee", amountText told.fee]

/-- Amounts sent to addresses of others, including zero amounts. -/
def paymentsToOthers (outputs : List (Nat × Destination)) : List Nat :=
  outputs.filterMap fun output => match output.2 with
    | .address _ => some output.1
    | _ => none

/-- The part of the "To others" total lost to data. -/
def lostToData (outputs : List (Nat × Destination)) : Nat :=
  (outputs.filterMap fun output => match output.2 with
    | .data _ => some output.1
    | _ => none).sum

/-- Count only the part of "To others" paid to addresses. If there are no such
addresses, count payments to our own addresses besides change instead. -/
def Told.payments (told : Told) : Nat :=
  if (paymentsToOthers told.outputs).isEmpty then told.ourselves
  else told.others - lostToData told.outputs

/-- The fee is above 5 % of the payments. -/
def Told.HighFee (told : Told) : Prop := told.fee * 100 > told.payments * 5

def highFee (fee payments : Nat) : List Page :=
  pagesOf (ascii "Warning: high fee")
    [ascii "The fee is above 5 %", ascii "of what is paid.",
      ascii "Fee", amountText fee, ascii "Paid", amountText payments]

/-- An output pays one of our own addresses that is outside of the limits for change. -/
def Told.HasOwn (told : Told) : Prop := ∃ output ∈ told.outputs, ∃ p a, output.2 = .own p a

def notChange : List Page :=
  pagesOf (ascii "Warning: not change")
    [ascii "An output pays one of", ascii "your own addresses,",
      ascii "but it is not where", ascii "change should go."]

/-- An output pays an address that is not known to be ours. -/
def Told.HasPayment (told : Told) : Prop := ∃ output ∈ told.outputs, ∃ a, output.2 = .address a

def noPayment : List Page :=
  pagesOf (ascii "Warning: no payment") [ascii "No output pays", ascii "anybody else."]

open Classical in
noncomputable def Told.warnings (told : Told) : List Page :=
  (if told.HighFee then highFee told.fee told.payments else []) ++
  (if told.HasOwn then notChange else []) ++
  (if told.HasPayment then [] else noPayment)

def heightRows (height : Nat) : List (List UInt8) :=
  [ascii "The network accepts", ascii "this payment only", ascii "after block", decimal height,
    ascii "If it has not arrived", ascii "do not pay again."]

def heightPages (height : Nat) : List Page :=
  if height = 0 then [] else pagesOf (ascii "Block height") (heightRows height)

/-- Only the longest delay is shown, and the coin that needs it may have waited already. So the page says "may". -/
def delayRows (blocks : Nat) : List (List UInt8) :=
  [ascii "This payment may wait", ascii "until one coin has", decimal blocks, ascii "confirmations.",
    ascii "If it has not arrived", ascii "do not pay again."]

def delayPages (blocks : Nat) : List Page :=
  if blocks = 0 then [] else pagesOf (ascii "Age of the coins") (delayRows blocks)

/-- The last page. Only here can the user approve. -/
def question : List Page :=
  pagesOf (ascii "Sign this transaction?") [ascii "You have now seen all", ascii "there is to see."]

/-- All pages, in their order. -/
noncomputable def Told.pages (told : Told) : List Page :=
  told.outputPages ++ told.sums ++ told.warnings ++ heightPages told.lockHeight ++ delayPages told.delay ++
    question

/-! ## What the review of a transaction tells -/

/-- The inputs of `t` spend the outputs `spent`, and its outputs go to these destinations. -/
def tells (t : Transaction) (spent : List Output) (destinations : List Destination) : Told where
  outputs := (t.outputs.map Output.amount).zip destinations
  others := totalTo Destination.isOther t.outputs destinations
  ourselves := totalTo Destination.isOwn t.outputs destinations
  fee := total spent - total t.outputs
  lockHeight := t.effectiveLock
  delay := t.longestDelay

end Spec
