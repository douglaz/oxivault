import OxivaultSigner.Proofs.Review
import OxivaultSigner.Proofs.SharedPath

/-! # One script per list, one reading per shared payment

The lemmas behind S7 and S8. None of them mentions Rust. A script of `sortedmulti` can be read back:
it has one threshold and one set of keys. The order of the signers in a list does not reach the
script. A shared payment has one reading, and that reading follows a rearrangement of its rows.
-/

open Spec Spec.Shared

namespace Proofs.Shared

/-! ## Rows -/

/-- Each member of a list of rows has its partner. -/
theorem row_of_mem {α β : Type} {R : α → β → Prop} {l : List α} {x : List β}
    (h : List.Forall₂ R l x) : ∀ a ∈ l, ∃ b, b ∈ x ∧ R a b := by
  induction h with
  | nil => intro a m; simp at m
  | cons r _ ih =>
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, by simp, r⟩
    · obtain ⟨b, mb, rb⟩ := ih a m
      exact ⟨b, by simp [mb], rb⟩

theorem row_of_partner {α β : Type} {R : α → β → Prop} {l : List α} {x : List β}
    (h : List.Forall₂ R l x) : ∀ b ∈ x, ∃ a, a ∈ l ∧ R a b := by
  induction h with
  | nil => intro b m; simp at m
  | cons r _ ih =>
    intro b m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, by simp, r⟩
    · obtain ⟨a, ma, ra⟩ := ih b m
      exact ⟨a, by simp [ma], ra⟩

theorem rows_exist {α β : Type} {R : α → β → Prop} : ∀ (l : List α),
    (∀ a ∈ l, ∃ b, R a b) → ∃ x, List.Forall₂ R l x := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], .nil⟩
  | cons a l ih =>
    intro each
    obtain ⟨b, r⟩ := each a (by simp)
    obtain ⟨x, rs⟩ := ih (fun a' m => each a' (by simp [m]))
    exact ⟨b :: x, .cons r rs⟩

theorem zip_snd {α β : Type} : ∀ (a : List α) (b : List β), a.length = b.length →
    (a.zip b).map Prod.snd = b := by
  intro a
  induction a with
  | nil =>
    intro b len
    cases b with
    | nil => rfl
    | cons y ys => simp at len
  | cons x xs ih =>
    intro b len
    cases b with
    | nil => simp at len
    | cons y ys => simp [ih ys (by simpa using len)]

theorem zip_fst {α β : Type} : ∀ (a : List α) (b : List β), a.length = b.length →
    (a.zip b).map Prod.fst = a := by
  intro a
  induction a with
  | nil => intro b _; simp
  | cons x xs ih =>
    intro b len
    cases b with
    | nil => simp at len
    | cons y ys => simp [ih ys (by simpa using len)]

/-- Rows that are determined one by one follow a rearrangement of their list. -/
theorem rows_perm {α β : Type} {R : α → β → Prop} (one : ∀ a b c, R a b → R a c → b = c)
    {l l' : List α} (perm : l.Perm l') : ∀ {x x' : List β},
    List.Forall₂ R l x → List.Forall₂ R l' x' → (l.zip x).Perm (l'.zip x') := by
  induction perm with
  | nil =>
    intro x x' h h'
    cases h
    cases h'
    exact .nil
  | cons a _ ih =>
    intro x x' h h'
    rcases h with _ | ⟨r, rs⟩
    rcases h' with _ | ⟨r', rs'⟩
    obtain rfl := one _ _ _ r r'
    simp only [List.zip_cons_cons]
    exact (ih rs rs').cons _
  | swap a b l =>
    intro x x' h h'
    rcases h with _ | ⟨r1, _ | ⟨r2, h2⟩⟩
    rcases h' with _ | ⟨r1', _ | ⟨r2', h2'⟩⟩
    obtain rfl := one _ _ _ r1 r2'
    obtain rfl := one _ _ _ r2 r1'
    obtain rfl := rows_unique one h2 h2'
    simp only [List.zip_cons_cons]
    exact List.Perm.swap _ _ _
  | trans p1 _ ih1 ih2 =>
    intro x x' h h'
    obtain ⟨mid, hm⟩ := rows_exist (R := R) _ (fun a m => by
      obtain ⟨b, -, r⟩ := row_of_mem h a (p1.mem_iff.mpr m)
      exact ⟨b, r⟩)
    exact (ih1 h hm).trans (ih2 hm h')

theorem mapM_rows {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β},
    l.mapM f = some ys → List.Forall₂ (fun a b => f a = some b) l ys := by
  intro l
  induction l with
  | nil =>
    intro ys h
    simp at h
    subst ys
    exact .nil
  | cons a l ih =>
    intro ys h
    rw [List.mapM_cons] at h
    cases ha : f a <;> cases hl : l.mapM f <;> simp [ha, hl] at h
    subst ys
    exact .cons ha (ih hl)

theorem rows_mapM {α β : Type} {f : α → Option β} {l : List α} {ys : List β}
    (h : List.Forall₂ (fun a b => f a = some b) l ys) : l.mapM f = some ys := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp [List.mapM_cons, ha, ih]

/-- A rearranged list maps to the rearranged results, or fails as the first one does. -/
theorem mapM_perm {α β : Type} {f : α → Option β} {l l' : List α} (perm : l.Perm l')
    {ys : List β} (h : l.mapM f = some ys) : ∃ ys', l'.mapM f = some ys' ∧ ys.Perm ys' := by
  have rows := mapM_rows h
  obtain ⟨ys', rows'⟩ := rows_exist (R := fun a b => f a = some b) l' (fun a m => by
    obtain ⟨b, -, r⟩ := row_of_mem rows a (perm.mem_iff.mpr m)
    exact ⟨b, r⟩)
  refine ⟨ys', rows_mapM rows', ?_⟩
  have zipped := (rows_perm (fun a b c g g' => Option.some.inj (g.symm.trans g')) perm
    rows rows').map Prod.snd
  rwa [zip_snd _ _ rows.length_eq, zip_snd _ _ rows'.length_eq] at zipped

/-! ## Compressed points have 33 bytes -/

theorem compressed_length {P : Secp256k1.Point} {b : List UInt8}
    (h : P.compressed = some b) : b.length = 33 := by
  cases P with
  | infinity => simp [Secp256k1.Point.compressed] at h
  | affine x y =>
    simp only [Secp256k1.Point.compressed, Option.some.injEq] at h
    subst h
    simp

theorem tweak_length {key : List UInt8} {tweak : Nat} {b : List UInt8}
    (h : Secp256k1.tweakPublic key tweak = some b) : b.length = 33 := by
  unfold Secp256k1.tweakPublic at h
  split at h
  · contradiction
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨point, -, h⟩ := h
    exact compressed_length h

theorem child_length {parent : PublicChild} {i : Nat} {kid : PublicChild}
    (h : ckdPub parent i = some kid) : kid.point.length = 33 ∧ i < 2 ^ 31 := by
  unfold ckdPub at h
  split at h
  · contradiction
  · rename_i small
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨point, tweaked, rfl⟩ := h
    exact ⟨tweak_length tweaked, by omega⟩

/-- A derived child is a compressed point at a normal index. -/
theorem childAt_length {key : ExtendedPublicKey} {change : Bool} {index : Nat}
    {kid : PublicChild} (h : childAt key change index = some kid) :
    kid.point.length = 33 ∧ index < 2 ^ 31 := by
  unfold childAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨branch, -, h⟩ := h
  exact child_length h

theorem point_of_child {key : ExtendedPublicKey} {change : Bool} {index : Nat}
    {point : List UInt8} (h : (childAt key change index).map (·.point) = some point) :
    point.length = 33 ∧ index < 2 ^ 31 := by
  cases kid : childAt key change index with
  | none => rw [kid] at h; simp at h
  | some k =>
    rw [kid] at h
    simp at h
    subst h
    exact childAt_length kid

theorem kids_length {signers : List Signer} {change : Bool} {index : Nat}
    {kids : List PublicChild}
    (made : signers.mapM (fun signer => childAt signer.key change index) = some kids) :
    ∀ x ∈ kids.map (·.point), x.length = 33 := by
  intro x mem
  obtain ⟨kid, mk, rfl⟩ := List.mem_map.mp mem
  obtain ⟨s, -, r⟩ := row_of_partner (mapM_rows made) kid mk
  exact (childAt_length r).1

/-! ## The script can be read back -/

/-- BIP-383's script for keys in the order given: the threshold, a direct push of each key, the
number of keys and OP_CHECKMULTISIG. -/
def multi (required : Nat) (keys : List (List UInt8)) : List UInt8 :=
  UInt8.ofNat (0x50 + required) :: keys.flatMap (fun key => 0x21 :: key) ++
    [UInt8.ofNat (0x50 + keys.length), 0xae]

/-- BIP-67's order, as the specification writes it. -/
def byteOrder (a b : List UInt8) : Bool := decide (ofBigEndian a ≤ ofBigEndian b)

theorem sortedScript_eq (required : Nat) (keys : List (List UInt8)) :
    sortedScript required keys = multi required (keys.mergeSort byteOrder) :=
  congrArg (fun n => UInt8.ofNat (0x50 + required) ::
      (keys.mergeSort byteOrder).flatMap (fun key => 0x21 :: key) ++ [UInt8.ofNat (0x50 + n), 0xae])
    (List.length_mergeSort keys : (keys.mergeSort byteOrder).length = keys.length).symm

/-- Pushes of 33 bytes each can be cut apart again. -/
theorem pushes_injective : ∀ (a b : List (List UInt8)), (∀ k ∈ a, k.length = 33) →
    (∀ k ∈ b, k.length = 33) →
    a.flatMap (fun key => 0x21 :: key) = b.flatMap (fun key => 0x21 :: key) → a = b := by
  intro a
  induction a with
  | nil =>
    intro b _ _ h
    cases b with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    intro b ha hb h
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.flatMap_cons, List.cons_append] at h
      have rest := (List.cons.inj h).2
      obtain ⟨hx, tail⟩ := List.append_inj rest (by rw [ha x (by simp), hb y (by simp)])
      subst hx
      rw [ih ys (fun k m => ha k (by simp [m])) (fun k m => hb k (by simp [m])) tail]

/-- The script gives back its threshold and its keys in their order. -/
theorem multi_injective {k k' : Nat} {keys keys' : List (List UInt8)}
    (hk : k ≤ 16) (hk' : k' ≤ 16)
    (len : ∀ x ∈ keys, x.length = 33) (len' : ∀ x ∈ keys', x.length = 33)
    (h : multi k keys = multi k' keys') : k = k' ∧ keys = keys' := by
  unfold multi at h
  obtain ⟨front, -⟩ := List.append_inj' h rfl
  obtain ⟨first, pushes⟩ := List.cons.inj front
  have same := byte_inj (by omega) (by omega) first
  exact ⟨by omega, pushes_injective keys keys' len len' pushes⟩

/-- Sorting forgets the order in which keys of one length were given. -/
theorem sort_perm {a b : List (List UInt8)} (len : ∀ x ∈ a, x.length = 33) (perm : a.Perm b) :
    a.mergeSort byteOrder = b.mergeSort byteOrder := by
  have trans : ∀ x y z, byteOrder x y → byteOrder y z → byteOrder x z := by
    simp only [byteOrder, decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ x y, (byteOrder x y || byteOrder y x) = true := by
    simp only [byteOrder, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  refine List.Perm.eq_of_pairwise ?_ (List.pairwise_mergeSort trans total a)
    (List.pairwise_mergeSort trans total b)
    ((List.mergeSort_perm a byteOrder).trans (perm.trans (List.mergeSort_perm b byteOrder).symm))
  intro x y hx hy hxy hyx
  have both : ofBigEndian x = ofBigEndian y :=
    Nat.le_antisymm (of_decide_eq_true hxy) (of_decide_eq_true hyx)
  have mx : x ∈ a := (List.mergeSort_perm a byteOrder).mem_iff.mp hx
  have my : y ∈ a := perm.mem_iff.mpr ((List.mergeSort_perm b byteOrder).mem_iff.mp hy)
  have ex := Derive.bigEndian_of x 33 (len x mx)
  have ey := Derive.bigEndian_of y 33 (len y my)
  rw [both] at ex
  exact ex.symm.trans ey

/-- BIP-67. The script does not depend on the order in which the keys are listed. -/
theorem sortedScript_perm {k : Nat} {a b : List (List UInt8)} (len : ∀ x ∈ a, x.length = 33)
    (perm : a.Perm b) : sortedScript k a = sortedScript k b := by
  rw [sortedScript_eq, sortedScript_eq, sort_perm len perm]

/-- One script has one threshold and one set of keys. -/
theorem sortedScript_binds {k k' : Nat} {a b : List (List UInt8)} (hk : k ≤ 16) (hk' : k' ≤ 16)
    (la : ∀ x ∈ a, x.length = 33) (lb : ∀ x ∈ b, x.length = 33)
    (h : sortedScript k a = sortedScript k' b) : k = k' ∧ a.Perm b := by
  rw [sortedScript_eq, sortedScript_eq] at h
  obtain ⟨same, sorted⟩ := multi_injective hk hk'
    (fun x m => la x ((List.mergeSort_perm a byteOrder).mem_iff.mp m))
    (fun x m => lb x ((List.mergeSort_perm b byteOrder).mem_iff.mp m)) h
  have pb := List.mergeSort_perm b byteOrder
  rw [← sorted] at pb
  exact ⟨same, (List.mergeSort_perm a byteOrder).symm.trans pb⟩

/-! ## The script of a list -/

theorem script_children {w : Spec.Shared.Wallet} {change : Bool} {index : Nat}
    {script : List UInt8} (h : Spec.Shared.witnessScript w change index = some script) :
    ∃ kids, w.signers.mapM (fun signer => childAt signer.key change index) = some kids ∧
      (kids.map (·.point)).Nodup ∧ script = sortedScript w.required (kids.map (·.point)) := by
  unfold Spec.Shared.witnessScript at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨kids, made, h⟩ := h
  split at h
  · rename_i nodup
    exact ⟨kids, made, nodup, (Option.some.inj h).symm⟩
  · contradiction

theorem children_script {w : Spec.Shared.Wallet} {change : Bool} {index : Nat}
    {kids : List PublicChild}
    (made : w.signers.mapM (fun signer => childAt signer.key change index) = some kids)
    (nodup : (kids.map (·.point)).Nodup) :
    Spec.Shared.witnessScript w change index =
      some (sortedScript w.required (kids.map (·.point))) := by
  simp [Spec.Shared.witnessScript, made, nodup]

/-- BIP-383. Two lists of the same signers in another order, with one threshold, have the same
script at every branch and index, and fail at the same ones. -/
theorem witnessScript_perm {w w' : Spec.Shared.Wallet} (perm : w.signers.Perm w'.signers)
    (same : w.required = w'.required) (change : Bool) (index : Nat) :
    Spec.Shared.witnessScript w change index = Spec.Shared.witnessScript w' change index := by
  have one : ∀ {a b : Spec.Shared.Wallet}, a.signers.Perm b.signers → a.required = b.required →
      ∀ {script}, Spec.Shared.witnessScript a change index = some script →
        Spec.Shared.witnessScript b change index = some script := by
    intro a b perm same script h
    obtain ⟨kids, made, nodup, rfl⟩ := script_children h
    obtain ⟨kids', made', pk⟩ := mapM_perm perm made
    have points := pk.map (·.point)
    rw [children_script made' (points.nodup_iff.mp nodup), ← same]
    exact congrArg some (sortedScript_perm (kids_length made) points).symm
  cases h : Spec.Shared.witnessScript w change index with
  | some script => exact (one perm same h).symm
  | none =>
    cases h' : Spec.Shared.witnessScript w' change index with
    | none => rfl
    | some script =>
      rw [one perm.symm same.symm h'] at h
      contradiction

/-! ## One reading of a shared payment -/

theorem origin_one {fp : List UInt8} {a i j : Nat} {x y : Bool}
    (hi : i < 2 ^ 31) (hj : j < 2 ^ 31)
    (eq : sharedOrigin fp a x i = sharedOrigin fp a y j) : x = y ∧ i = j := by
  simp only [sharedOrigin, List.flatMap_append, List.append_cancel_left_eq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at eq
  have both := List.append_inj eq (by simp)
  have first := littleEndian_inj (by split <;> decide) (by split <;> decide) both.1
  exact ⟨by cases x <;> cases y <;> simp_all, littleEndian_inj (by omega) (by omega) both.2⟩

/-- The one claim for this device fixes the path, the point and the script. -/
theorem matches_unique {w : Spec.Shared.Wallet} {own account : Nat} {signer : Signer} {m : Map}
    {kind : Nat} {script script' : List UInt8} {a b : Spec.Shared.Witness}
    (ha : Spec.Shared.Matches w own account signer m kind script a)
    (hb : Spec.Shared.Matches w own account signer m kind script' b) : a = b := by
  obtain ⟨⟨aa, ac, ai, ax⟩, ap, script₁⟩ := a
  obtain ⟨⟨ba, bc, bi, bx⟩, bp, script₂⟩ := b
  obtain ⟨acc, tap, -, child, ws, -, claim⟩ := ha
  obtain ⟨acc', tap', -, child', ws', -, claim'⟩ := hb
  dsimp only at acc tap child ws claim acc' tap' child' ws' claim'
  have same := (List.cons.inj (claim.symm.trans claim')).1
  rw [Claim.mk.injEq] at same
  obtain ⟨-, point, origin⟩ := same
  have origins : sharedOrigin signer.fingerprint account ac ai =
      sharedOrigin signer.fingerprint account bc bi := origin
  obtain ⟨hc, hi⟩ := origin_one (point_of_child child).2 (point_of_child child').2 origins
  subst hc hi point
  obtain rfl := Option.some.inj (ws.symm.trans ws')
  rw [acc, acc', tap, tap']

theorem spendsShared_unique {w : Spec.Shared.Wallet} {own account : Nat} {signer : Signer}
    {m : Map} {input : Input} {o o' : Output} {v v' : Spec.Shared.Witness}
    (h : SpendsShared w own account signer m input o v)
    (h' : SpendsShared w own account signer m input o' v') : o = o' ∧ v = v' :=
  ⟨funding_unique h.1 h'.1, matches_unique h.2.2.2.2 h'.2.2.2.2⟩

theorem destinationOf_unique {w : Spec.Shared.Wallet} {own account : Nat} {signer : Signer}
    {used : List KeyPath} {m : Map} {o : Output} {d d' : Destination}
    (h : DestinationOf w own account signer used m o d)
    (h' : DestinationOf w own account signer used m o d') : d = d' := by
  have clash : ∀ {v : Spec.Shared.Witness},
      Spec.Shared.Matches w own account signer m outBip32Derivation o.script v →
      claimsFor signer.fingerprint outBip32Derivation m = [] → False := by
    intro v mt none
    have one := mt.2.2.2.2.2.2
    rw [none] at one
    simp at one
  rcases d with p | ⟨p, a⟩ | a | a <;> rcases d' with q | ⟨q, b⟩ | b | b
  · obtain ⟨v, h1, -, rfl, h2⟩ := h
    obtain ⟨v', h1', -, rfl, h2'⟩ := h'
    rw [matches_unique h1 h1']
  · obtain ⟨v, h1, -, rfl, h2⟩ := h
    obtain ⟨v', h1', -, rfl, h2', -⟩ := h'
    rw [matches_unique h1 h1'] at h2; exact absurd h2 h2'
  · obtain ⟨v, h1, -⟩ := h; exact (clash h1 h'.1).elim
  · obtain ⟨v, h1, -⟩ := h; exact (clash h1 h'.1).elim
  · obtain ⟨v, h1, -, rfl, h2, -⟩ := h
    obtain ⟨v', h1', -, rfl, h2'⟩ := h'
    rw [matches_unique h1 h1'] at h2; exact absurd h2' h2
  · obtain ⟨v, h1, -, rfl, h2, h3⟩ := h
    obtain ⟨v', h1', -, rfl, h2', h3'⟩ := h'
    rw [matches_unique h1 h1', address_unique h3 h3']
  · obtain ⟨v, h1, -⟩ := h; exact (clash h1 h'.1).elim
  · obtain ⟨v, h1, -⟩ := h; exact (clash h1 h'.1).elim
  · obtain ⟨v, h1, -⟩ := h'; exact (clash h1 h.1).elim
  · obtain ⟨v, h1, -⟩ := h'; exact (clash h1 h.1).elim
  · rw [address_unique h.2 h'.2]
  · have e := h.2; rw [h'.2] at e; exact (data_no_address _ _ e).elim
  · obtain ⟨v, h1, -⟩ := h'; exact (clash h1 h.1).elim
  · obtain ⟨v, h1, -⟩ := h'; exact (clash h1 h.1).elim
  · have e := h'.2; rw [h.2] at e; exact (data_no_address _ _ e).elim
  · have e := h.2.symm.trans h'.2; simp at e; rw [e]

/-- The bytes of a file have at most one reading as a shared payment. -/
theorem payment_unique {w : Spec.Shared.Wallet} {own account : Nat} {signer : Signer}
    {bytes : List UInt8} {p p' : Psbt} {t t' : Transaction}
    {inputs inputs' : List (Output × Spec.Shared.Witness)} {ds ds' : List Destination}
    (h : Payment w own account signer bytes p t inputs ds)
    (h' : Payment w own account signer bytes p' t' inputs' ds') :
    p = p' ∧ t = t' ∧ inputs = inputs' ∧ ds = ds' := by
  obtain ⟨rfl, rfl⟩ := psbt_unique h.file h'.file
  obtain rfl : inputs = inputs' := by
    refine rows_unique ?_ h.spends h'.spends
    exact fun a b c g g' => Prod.ext (spendsShared_unique g g').1 (spendsShared_unique g g').2
  obtain rfl : ds = ds' := by
    refine rows_unique ?_ h.goesTo h'.goesTo
    exact fun a b c g g' => destinationOf_unique g g'
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem destinations_length {w : Spec.Shared.Wallet} {own account : Nat} {signer : Signer}
    {bytes : List UInt8} {p : Psbt} {t : Transaction}
    {inputs : List (Output × Spec.Shared.Witness)} {ds : List Destination}
    (h : Payment w own account signer bytes p t inputs ds) : t.outputs.length = ds.length := by
  rw [← h.goesTo.length_eq, List.length_zip, h.file.1.outputMaps, Nat.min_self]

/-! ## The order of the rows -/

theorem mayBeChange_of_mem {used used' : List KeyPath} (same : ∀ k, k ∈ used ↔ k ∈ used')
    (path : KeyPath) : MayBeChange used path ↔ MayBeChange used' path := by
  unfold MayBeChange
  constructor
  · rintro ⟨c, acct, lt, input, mem, near⟩
    exact ⟨c, fun i hi => acct i ((same i).mpr hi), lt, input, (same input).mp mem, near⟩
  · rintro ⟨c, acct, lt, input, mem, near⟩
    exact ⟨c, fun i hi => acct i ((same i).mp hi), lt, input, (same input).mpr mem, near⟩

/-- Where an output goes depends on its own map and script, and on which paths the inputs use,
but not on how often or in which order they use them. -/
theorem destinationOf_of_mem {w : Spec.Shared.Wallet} {own account : Nat} {signer : Signer}
    {used used' : List KeyPath} (same : ∀ k, k ∈ used ↔ k ∈ used') {m : Map} {o : Output}
    {d : Destination} (h : DestinationOf w own account signer used m o d) :
    DestinationOf w own account signer used' m o d := by
  rcases d with p | ⟨p, a⟩ | a | a
  · obtain ⟨v, h1, h2, h3, h4⟩ := h
    exact ⟨v, h1, h2, h3, (mayBeChange_of_mem same p).mp h4⟩
  · obtain ⟨v, h1, h2, h3, h4, h5⟩ := h
    exact ⟨v, h1, h2, h3, fun near => h4 ((mayBeChange_of_mem same p).mpr near), h5⟩
  · exact h
  · exact h

theorem totalTo_perm (kind : Destination → Bool) {o o' : List Output} {ds ds' : List Destination}
    (perm : (o.zip ds).Perm (o'.zip ds')) : totalTo kind o ds = totalTo kind o' ds' := by
  unfold totalTo total
  exact (((perm.filter _).map _).map _).sum_eq

theorem total_perm {a b : List Output} (perm : a.Perm b) : total a = total b := by
  unfold total
  exact (perm.map _).sum_eq

/-- The four parts of what the inputs spend. -/
theorem parts_add {spent out change ours others fee : Nat}
    (parts : out = change + ours + others) (covered : out ≤ spent) (paid : fee = spent - out) :
    others + ours + fee + change = spent := by
  omega

theorem fee_same {fee fee' spent spent' out out' : Nat} (paid : fee = spent - out)
    (paid' : fee' = spent' - out') (ins : spent = spent') (outs : out = out') : fee = fee' := by
  rw [paid, paid', ins, outs]

/-- The second and third of three lists that were zipped. -/
theorem zip_outer {α β γ : Type} : ∀ (a : List α) (b : List β) (c : List γ),
    a.length = b.length → ((a.zip b).zip c).map (fun x => (x.1.2, x.2)) = b.zip c := by
  intro a
  induction a with
  | nil =>
    intro b c len
    cases b with
    | nil => simp
    | cons y ys => simp at len
  | cons x xs ih =>
    intro b c len
    cases b with
    | nil => simp at len
    | cons y ys =>
      cases c with
      | nil => simp
      | cons z zs => simp [ih ys zs (by simpa using len)]

/-- Two shared payments whose inputs and outputs are the same rows in another order are read
alike: every input spends the same output with the same key, and every output goes to the same
destination. -/
theorem reordered {w : Spec.Shared.Wallet} {own account : Nat} {signer : Signer}
    {bytes bytes' : List UInt8} {p p' : Psbt} {t t' : Transaction}
    {inputs inputs' : List (Output × Spec.Shared.Witness)} {ds ds' : List Destination}
    (h : Payment w own account signer bytes p t inputs ds)
    (h' : Payment w own account signer bytes' p' t' inputs' ds')
    (ins : (p.inputs.zip t.inputs).Perm (p'.inputs.zip t'.inputs))
    (outs : (p.outputs.zip t.outputs).Perm (p'.outputs.zip t'.outputs)) :
    inputs.Perm inputs' ∧ (t.outputs.zip ds).Perm (t'.outputs.zip ds') := by
  have rows : ((p.inputs.zip t.inputs).zip inputs).Perm
      ((p'.inputs.zip t'.inputs).zip inputs') := by
    refine rows_perm ?_ ins h.spends h'.spends
    exact fun a b c g g' => Prod.ext (spendsShared_unique g g').1 (spendsShared_unique g g').2
  have spent : inputs.Perm inputs' := by
    have both := rows.map Prod.snd
    rwa [zip_snd _ _ h.spends.length_eq, zip_snd _ _ h'.spends.length_eq] at both
  have same : ∀ k, k ∈ inputs'.map (·.2.path) ↔ k ∈ inputs.map (·.2.path) :=
    fun k => ((spent.map (·.2.path)).mem_iff).symm
  have goes : List.Forall₂
      (fun (m, o) d => DestinationOf w own account signer (inputs.map (·.2.path)) m o d)
      (p'.outputs.zip t'.outputs) ds' := by
    refine h'.goesTo.imp ?_
    rintro ⟨m, o⟩ d g
    exact destinationOf_of_mem same g
  have paired : ((p.outputs.zip t.outputs).zip ds).Perm
      ((p'.outputs.zip t'.outputs).zip ds') := by
    refine rows_perm ?_ outs h.goesTo goes
    exact fun a b c g g' => destinationOf_unique g g'
  have told := paired.map (fun x => (x.1.2, x.2))
  rw [zip_outer _ _ _ h.file.1.outputMaps, zip_outer _ _ _ h'.file.1.outputMaps] at told
  exact ⟨spent, told⟩

end Proofs.Shared
