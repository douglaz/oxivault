import OxivaultSigner.Meaning.Review
import OxivaultSigner.Proofs.Address
import OxivaultSigner.Proofs.Change
import OxivaultSigner.Proofs.TapDigest
import OxivaultSigner.Proofs.Keys
import OxivaultSigner.Proofs.Money
import OxivaultSigner.Spec.Pages

/-! # The review: what each input spends, where each output goes, and the sums -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal)

namespace Proofs

open Spec

/-! ## No output is spent twice -/

/-- What an input spends. -/
def outpoint (i : Spec.Input) : List UInt8 × Nat := (i.txid, i.vout)

@[step]
theorem same_output_spec (one other : core_rs.transactions.Input) :
    core_rs.review.same_output one other ⦃ r =>
      r = true ↔ outpoint (Meaning.input one) = outpoint (Meaning.input other) ⦄ := by
  unfold core_rs.review.same_output
  simp only [outpoint, Meaning.input, Prod.mk.injEq]
  step as ⟨ r, h ⟩
  split
  · rename_i yes
    simp only [WP.spec_ok, h.mp yes, true_and, decide_eq_true_eq]
    exact ⟨ congrArg _, UScalar.eq_of_val_eq ⟩
  · rename_i no
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun e => no (h.mpr e.1)

/-- Only the initialized prefix is read. Each entry is the input at that position. -/
def Seen (seen : Array core_rs.transactions.Input 64#usize) (t : Spec.Transaction) (k : Nat) : Prop :=
  ∀ n, n < k → t.inputs[n]? = (seen.val[n]?).map Meaning.input

theorem spent_before_loop_spec (seen : Array core_rs.transactions.Input 64#usize)
    (t : Spec.Transaction) (iter : core.ops.range.Range Usize) (input : core_rs.transactions.Input)
    (le : iter.end.val ≤ 64) (saved : Seen seen t iter.end.val) :
    core_rs.review.spent_before_loop iter seen input ⦃ found => found = true ↔
      ∃ n, iter.start.val ≤ n ∧ n < iter.end.val ∧
        (t.inputs[n]?).map outpoint = some (outpoint (Meaning.input input)) ⦄ := by
  unfold core_rs.review.spent_before_loop
  step as ⟨o, iter', h⟩
  rcases h with ⟨hlt, rfl, hs, he⟩ | ⟨hge, rfl⟩
  · simp only
    have lt : iter.start.val < seen.val.length := by simp; omega
    step as ⟨other, ho⟩
    have h1 := saved iter.start.val hlt
    rw [List.getElem?_eq_getElem lt, ← ho, Option.map_some] at h1
    step as ⟨same, h2⟩
    split
    · rename_i yes
      simp only [WP.spec_ok]
      exact ⟨fun _ => ⟨_, le_rfl, hlt, by simp [h1, h2.mp yes]⟩, fun _ => trivial⟩
    · rename_i no
      apply WP.spec_mono (spent_before_loop_spec seen t iter' input (by rw [he]; exact le)
        (by rw [he]; exact saved))
      intro found h3
      apply h3.trans
      rw [hs, he]
      constructor
      · rintro ⟨ n, a, b, c ⟩; exact ⟨ n, by omega, b, c ⟩
      · rintro ⟨ n, a, b, c ⟩
        refine ⟨ n, ?_, b, c ⟩
        by_contra k
        obtain rfl : n = iter.start.val := by omega
        rw [h1] at c
        exact no (h2.mpr (Option.some.inj c))
  · simp only [WP.spec_ok]
    simp; intro n a b; omega
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem nodup_next {l : List Spec.Input} {n : Nat} {i : Spec.Input} (h : l[n]? = some i) :
    ((l.take (n + 1)).map outpoint).Nodup ↔ ((l.take n).map outpoint).Nodup ∧
      ¬ ∃ k, 0 ≤ k ∧ k < n ∧ (l[k]?).map outpoint = some (outpoint i) := by
  rw [List.take_add_one, h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.nodup_append, List.nodup_singleton, true_and]
  refine and_congr_right fun _ => ?_
  simp only [List.mem_singleton, List.mem_map, List.mem_take_iff_getElem]
  constructor
  · rintro h ⟨ k, -, lt, e ⟩
    obtain ⟨ hk, e' ⟩ : ∃ hk : k < l.length, outpoint l[k] = outpoint i := by
      rcases Nat.lt_or_ge k l.length with hk | hk
      · exact ⟨ hk, by simpa [List.getElem?_eq_getElem hk] using e ⟩
      · simp [List.getElem?_eq_none hk] at e
    exact h _ ⟨ _, ⟨ k, by omega, rfl ⟩, e' ⟩ _ rfl rfl
  · rintro h _ ⟨ _, ⟨ k, hk, rfl ⟩, rfl ⟩ _ rfl e
    exact h ⟨ k, by omega, by omega, by simp [List.getElem?_eq_getElem (show k < l.length by omega), e] ⟩

theorem refuse_duplicates_loop_spec (tx : core_rs.unsigned.UnsignedTransaction)
    (t : Spec.Transaction) (st : Stands tx t) (iter : core.ops.range.Range Usize)
    (h_end : iter.end.val = t.inputs.length) (h_start : iter.start.val ≤ iter.end.val)
    (before : ((t.inputs.take iter.start.val).map outpoint).Nodup)
    (seen : Array core_rs.transactions.Input 64#usize) (saved : Seen seen t iter.start.val) :
    core_rs.review.refuse_duplicates_loop iter tx.version tx.input_count tx.inputs
      tx.output_count tx.outputs tx.lock_time tx.maps seen ⦃ r =>
      match r with
      | .Ok _ => (t.inputs.map outpoint).Nodup
      | .Err _ => ¬ (t.inputs.map outpoint).Nodup ⦄ := by
  unfold core_rs.review.refuse_duplicates_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with input_spec tx iter.start t st as ⟨ r, h1 ⟩
    rcases r with input | e
    swap
    · exfalso; omega
    question_mark
    unfold core_rs.review.spent_before
    have bound : t.inputs.length ≤ 64 := st.unsigned.2.1
    step with spent_before_loop_spec seen t { start := 0#usize, «end» := iter.start } input
      (by simp only; omega) saved as ⟨found, h2⟩
    have next := nodup_next h1
    replace h2 : found = true ↔ ∃ k, 0 ≤ k ∧ k < iter.start.val ∧
        (t.inputs[k]?).map outpoint = some (outpoint (Meaning.input input)) := h2
    split
    · rename_i yes
      simp only [WP.spec_ok]
      intro n
      have : ((t.inputs.take (iter.start.val + 1)).map outpoint).Nodup :=
        n.sublist ((List.take_sublist _ _).map _)
      exact (next.mp this).2 (h2.mp yes)
    · rename_i no
      step as ⟨updated, hu⟩
      refine refuse_duplicates_loop_spec tx t st iter' (by rw [he, h_end]) (by rw [he, hs]; omega)
        ?_ updated ?_
      · rw [hs]
        exact next.mpr ⟨before, fun e => no (h2.mpr e)⟩
      · intro n lt
        rw [hs] at lt
        rw [hu, Array.set_val_eq, List.getElem?_set]
        by_cases eq : iter.start.val = n
        · subst n
          simpa [show iter.start.val < 64 by omega] using h1
        · simpa [eq, Ne.symm eq] using saved n (by omega)
  · simp only [WP.spec_ok]
    rwa [List.take_of_length_le (by omega)] at before
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem refuse_duplicates_spec (tx : core_rs.unsigned.UnsignedTransaction)
    (t : Spec.Transaction) (st : Stands tx t) :
    core_rs.review.refuse_duplicates tx ⦃ r =>
      match r with
      | .Ok _ => (t.inputs.map outpoint).Nodup
      | .Err _ => ¬ (t.inputs.map outpoint).Nodup ⦄ := by
  unfold core_rs.review.refuse_duplicates
  simp only [core_rs.unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  exact refuse_duplicates_loop_spec tx t st { start := 0#usize, «end» := tx.input_count }
    st.input_count (by simp) (by simp) _ (by simp [Seen])

/-! ## Lock times -/

theorem delay_spec (input : core_rs.transactions.Input) :
    core_rs.review.delay input.sequence ⦃ r =>
      match r with
      | .Ok blocks => (Meaning.input input).NoTimeDelay ∧ blocks.val = (Meaning.input input).delay
      | .Err _ => ¬ (Meaning.input input).NoTimeDelay ⦄ := by
  have small : input.sequence.val < 2 ^ 32 := by scalar_tac
  have high : input.sequence.val.testBit 31 = decide (2147483648 ≤ input.sequence.val) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; congr 1; apply propext; omega
  have unit : (input.sequence &&& 4194304#u32).val = (input.sequence.val.testBit 22).toNat * 2 ^ 22 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow _ 22
  unfold core_rs.review.delay
  step as ⟨ length, h ⟩
  simp only [Input.NoTimeDelay, Input.delay, Meaning.input, high]
  split
  · rename_i off
    have off : 2147483648 ≤ input.sequence.val := by scalar_tac
    simp [off, Nat.not_lt.mpr off]
  rename_i on
  have on : input.sequence.val < 2147483648 := by scalar_tac
  split
  · rename_i zero
    have zero : input.sequence.val % 65536 = 0 := by rw [← h, zero]; rfl
    simp [zero]
  rename_i some_length
  have some_length : input.sequence.val % 65536 ≠ 0 := by
    rw [← h]; exact fun e => some_length (UScalar.eq_of_val_eq e)
  simp only [lift, Std.bind_ok]
  cases e : input.sequence.val.testBit 22
  · have zero : input.sequence &&& 4194304#u32 = 0#u32 := UScalar.eq_of_val_eq (by rw [unit, e]; rfl)
    simp [zero, Nat.not_le.mpr on, h]
  · have one : input.sequence &&& 4194304#u32 ≠ 0#u32 := fun z => by
      have := congrArg UScalar.val z
      rw [unit, e] at this
      simp at this
    simp [one, on, Nat.not_le.mpr on, some_length]

theorem check_locks_loop_spec (tx : core_rs.unsigned.UnsignedTransaction) (t : Spec.Transaction)
    (st : Stands tx t) (iter : core.ops.range.Range Usize) (active : Bool) (longest : U32)
    (last : iter.end.val = t.inputs.length)
    (before : ∀ i ∈ t.inputs.take iter.start.val, i.NoTimeDelay)
    (seen : active = (t.inputs.take iter.start.val).any (fun i => i.sequence != 0xffffffff))
    (so_far : longest.val = ((t.inputs.take iter.start.val).map Input.delay).foldl max 0) :
    core_rs.review.check_locks_loop iter tx.version tx.input_count tx.inputs
      tx.output_count tx.outputs tx.lock_time tx.maps active longest ⦃ r =>
      match r with
      | .Ok (height, blocks) => (∀ i ∈ t.inputs, i.NoTimeDelay) ∧ t.effectiveLock < 500000000 ∧
          height.val = t.effectiveLock ∧ blocks.val = t.longestDelay
      | .Err _ => ¬ ((∀ i ∈ t.inputs, i.NoTimeDelay) ∧ t.effectiveLock < 500000000) ⦄ := by
  unfold core_rs.review.check_locks_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with input_spec tx iter.start t st as ⟨ r, at_i ⟩
    rcases r with input | e
    swap
    · exfalso; omega
    question_mark
    step with delay_spec input as ⟨ r, own ⟩
    rcases r with blocks | e
    swap
    · question_mark
      exact fun h => own (h.1 _ (List.mem_of_getElem? at_i))
    question_mark
    have next : ∀ i ∈ t.inputs.take iter'.start.val, i.NoTimeDelay := by
      rw [hs, List.take_add_one, at_i]
      exact List.forall_mem_append.mpr ⟨ before, by simpa using own.1 ⟩
    have more : (t.inputs.take iter'.start.val).any (fun i => i.sequence != 0xffffffff) =
        (active || (input.sequence.val != 0xffffffff)) := by
      rw [hs, List.take_add_one, at_i, List.any_append, ← seen]
      simp [Meaning.input]
    have longer : ((t.inputs.take iter'.start.val).map Input.delay).foldl max 0 =
        max longest.val blocks.val := by
      rw [hs, List.take_add_one, at_i, List.map_append, List.foldl_append, ← so_far, own.2]
      rfl
    split <;> rename_i larger <;> split <;> rename_i nonfinal <;> simp only [Std.bind_ok] <;>
      refine check_locks_loop_spec tx t st iter' _ _ (by rw [he, last]) next ?_ ?_
    all_goals first
      | rw [longer]; scalar_tac
      | rw [more]
        have ne : input.sequence.val ≠ 0xffffffff := fun e => bne_iff_ne.mp nonfinal (UScalar.eq_of_val_eq e)
        simp [ne]
      | rw [more]
        have eq : input.sequence = 4294967295#u32 := not_not.mp (mt bne_iff_ne.mpr nonfinal)
        simp [eq]
  · rw [List.take_of_length_le (by omega)] at before seen so_far
    simp only [Transaction.effectiveLock, ← seen]
    cases active
    · simpa using ⟨ before, so_far ⟩
    · simp only [core_rs.unsigned.UnsignedTransaction.impl.lock_time, Std.bind_ok, ite_true]
      split
      · simp only [WP.spec_ok]
        rintro ⟨ _, lt ⟩
        rw [← st.lock_time] at lt
        scalar_tac
      · simp only [WP.spec_ok]
        exact ⟨ before, by rw [← st.lock_time]; scalar_tac, st.lock_time, so_far ⟩
termination_by iter.end.val - iter.start.val
decreasing_by all_goals rw [he, hs]; omega

theorem delay_short (t : Spec.Transaction) : t.longestDelay < 65536 := by
  have all : ∀ (l : List Input) (n : Nat), n < 65536 → (l.map Input.delay).foldl max n < 65536 := by
    intro l
    induction l with
    | nil => exact fun n h => h
    | cons i l ih =>
      intro n h
      refine ih _ (max_lt h ?_)
      unfold Input.delay
      split <;> omega
  exact all t.inputs 0 (by decide)

/-! ## What an input spends -/

/-- A field that the map may leave out, and that must be `value` if it is there. -/
def Repeats (value : List UInt8) (field : Option (List UInt8)) : Prop :=
  field = none ∨ field = some value

theorem repeats_iff {m : Map} {type : Nat} {field : Option (List UInt8)} (h : m.Has type field)
    (value : List UInt8) :
    (m.Has type none ∨ m.Has type (some value)) ↔ Repeats value field := by
  constructor
  · rintro (h' | h')
    · exact .inl (has_unique h h')
    · exact .inr (has_unique h h')
  · rintro (rfl | rfl)
    · exact .inl h
    · exact .inr h

@[step]
theorem check_witness_utxo_spec (value : Option (Slice U8)) (spent : core_rs.transactions.Output)
    (fits : (Meaning.output spent).Fits) :
    core_rs.review.check_witness_utxo value spent ⦃ r =>
      let good := Repeats (Meaning.output spent).bytes (value.map fun s => Meaning.bytes s.val)
      match r with
      | .Ok _ => good
      | .Err _ => ¬ good ⦄ := by
  unfold core_rs.review.check_witness_utxo
  rcases value with _ | value
  · simp only [WP.spec_ok]; exact .inl rfl
  have iff : Repeats (Meaning.output spent).bytes ((some value).map fun s => Meaning.bytes s.val) ↔
      Meaning.bytes value.val = (Meaning.output spent).bytes := by simp [Repeats]
  simp only [iff]
  step as ⟨ r0, h0 ⟩
  rw [← h0]
  step as ⟨ r, r1, h1 ⟩
  rcases r with o | e
  swap
  · question_mark
    exact fun e => h1 _ [] fits (e.trans (List.append_nil _).symm)
  question_mark
  obtain ⟨ g1, h1 ⟩ := h1
  have known : left r0 = (Meaning.output spent).bytes →
      Meaning.output o = Meaning.output spent ∧ left r1 = [] := fun e =>
    unique_output _ _ _ _ g1 fits (h1.symm.trans (e.trans (List.append_nil _).symm))
  step as ⟨ r, h2 ⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun e => h2 (known e).2
  question_mark
  have amounts : Meaning.output o = Meaning.output spent → o.amount.val = spent.amount.val :=
    fun h => congrArg Output.amount h
  have scripts : Meaning.output o = Meaning.output spent →
      Meaning.bytes o.script.val = Meaning.bytes spent.script.val :=
    fun h => congrArg Output.script h
  split
  · rename_i other
    simp only [WP.spec_ok]
    intro e
    have := UScalar.eq_of_val_eq (amounts (known e).1)
    simp [this] at other
  rename_i same
  have same : o.amount.val = spent.amount.val := by simpa using same
  step as ⟨ r, h3 ⟩
  split
  · rename_i other
    simp only [WP.spec_ok]
    exact fun e => h3.mp other (scripts (known e).1)
  · rename_i no
    simp only [WP.spec_ok]
    have : Meaning.bytes o.script.val = Meaning.bytes spent.script.val := by
      by_contra n; exact no (h3.mpr n)
    rw [h1, h2, List.append_nil, Meaning.output, same, this, Meaning.output]

@[step]
theorem expected_type_spec (tap : Bool) :
    core_rs.review.expected_type tap ⦃ v => v.val = if tap then 0 else sighashAll ⦄ := by
  cases tap <;> simp [core_rs.review.expected_type, core_rs.digest.SIGHASH_ALL, sighashAll, WP.spec_ok]

@[step]
theorem check_sighash_type_spec (value : Option (Slice U8)) (expected : U32) :
    core_rs.review.check_sighash_type value expected ⦃ r =>
      let good := Repeats (littleEndian 4 expected.val) (value.map fun s => Meaning.bytes s.val)
      match r with
      | .Ok _ => good
      | .Err _ => ¬ good ⦄ := by
  unfold core_rs.review.check_sighash_type
  rcases value with _ | value
  · simp only [WP.spec_ok]; exact .inl rfl
  have iff : Repeats (littleEndian 4 expected.val) ((some value).map fun s => Meaning.bytes s.val) ↔
      Meaning.bytes value.val = littleEndian 4 expected.val := by simp [Repeats]
  have fits : expected.val < 2 ^ 32 := by scalar_tac
  simp only [iff]
  step as ⟨ r0, h0 ⟩
  rw [← h0]
  step as ⟨ r, r1, h1 ⟩
  rcases r with v | e
  swap
  · question_mark
    exact fun e => h1 _ [] fits (e.trans (List.append_nil _).symm)
  question_mark
  obtain ⟨ g1, h1 ⟩ := h1
  have known : left r0 = littleEndian 4 expected.val → v.val = expected.val ∧ left r1 = [] := fun e =>
    unique_littleEndian 4 _ _ _ _ g1 fits
      (h1.symm.trans (e.trans (List.append_nil _).symm))
  step as ⟨ r, h2 ⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun e => h2 (known e).2
  question_mark
  split
  · rename_i other
    simp only [WP.spec_ok]
    intro e
    have : v = expected := UScalar.eq_of_val_eq (known e).1
    simp [this] at other
  · rename_i same
    have same : v.val = expected.val := by simpa using same
    simp only [WP.spec_ok]
    rw [h1, h2, List.append_nil]
    exact congrArg _ same

theorem spends_unique {i : Spec.Input} {previous : List UInt8} {o o' : Spec.Output}
    (h : Spends i previous o) (h' : Spends i previous o') : o = o' := by
  obtain ⟨ t, e, -, k ⟩ := h
  obtain ⟨ t', e', -, k' ⟩ := h'
  obtain rfl := either_unique e e'
  exact Option.some.inj (k.symm.trans k')

theorem spent_output_unique {m : Map} {i : Spec.Input} {o o' : Spec.Output}
    (h : SpentOutput m i o) (h' : SpentOutput m i o') : o = o' := by
  rcases h with ⟨ p, hp, s, - ⟩ | ⟨ hp, w, f ⟩ <;>
    rcases h' with ⟨ p', hp', s', - ⟩ | ⟨ hp', w', f' ⟩
  · obtain rfl := Option.some.inj (has_unique hp hp')
    exact spends_unique s s'
  · cases has_unique hp hp'
  · cases has_unique hp hp'
  · have e := Option.some.inj (has_unique w w')
    exact (unique_output o o' [] [] f f' (by simp [e])).1

theorem funding_unique {m : Map} {i : Spec.Input} {o o' : Spec.Output}
    (h : Funding m i o) (h' : Funding m i o') : o = o' := spent_output_unique h.1 h'.1

theorem spendsOwn_unique {w : Spec.Wallet} {m : Map} {i : Spec.Input} {o o' : Spec.Output}
    {k k' : Key} (h : SpendsOwn w m i o k) (h' : SpendsOwn w m i o' k') : o = o' ∧ k = k' := by
  obtain rfl := funding_unique h.funding h'.funding
  exact ⟨ rfl, Option.some.inj (owner_unique h.owner h'.owner) ⟩

theorem spends_fits {i : Spec.Input} {previous : List UInt8} {o : Spec.Output}
    (h : Spends i previous o) : o.Fits := by
  obtain ⟨ t, e, -, k ⟩ := h
  have f : t.Fits := by
    rcases e with e | ⟨ w, e ⟩
    · exact e.1
    · exact e.1
  exact f.2.2.2.2.2.2 _ (List.mem_of_getElem? k)

theorem require_all_loop_spec (file : core_rs.psbt.Psbt) (kind : U64)
    (p : Psbt) (t : Spec.Transaction) (h : IsFile file p t)
    (iter : core.ops.range.Range Usize) (count : iter.end.val = p.inputs.length) :
    core_rs.review.require_all_loop iter file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs kind ⦃ r =>
      match r with
      | .Ok _ => AllHave (p.inputs.drop iter.start.val) kind.val
      | .Err _ => ¬ AllHave (p.inputs.drop iter.start.val) kind.val ⦄ := by
  unfold core_rs.review.require_all_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · have hp : iter.start.val < p.inputs.length := by omega
    step with input_map_spec file iter.start p t h as ⟨ r, hm ⟩
    rcases r with map | e
    swap
    · exfalso; omega
    question_mark
    obtain ⟨ m, tail, at_m, fm, bytes ⟩ := hm
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans at_m)
    have cons : AllHave (p.inputs.drop iter.start.val) kind.val ↔
        (∃ v, p.inputs[iter.start.val].Has kind.val (some v)) ∧
          AllHave (p.inputs.drop iter'.start.val) kind.val := by
      rw [List.drop_eq_getElem_cons hp, hs]
      simp only [AllHave, List.forall_mem_cons]
    step with find_spec map kind _ tail fm bytes as ⟨ r, found ⟩
    rcases r with (_ | value) | e
    · question_mark
      intro all
      obtain ⟨ v, hv ⟩ := (cons.mp all).1
      cases has_unique found hv
    · question_mark
      apply WP.spec_mono (require_all_loop_spec file kind p t h iter' (by rw [he, count]))
      rintro (u | e) rest
      · exact cons.mpr ⟨ ⟨ _, found ⟩, rest ⟩
      · exact fun all => rest (cons.mp all).2
    · question_mark
      intro all
      obtain ⟨ v, hv ⟩ := (cons.mp all).1
      exact found _ hv
  · have nil : p.inputs.drop iter.start.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [WP.spec_ok, nil, AllHave]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem require_all_spec (file : core_rs.psbt.Psbt) (kind : U64) (p : Psbt)
    (t : Spec.Transaction) (h : IsFile file p t) :
    core_rs.review.require_all file kind ⦃ r =>
      match r with
      | .Ok _ => AllHave p.inputs kind.val
      | .Err _ => ¬ AllHave p.inputs kind.val ⦄ := by
  unfold core_rs.review.require_all
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.input_count]
  exact require_all_loop_spec file kind p t h
    { start := 0#usize, «end» := file.transaction.input_count }
    (by rw [h.valid.inputMaps, h.transaction.input_count])

theorem check_funding_spec (file : core_rs.psbt.Psbt) (p : Psbt)
    (t : Spec.Transaction) (h : IsFile file p t) :
    core_rs.review.check_funding file ⦃ r =>
      match r with
      | .Ok _ => p.Funded
      | .Err _ => ¬ p.Funded ⦄ := by
  unfold core_rs.review.check_funding
  step with require_all_spec file _ p t h as ⟨ r, prev ⟩
  have p0 : core_rs.review.PREVIOUS_TRANSACTION.val = inNonWitnessUtxo := by
    simp [core_rs.review.PREVIOUS_TRANSACTION, inNonWitnessUtxo]
  rw [p0] at prev
  rcases r with u | e
  · simp only [WP.spec_ok]
    exact .inl prev
  · step with require_all_spec file _ p t h as ⟨ r, tap ⟩
    have p17 : core_rs.review.TAP_INTERNAL_KEY.val = internalKey inBip32Derivation := by
      simp [core_rs.review.TAP_INTERNAL_KEY, internalKey, inBip32Derivation]
    rw [p17] at tap
    rcases r with u | e
    · exact .inr tap
    · exact fun both => both.elim prev tap

theorem spent_output_spec (map : Slice U8) (input : core_rs.transactions.Input)
    (m : Map) (tail : List UInt8) (fm : m.Fits) (h2 : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.review.spent_output map input ⦃ r =>
      match r with
      | .Ok output => SpentOutput m (Meaning.input input) (Meaning.output output)
      | .Err _ => ∀ o, ¬ SpentOutput m (Meaning.input input) o ⦄ := by
  unfold core_rs.review.spent_output
  have t0 : core_rs.review.PREVIOUS_TRANSACTION.val = inNonWitnessUtxo := by
    simp [core_rs.review.PREVIOUS_TRANSACTION, inNonWitnessUtxo]
  have t1 : core_rs.review.WITNESS_UTXO.val = inWitnessUtxo := by
    simp [core_rs.review.WITNESS_UTXO, inWitnessUtxo]
  step with find_spec map _ m tail fm h2 as ⟨ r, h3 ⟩
  rw [t0] at h3
  rcases r with (_ | previous) | e
  · question_mark
    have witness : ∀ o, SpentOutput m (Meaning.input input) o →
        m.Has inWitnessUtxo (some o.bytes) ∧ o.Fits := by
      rintro o (⟨ _, has, - ⟩ | ⟨ _, w, f ⟩)
      · cases has_unique h3 has
      · exact ⟨w, f⟩
    step with find_spec map _ m tail fm h2 as ⟨ r, hw ⟩
    rw [t1] at hw
    rcases r with (_ | bytes) | e
    · question_mark
      intro o s
      cases has_unique hw (witness o s).1
    swap
    · question_mark
      exact fun o s => hw _ (witness o s).1
    question_mark
    step as ⟨ r0, h0 ⟩
    have known : ∀ o, SpentOutput m (Meaning.input input) o → left r0 = o.bytes ∧ o.Fits :=
      fun o s => ⟨h0.trans (Option.some.inj (has_unique hw (witness o s).1)), (witness o s).2⟩
    step as ⟨ r, r1, hr ⟩
    rcases r with output | e
    swap
    · question_mark
      exact fun o s => hr o [] (known o s).2 (by rw [(known o s).1, List.append_nil])
    question_mark
    obtain ⟨ fits, hr ⟩ := hr
    step as ⟨ r, done ⟩
    rcases r with u | e
    · question_mark
      refine .inr ⟨ h3, ?_, fits ⟩
      rw [done, List.append_nil] at hr
      rw [← hr, h0]
      exact hw
    · question_mark
      intro o s
      exact done (unique_output _ _ _ [] fits (known o s).2
        (hr.symm.trans (by rw [(known o s).1, List.append_nil]))).2
  swap
  · question_mark
    rintro o (⟨ _, has, - ⟩ | ⟨ has, - ⟩) <;> exact h3 _ has
  question_mark
  have both : ∀ o, SpentOutput m (Meaning.input input) o →
      Spends (Meaning.input input) (Meaning.bytes previous.val) o ∧
      (m.Has inWitnessUtxo none ∨ m.Has inWitnessUtxo (some o.bytes)) := by
    rintro o (⟨ _, has, s, w ⟩ | ⟨ has, - ⟩)
    · obtain rfl := Option.some.inj (has_unique h3 has)
      exact ⟨s, w⟩
    · cases has_unique h3 has
  have found := fun o s => (both o s).1
  have repeated := fun o s => (both o s).2
  step as ⟨ r, h4 ⟩
  rcases r with ⟨ txid, output ⟩ | e
  swap
  · question_mark
    intro o s
    obtain ⟨ q, en, -, at_index ⟩ := found o s
    have := h4 q en
    have at_index : q.outputs[input.vout.val]? = some o := at_index
    simp [List.getElem?_eq_none this] at at_index
  question_mark
  obtain ⟨ q, en, id_is, at_index ⟩ := h4
  step as ⟨ other, h5 ⟩
  split
  · rename_i yes
    simp only [WP.spec_ok]
    intro o s
    obtain ⟨ q', en', id_is', - ⟩ := found o s
    obtain rfl := either_unique en en'
    exact h5.mp yes (id_is.trans id_is')
  rename_i no
  have spends : Spends (Meaning.input input) (Meaning.bytes previous.val) (Meaning.output output) :=
    ⟨ q, en, by rw [← id_is]; by_contra n; exact no (h5.mpr n), at_index ⟩
  replace found := fun o (s : SpentOutput m (Meaning.input input) o) =>
    spends_unique spends (found o s)
  step with find_spec map _ m tail fm h2 as ⟨ r, h6 ⟩
  rw [t1] at h6
  rcases r with utxo | e
  swap
  · question_mark
    exact fun o s => (repeated o s).elim (h6 _) (h6 _)
  question_mark
  step with check_witness_utxo_spec utxo output (spends_fits spends) as ⟨ r, h7 ⟩
  rcases r with u | e
  swap
  · question_mark
    intro o s
    obtain rfl := found o s
    exact h7 ((repeats_iff h6 _).mp (repeated _ s))
  question_mark
  exact .inl ⟨ _, h3, spends, (repeats_iff h6 _).mpr h7 ⟩

theorem funding_spec (map : Slice U8) (input : core_rs.transactions.Input)
    (m : Map) (tail : List UInt8) (fm : m.Fits) (h2 : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.review.funding map input ⦃ r =>
      match r with
      | .Ok output => Funding m (Meaning.input input) (Meaning.output output)
      | .Err _ => ∀ o, ¬ Funding m (Meaning.input input) o ⦄ := by
  unfold core_rs.review.funding
  step with spent_output_spec map input m tail fm h2 as ⟨ r, spends ⟩
  rcases r with output | e
  swap
  · question_mark
    exact fun o s => spends o s.1
  question_mark
  split
  · rename_i zero
    simp only [WP.spec_ok]
    rintro o ⟨ s, worth ⟩
    obtain rfl := spent_output_unique spends s
    simp [Meaning.output, zero] at worth
  · simp only [WP.spec_ok]
    exact ⟨ spends, by simp only [Meaning.output]; scalar_tac ⟩

/-- What input `i` of the file spends, and nothing if the map and the input do not allow it. -/
@[step]
theorem spent_spec (file : core_rs.psbt.Psbt) (w : core_rs.keys.Wallet) (i : Usize) (p : Psbt)
    (t : Spec.Transaction) (h : IsFile file p t) :
    core_rs.review.spent file w i ⦃ r =>
      match r with
      | .Ok s => ∃ m input o, p.inputs[i.val]? = some m ∧ t.inputs[i.val]? = some input ∧
          SpendsOwn (Meaning.wallet w) m input o (Meaning.key s.key) ∧ s.amount.val = o.amount
      | .Err _ => ∀ m input, p.inputs[i.val]? = some m → t.inputs[i.val]? = some input →
          ∀ o k, ¬ SpendsOwn (Meaning.wallet w) m input o k ⦄ := by
  unfold core_rs.review.spent
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok]
  step with input_spec _ i t h.transaction as ⟨ r, h1 ⟩
  rcases r with input | e
  swap
  · question_mark
    intro m input _ e
    simp [List.getElem?_eq_none h1] at e
  question_mark
  step as ⟨ r, h2 ⟩
  rcases r with map | e
  swap
  · question_mark
    intro m input e
    simp [List.getElem?_eq_none h2] at e
  question_mark
  obtain ⟨ m, tail, hm, fm, h2 ⟩ := h2
  -- It is enough to speak about this map and this input.
  have here : ∀ P : Map → Spec.Input → Prop, P m (Meaning.input input) →
      ∀ m' input', p.inputs[i.val]? = some m' → t.inputs[i.val]? = some input' → P m' input' := by
    intro P hP m' input' e e'
    obtain rfl := Option.some.inj (hm.symm.trans e)
    obtain rfl := Option.some.inj (h1.symm.trans e')
    exact hP
  have t3 : core_rs.review.SIGHASH_TYPE.val = inSighashType := by
    simp [core_rs.review.SIGHASH_TYPE, inSighashType]
  have t6 : core_rs.keys.INPUT_KEY.val = inBip32Derivation := by
    simp [core_rs.keys.INPUT_KEY, inBip32Derivation]
  step with funding_spec map input m tail fm h2 as ⟨ r, funds ⟩
  rcases r with output | e
  swap
  · question_mark
    exact here _ fun o k s => funds _ s.funding
  question_mark
  have found := fun o k (s : SpendsOwn (Meaning.wallet w) m (Meaning.input input) o k) =>
    funding_unique funds s.funding
  step with find_spec map _ m tail fm h2 as ⟨ r, h8 ⟩
  rw [t3] at h8
  rcases r with type | e
  swap
  · question_mark
    exact here _ fun o k s => s.sighashType.elim (h8 _) (h8 _)
  question_mark
  step with owner_spec map _ output.script w m tail fm h2 as ⟨ r, h10 ⟩
  rw [t6] at h10
  rcases r with (_ | key) | e
  · question_mark
    refine here _ fun o k s => ?_
    obtain rfl := found o k s
    have := owner_unique h10 s.owner
    simp at this
  · question_mark
    step as ⟨ expected, he ⟩
    step as ⟨ r, h9 ⟩
    rw [he] at h9
    rcases r with u | e
    swap
    · question_mark
      refine here _ fun o k s => ?_
      obtain rfl := found o k s
      obtain rfl := Option.some.inj (owner_unique h10 s.owner)
      exact h9 ((repeats_iff h8 _).mp s.sighashType)
    question_mark
    exact ⟨ m, _, _, hm, h1, ⟨ funds, (repeats_iff h8 _).mpr h9, h10 ⟩, rfl ⟩
  · question_mark
    refine here _ fun o k s => ?_
    obtain rfl := found o k s
    exact h10 _ s.owner

/-! ## Where an output goes -/

/-- `as_bytes` gives the text of every address in the destination. -/
def Readable (d : core_rs.review.Destination) : Prop :=
  match d with
  | .OwnAddress _ t | .Address t => ∃ s, Holds t s
  | _ => True

theorem holds_text {t : core_rs.address.Text} {s : List UInt8} (h : Holds t s) :
    Meaning.text t = s := h.2.2

theorem data_no_address (bytes text : List UInt8) : ¬ IsAddress (0x6a :: bytes) text := by
  rintro (⟨ hash, -, e, - ⟩ | ⟨ hash, -, e, - ⟩ | ⟨ v, program, valid, e, - ⟩)
  · simp [p2pkh] at e
  · simp [p2sh] at e
  · have first : ∀ v ≤ 16, (0x6a : UInt8) ≠ UInt8.ofNat (if v = 0 then 0 else 0x50 + v) := by decide
    simp only [witnessScript, List.cons_append, List.cons.injEq] at e
    exact first v valid.1 e.1

theorem goesTo_unique {w : Spec.Wallet} {used : List Spec.KeyPath} {m : Map} {o : Spec.Output}
    {d d' : Spec.Destination} (h : GoesTo w used m o d) (h' : GoesTo w used m o d') : d = d' := by
  have clash : ∀ {k : Key}, w.Owner m outBip32Derivation o.script (some k) →
      w.Owner m outBip32Derivation o.script none → False := fun a b => by
    simpa using owner_unique a b
  rcases d with p | ⟨ p, a ⟩ | a | a <;> rcases d' with q | ⟨ q, b ⟩ | b | b
  · obtain ⟨ k, h1, rfl, h2 ⟩ := h
    obtain ⟨ k', h1', rfl, h2' ⟩ := h'
    rw [Option.some.inj (owner_unique h1 h1')]
  · obtain ⟨ k, h1, rfl, h2 ⟩ := h
    obtain ⟨ k', h1', rfl, h2', - ⟩ := h'
    rw [Option.some.inj (owner_unique h1 h1')] at h2; exact absurd h2 h2'
  · obtain ⟨ k, h1, - ⟩ := h; exact (clash h1 h'.1).elim
  · obtain ⟨ k, h1, - ⟩ := h; exact (clash h1 h'.1).elim
  · obtain ⟨ k, h1, rfl, h2, - ⟩ := h
    obtain ⟨ k', h1', rfl, h2' ⟩ := h'
    rw [Option.some.inj (owner_unique h1 h1')] at h2; exact absurd h2' h2
  · obtain ⟨ k, h1, rfl, h2, h3 ⟩ := h
    obtain ⟨ k', h1', rfl, h2', h3' ⟩ := h'
    rw [Option.some.inj (owner_unique h1 h1'), address_unique h3 h3']
  · obtain ⟨ k, h1, - ⟩ := h; exact (clash h1 h'.1).elim
  · obtain ⟨ k, h1, - ⟩ := h; exact (clash h1 h'.1).elim
  · obtain ⟨ k, h1, - ⟩ := h'; exact (clash h1 h.1).elim
  · obtain ⟨ k, h1, - ⟩ := h'; exact (clash h1 h.1).elim
  · rw [address_unique h.2 h'.2]
  · have := h.2; rw [h'.2] at this; exact (data_no_address _ _ this).elim
  · obtain ⟨ k, h1, - ⟩ := h'; exact (clash h1 h.1).elim
  · obtain ⟨ k, h1, - ⟩ := h'; exact (clash h1 h.1).elim
  · have := h'.2; rw [h.2] at this; exact (data_no_address _ _ this).elim
  · have := h.2.symm.trans h'.2; simp at this; rw [this]

@[step]
theorem is_data_spec (script : Slice U8) :
    core_rs.review.is_data script ⦃ r =>
      r = true ↔ ∃ bytes, Meaning.bytes script.val = 0x6a :: bytes ⦄ := by
  unfold core_rs.review.is_data
  step as ⟨ empty, h_empty ⟩
  split
  · have : script.val = [] := by simp_all
    simp [this, Meaning.bytes]
  · obtain ⟨ b, rest, e ⟩ : ∃ b rest, script.val = b :: rest := by
      cases h : script.val <;> simp_all
    step as ⟨ first, h1 ⟩
    have : first = b := by simp [h1, e]
    have op : Meaning.byte core_rs.review.OP_RETURN = 0x6a := by
      simp only [core_rs.review.OP_RETURN]; rfl
    simp only [this, e, Meaning.bytes, List.map_cons, List.cons.injEq, exists_and_left,
      exists_eq', and_true, decide_eq_true_eq]
    rw [← op]
    exact ⟨ congrArg _, fun h => byte_injective h ⟩

/-- Where output `i` of the file goes, and nothing if the map and the output do not allow it. -/
@[step]
theorem shown_spec (file : core_rs.psbt.Psbt) (w : core_rs.keys.Wallet)
    (limit : core_rs.change.ChangeLimit) (i : Usize) (p : Psbt) (t : Spec.Transaction)
    (used : List Spec.KeyPath) (h : IsFile file p t) (k : Knows limit used) :
    core_rs.review.shown file w limit i ⦃ r =>
      match r with
      | .Ok s => ∃ m o, p.outputs[i.val]? = some m ∧ t.outputs[i.val]? = some o ∧
          GoesTo (Meaning.wallet w) used m o (Meaning.destination s.destination) ∧
          s.amount.val = o.amount ∧ Readable s.destination
      | .Err _ => ∀ m o, p.outputs[i.val]? = some m → t.outputs[i.val]? = some o →
          ∀ d, ¬ GoesTo (Meaning.wallet w) used m o d ⦄ := by
  unfold core_rs.review.shown
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok]
  step with output_spec _ i t h.transaction as ⟨ r, h1 ⟩
  rcases r with output | e
  swap
  · question_mark
    intro m o _ e
    simp [List.getElem?_eq_none h1] at e
  question_mark
  step as ⟨ r, h2 ⟩
  rcases r with map | e
  swap
  · question_mark
    intro m o e
    simp [List.getElem?_eq_none h2] at e
  question_mark
  obtain ⟨ m, tail, hm, fm, h2 ⟩ := h2
  have here : ∀ P : Map → Spec.Output → Prop, P m (Meaning.output output) →
      ∀ m' o', p.outputs[i.val]? = some m' → t.outputs[i.val]? = some o' → P m' o' := by
    intro P hP m' o' e e'
    obtain rfl := Option.some.inj (hm.symm.trans e)
    obtain rfl := Option.some.inj (h1.symm.trans e')
    exact hP
  have t2 : core_rs.keys.OUTPUT_KEY.val = outBip32Derivation := by
    simp [core_rs.keys.OUTPUT_KEY, outBip32Derivation]
  step with owner_spec map _ output.script w m tail fm h2 as ⟨ r, h3 ⟩
  rw [t2] at h3
  rcases r with (_ | key) | e
  · -- Nobody claims it.
    question_mark
    step as ⟨ data, h4 ⟩
    split
    · rename_i yes
      obtain ⟨ bytes, e ⟩ := h4.mp yes
      step as ⟨ s, h5 ⟩
      · have := congrArg List.length e
        simp only [bytes_length, List.length_cons] at this
        scalar_tac
      refine ⟨ m, _, hm, h1, ⟨ h3, ?_ ⟩, rfl, trivial ⟩
      have : Meaning.bytes s.val = bytes := by
        rw [h5, Meaning.bytes, List.map_drop]
        show (Meaning.bytes output.script.val).drop 1 = bytes
        rw [e]; rfl
      rw [this]; exact e
    · rename_i no
      step as ⟨ r, h5 ⟩
      rcases r with text | e
      · question_mark
        obtain ⟨ s, h5, h6 ⟩ := h5
        exact ⟨ m, _, hm, h1, ⟨ h3, by rw [holds_text h6]; exact h5 ⟩, rfl, s, h6 ⟩
      · question_mark
        refine here _ ?_
        rintro (q | ⟨ q, a ⟩ | a | a) g
        · obtain ⟨ k, o, - ⟩ := g; simpa using owner_unique h3 o
        · obtain ⟨ k, o, - ⟩ := g; simpa using owner_unique h3 o
        · exact h5 _ g.2
        · exact no (h4.mpr ⟨ a, g.2 ⟩)
  · question_mark
    step with allows_spec limit key.path used k as ⟨ may, h_may ⟩
    split
    · rename_i yes
      simp only [WP.spec_ok]
      exact ⟨ m, _, hm, h1, ⟨ _, h3, rfl, h_may.mp yes ⟩, rfl, trivial ⟩
    · rename_i no
      have no := fun yes => no (h_may.mpr yes)
      step as ⟨ r, h5 ⟩
      rcases r with text | e
      · question_mark
        obtain ⟨ s, h5, h6 ⟩ := h5
        exact ⟨ m, _, hm, h1, ⟨ _, h3, rfl, no, by rw [holds_text h6]; exact h5 ⟩, rfl, s, h6 ⟩
      · question_mark
        refine here _ ?_
        rintro (q | ⟨ q, a ⟩ | a | a) g
        · obtain ⟨ k, o, rfl, c ⟩ := g
          rw [← Option.some.inj (owner_unique h3 o)] at c
          exact no c
        · obtain ⟨ k, o, -, -, g ⟩ := g; exact h5 _ g
        · simpa using owner_unique h3 g.1
        · simpa using owner_unique h3 g.1
  · question_mark
    refine here _ ?_
    rintro (q | ⟨ q, a ⟩ | a | a) g
    · obtain ⟨ k, o, - ⟩ := g; exact h3 _ o
    · obtain ⟨ k, o, - ⟩ := g; exact h3 _ o
    · exact h3 _ g.1
    · exact h3 _ g.1

/-! ## The sums -/

theorem total_cons (o : Spec.Output) (l : List Spec.Output) :
    total (o :: l) = o.amount + total l := by simp [total]

/-- The rows from `n` on: the one at `n`, then the ones behind it. -/
theorem zip_drop {α β : Type} {a : List α} {b : List β} {n : Nat} {x : α} {y : β}
    (ha : a[n]? = some x) (hb : b[n]? = some y) :
    (a.zip b).drop n = (x, y) :: (a.zip b).drop (n + 1) := by
  have hz : (a.zip b)[n]? = some (x, y) := by simp [List.getElem?_zip_eq_some, ha, hb]
  obtain ⟨ h, e ⟩ := List.getElem?_eq_some_iff.mp hz
  rw [List.drop_eq_getElem_cons h, e]

theorem total_spent_loop_spec (file : core_rs.psbt.Psbt) (w : core_rs.keys.Wallet) (p : Psbt)
    (t : Spec.Transaction) (h : IsFile file p t) (iter : core.ops.range.Range Usize) (sum : U64)
    (limit : core_rs.change.ChangeLimit) (used : List Spec.KeyPath)
    (writer : core_rs.digest.SpentWriter) (coins : List Spec.Output) (writing : Writing writer coins)
    (h_end : iter.end.val = t.inputs.length) (small : sum.val ≤ maxMoney) (k : Knows limit used) :
    core_rs.review.total_spent_loop iter file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs
      w.master w.fingerprint w.keys sum limit writer ⦃ r =>
      let Rows := List.Forall₂
        (fun (m, input) (output, key) => SpendsOwn (Meaning.wallet w) m input output key)
        ((p.inputs.zip t.inputs).drop iter.start.val)
      match r with
      | .Ok (all, limit', hashes) => ∃ spent, Rows spent ∧ all.val ≤ maxMoney ∧
          all.val = sum.val + total (spent.map (·.1)) ∧
          Knows limit' (used ++ spent.map (·.2.path)) ∧
          Committed hashes (coins ++ spent.map (·.1))
      | .Err _ => ∀ spent, Rows spent →
          maxMoney < sum.val + total (spent.map (·.1)) ⦄ := by
  unfold core_rs.review.total_spent_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · have hi : iter.start.val < t.inputs.length := by omega
    have hp : iter.start.val < p.inputs.length := by rw [h.valid.inputMaps]; exact hi
    have rows := zip_drop (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem hi)
    simp only [rows]
    step with spent_spec file w iter.start p t h as ⟨ r, h1 ⟩
    rcases r with s | e
    swap
    · question_mark
      rintro _ (_ | ⟨ g, - ⟩)
      exact absurd g (h1 _ _ (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem hi) _ _)
    question_mark
    obtain ⟨ m, input, output, hm, hin, own, amount ⟩ := h1
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans hm)
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hin)
    step as ⟨ r, h2 ⟩
    rcases r with sum' | e
    · question_mark
      step with with_input_spec limit s.key.path used k as ⟨ limit', k' ⟩
      step with writer_add writer s.amount s.key coins writing as ⟨ writer', writing' ⟩
      have same : (⟨s.amount.val, (Meaning.key s.key).script⟩ : Spec.Output) = output := by
        rw [amount, ← own.owner.2.2.2.1]
      rw [same] at writing'
      apply WP.spec_mono
        (total_spent_loop_spec file w p t h iter' sum' limit' _ writer' _ writing' (by rw [he, h_end]) h2.2 k')
      rw [hs]
      rintro (⟨ all, limit'', hashes ⟩ | e) h3
      · obtain ⟨ spent, g, a, b, c, d ⟩ := h3
        refine ⟨ (output, _) :: spent, .cons own g, a, ?_, by simpa [Meaning.key] using c,
          by simpa using d ⟩
        simp only [List.map_cons, total_cons, b]; omega
      · rintro _ (_ | ⟨ g, gs ⟩)
        rename_i one rest
        obtain rfl := (spendsOwn_unique own g).1
        have := h3 _ gs
        simp only [List.map_cons, total_cons]; omega
    · question_mark
      rintro _ (_ | ⟨ g, gs ⟩)
      rename_i one rest
      obtain rfl := (spendsOwn_unique own g).1
      simp only [List.map_cons, total_cons]; omega
  · have : (p.inputs.zip t.inputs).drop iter.start.val = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    simp only [this, WP.spec_ok]
    step with writer_finish writer coins writing as ⟨ hashes, hc ⟩
    exact ⟨ [], .nil, small, by simp [total], by simpa using k, by simpa using hc ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem totalTo_cons (kind : Spec.Destination → Bool) (o : Spec.Output) (l : List Spec.Output)
    (d : Spec.Destination) (ds : List Spec.Destination) : totalTo kind (o :: l) (d :: ds) =
      (if kind d then o.amount else 0) + totalTo kind l ds := by
  simp only [totalTo, List.zip_cons_cons, List.filter_cons]
  split <;> simp [total]

/-- Every output is change, or ours, or somebody else's. -/
theorem total_parts {outputs : List Spec.Output} {ds : List Spec.Destination}
    (h : ds.length = outputs.length) : total outputs = totalTo Spec.Destination.isChange outputs ds +
      totalTo Spec.Destination.isOwn outputs ds + totalTo Spec.Destination.isOther outputs ds := by
  induction outputs generalizing ds with
  | nil => simp [total, totalTo]
  | cons o l ih =>
    rcases ds with _ | ⟨ d, ds ⟩
    · simp at h
    rw [total_cons, totalTo_cons, totalTo_cons, totalTo_cons, ih (by simpa using h)]
    cases d <;> simp [Destination.isChange, Destination.isOwn, Destination.isOther] <;> omega

/-- What the pages say about all outputs together: what goes to addresses of others, whether there is such a payment,
and whether an output pays an address of our own that is not change. -/
structure Found (paid : Nat) (payment own : Bool) (outputs : List (Nat × Spec.Destination)) : Prop where
  paid : paid = (paymentsToOthers outputs).sum
  payment : payment = true ↔ ∃ output ∈ outputs, ∃ a, output.2 = .address a
  own : own = true ↔ ∃ output ∈ outputs, ∃ p a, output.2 = .own p a

/-- One more output at the end. -/
theorem Found.next {paid : Nat} {payment own : Bool} {l : List (Nat × Spec.Destination)}
    (h : Found paid payment own l) (amount : Nat) (d : Spec.Destination) :
    Found (paid + if d matches .address _ then amount else 0) (payment || d matches .address _)
      (own || d matches .own _ _) (l ++ [(amount, d)]) where
  paid := by cases d <;> simp [paymentsToOthers, h.paid]
  payment := by cases d <;> simp [or_and_right, exists_or, h.payment]
  own := by cases d <;> simp [or_and_right, exists_or, h.own]

theorem total_outputs_loop_spec (file : core_rs.psbt.Psbt) (w : core_rs.keys.Wallet)
    (limit : core_rs.change.ChangeLimit) (p : Psbt) (t : Spec.Transaction)
    (used : List Spec.KeyPath) (h : IsFile file p t) (k : Knows limit used)
    (iter : core.ops.range.Range Usize) (sum others ours paid : U64) (payment own : Bool)
    (before : List (Nat × Spec.Destination)) (found : Found paid.val payment own before)
    (h_end : iter.end.val = t.outputs.length) (small : sum.val ≤ maxMoney)
    (part : others.val + ours.val ≤ sum.val) (less : paid.val ≤ others.val) :
    core_rs.review.total_outputs_loop iter file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs
      w.master w.fingerprint w.keys limit sum others ours paid payment own ⦃ r =>
      let Rows := List.Forall₂
        (fun (m, output) destination => GoesTo (Meaning.wallet w) used m output destination)
        ((p.outputs.zip t.outputs).drop iter.start.val)
      let outputs := t.outputs.drop iter.start.val
      match r with
      | .Ok totals => ∃ destinations, Rows destinations ∧
          totals.all.val = sum.val + total outputs ∧
          totals.to_others.val = others.val + totalTo Spec.Destination.isOther outputs destinations ∧
          totals.to_ourselves.val = ours.val + totalTo Spec.Destination.isOwn outputs destinations ∧
          Found totals.payments.val totals.has_payment totals.has_own
            (before ++ (outputs.map Spec.Output.amount).zip destinations)
      | .Err _ => ∀ destinations, Rows destinations → maxMoney < sum.val + total outputs ⦄ := by
  unfold core_rs.review.total_outputs_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · have hi : iter.start.val < t.outputs.length := by omega
    have hp : iter.start.val < p.outputs.length := by rw [h.valid.outputMaps]; exact hi
    have rows := zip_drop (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem hi)
    simp only [rows, List.drop_eq_getElem_cons hi]
    step with shown_spec file w limit iter.start p t used h k as ⟨ r, h1 ⟩
    rcases r with s | e
    swap
    · question_mark
      rintro _ (_ | ⟨ g, - ⟩)
      exact absurd g (h1 _ _ (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem hi) _)
    question_mark
    obtain ⟨ m, output, hm, ho, goes, amount, - ⟩ := h1
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans hm)
    obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans ho)
    step as ⟨ r, h2 ⟩
    rcases r with sum' | e
    swap
    · question_mark
      rintro _ (_ | ⟨ g, gs ⟩)
      rw [total_cons]; omega
    question_mark
    have max : maxMoney = 2100000000000000 := rfl
    have next : ∀ (others1 ours1 paid1 : U64) (payment1 own1 : Bool),
        others1.val = others.val + (if (Meaning.destination s.destination).isOther then
          t.outputs[iter.start.val].amount else 0) →
        ours1.val = ours.val + (if (Meaning.destination s.destination).isOwn then
          t.outputs[iter.start.val].amount else 0) →
        others1.val + ours1.val ≤ sum'.val → paid1.val ≤ others1.val →
        Found paid1.val payment1 own1
          (before ++ [(t.outputs[iter.start.val].amount, Meaning.destination s.destination)]) →
        core_rs.review.total_outputs_loop iter' file.head file.transaction.version
        file.transaction.input_count file.transaction.inputs file.transaction.output_count
        file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs
        w.master w.fingerprint w.keys limit sum' others1 ours1 paid1 payment1 own1 ⦃ r =>
        let Rows := List.Forall₂
          (fun (m, output) destination => GoesTo (Meaning.wallet w) used m output destination)
          ((p.outputs[iter.start.val], t.outputs[iter.start.val]) ::
            (p.outputs.zip t.outputs).drop (iter.start.val + 1))
        let outputs := t.outputs[iter.start.val] :: t.outputs.drop (iter.start.val + 1)
        match r with
        | .Ok totals => ∃ destinations, Rows destinations ∧
            totals.all.val = sum.val + total outputs ∧
            totals.to_others.val = others.val + totalTo Spec.Destination.isOther outputs destinations ∧
            totals.to_ourselves.val = ours.val + totalTo Spec.Destination.isOwn outputs destinations ∧
            Found totals.payments.val totals.has_payment totals.has_own
              (before ++ (outputs.map Spec.Output.amount).zip destinations)
        | .Err _ => ∀ destinations, Rows destinations →
            maxMoney < sum.val + total outputs ⦄ := by
      intro others1 ours1 paid1 payment1 own1 ho1 ho2 part1 less1 found1
      apply WP.spec_mono (total_outputs_loop_spec file w limit p t used h k iter' sum' others1 ours1
        paid1 payment1 own1 _ found1 (by rw [he, h_end]) h2.2 part1 less1)
      rw [hs]
      rintro (totals | e) h3
      · obtain ⟨ ds, g, a, b, c, d ⟩ := h3
        refine ⟨ _ :: ds, .cons goes g, ?_, ?_, ?_, by simpa only [List.append_assoc, List.singleton_append,
          List.map_cons, List.zip_cons_cons] using d ⟩
        · rw [total_cons, a]; omega
        · rw [totalTo_cons, b, ho1]; omega
        · rw [totalTo_cons, c, ho2]; omega
      · intro _ _ _ rows
        cases rows with
        | cons g gs =>
          have := h3 _ gs
          rw [total_cons]; omega
    have h2 := h2.1
    have found1 := found.next t.outputs[iter.start.val].amount (Meaning.destination s.destination)
    split <;> rename_i e <;> simp only [e, Meaning.destination] at found1 next ⊢
    · exact next others ours paid payment own (by simp [Spec.Destination.isOther])
        (by simp [Spec.Destination.isOwn]) (by omega) less (by simpa using found1)
    · step as ⟨ ours1, hb ⟩
      exact next others ours1 paid payment true (by simp [Spec.Destination.isOther])
        (by rw [hb, amount]; simp [Spec.Destination.isOwn]) (by omega) less (by simpa using found1)
    · step as ⟨ others1, hb ⟩
      step as ⟨ paid1, hc ⟩
      exact next others1 ours paid1 true own (by rw [hb, amount]; simp [Spec.Destination.isOther])
        (by simp [Spec.Destination.isOwn]) (by omega) (by omega)
        (by rw [hc, amount]; simpa using found1)
    · step as ⟨ others1, hb ⟩
      exact next others1 ours paid payment own (by rw [hb, amount]; simp [Spec.Destination.isOther])
        (by simp [Spec.Destination.isOwn]) (by omega) (by omega) (by simpa using found1)
  · have : (p.outputs.zip t.outputs).drop iter.start.val = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    have none : t.outputs.drop iter.start.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [this, none, WP.spec_ok]
    exact ⟨ [], .nil, by simp [total], by simp [total, totalTo], by simp [total, totalTo],
      by simpa using found ⟩
termination_by iter.end.val - iter.start.val
decreasing_by all_goals (rw [he, hs]; omega)

theorem rows_unique {α β : Type} {R : α → β → Prop} (one : ∀ a b c, R a b → R a c → b = c)
    {l : List α} {x y : List β} (hx : List.Forall₂ R l x) (hy : List.Forall₂ R l y) : x = y := by
  induction hx generalizing y with
  | nil => cases hy; rfl
  | cons h _ ih =>
    rcases hy with _ | ⟨ h', hs ⟩
    rw [one _ _ _ h h', ih hs]

/-! ## The review -/

/-- What a review stands for. -/
structure IsReview (review : core_rs.review.Review) (p : Psbt) (t : Spec.Transaction)
    (spent : List (Spec.Output × Key)) (destinations : List Spec.Destination) : Prop where
  file : IsFile review.file p t
  height : review.lock_height.val = t.effectiveLock
  delay : review.delay.val = t.longestDelay
  committed : Committed review.hashes (spent.map (·.1))
  fee : review.fee.val + total t.outputs = total (spent.map (·.1))
  others : review.to_others.val = totalTo Spec.Destination.isOther t.outputs destinations
  ourselves : review.to_ourselves.val = totalTo Spec.Destination.isOwn t.outputs destinations
  found : Found review.payments.val review.has_payment review.has_own
    ((t.outputs.map Spec.Output.amount).zip destinations)
  limit : Knows review.limit (spent.map (·.2.path))

theorem review_spec (file : core_rs.psbt.Psbt) (w : core_rs.keys.Wallet) (bytes : List UInt8)
    (p : Psbt) (t : Spec.Transaction) (h : IsFile file p t) (e : p.bytes = bytes) :
    core_rs.review.Review.check file w ⦃ r =>
      match r with
      | .Ok review => ∃ spent destinations,
          Reviewable bytes (Meaning.wallet w) p t spent destinations ∧
          IsReview review p t spent destinations ∧ review.file = file ∧ review.wallet = w
      | .Err _ => ∀ spent destinations,
          ¬ Reviewable bytes (Meaning.wallet w) p t spent destinations ⦄ := by
  unfold core_rs.review.Review.check
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.output_count]
  have count := h.transaction.output_count
  split
  · rename_i zero
    simp only [WP.spec_ok]
    intro spent ds r
    rw [zero] at count
    exact r.hasOutputs (List.length_eq_zero_iff.mp count.symm)
  rename_i some_outputs
  step with refuse_duplicates_spec _ t h.transaction as ⟨ r, h1 ⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun spent ds r => h1 r.distinctInputs
  question_mark
  unfold core_rs.review.check_locks
  simp only [core_rs.unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  step with check_locks_loop_spec file.transaction t h.transaction
    { start := 0#usize, «end» := file.transaction.input_count } false 0#u32
    h.transaction.input_count (by simp) (by simp) (by simp) as ⟨ r, locks ⟩
  rcases r with ⟨ height, blocks ⟩ | e
  swap
  · question_mark
    exact fun _ _ r => locks ⟨ r.noTimeDelay, r.heightOnly ⟩
  question_mark
  obtain ⟨ delays, heightOnly, lock, longest ⟩ := locks
  step with check_funding_spec file p t h as ⟨ r, funded ⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun spent ds r => funded r.funded
  question_mark
  unfold core_rs.review.total_spent
  step as ⟨ limit0, k0 ⟩
  step as ⟨ writer, hw ⟩
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.input_count]
  step with total_spent_loop_spec file w p t h
    { start := 0#usize, «end» := file.transaction.input_count } 0#u64 limit0 [] writer [] hw
    h.transaction.input_count (by simp) k0 as ⟨ r, h2 ⟩
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] at h2
  rcases r with ⟨ total_in, limit, hashes ⟩ | e
  swap
  · question_mark
    intro spent ds r
    have := h2 _ r.spends
    have := r.possible
    omega
  question_mark
  obtain ⟨ spent, spends, possible, h2, k, committed ⟩ := h2
  rw [List.nil_append] at k
  have same : ∀ spent' ds, Reviewable bytes (Meaning.wallet w) p t spent' ds → spent' = spent := by
    intro spent' ds r
    refine rows_unique ?_ r.spends spends
    exact fun a b c h h' => Prod.ext (spendsOwn_unique h h').1 (spendsOwn_unique h h').2
  unfold core_rs.review.total_outputs
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.output_count]
  step with total_outputs_loop_spec file w limit p t _ h k
    { start := 0#usize, «end» := file.transaction.output_count } 0#u64 0#u64 0#u64 0#u64 false false
    [] ⟨ by simp [paymentsToOthers], by simp, by simp ⟩ count (by simp) (by simp) (by simp) as ⟨ r, h3 ⟩
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] at h3
  rcases r with ⟨ total_out, others, ours, paid, payment, own ⟩ | e
  swap
  · question_mark
    intro spent' ds r
    obtain rfl := same _ _ r
    have := h3 _ r.goesTo
    have := r.possible
    have := r.covered
    omega
  question_mark
  obtain ⟨ ds, goes, h3, h4, h5, found ⟩ := h3
  simp only [List.nil_append] at h3 h4 h5 found
  show (if total_out > total_in then _ else _) ⦃ _ ⦄
  split
  · rename_i more
    simp only [WP.spec_ok]
    intro spent' ds' r
    obtain rfl := same _ _ r
    have := r.covered
    scalar_tac
  rename_i enough
  have enough : total_out.val ≤ total_in.val := by scalar_tac
  step as ⟨ fee, h6 ⟩
  have good : Reviewable bytes (Meaning.wallet w) p t spent ds := {
    encoded := ⟨ h.valid, e ⟩
    small := h.small
    hasOutputs := fun n => some_outputs (UScalar.eq_of_val_eq (by rw [count, n]; rfl))
    distinctInputs := h1
    noTimeDelay := delays
    heightOnly := heightOnly
    funded := funded
    spends := spends
    goesTo := goes
    possible := by omega
    covered := by omega }
  have shows : IsReview ⟨ file, w, limit, fee, others, ours, paid, payment, own, height, blocks, hashes ⟩
      p t spent ds := {
    file := h
    height := lock
    delay := longest
    committed := by simpa using committed
    fee := by simp only; omega
    others := h4
    ourselves := h5
    found := found
    limit := k }
  exact ⟨ spent, ds, good, shows ⟩

/-! ## Reading a review and a signing request -/

/-- What pairs up with the row at `n`. -/
theorem row_at {α β γ : Type} {R : α × β → γ → Prop} {a : List α} {b : List β} {l : List γ}
    (h : List.Forall₂ R (a.zip b) l) {n : Nat} {x : α} {y : β} (ha : a[n]? = some x)
    (hb : b[n]? = some y) : ∃ z, l[n]? = some z ∧ R (x, y) z := by
  have hz : (a.zip b)[n]? = some (x, y) := by simp [List.getElem?_zip_eq_some, ha, hb]
  obtain ⟨ hn, e ⟩ := List.getElem?_eq_some_iff.mp hz
  have hl : n < l.length := by rw [← h.length_eq]; exact hn
  have := (List.forall₂_iff_get.mp h).2 n hn hl
  exact ⟨ l[n], List.getElem?_eq_getElem hl, by simpa [e] using this ⟩

theorem reviewable_unique {bytes : List UInt8} {w : Spec.Wallet} {p p' : Psbt}
    {t t' : Spec.Transaction} {spent spent' : List (Spec.Output × Key)}
    {ds ds' : List Spec.Destination} (h : Reviewable bytes w p t spent ds)
    (h' : Reviewable bytes w p' t' spent' ds') : p = p' ∧ t = t' ∧ spent = spent' ∧ ds = ds' := by
  obtain ⟨ rfl, rfl ⟩ := psbt_unique h.encoded h'.encoded
  obtain rfl : spent = spent' := by
    refine rows_unique ?_ h.spends h'.spends
    exact fun a b c g g' => Prod.ext (spendsOwn_unique g g').1 (spendsOwn_unique g g').2
  refine ⟨ rfl, rfl, rfl, rows_unique ?_ h.goesTo h'.goesTo ⟩
  exact fun a b c g g' => goesTo_unique g g'

/-- Every output of a reviewed file is shown, and nothing else. -/
theorem shown_of_reviewable {file : core_rs.psbt.Psbt} {w : core_rs.keys.Wallet}
    {limit : core_rs.change.ChangeLimit} {bytes : List UInt8} {p : Psbt} {t : Spec.Transaction} {spent : List (Spec.Output × Key)}
    {ds : List Spec.Destination} (h : IsFile file p t)
    (r : Reviewable bytes (Meaning.wallet w) p t spent ds) (k : Knows limit (spent.map (·.2.path)))
    (i : Usize) : core_rs.review.shown file w limit i ⦃ r =>
      match r with
      | .Ok s => ∃ m o, p.outputs[i.val]? = some m ∧ t.outputs[i.val]? = some o ∧
          GoesTo (Meaning.wallet w) (spent.map (·.2.path)) m o
            (Meaning.destination s.destination) ∧
          s.amount.val = o.amount ∧ Readable s.destination
      | .Err _ => t.outputs.length ≤ i.val ⦄ := by
  apply WP.spec_mono (shown_spec file w limit i p t _ h k)
  rintro (s | e) h1
  · exact h1
  · by_contra n
    have ho := List.getElem?_eq_getElem (Nat.lt_of_not_le n)
    have hm := List.getElem?_eq_getElem (l := p.outputs) (i := i.val)
      (by rw [h.valid.outputMaps]; exact Nat.lt_of_not_le n)
    obtain ⟨ d, -, g ⟩ := row_at r.goesTo hm ho
    exact h1 _ _ hm ho d g

/-- Every input of a reviewed file has a digest, and nothing else. -/
theorem to_sign_spec {file : core_rs.psbt.Psbt} {w : core_rs.keys.Wallet} {bytes : List UInt8} {p : Psbt}
    {t : Spec.Transaction} {spent : List (Spec.Output × Key)} {ds : List Spec.Destination}
    (h : IsFile file p t) {hashes : core_rs.digest.SpentHashes}
    (hc : Committed hashes (spent.map (·.1)))
    (r : Reviewable bytes (Meaning.wallet w) p t spent ds) (i : Usize) :
    core_rs.review.to_sign file w hashes i ⦃ r =>
      match r with
      | .Ok s => ∃ m input o, p.inputs[i.val]? = some m ∧ t.inputs[i.val]? = some input ∧
          spent[i.val]? = some (o, Meaning.key s.key) ∧
          SpendsOwn (Meaning.wallet w) m input o (Meaning.key s.key) ∧
          Meaning.bytes s.digest.val =
            if s.key.path.taproot then t.tapDigest (spent.map (·.1)) i.val else
            t.digest input (hash160 (Meaning.bytes s.key.public_key.val)) o.amount
      | .Err _ => t.inputs.length ≤ i.val ⦄ := by
  unfold core_rs.review.to_sign
  step with spent_spec file w i p t h as ⟨ r1, h1 ⟩
  rcases r1 with s | e
  swap
  · question_mark
    by_contra n
    have hi := List.getElem?_eq_getElem (Nat.lt_of_not_le n)
    have hm := List.getElem?_eq_getElem (l := p.inputs) (i := i.val)
      (by rw [h.valid.inputMaps]; exact Nat.lt_of_not_le n)
    obtain ⟨ d, -, g ⟩ := row_at r.spends hm hi
    exact h1 _ _ hm hi _ _ g
  question_mark
  obtain ⟨ m, input, o, hm, hi, own, amount ⟩ := h1
  obtain ⟨ ⟨ o', k' ⟩, at_i, own' ⟩ := row_at r.spends hm hi
  obtain ⟨ rfl, rfl ⟩ := spendsOwn_unique own own'
  simp only [lift, Std.bind_ok, core_rs.psbt.Psbt.impl.transaction]
  split
  · rename_i tap
    have lt := List.getElem?_eq_some_iff.mp hi
    have limit : t.inputs.length ≤ 64 := h.valid.unsigned.2.1
    have cast : (UScalar.cast UScalarTy.U32 i).val = i.val := by
      have := lt.choose
      scalar_tac
    step with tap_digest_spec _ _ hashes t h.transaction _ hc as ⟨ r, d, hr, hd ⟩
    subst hr
    question_mark
    refine ⟨m, input, _, hm, hi, at_i, own, ?_⟩
    simp only [tap, ite_true, hd, cast]
  rename_i legacy
  step as ⟨ key_hash, h2 ⟩
  step with digest_spec _ i _ _ t h.transaction as ⟨ r2, h3 ⟩
  rcases r2 with d | e
  · question_mark
    obtain ⟨ input', hi', h3 ⟩ := h3
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    refine ⟨ m, input, _, hm, hi, at_i, own, ?_ ⟩
    simp only [legacy, Bool.false_eq_true, ite_false, h3, amount, Array.val_to_slice, h2]
  · question_mark
    exact h3

end Proofs
