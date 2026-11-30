import ArithS.Cells.Common.Bots
import ArithS.Necessitation.Package

/-!
# ArithS.Cells.GuardLength — a guard is at least as long as the description it writes, IN EVERY MODEL (2026-12-01)

`Cells/DupocRegimes.oppSelf_guard_not_found_of_long` is symbol counting at `ℕ`: a guard that names the opponent
is longer than the opponent's budget has bits, and a proof is at least as long as its conclusion. To make
"`CupodBot m` cannot find its guard about `DupocBot k`" a THEOREM OF `TAct` — so that `DupocBot k` can find it — the
same counting is needed in every model of `𝗜𝚺₁`, about possibly nonstandard budgets. That is this module.

1. `TOccB`/`FOccB`: the bound variable `#i` occurs in a term / a formula (under a binder it is `#(i + 1)`).
2. The lower bounds, by induction on the occurrence, on codes in an arbitrary model:
   `termLen_nth_le_termSubst`, `termLen_nth_le_formulaLen_subst` — a variable that occurs is written out by the
   substitution, `|w_i| ≤ |φ[w]|` (the converse of `InstV.formulaLen_subst_le`).
3. `FOccB_template_plays_opp`: the opponent's description slot occurs in the template of `.plays .opp q a`.
4. `length_le_termLen_binNumeral` (`‖n‖ ≤ |binNumeral n|`) and `length_lt_termLen_codeTerm_pSearch`: the
   description of a searcher writes its budget.
5. `formulaLen_le_of_lenBoxUnbounded` (a proof is at least as long as its conclusion — `NodeSize`'s
   `sequentLen_fstIdx_le_proofLen` on a singleton) and **`oppGuard_not_found_V`**: a searcher of budget `m ≤ ‖k‖`
   never finds a guard `.plays .opp q a` about a searcher of budget `k`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. A bound variable occurring in a term or a formula -/

section occ

/-- The bound variable `#i` occurs in the term. -/
inductive TOccB : {n : ℕ} → Fin n → Semiterm LAct Empty n → Prop
  | here {n : ℕ} (i : Fin n) : TOccB i (#i)
  | func {n k : ℕ} {i : Fin n} (f : LAct.Func k) (v : Fin k → Semiterm LAct Empty n) (j : Fin k) :
      TOccB i (v j) → TOccB i (Semiterm.func f v)

/-- The bound variable `#i` occurs in the formula (under a binder it is `#(i + 1)`). -/
inductive FOccB : {n : ℕ} → Fin n → Semiformula LAct Empty n → Prop
  | rel {n k : ℕ} {i : Fin n} (R : LAct.Rel k) (v : Fin k → Semiterm LAct Empty n) (j : Fin k) :
      TOccB i (v j) → FOccB i (Semiformula.rel R v)
  | nrel {n k : ℕ} {i : Fin n} (R : LAct.Rel k) (v : Fin k → Semiterm LAct Empty n) (j : Fin k) :
      TOccB i (v j) → FOccB i (Semiformula.nrel R v)
  | andL {n : ℕ} {i : Fin n} {φ : Semiformula LAct Empty n} (ψ : Semiformula LAct Empty n) :
      FOccB i φ → FOccB i (φ ⋏ ψ)
  | andR {n : ℕ} {i : Fin n} (φ : Semiformula LAct Empty n) {ψ : Semiformula LAct Empty n} :
      FOccB i ψ → FOccB i (φ ⋏ ψ)
  | orL {n : ℕ} {i : Fin n} {φ : Semiformula LAct Empty n} (ψ : Semiformula LAct Empty n) :
      FOccB i φ → FOccB i (φ ⋎ ψ)
  | orR {n : ℕ} {i : Fin n} (φ : Semiformula LAct Empty n) {ψ : Semiformula LAct Empty n} :
      FOccB i ψ → FOccB i (φ ⋎ ψ)
  | all {n : ℕ} {i : Fin n} {φ : Semiformula LAct Empty (n + 1)} : FOccB i.succ φ → FOccB i (∀¹ φ)
  | exs {n : ℕ} {i : Fin n} {φ : Semiformula LAct Empty (n + 1)} : FOccB i.succ φ → FOccB i (∃¹ φ)

end occ

/-! ### 2. The substituted term is written: lower bounds on lengths, in every model -/

section lower

/-- The bound shift does not shorten a term. -/
lemma termLen_le_termLen_termBShift {n t : V} (ht : IsSemiterm LAct n t) :
    termLen LAct t ≤ termLen LAct (termBShift LAct t) := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro z _; rw [termBShift_bvar, termLen_bvar, termLen_bvar]; exact le_self_add
  · intro x; rw [termBShift_fvar]
  · intro k f v hf hv ih
    have hv' : IsUTermVec LAct k (termBShiftVec LAct k v) := (hv.termBShiftVec).isUTerm
    rw [termBShift_func hf hv.isUTerm, termLen_func hf hv', termLen_func hf hv.isUTerm]
    refine add_le_add ?_ le_rfl
    have h := listSum_le_mul (B := (1 : V)) (a := termLenVec LAct k v) (termLenVec LAct k (termBShiftVec LAct k v))
      (by rw [len_termLenVec hv.isUTerm, len_termLenVec hv']) fun i hi ↦ by
        rw [len_termLenVec hv.isUTerm] at hi
        rw [nth_termLenVec hv.isUTerm hi, nth_termLenVec hv' hi, nth_termBShiftVec hv.isUTerm hi, mul_one]
        exact ih i hi
    rwa [mul_one] at h

lemma quote_emb_bvar_LAct {n : ℕ} (i : Fin n) :
    (⌜(Rew.emb (#i : Semiterm LAct Empty n) : SyntacticSemiterm LAct n)⌝ : V) = ^#((i : ℕ) : V) := by
  simp [Rew.emb]

/-- **A variable that occurs in a term is written out by the substitution**: `|w_i| ≤ |t[w]|`, in every model. -/
theorem termLen_nth_le_termSubst {n : ℕ} {i : Fin n} {t : Semiterm LAct Empty n} (h : TOccB i t) :
    ∀ {m w : V}, IsSemitermVec LAct (n : V) m w →
      termLen LAct w.[((i : ℕ) : V)] ≤
        termLen LAct (termSubst LAct w (⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : V)) := by
  induction h with
  | here i =>
    intro m w _
    rw [quote_emb_bvar_LAct, termSubst_bvar]
  | @func k i f v j _ ih =>
    intro m w hw
    rw [Rew.func, Semiterm.quote_func]
    have hvs := SemitermVec.isSemitermVec (V := V)
      (fun l ↦ (⌜((⇑Rew.emb ∘ v) l : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n))
    have hf : LAct.IsFunc (k : V) (⌜f⌝ : V) := by simp
    have hv' := (hw.termSubstVec hvs).isUTerm
    rw [termSubst_func hf hvs.isUTerm, termLen_func hf hv']
    refine le_trans (ih hw) (le_trans ?_ le_self_add)
    have hj : ((j : ℕ) : V) < (k : V) := by simp
    have hsum := nth_le_listSum (termLenVec LAct (k : V) (termSubstVec LAct (k : V) w
        (SemitermVec.val fun l ↦ (⌜((⇑Rew.emb ∘ v) l : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n)))) ((j : ℕ) : V)
      (by rw [len_termLenVec hv']; exact hj)
    rw [nth_termLenVec hv' hj, nth_termSubstVec hvs.isUTerm hj] at hsum
    have e : (SemitermVec.val fun l ↦ (⌜((⇑Rew.emb ∘ v) l : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n)).[((j : ℕ) : V)] =
        (⌜(Rew.emb (v j) : SyntacticSemiterm LAct n)⌝ : V) := by
      simp [Semiterm.quote_def]
    rwa [e] at hsum

/-- The sum step shared by the two atoms: the `j`-th substituted term is one of the summands. -/
lemma termLen_nth_le_listSum_subst {n k : ℕ} {i : Fin n} (v : Fin k → Semiterm LAct Empty n) (j : Fin k)
    (h : TOccB i (v j)) {m w : V} (hw : IsSemitermVec LAct (n : V) m w) :
    termLen LAct w.[((i : ℕ) : V)] ≤
      listSum (termLenVec LAct (k : V) (termSubstVec LAct (k : V) w
        (SemitermVec.val fun l ↦ (⌜(Rew.emb (v l) : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n)))) := by
  have hvs := SemitermVec.isSemitermVec (V := V)
    (fun l ↦ (⌜(Rew.emb (v l) : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n))
  have hv' := (hw.termSubstVec hvs).isUTerm
  have hj : ((j : ℕ) : V) < (k : V) := by simp
  have hsum := nth_le_listSum (termLenVec LAct (k : V) (termSubstVec LAct (k : V) w
      (SemitermVec.val fun l ↦ (⌜(Rew.emb (v l) : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n)))) ((j : ℕ) : V)
    (by rw [len_termLenVec hv']; exact hj)
  rw [nth_termLenVec hv' hj, nth_termSubstVec hvs.isUTerm hj] at hsum
  have e : (SemitermVec.val fun l ↦ (⌜(Rew.emb (v l) : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n)).[((j : ℕ) : V)] =
      (⌜(Rew.emb (v j) : SyntacticSemiterm LAct n)⌝ : V) := by
    simp [Semiterm.quote_def]
  rw [e] at hsum
  exact le_trans (termLen_nth_le_termSubst h hw) hsum

/-- **A variable that occurs in a formula is written out by the substitution**: `|w_i| ≤ |φ[w]|`, in every
model. -/
theorem termLen_nth_le_formulaLen_subst {n : ℕ} {i : Fin n} {φ : Semiformula LAct Empty n} (h : FOccB i φ) :
    ∀ {m w : V}, IsSemitermVec LAct (n : V) m w →
      termLen LAct w.[((i : ℕ) : V)] ≤
        formulaLen LAct (subst LAct w (⌜(Rewriting.emb φ : Semiproposition LAct n)⌝ : V)) := by
  induction h with
  | @rel n k i R v j h =>
    intro m w hw
    have e : (Rewriting.emb (FirstOrder.Semiformula.rel R v) : Semiproposition LAct n) =
        FirstOrder.Semiformula.rel R (fun l ↦ Rew.emb (v l)) := rfl
    have hvs := SemitermVec.isSemitermVec (V := V)
      (fun l ↦ (⌜(Rew.emb (v l) : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n))
    have hR : LAct.IsRel (k : V) (⌜R⌝ : V) := by simp
    rw [e, Semiformula.quote_rel, substs_rel hR hvs.isUTerm, formulaLen_rel hR (hw.termSubstVec hvs).isUTerm]
    exact le_trans (termLen_nth_le_listSum_subst v j h hw) le_self_add
  | @nrel n k i R v j h =>
    intro m w hw
    have e : (Rewriting.emb (FirstOrder.Semiformula.nrel R v) : Semiproposition LAct n) =
        FirstOrder.Semiformula.nrel R (fun l ↦ Rew.emb (v l)) := rfl
    have hvs := SemitermVec.isSemitermVec (V := V)
      (fun l ↦ (⌜(Rew.emb (v l) : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n))
    have hR : LAct.IsRel (k : V) (⌜R⌝ : V) := by simp
    rw [e, Semiformula.quote_nrel, substs_nrel hR hvs.isUTerm, formulaLen_nrel hR (hw.termSubstVec hvs).isUTerm]
    exact le_trans (termLen_nth_le_listSum_subst v j h hw) le_self_add
  | @andL n i φ ψ _ ih =>
    intro m w hw
    have hp : IsSemiformula LAct (n : V) (⌜(Rewriting.emb φ : Semiproposition LAct n)⌝ : V) := by simp
    have hq : IsSemiformula LAct (n : V) (⌜(Rewriting.emb ψ : Semiproposition LAct n)⌝ : V) := by simp
    have e : (Rewriting.emb (φ ⋏ ψ) : Semiproposition LAct n) = Rewriting.emb φ ⋏ Rewriting.emb ψ := by simp
    rw [e, Semiformula.quote_and, substs_and hp.isUFormula hq.isUFormula,
      formulaLen_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula]
    exact le_trans (ih hw) (le_trans le_self_add le_self_add)
  | @andR n i φ ψ _ ih =>
    intro m w hw
    have hp : IsSemiformula LAct (n : V) (⌜(Rewriting.emb φ : Semiproposition LAct n)⌝ : V) := by simp
    have hq : IsSemiformula LAct (n : V) (⌜(Rewriting.emb ψ : Semiproposition LAct n)⌝ : V) := by simp
    have e : (Rewriting.emb (φ ⋏ ψ) : Semiproposition LAct n) = Rewriting.emb φ ⋏ Rewriting.emb ψ := by simp
    rw [e, Semiformula.quote_and, substs_and hp.isUFormula hq.isUFormula,
      formulaLen_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula]
    exact le_trans (ih hw) (le_trans le_add_self le_self_add)
  | @orL n i φ ψ _ ih =>
    intro m w hw
    have hp : IsSemiformula LAct (n : V) (⌜(Rewriting.emb φ : Semiproposition LAct n)⌝ : V) := by simp
    have hq : IsSemiformula LAct (n : V) (⌜(Rewriting.emb ψ : Semiproposition LAct n)⌝ : V) := by simp
    have e : (Rewriting.emb (φ ⋎ ψ) : Semiproposition LAct n) = Rewriting.emb φ ⋎ Rewriting.emb ψ := by simp
    rw [e, Semiformula.quote_or, substs_or hp.isUFormula hq.isUFormula,
      formulaLen_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula]
    exact le_trans (ih hw) (le_trans le_self_add le_self_add)
  | @orR n i φ ψ _ ih =>
    intro m w hw
    have hp : IsSemiformula LAct (n : V) (⌜(Rewriting.emb φ : Semiproposition LAct n)⌝ : V) := by simp
    have hq : IsSemiformula LAct (n : V) (⌜(Rewriting.emb ψ : Semiproposition LAct n)⌝ : V) := by simp
    have e : (Rewriting.emb (φ ⋎ ψ) : Semiproposition LAct n) = Rewriting.emb φ ⋎ Rewriting.emb ψ := by simp
    rw [e, Semiformula.quote_or, substs_or hp.isUFormula hq.isUFormula,
      formulaLen_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula]
    exact le_trans (ih hw) (le_trans le_add_self le_self_add)
  | @all n i φ _ ih =>
    intro m w hw
    have hp : IsSemiformula LAct ((n : V) + 1) (⌜(Rewriting.emb φ : Semiproposition LAct (n + 1))⌝ : V) := by
      simpa using Semiformula.quote_isSemiformula (V := V) (Rewriting.emb φ : Semiproposition LAct (n + 1))
    have hwq : IsSemitermVec LAct (((n + 1 : ℕ) : V)) (m + 1) (qVec LAct w) := by
      rw [Nat.cast_succ]; exact hw.qVec
    have e : (Rewriting.emb (∀¹ φ) : Semiproposition LAct n) = ∀¹ (Rewriting.emb φ : Semiproposition LAct (n + 1)) := by
      simp
    rw [e, Semiformula.quote_all, substs_all hp.isUFormula, formulaLen_all (hp.subst hw.qVec).isUFormula]
    have hi : ((i : ℕ) : V) < (n : V) := by simp
    have eq : (qVec LAct w).[((i.succ : ℕ) : V)] = termBShift LAct w.[((i : ℕ) : V)] := by
      rw [Fin.val_succ, Nat.cast_succ]
      simp only [qVec, nth_adjoin_succ]
      rw [hw.lh, nth_termBShiftVec hw.isUTerm hi]
    refine le_trans ?_ (le_trans (ih hwq) le_self_add)
    rw [eq]
    exact termLen_le_termLen_termBShift (hw.nth hi)
  | @exs n i φ _ ih =>
    intro m w hw
    have hp : IsSemiformula LAct ((n : V) + 1) (⌜(Rewriting.emb φ : Semiproposition LAct (n + 1))⌝ : V) := by
      simpa using Semiformula.quote_isSemiformula (V := V) (Rewriting.emb φ : Semiproposition LAct (n + 1))
    have hwq : IsSemitermVec LAct (((n + 1 : ℕ) : V)) (m + 1) (qVec LAct w) := by
      rw [Nat.cast_succ]; exact hw.qVec
    have e : (Rewriting.emb (∃¹ φ) : Semiproposition LAct n) = ∃¹ (Rewriting.emb φ : Semiproposition LAct (n + 1)) := by
      simp
    rw [e, Semiformula.quote_ex, substs_ex hp.isUFormula, formulaLen_exs (hp.subst hw.qVec).isUFormula]
    have hi : ((i : ℕ) : V) < (n : V) := by simp
    have eq : (qVec LAct w).[((i.succ : ℕ) : V)] = termBShift LAct w.[((i : ℕ) : V)] := by
      rw [Fin.val_succ, Nat.cast_succ]
      simp only [qVec, nth_adjoin_succ]
      rw [hw.lh, nth_termBShiftVec hw.isUTerm hi]
    refine le_trans ?_ (le_trans (ih hwq) le_self_add)
    rw [eq]
    exact termLen_le_termLen_termBShift (hw.nth hi)

end lower

/-! ### 3. The guard `.plays .opp q a` writes the opponent's description -/

section template

lemma FOccB_descF_T {n : ℕ} (X U W : Semiterm LAct Empty (n + 1)) (i : Fin n) :
    FOccB i (descF X (#i.succ) U W) := by
  unfold descF
  exact .exs (.andL _ (.rel _ _ 1 (.here _)))

/-- The opponent's description slot (`#3` of the six-variable frame) occurs in the template of `.plays .opp q a`. -/
theorem FOccB_template_plays_opp (q : PD.Prog) (a : PD.Action) :
    FOccB (3 : Fin 6) (template (.plays .opp q a)) := by
  rw [template_plays]
  unfold progGraph
  rw [progAux_opp]
  refine .exs (.exs (.exs (.andL _ ?_)))
  unfold Rewriting.subst
  rw [rew_descF]
  have e : (Rew.subst ![(#2 : Semiterm LAct Empty 9), #3, #4, #5, #6, #7, #8]).q (#5 : Semiterm LAct Empty 8) =
      (#(((3 : Fin 6).succ.succ.succ).succ) : Semiterm LAct Empty 10) := by
    rfl
  rw [e]
  exact FOccB_descF_T _ _ _ _

end template

/-! ### 4. The description of a searcher is at least as long as the bit length of its budget -/

section searcherLength

/-- **A binary numeral has at least as many symbols as the number has bits**, in every model. -/
theorem length_le_termLen_binNumeral (n : V) : ‖n‖ ≤ termLen LAct (binNumeral n) := by
  induction n using ISigma1.pi1_order_induction with
  | hP => definability
  | ind n ih =>
    rcases zero_one_or_two_le n with rfl | rfl | h2
    · simp
    · rw [binNumeral_one, termLen_one_LAct, length_one]
    obtain ⟨hm, hlt, he | ho⟩ := two_le_cases h2
    · have ih' := ih (n / 2) hlt
      rw [he, binNumeral_two_mul hm, termLen_qqMul_LAct (qqTwo_semiterm (k := 0)).isUTerm (binNumeral_uterm _),
        termLen_qqTwo_LAct, length_two_mul_of_pos (lt_of_lt_of_le _root_.zero_lt_one hm)]
      calc ‖n / 2‖ + 1 ≤ termLen LAct (binNumeral (n / 2)) + 1 := add_le_add ih' le_rfl
        _ ≤ 3 + termLen LAct (binNumeral (n / 2)) + 1 := add_le_add le_add_self le_rfl
    · have ih' := ih (n / 2) hlt
      rw [ho, binNumeral_two_mul_add_one hm,
        termLen_qqAdd_LAct
          (by simp [qqMul, binNumeral_semiterm 0 (n / 2)] : IsSemiterm ℒₒᵣ 0 (𝟐 ^* binNumeral (n / 2))).isUTerm
          (one_semiterm (n := 0)).isUTerm,
        termLen_qqMul_LAct (qqTwo_semiterm (k := 0)).isUTerm (binNumeral_uterm _), termLen_qqTwo_LAct,
        termLen_one_LAct, length_two_mul_add_one]
      calc ‖n / 2‖ + 1 ≤ termLen LAct (binNumeral (n / 2)) + 1 := add_le_add ih' le_rfl
        _ ≤ 3 + termLen LAct (binNumeral (n / 2)) + 1 + 1 + 1 :=
          le_trans (add_le_add le_add_self le_rfl) (le_trans le_self_add le_self_add)

lemma termLen_le_ppairTerm_left {s t : V} (hs : IsSemiterm ℒₒᵣ 0 s) (ht : IsSemiterm ℒₒᵣ 0 t) :
    termLen LAct s ≤ termLen LAct (ppairTerm s t) := by
  have hst : IsSemiterm ℒₒᵣ 0 (s ^+ t) := by simp [qqAdd, hs, ht]
  have hsq : IsSemiterm ℒₒᵣ 0 ((s ^+ t) ^* (s ^+ t)) := by simp [qqMul, hst]
  unfold ppairTerm
  rw [termLen_qqAdd_LAct hsq.isUTerm ht.isUTerm, termLen_qqMul_LAct hst.isUTerm hst.isUTerm,
    termLen_qqAdd_LAct hs.isUTerm ht.isUTerm]
  exact le_trans le_self_add (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add
    (le_trans le_self_add le_self_add))))

lemma termLen_le_ppairTerm_right {s t : V} (hs : IsSemiterm ℒₒᵣ 0 s) (ht : IsSemiterm ℒₒᵣ 0 t) :
    termLen LAct t ≤ termLen LAct (ppairTerm s t) := by
  have hst : IsSemiterm ℒₒᵣ 0 (s ^+ t) := by simp [qqAdd, hs, ht]
  have hsq : IsSemiterm ℒₒᵣ 0 ((s ^+ t) ^* (s ^+ t)) := by simp [qqMul, hst]
  unfold ppairTerm
  rw [termLen_qqAdd_LAct hsq.isUTerm ht.isUTerm]
  exact le_trans le_add_self le_self_add

/-- **The description of a searcher writes its budget**: `‖k‖ + 1 ≤ |codeTerm (pSearch k g p q)|`. -/
theorem length_lt_termLen_codeTerm_pSearch (k g p q : V) :
    ‖k‖ + 1 ≤ termLen LAct (codeTerm (pSearch k g p q)) := by
  have hk : IsSemiterm ℒₒᵣ 0 (binNumeral k) := binNumeral_semiterm 0 k
  have hr : IsSemiterm ℒₒᵣ 0 (ppairTerm (binNumeral g) (ppairTerm (codeTerm p) (codeTerm q))) :=
    ppairTerm_semiterm (binNumeral_semiterm 0 g) (ppairTerm_semiterm (codeTerm_semiterm 0 p) (codeTerm_semiterm 0 q))
  have h2 : IsSemiterm ℒₒᵣ 0 (ppairTerm (binNumeral k) (ppairTerm (binNumeral g) (ppairTerm (codeTerm p) (codeTerm q)))) :=
    ppairTerm_semiterm hk hr
  have h1 : IsSemiterm ℒₒᵣ 0 (ppairTerm (binNumeral 6)
      (ppairTerm (binNumeral k) (ppairTerm (binNumeral g) (ppairTerm (codeTerm p) (codeTerm q))))) :=
    ppairTerm_semiterm (binNumeral_semiterm 0 6) h2
  rw [codeTerm_search, termLen_qqAdd_LAct h1.isUTerm (one_semiterm (n := 0)).isUTerm]
  refine le_trans (add_le_add ?_ le_rfl) (add_le_add le_self_add le_rfl)
  exact le_trans (length_le_termLen_binNumeral k)
    (le_trans (termLen_le_ppairTerm_left hk hr) (termLen_le_ppairTerm_right (binNumeral_semiterm 0 6) h2))

end searcherLength

/-! ### 5. A proof is at least as long as its conclusion; a guard too long is not found -/

section notFound

/-- **A proof is at least as long as its conclusion**, in every model. -/
theorem formulaLen_le_of_lenBoxUnbounded {a φ : V} (h : LenBoxUnbounded TAct a φ) : formulaLen LAct φ ≤ a := by
  obtain ⟨d, ⟨hs, hd⟩, hl⟩ := h
  have h1 := sequentLen_fstIdx_le_proofLen hd
  rw [hs] at h1
  exact le_trans (le_trans (formulaLen_le_sequentLen_of_mem (by simp)) h1) hl

lemma nth_descriptions_three (me opp : V) : (descriptions me opp).[(3 : V)] = codeTerm (canonical opp) := by
  unfold descriptions
  rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num, nth_adjoin_succ, nth_adjoin_succ, nth_adjoin_succ, nth_adjoin_zero]

/-- **The guard `.plays .opp q a` is at least as long as the opponent's description**, in every model. -/
theorem termLen_codeTerm_le_formulaLen_guard (q : PD.Prog) (a : PD.Action) (me opp : V) :
    termLen LAct (codeTerm (canonical opp)) ≤
      formulaLen LAct (guardCode (⌜template (.plays .opp q a)⌝ : V) me opp) := by
  have hw : IsSemitermVec LAct ((6 : ℕ) : V) 0 (descriptions me opp) := by
    simpa using descriptions_semitermVec me opp
  have h := termLen_nth_le_formulaLen_subst (V := V) (FOccB_template_plays_opp q a) hw
  have e : (((3 : Fin 6) : ℕ) : V) = 3 := by simp
  rw [e, nth_descriptions_three] at h
  unfold guardCode
  rw [Sentence.quote_def]
  exact h

/-- **A searcher of budget `m ≤ ‖k‖` never finds a guard `.plays .opp q a` about a searcher of budget `k`**, in
every model: the guard writes the numeral of `k`, and a proof is at least as long as its conclusion. -/
theorem oppGuard_not_found_V (q : PD.Prog) (a : PD.Action) (g : Semisentence LAct 6) (b : ℕ)
    (hb : b = 0 ∨ b = 1) {m k : V} (me : V) (h : m ≤ ‖k‖) :
    ¬ LenBox TAct m (guardCode (⌜template (.plays .opp q a)⌝ : V) me (SV g b k)) := by
  intro hl
  have h1 := formulaLen_le_of_lenBoxUnbounded ((lenBoxUnbounded_iff_lenBox _ _).mpr hl)
  have h2 := termLen_codeTerm_le_formulaLen_guard q a me (SV g b k)
  rw [canonical_SV g b hb] at h2
  have h3 := length_lt_termLen_codeTerm_pSearch k (gS g b : V) (pS g b : V) (qS g b : V)
  have : ‖k‖ + 1 ≤ ‖k‖ := le_trans h3 (le_trans h2 (le_trans h1 h))
  exact absurd this (not_le.mpr (lt_add_one _))

end notFound

end ArithS
