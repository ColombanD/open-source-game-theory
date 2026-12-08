import ArithS.Cells.DupocCupodReduction

/-!
# ArithS.Cells.QuadCompare — a comparison of binary numerals has a QUADRATIC proof (2026-11-30)

`Assembly/NumeralCompare.exists_leFact_proofs` proves `binNumeral a ≤ binNumeral b` within `O(‖b‖³)`: the prover
of `Necessitation/NumSteps` goes through an addition (`a + c = b`), one bit at a time, each step re-writing the
numerals. That is enough for the two-budget windows, and too much for `Outcome/NoShortConBand`, where the overhead
allowed by `NoShortCon` is quadratic. This file proves the comparison DIRECTLY, by the recursion on the bits of
both numerals at once:

    2x     ≤ 2y      from  x ≤ y          2x     < 2y      from  x < y
    2x     ≤ 2y + 1  from  x ≤ y          2x     < 2y + 1  from  x ≤ y
    2x + 1 ≤ 2y + 1  from  x ≤ y          2x + 1 < 2y      from  x < y
    2x + 1 ≤ 2y      from  x < y          2x + 1 < 2y + 1  from  x < y

`≤` and `<` are proved TOGETHER (the fourth row needs it). Each row is a theorem of `TAct` in two variables
(`row_L1 … row_T4`, by completeness: true in every model, both readings); since `binNumeral (2x) = 𝟐 ^* binNumeral x`
and `binNumeral (2x + 1) = (𝟐 ^* binNumeral x) ^+ 𝟏` are IDENTITIES of terms, one step of the recursion is two
instantiations and one modus ponens, of cost linear in the bit lengths (`exists_cmp_steps`). `‖b‖` steps:

    exists_cmp_quad : ∃ K, ∀ V a b, a ≤ b → □_{K·(‖b‖ + 1)²} (binNumeral a ≤ binNumeral b)
                                     ∧ (a < b → □_{K·(‖b‖ + 1)²} (binNumeral a < binNumeral b)),

in every model of `𝗜𝚺₁` (the induction is a `Σ₁` order induction on `b`, the bound a definable function of `b`).
The base cases (`a ≤ 1`) are `Assembly/NumeralCompare.exists_small_proofs`. `exists_leFact_proofs_quad` is the
statement in the shape of the cubic one.

No program, no evaluator: a fact about `TAct` and binary numerals. In the results tier because it is built on the
two-variable kit of `Cells/TwoBudget` (`inst2`, `ren`) and `Cells/DupocCupodReduction.exists_transfer2`; it uses of
the necessitation only the base cases, through the Löb-tier statement.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The three terms `x`, `2x`, `2x + 1` -/

section terms

/-- The one-variable term `2·#0 + 1`, over `LAct`. -/
noncomputable def oddA : Semiterm LAct Empty 1 := Semiterm.lMap emb (succT1 dblT1)

/-- The variable itself. -/
noncomputable def idA : Semiterm LAct Empty 1 := #0

lemma termSubst_idA (x : V) :
    termSubst LAct (binNumeral x ∷ (0 : V)) (⌜(Rew.emb idA : SyntacticSemiterm LAct 1)⌝ : V) = binNumeral x := by
  unfold idA
  rw [quote_emb_bvar0_LAct, termSubst_bvar, nth_adjoin_zero]

lemma termSubst_dblA {x : V} (hx : 1 ≤ x) :
    termSubst LAct (binNumeral x ∷ (0 : V)) (⌜(Rew.emb dblA : SyntacticSemiterm LAct 1)⌝ : V) = binNumeral (2 * x) := by
  have htwo : IsSemiterm LAct 0 (𝟐 : V) := IsSemiterm.LAct_of_LOR qqTwo_semiterm
  unfold dblA
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, quote_emb_dblT1, termSubst_qqMul _ htwo.isUTerm bvar_zero_uterm,
    termSubst_bvar, nth_adjoin_zero, termSubst_closed _ htwo, ← binNumeral_two_mul hx]

lemma termSubst_oddA {x : V} (hx : 1 ≤ x) :
    termSubst LAct (binNumeral x ∷ (0 : V)) (⌜(Rew.emb oddA : SyntacticSemiterm LAct 1)⌝ : V) =
      binNumeral (2 * x + 1) := by
  have htwo : IsSemiterm LAct 0 (𝟐 : V) := IsSemiterm.LAct_of_LOR qqTwo_semiterm
  have hone : IsSemiterm LAct 0 (𝟏 : V) := IsSemiterm.LAct_of_LOR (one_semiterm (n := 0))
  have hd : IsUTerm LAct (𝟐 ^* ^#0 : V) := qqMul_uterm_LAct htwo.isUTerm bvar_zero_uterm
  unfold oddA
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, quote_emb_succT1, quote_emb_dblT1, termSubst_qqAdd _ hd hone.isUTerm,
    termSubst_qqMul _ htwo.isUTerm bvar_zero_uterm, termSubst_bvar, nth_adjoin_zero, termSubst_closed _ htwo,
    termSubst_closed _ hone, ← binNumeral_two_mul_add_one hx]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma val_idA (x : V) : idA.val (s := stdReadingV V) ![x] Empty.elim = x := rfl

lemma val_dblA (x : V) : dblA.val (s := stdReadingV V) ![x] Empty.elim = 2 * x := by
  unfold dblA
  rw [Semiterm.val_lMap, stdReadingV_lMap_emb, val_dblT1_V]
  rfl

lemma val_oddA (x : V) : oddA.val (s := stdReadingV V) ![x] Empty.elim = 2 * x + 1 := by
  unfold oddA
  rw [Semiterm.val_lMap, stdReadingV_lMap_emb, val_succT1_V, val_dblT1_V]
  rfl

lemma lMap_swap_idA : Semiterm.lMap swap idA = idA := rfl
lemma lMap_swap_dblA : Semiterm.lMap swap dblA = dblA := term_lMap_swap_emb _
lemma lMap_swap_oddA : Semiterm.lMap swap oddA = oddA := term_lMap_swap_emb _

end terms

/-! ### 2. A comparison between a term at `x` and a term at `y` -/

section facts

/-- **`S(t(x), u(y))`** as a two-variable formula (`#1` = `x`, `#0` = `y`). -/
noncomputable def cmpF (S : Semisentence LAct 2) (t u : Semiterm LAct Empty 1) : Semisentence LAct 2 :=
  fact2S S (ren 1 t) (ren 0 u)

/-- The `(y, x)`-instance of a comparison: the canonical fact between the two instantiated terms. -/
theorem inst2_cmpF (S : Semisentence LAct 2) (t u : Semiterm LAct Empty 1) (y x : V) :
    inst2 (⌜cmpF S t u⌝ : V) y x =
      subst LAct (termSubst LAct (binNumeral x ∷ (0 : V)) (⌜(Rew.emb t : SyntacticSemiterm LAct 1)⌝ : V) ∷
        termSubst LAct (binNumeral y ∷ (0 : V)) (⌜(Rew.emb u : SyntacticSemiterm LAct 1)⌝ : V) ∷ 0) (⌜S⌝ : V) := by
  have hw : IsSemitermVec LAct ((2 : ℕ) : V) 0 (binNumeral y ∷ binNumeral x ∷ (0 : V)) := by
    simp [binNumeral2_semitermVec y x]
  unfold cmpF inst2
  rw [subst_quote_fact2S S _ _ hw, termSubst_ren_one, termSubst_ren_zero]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem eval_cmpF (S : Semisentence LAct 2) (t u : Semiterm LAct Empty 1) (y x : V) :
    Semiformula.Eval (s := stdReadingV V) ![y, x] Empty.elim (cmpF S t u) ↔
      Semiformula.Eval (s := stdReadingV V)
        ![t.val (s := stdReadingV V) ![x] Empty.elim, u.val (s := stdReadingV V) ![y] Empty.elim] Empty.elim S := by
  unfold cmpF
  rw [eval_fact2S, val_ren, val_ren]
  rfl

lemma lMap_swap_cmpF (S : Semisentence LAct 2) (t u : Semiterm LAct Empty 1) (hS : Semiformula.lMap swap S = S)
    (ht : Semiterm.lMap swap t = t) (hu : Semiterm.lMap swap u = u) :
    Semiformula.lMap swap (cmpF S t u) = cmpF S t u := by
  unfold cmpF
  rw [lMap_swap_fact2S, lMap_swap_ren, lMap_swap_ren, hS, ht, hu]

lemma lMap_swap_ltS : Semiformula.lMap swap ltS = ltS := lMap_swap_emb _

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma eval_ltS (x y : V) : Semiformula.Eval (s := stdReadingV V) ![x, y] Empty.elim ltS ↔ x < y := by
  unfold ltS
  rw [Semiformula.eval_lMap, stdReadingV_lMap_emb]
  simp only [Semiformula.eval_emb]
  exact Structure.lt_iff_lt (L := ℒₒᵣ) (M := V) (v := ![x, y])

/-- **A doubling row is a theorem of `TAct`**, from its truth in every model of `𝗣𝗔`: the row is an `ℒₒᵣ`-fact,
the same in both readings. -/
theorem tact_row (S₁ S₂ : Semisentence LAct 2) (t₁ u₁ t₂ u₂ : Semiterm LAct Empty 1)
    (hS₁ : Semiformula.lMap swap S₁ = S₁) (hS₂ : Semiformula.lMap swap S₂ = S₂)
    (ht₁ : Semiterm.lMap swap t₁ = t₁) (hu₁ : Semiterm.lMap swap u₁ = u₁)
    (ht₂ : Semiterm.lMap swap t₂ = t₂) (hu₂ : Semiterm.lMap swap u₂ = u₂)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M),
      Semiformula.Eval (s := stdReadingV M)
        ![t₁.val (s := stdReadingV M) ![x] Empty.elim, u₁.val (s := stdReadingV M) ![y] Empty.elim] Empty.elim S₁ →
      Semiformula.Eval (s := stdReadingV M)
        ![t₂.val (s := stdReadingV M) ![x] Empty.elim, u₂.val (s := stdReadingV M) ![y] Empty.elim] Empty.elim S₂) :
    TAct ⊢ (∀¹ ∀¹ (cmpF S₁ t₁ u₁ 🡒 cmpF S₂ t₂ u₂) : Sentence LAct) := by
  refine TAct_complete_of_readings _ fun M _ _ ↦ ?_
  have key : Semiformula.Eval (s := stdReading M) ![] Empty.elim
      (∀¹ ∀¹ (cmpF S₁ t₁ u₁ 🡒 cmpF S₂ t₂ u₂) : Sentence LAct) := by
    simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro x y hr
    have hr' : Semiformula.Eval (s := stdReadingV M) ![y, x] Empty.elim (cmpF S₁ t₁ u₁) := by
      rw [stdReadingV_eq_stdReading]; exact hr
    have hc := (eval_cmpF S₂ t₂ u₂ y x).mpr (h M x y ((eval_cmpF S₁ t₁ u₁ y x).mp hr'))
    rw [stdReadingV_eq_stdReading] at hc
    exact hc
  refine ⟨key, ?_⟩
  have e : Semiformula.lMap swap (∀¹ ∀¹ (cmpF S₁ t₁ u₁ 🡒 cmpF S₂ t₂ u₂) : Sentence LAct) =
      (∀¹ ∀¹ (cmpF S₁ t₁ u₁ 🡒 cmpF S₂ t₂ u₂) : Sentence LAct) := by
    simp [lMap_swap_cmpF S₁ t₁ u₁ hS₁ ht₁ hu₁, lMap_swap_cmpF S₂ t₂ u₂ hS₂ ht₂ hu₂]
  rw [← Semiformula.eval_lMap (s₂ := stdReading M) (Φ := swap), e]
  exact key

end facts

/-! ### 3. The eight doubling rows -/

section rows

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

lemma two_mul_le_two_mul {x y : M} (h : x ≤ y) : 2 * x ≤ 2 * y := by gcongr

lemma two_mul_succ_le_two_mul {x y : M} (h : x < y) : 2 * x + 1 ≤ 2 * y := by
  have h1 : x + 1 ≤ y := lt_iff_succ_le.mp h
  calc 2 * x + 1 ≤ 2 * x + 2 := add_le_add le_rfl one_le_two
    _ = 2 * (x + 1) := by ring
    _ ≤ 2 * y := by gcongr

lemma two_mul_succ_lt_two_mul {x y : M} (h : x < y) : 2 * x + 1 < 2 * y := by
  have h1 : x + 1 ≤ y := lt_iff_succ_le.mp h
  calc 2 * x + 1 < 2 * x + 1 + 1 := lt_add_one _
    _ = 2 * (x + 1) := by ring
    _ ≤ 2 * y := by gcongr

end rows

section rowThms

/-- `x ≤ y → 2x ≤ 2y`. -/
theorem row_L1 : TAct ⊢ (∀¹ ∀¹ (cmpF leS idA idA 🡒 cmpF leS dblA dblA) : Sentence LAct) :=
  tact_row _ _ _ _ _ _ lMap_swap_leS lMap_swap_leS lMap_swap_idA lMap_swap_idA lMap_swap_dblA lMap_swap_dblA
    fun M _ _ x y h ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      rw [eval_leS, val_idA, val_idA] at h
      rw [eval_leS, val_dblA, val_dblA]
      exact two_mul_le_two_mul h

/-- `x ≤ y → 2x ≤ 2y + 1`. -/
theorem row_L2 : TAct ⊢ (∀¹ ∀¹ (cmpF leS idA idA 🡒 cmpF leS dblA oddA) : Sentence LAct) :=
  tact_row _ _ _ _ _ _ lMap_swap_leS lMap_swap_leS lMap_swap_idA lMap_swap_idA lMap_swap_dblA lMap_swap_oddA
    fun M _ _ x y h ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      rw [eval_leS, val_idA, val_idA] at h
      rw [eval_leS, val_dblA, val_oddA]
      exact le_trans (two_mul_le_two_mul h) le_self_add

/-- `x ≤ y → 2x + 1 ≤ 2y + 1`. -/
theorem row_L3 : TAct ⊢ (∀¹ ∀¹ (cmpF leS idA idA 🡒 cmpF leS oddA oddA) : Sentence LAct) :=
  tact_row _ _ _ _ _ _ lMap_swap_leS lMap_swap_leS lMap_swap_idA lMap_swap_idA lMap_swap_oddA lMap_swap_oddA
    fun M _ _ x y h ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      rw [eval_leS, val_idA, val_idA] at h
      rw [eval_leS, val_oddA, val_oddA]
      exact add_le_add (two_mul_le_two_mul h) le_rfl

/-- `x < y → 2x + 1 ≤ 2y`. -/
theorem row_L4 : TAct ⊢ (∀¹ ∀¹ (cmpF ltS idA idA 🡒 cmpF leS oddA dblA) : Sentence LAct) :=
  tact_row _ _ _ _ _ _ lMap_swap_ltS lMap_swap_leS lMap_swap_idA lMap_swap_idA lMap_swap_oddA lMap_swap_dblA
    fun M _ _ x y h ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      rw [eval_ltS, val_idA, val_idA] at h
      rw [eval_leS, val_oddA, val_dblA]
      exact two_mul_succ_le_two_mul h

/-- `x < y → 2x < 2y`. -/
theorem row_T1 : TAct ⊢ (∀¹ ∀¹ (cmpF ltS idA idA 🡒 cmpF ltS dblA dblA) : Sentence LAct) :=
  tact_row _ _ _ _ _ _ lMap_swap_ltS lMap_swap_ltS lMap_swap_idA lMap_swap_idA lMap_swap_dblA lMap_swap_dblA
    fun M _ _ x y h ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      rw [eval_ltS, val_idA, val_idA] at h
      rw [eval_ltS, val_dblA, val_dblA]
      exact lt_of_le_of_lt le_self_add (two_mul_succ_lt_two_mul h)

/-- `x ≤ y → 2x < 2y + 1`. -/
theorem row_T2 : TAct ⊢ (∀¹ ∀¹ (cmpF leS idA idA 🡒 cmpF ltS dblA oddA) : Sentence LAct) :=
  tact_row _ _ _ _ _ _ lMap_swap_leS lMap_swap_ltS lMap_swap_idA lMap_swap_idA lMap_swap_dblA lMap_swap_oddA
    fun M _ _ x y h ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      rw [eval_leS, val_idA, val_idA] at h
      rw [eval_ltS, val_dblA, val_oddA]
      exact lt_of_le_of_lt (two_mul_le_two_mul h) (lt_add_one _)

/-- `x < y → 2x + 1 < 2y`. -/
theorem row_T3 : TAct ⊢ (∀¹ ∀¹ (cmpF ltS idA idA 🡒 cmpF ltS oddA dblA) : Sentence LAct) :=
  tact_row _ _ _ _ _ _ lMap_swap_ltS lMap_swap_ltS lMap_swap_idA lMap_swap_idA lMap_swap_oddA lMap_swap_dblA
    fun M _ _ x y h ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      rw [eval_ltS, val_idA, val_idA] at h
      rw [eval_ltS, val_oddA, val_dblA]
      exact two_mul_succ_lt_two_mul h

/-- `x < y → 2x + 1 < 2y + 1`. -/
theorem row_T4 : TAct ⊢ (∀¹ ∀¹ (cmpF ltS idA idA 🡒 cmpF ltS oddA oddA) : Sentence LAct) :=
  tact_row _ _ _ _ _ _ lMap_swap_ltS lMap_swap_ltS lMap_swap_idA lMap_swap_idA lMap_swap_oddA lMap_swap_oddA
    fun M _ _ x y h ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      rw [eval_ltS, val_idA, val_idA] at h
      rw [eval_ltS, val_oddA, val_oddA]
      exact lt_of_lt_of_le (two_mul_succ_lt_two_mul h) le_self_add

end rowThms

/-! ### 4. The steps on numerals -/

section steps

lemma inst_ii (S : Semisentence LAct 2) (y x : V) :
    inst2 (⌜cmpF S idA idA⌝ : V) y x = subst LAct (binNumeral x ∷ binNumeral y ∷ (0 : V)) (⌜S⌝ : V) := by
  rw [inst2_cmpF, termSubst_idA, termSubst_idA]

lemma inst_dd (S : Semisentence LAct 2) {y x : V} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    inst2 (⌜cmpF S dblA dblA⌝ : V) y x =
      subst LAct (binNumeral (2 * x) ∷ binNumeral (2 * y) ∷ (0 : V)) (⌜S⌝ : V) := by
  rw [inst2_cmpF, termSubst_dblA hx, termSubst_dblA hy]

lemma inst_do (S : Semisentence LAct 2) {y x : V} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    inst2 (⌜cmpF S dblA oddA⌝ : V) y x =
      subst LAct (binNumeral (2 * x) ∷ binNumeral (2 * y + 1) ∷ (0 : V)) (⌜S⌝ : V) := by
  rw [inst2_cmpF, termSubst_dblA hx, termSubst_oddA hy]

lemma inst_od (S : Semisentence LAct 2) {y x : V} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    inst2 (⌜cmpF S oddA dblA⌝ : V) y x =
      subst LAct (binNumeral (2 * x + 1) ∷ binNumeral (2 * y) ∷ (0 : V)) (⌜S⌝ : V) := by
  rw [inst2_cmpF, termSubst_oddA hx, termSubst_dblA hy]

lemma inst_oo (S : Semisentence LAct 2) {y x : V} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    inst2 (⌜cmpF S oddA oddA⌝ : V) y x =
      subst LAct (binNumeral (2 * x + 1) ∷ binNumeral (2 * y + 1) ∷ (0 : V)) (⌜S⌝ : V) := by
  rw [inst2_cmpF, termSubst_oddA hx, termSubst_oddA hy]

lemma leFact_eq (a b : V) : leFact a b = subst LAct (a ∷ b ∷ (0 : V)) (⌜leS⌝ : V) := rfl
lemma ltFact_eq (a b : V) : ltFact a b = subst LAct (a ∷ b ∷ (0 : V)) (⌜ltS⌝ : V) := rfl

/-- **The eight steps, with ONE constant**: from a comparison of `x` and `y` (both `≥ 1`) to the comparisons of
their doubles, at a cost linear in the two bit lengths. -/
theorem exists_cmp_steps :
    ∃ C : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y c : V), 1 ≤ x → 1 ≤ y →
      (LenBoxUnbounded TAct c (leFact (binNumeral x) (binNumeral y)) →
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (leFact (binNumeral (2 * x)) (binNumeral (2 * y))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (leFact (binNumeral (2 * x)) (binNumeral (2 * y + 1))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1))
          (leFact (binNumeral (2 * x + 1)) (binNumeral (2 * y + 1))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (ltFact (binNumeral (2 * x)) (binNumeral (2 * y + 1)))) ∧
      (LenBoxUnbounded TAct c (ltFact (binNumeral x) (binNumeral y)) →
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (leFact (binNumeral (2 * x + 1)) (binNumeral (2 * y))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (ltFact (binNumeral (2 * x)) (binNumeral (2 * y))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (ltFact (binNumeral (2 * x + 1)) (binNumeral (2 * y))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1))
          (ltFact (binNumeral (2 * x + 1)) (binNumeral (2 * y + 1)))) := by
  obtain ⟨C₁, h₁⟩ := exists_transfer2 _ _ row_L1
  obtain ⟨C₂, h₂⟩ := exists_transfer2 _ _ row_L2
  obtain ⟨C₃, h₃⟩ := exists_transfer2 _ _ row_L3
  obtain ⟨C₄, h₄⟩ := exists_transfer2 _ _ row_L4
  obtain ⟨C₅, h₅⟩ := exists_transfer2 _ _ row_T1
  obtain ⟨C₆, h₆⟩ := exists_transfer2 _ _ row_T2
  obtain ⟨C₇, h₇⟩ := exists_transfer2 _ _ row_T3
  obtain ⟨C₈, h₈⟩ := exists_transfer2 _ _ row_T4
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈, fun V _ _ x y c hx hy ↦ ?_⟩
  have up : ∀ {Cᵢ : ℕ} {φ : V}, Cᵢ ≤ C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ →
      LenBoxUnbounded TAct (c + (Cᵢ : V) * (‖x‖ + ‖y‖ + 1)) φ →
      LenBoxUnbounded TAct (c + ((C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ + C₈ : ℕ) : V) * (‖x‖ + ‖y‖ + 1)) φ :=
    fun hC h ↦ lenBoxUnbounded_mono_V (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.mpr hC) le_rfl)) h
  constructor
  · intro h
    rw [leFact_eq, ← inst_ii] at h
    have r1 := h₁ V x y c h
    have r2 := h₂ V x y c h
    have r3 := h₃ V x y c h
    have r6 := h₆ V x y c h
    rw [inst_dd _ hx hy] at r1
    rw [inst_do _ hx hy] at r2 r6
    rw [inst_oo _ hx hy] at r3
    exact ⟨up (by omega) r1, up (by omega) r2, up (by omega) r3, up (by omega) r6⟩
  · intro h
    rw [ltFact_eq, ← inst_ii] at h
    have r4 := h₄ V x y c h
    have r5 := h₅ V x y c h
    have r7 := h₇ V x y c h
    have r8 := h₈ V x y c h
    rw [inst_od _ hx hy] at r4 r7
    rw [inst_dd _ hx hy] at r5
    rw [inst_oo _ hx hy] at r8
    exact ⟨up (by omega) r4, up (by omega) r5, up (by omega) r7, up (by omega) r8⟩

end steps

/-! ### 5. The induction: a comparison of binary numerals has a QUADRATIC proof -/

section induction

instance lenBoxUnbounded_TAct_definable : 𝚺₁-Relation[V] (LenBoxUnbounded TAct) :=
  (LenBoxUnbounded.defined (V := V) TAct).to_definable

/-- One more bit: the bound grows by at least the cost of a step. -/
lemma quad_step {K C : ℕ} (hCK : C ≤ K) {tx ty : V} (h : tx ≤ ty) :
    (K : V) * ((ty + 1) * (ty + 1)) + (C : V) * (tx + ty + 1) ≤ (K : V) * ((ty + 1 + 1) * (ty + 1 + 1)) := by
  have hc : (C : V) ≤ (K : V) := Nat.cast_le.mpr hCK
  calc (K : V) * ((ty + 1) * (ty + 1)) + (C : V) * (tx + ty + 1)
      ≤ (K : V) * ((ty + 1) * (ty + 1)) + (K : V) * (ty + ty + 1 + 2) := by
        refine add_le_add le_rfl (mul_le_mul' hc ?_)
        exact le_trans (add_le_add (add_le_add h le_rfl) le_rfl) le_self_add
    _ = (K : V) * ((ty + 1 + 1) * (ty + 1 + 1)) := by ring

lemma lt_of_two_mul_lt_two_mul {x y : V} (h : 2 * x < 2 * y) : x < y := by
  by_contra hn
  exact absurd (mul_le_mul' (le_refl (2 : V)) (not_lt.mp hn)) (not_le.mpr h)

lemma lt_of_two_mul_succ_le_two_mul {x y : V} (h : 2 * x + 1 ≤ 2 * y) : x < y := by
  by_contra hn
  have h1 : 2 * y ≤ 2 * x := mul_le_mul' (le_refl (2 : V)) (not_lt.mp hn)
  exact absurd (le_trans h h1) (not_le.mpr (lt_add_one _))

lemma lt_of_two_mul_succ_lt_two_mul_succ {x y : V} (h : 2 * x + 1 < 2 * y + 1) : x < y :=
  lt_of_two_mul_lt_two_mul (lt_of_add_lt_add_right h)

/-- `binNumeral a ≤ binNumeral b`, as a function of the two numbers. -/
noncomputable def leNum (a b : V) : V := leFact (binNumeral a) (binNumeral b)
noncomputable def leNumDef : 𝚺₁.Semisentence 3 := .mkSigma
  “y a b. ∃ ta, !binNumeralGraph ta a ∧ ∃ tb, !binNumeralGraph tb b ∧ !leFactDef y ta tb”
instance leNum_defined : 𝚺₁-Function₂ (leNum : V → V → V) via leNumDef := .mk fun v ↦ by
  simp [leNumDef, binNumeral.defined.iff, leFact_defined.iff, leNum]
instance leNum_definable : 𝚺₁-Function₂ (leNum : V → V → V) := leNum_defined.to_definable

/-- `binNumeral a < binNumeral b`, as a function of the two numbers. -/
noncomputable def ltNum (a b : V) : V := ltFact (binNumeral a) (binNumeral b)
noncomputable def ltNumDef : 𝚺₁.Semisentence 3 := .mkSigma
  “y a b. ∃ ta, !binNumeralGraph ta a ∧ ∃ tb, !binNumeralGraph tb b ∧ !ltFactDef y ta tb”
instance ltNum_defined : 𝚺₁-Function₂ (ltNum : V → V → V) via ltNumDef := .mk fun v ↦ by
  simp [ltNumDef, binNumeral.defined.iff, ltFact_defined'.iff, ltNum]
instance ltNum_definable : 𝚺₁-Function₂ (ltNum : V → V → V) := ltNum_defined.to_definable

/-- The quadratic bound `κ·(‖b‖ + 1)²`, as a function. -/
noncomputable def quadBd (κ b : V) : V := κ * ((‖b‖ + 1) * (‖b‖ + 1))
noncomputable def quadBdDef : 𝚺₁.Semisentence 3 := .mkSigma
  “y κ b. ∃ l, !lengthDef l b ∧ y = κ * ((l + 1) * (l + 1))”
instance quadBd_defined : 𝚺₁-Function₂ (quadBd : V → V → V) via quadBdDef := .mk fun v ↦ by
  simp [quadBdDef, length_defined.iff, quadBd]
instance quadBd_definable : 𝚺₁-Function₂ (quadBd : V → V → V) := quadBd_defined.to_definable

/-- The induction, on the definable vocabulary. -/
theorem cmp_quad_aux {S₀ C : ℕ}
    (hbase : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b s : V), 1 ≤ s → a ≤ 1 → ‖b‖ ≤ s →
      (a ≤ b → LenBoxUnbounded TAct ((S₀ : V) * s ^ 2) (leFact (binNumeral a) (binNumeral b))) ∧
      (a < b → LenBoxUnbounded TAct ((S₀ : V) * s ^ 2) (ltFact (binNumeral a) (binNumeral b))))
    (hstepE : ∀ (x y c : V), 1 ≤ x → 1 ≤ y →
      (LenBoxUnbounded TAct c (leFact (binNumeral x) (binNumeral y)) →
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (leFact (binNumeral (2 * x)) (binNumeral (2 * y))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (leFact (binNumeral (2 * x)) (binNumeral (2 * y + 1))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1))
          (leFact (binNumeral (2 * x + 1)) (binNumeral (2 * y + 1))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (ltFact (binNumeral (2 * x)) (binNumeral (2 * y + 1)))) ∧
      (LenBoxUnbounded TAct c (ltFact (binNumeral x) (binNumeral y)) →
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (leFact (binNumeral (2 * x + 1)) (binNumeral (2 * y))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (ltFact (binNumeral (2 * x)) (binNumeral (2 * y))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1)) (ltFact (binNumeral (2 * x + 1)) (binNumeral (2 * y))) ∧
        LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + ‖y‖ + 1))
          (ltFact (binNumeral (2 * x + 1)) (binNumeral (2 * y + 1)))))
    (b : V) : ∀ a ≤ b,
      LenBoxUnbounded TAct (quadBd ((S₀ + C : ℕ) : V) b) (leNum a b) ∧
      (a < b → LenBoxUnbounded TAct (quadBd ((S₀ + C : ℕ) : V) b) (ltNum a b)) := by
  induction b using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind b ih =>
    intro a hab
    unfold quadBd leNum ltNum at ih ⊢
    have hs : (1 : V) ≤ ‖b‖ + 1 := le_add_self
    have hbaseB : (S₀ : V) * (‖b‖ + 1) ^ 2 ≤ ((S₀ + C : ℕ) : V) * ((‖b‖ + 1) * (‖b‖ + 1)) := by
      rw [pow_two]
      exact mul_le_mul' (Nat.cast_le.mpr (Nat.le_add_right S₀ C)) le_rfl
    by_cases ha1 : a ≤ 1
    · obtain ⟨h1, h2⟩ := hbase V a b (‖b‖ + 1) hs ha1 le_self_add
      exact ⟨lenBoxUnbounded_mono_V hbaseB (h1 hab), fun h ↦ lenBoxUnbounded_mono_V hbaseB (h2 h)⟩
    · have ha2 : 2 ≤ a := one_lt_iff_two_le.mp (lt_of_not_ge ha1)
      have hb2 : 2 ≤ b := le_trans ha2 hab
      obtain ⟨hx1, -, hae⟩ := two_le_cases ha2
      obtain ⟨hy1, hylt, hbe⟩ := two_le_cases hb2
      have hxy : a / 2 ≤ b / 2 := div_monotone hab 2
      obtain ⟨ihle, ihlt⟩ := ih (b / 2) hylt (a / 2) hxy
      obtain ⟨sLE, sLT⟩ := hstepE (a / 2) (b / 2) _ hx1 hy1
      obtain ⟨le_dd, le_do, le_oo, lt_do⟩ := sLE ihle
      have hypos : 0 < b / 2 := lt_of_lt_of_le _root_.zero_lt_one hy1
      have hlx : ‖a / 2‖ ≤ ‖b / 2‖ := length_monotone hxy
      have hq := quad_step (V := V) (Nat.le_add_left C S₀) hlx
      have hlb : ‖b‖ = ‖b / 2‖ + 1 := by
        rcases hbe with e | e
        · conv_lhs => rw [e]
          exact length_two_mul_of_pos hypos
        · conv_lhs => rw [e]
          exact length_two_mul_add_one _
      rw [hlb]
      rcases hae with ea | ea <;> rcases hbe with eb | eb
      · -- even, even
        have ea' : binNumeral a = binNumeral (2 * (a / 2)) := congrArg binNumeral ea
        have eb' : binNumeral b = binNumeral (2 * (b / 2)) := congrArg binNumeral eb
        rw [ea', eb']
        refine ⟨lenBoxUnbounded_mono_V hq le_dd, fun h ↦ ?_⟩
        have h' : 2 * (a / 2) < 2 * (b / 2) := by rw [ea, eb] at h; exact h
        exact lenBoxUnbounded_mono_V hq (sLT (ihlt (lt_of_two_mul_lt_two_mul h'))).2.1
      · -- even, odd
        have ea' : binNumeral a = binNumeral (2 * (a / 2)) := congrArg binNumeral ea
        have eb' : binNumeral b = binNumeral (2 * (b / 2) + 1) := congrArg binNumeral eb
        rw [ea', eb']
        exact ⟨lenBoxUnbounded_mono_V hq le_do, fun _ ↦ lenBoxUnbounded_mono_V hq lt_do⟩
      · -- odd, even
        have ea' : binNumeral a = binNumeral (2 * (a / 2) + 1) := congrArg binNumeral ea
        have eb' : binNumeral b = binNumeral (2 * (b / 2)) := congrArg binNumeral eb
        have hab' : 2 * (a / 2) + 1 ≤ 2 * (b / 2) := by
          have h := hab
          rw [ea, eb] at h
          exact h
        obtain ⟨le_od, -, lt_od, -⟩ := sLT (ihlt (lt_of_two_mul_succ_le_two_mul hab'))
        rw [ea', eb']
        exact ⟨lenBoxUnbounded_mono_V hq le_od, fun _ ↦ lenBoxUnbounded_mono_V hq lt_od⟩
      · -- odd, odd
        have ea' : binNumeral a = binNumeral (2 * (a / 2) + 1) := congrArg binNumeral ea
        have eb' : binNumeral b = binNumeral (2 * (b / 2) + 1) := congrArg binNumeral eb
        rw [ea', eb']
        refine ⟨lenBoxUnbounded_mono_V hq le_oo, fun h ↦ ?_⟩
        have h' : 2 * (a / 2) + 1 < 2 * (b / 2) + 1 := by rw [ea, eb] at h; exact h
        exact lenBoxUnbounded_mono_V hq (sLT (ihlt (lt_of_two_mul_succ_lt_two_mul_succ h'))).2.2.2

/-- **A comparison of binary numerals has a proof QUADRATIC in the bit length**, in every model, with ONE standard
constant: for `a ≤ b`, `binNumeral a ≤ binNumeral b` within `K·(‖b‖ + 1)²`, and for `a < b` the strict fact too.
Bit by bit: the comparison of `(a, b)` from that of `(a / 2, b / 2)` by one doubling row (`exists_cmp_steps`), the
base cases `a ≤ 1` from `Assembly/NumeralCompare.exists_small_proofs`. No addition, hence no carries — the provers
of `Necessitation/NumSteps` go through `a + (b − a) = b` and are cubic. -/
theorem exists_cmp_quad :
    ∃ K : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b : V), a ≤ b →
      LenBoxUnbounded TAct ((K : V) * ((‖b‖ + 1) * (‖b‖ + 1))) (leFact (binNumeral a) (binNumeral b)) ∧
      (a < b →
        LenBoxUnbounded TAct ((K : V) * ((‖b‖ + 1) * (‖b‖ + 1))) (ltFact (binNumeral a) (binNumeral b))) := by
  obtain ⟨S₀, hbase⟩ := exists_small_proofs
  obtain ⟨C, hstep⟩ := exists_cmp_steps
  exact ⟨S₀ + C, fun V _ _ a b hab ↦ cmp_quad_aux hbase (hstep V) b a hab⟩

/-- **`binNumeral a ≤ binNumeral b` within `S·s²`**, for `a ≤ b` and `‖b‖ + 1 ≤ s` — the quadratic form of
`Assembly/NumeralCompare.exists_leFact_proofs` (cubic). -/
theorem exists_leFact_proofs_quad :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b s : V), a ≤ b → ‖b‖ + 1 ≤ s →
      LenBoxUnbounded TAct ((S : V) * (s * s)) (leFact (binNumeral a) (binNumeral b)) := by
  obtain ⟨K, hK⟩ := exists_cmp_quad
  refine ⟨K, fun V _ _ a b s hab hs ↦ lenBoxUnbounded_mono_V ?_ (hK V a b hab).1⟩
  exact mul_le_mul' le_rfl (mul_le_mul' hs hs)

end induction

end ArithS
