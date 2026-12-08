import ArithS.Cells.ReflFamily

/-!
# ArithS.Cells.ReflBudget — DupocBot `k` against CupodBot `m`: the Löb argument, given reflection (2026-12-02)

`docs/notes/RED_CELL_UPPER_BOUND_SCOPE.md`, stage A. Write `A` for Dupoc's guard ("Cupod `m` cooperates with me")
and `G` for Cupod's ("Dupoc `k` defects against me"). Provably `A ↔ ¬□_m G` and `G ↔ ¬□_k A`. Bounded reflection
at Cupod's level, `□_m G → G`, does NOT refute `□_m G`: `G` is false only if Dupoc itself succeeds. But it gives

    □_k A  ⟹  ¬G  ⟹  ¬□_m G  ⟹  A,

a Löb premise. This module is that Löb argument, in the ONE variable `k`, with necessitation unchanged.

**The difficulty.** The premise must hold in every model, and in a model with a nonstandard `m` nothing produces a
proof of the reflection instance `rfl2 (m, k)`. So the family assumes it — both that the instance HOLDS and that
it HAS a short proof — and a hypothesis of the second kind is a box, which the searcher must cut: `□ → □□`, inner
necessitation. The existing one works at the budget `‖n‖³` of a one-variable sentence; `Cells/ReflFamily` turns
its variable into padding. The family, with the constant of its window as data (`Cells/SquareBudget`):

    rfR (k, t) := ∀ m n, [r·‖m‖ ≤ ‖‖n‖‖] → [t·‖‖n‖‖ ≤ ‖k‖] → rfl2 (m, k) → □_{‖n‖³} χ(n) → A(m, k) ∧ Aᵀ(m, k).

1. The family (ten variables: the bit lengths and the two products are quantified values), its instance equations,
   truth and τ.
2. **`exists_reflBoxes`**: from a proof of the family and a proof of `χ(n)` within `‖n‖³`, the two guards — eight
   instantiations, eight numeral facts, the reflection instance out of `χ` (`exists_use_chi`), the box hypothesis
   by `boundedInnerNec_sixteen` at `χ`. Cost `A·((‖n‖³)¹⁶ + 1) + B·(‖k‖ + 2)²`, ONE `(A, B)` for every constant of
   the window.
3. `rfl2`, reflection for Cupod's guard and its τ-twin; the semantic step (`not_qCD_of_found`, `qDC_of_not_box`).
4. **`loebSoundOn_refl`**, **`found_refl`**: the family is found for all large `k`, with the slack `QuadFits`.

The consumer is `Outcome/ShortReflection`, which supplies the proof of `χ(n)` at ℕ from a hypothesis.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The family -/

section family

variable (r : ℕ) (H Q : Semisentence LAct 2) (X : Semisentence LAct 1)

/-! The ten-variable context: `#0 = d₂`, `#1 = i`, `#2 = d`, `#3 = b`, `#4 = a`, `#5 = l`, `#6 = n` (the
padding), `#7 = m` (the second budget), `#8 = k` (the family's budget), `#9 = t` (the constant of the window). -/

/-- `l = ‖n‖`. -/
noncomputable def pF1 : Semisentence LAct 10 := fact2S lengthS #5 #6
/-- `a = ‖m‖`. -/
noncomputable def pF2 : Semisentence LAct 10 := fact2S lengthS #4 #7
/-- `b = ‖l‖`. -/
noncomputable def pF3 : Semisentence LAct 10 := fact2S lengthS #3 #5
/-- `r̄·a = d`. -/
noncomputable def pF4 : Semisentence LAct 10 := fact2S eqS (renN 4 (cMulA r)) #2
/-- `d ≤ b`. -/
noncomputable def pF5 : Semisentence LAct 10 := fact2S leS #2 #3
/-- `i = ‖k‖`. -/
noncomputable def pF6 : Semisentence LAct 10 := fact2S lengthS #1 #8
/-- `t·b = d₂`. -/
noncomputable def pF7 : Semisentence LAct 10 := fact2S eqS (mulVarT 9 3) #0
/-- `d₂ ≤ i`. -/
noncomputable def pF8 : Semisentence LAct 10 := fact2S leS #0 #1
/-- `H(m, k)`. -/
noncomputable def pH1 : Semisentence LAct 10 := fact2S H #7 #8
/-- "`X(n)` has a proof within `‖n‖³`". -/
noncomputable def pH2 : Semisentence LAct 10 := fact1S (Box_g X) #6
/-- `Q(m, k)`. -/
noncomputable def pCc : Semisentence LAct 10 := fact2S Q #7 #8

noncomputable def pR10 : Semisentence LAct 10 := pH2 X 🡒 pCc Q
noncomputable def pR9 : Semisentence LAct 10 := pH1 H 🡒 pR10 Q X
noncomputable def pR8 : Semisentence LAct 10 := pF8 🡒 pR9 H Q X
noncomputable def pR7 : Semisentence LAct 10 := pF7 🡒 pR8 H Q X
noncomputable def pR6 : Semisentence LAct 10 := pF6 🡒 pR7 H Q X
noncomputable def pR5 : Semisentence LAct 10 := pF5 🡒 pR6 H Q X
noncomputable def pR4 : Semisentence LAct 10 := pF4 r 🡒 pR5 H Q X
noncomputable def pR3 : Semisentence LAct 10 := pF3 🡒 pR4 r H Q X
noncomputable def pR2 : Semisentence LAct 10 := pF2 🡒 pR3 r H Q X
noncomputable def rfBody : Semisentence LAct 10 := pF1 🡒 pR2 r H Q X

noncomputable def rf7 : Semisentence LAct 9 := ∀¹ rfBody r H Q X
noncomputable def rf6 : Semisentence LAct 8 := ∀¹ rf7 r H Q X
noncomputable def rf5 : Semisentence LAct 7 := ∀¹ rf6 r H Q X
noncomputable def rf4 : Semisentence LAct 6 := ∀¹ rf5 r H Q X
noncomputable def rf3 : Semisentence LAct 5 := ∀¹ rf4 r H Q X
noncomputable def rf2 : Semisentence LAct 4 := ∀¹ rf3 r H Q X
noncomputable def rf1 : Semisentence LAct 3 := ∀¹ rf2 r H Q X

/-- **The reflection family, with the constant of its window as a VARIABLE** (`#0 = k`, `#1 = t`):
`rfR (k, t) := ∀ m n l a b d i d₂, l = ‖n‖ → a = ‖m‖ → b = ‖l‖ → r·a = d → d ≤ b → i = ‖k‖ → t·b = d₂ → d₂ ≤ i →
H(m, k) → □_{‖n‖³} X(n) → Q(m, k)` — that is: for every `m` and every padding `n` with `r·‖m‖ ≤ ‖‖n‖‖` and
`t·‖‖n‖‖ ≤ ‖k‖`, if `H(m, k)` holds and `X(n)` has a proof within `‖n‖³`, then `Q(m, k)`. -/
noncomputable def rfR : Semisentence LAct 2 := ∀¹ rf1 r H Q X

/-- **The reflection family at the standard constant `T`.** -/
noncomputable def pRefl (T : ℕ) : Semisentence LAct 1 := fact2S (rfR r H Q X) #0 (stdNumA T)

theorem instB_pRefl (T : ℕ) (k : V) :
    instB (⌜pRefl r H Q X T⌝ : V) k = subst LAct (numVec [k, (T : V)]) (⌜rfR r H Q X⌝ : V) := by
  have hw : IsSemitermVec LAct ((1 : ℕ) : V) 0 (numVec [k]) := numVec_semitermVec 0 [k]
  rw [instB_eq_numVec]
  unfold pRefl
  rw [subst_quote_fact2S (rfR r H Q X) _ _ hw, termSubst_bvar_numVec _ 0 (by simp), termSubst_stdNumA]
  rfl

theorem eval_rfR_iff (k t : V) :
    Semiformula.Eval (s := stdReadingV V) ![k, t] Empty.elim (rfR r H Q X) ↔
      ∀ m n l a b d i d₂ : V, l = ‖n‖ → a = ‖m‖ → b = ‖l‖ → (r : V) * a = d → d ≤ b → i = ‖k‖ →
        t * b = d₂ → d₂ ≤ i → Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim H →
        LenBoxUnbounded TAct (gBudget n) (instB (⌜X⌝ : V) n) →
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim Q := by
  unfold rfR rf1 rf2 rf3 rf4 rf5 rf6 rf7 rfBody pR2 pR3 pR4 pR5 pR6 pR7 pR8 pR9 pR10 pCc pH2 pH1
    pF1 pF2 pF3 pF4 pF5 pF6 pF7 pF8
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
    eval_fact2S, eval_fact1S, eval_leS, eval_lengthS, eval_eqS, val_renN, val_cMulA, val_mulVarT,
    Semiterm.val_bvar, eval_Box_g_iff X (stdReadingV V) (stdReadingV_lMap_emb V)]
  exact Iff.rfl

theorem eval_pRefl_iff (T : ℕ) (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (pRefl r H Q X T) ↔
      ∀ m n l a b d i d₂ : V, l = ‖n‖ → a = ‖m‖ → b = ‖l‖ → (r : V) * a = d → d ≤ b → i = ‖k‖ →
        (T : V) * b = d₂ → d₂ ≤ i → Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim H →
        LenBoxUnbounded TAct (gBudget n) (instB (⌜X⌝ : V) n) →
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim Q := by
  unfold pRefl
  rw [eval_fact2S, val_stdNumA, ← eval_rfR_iff]
  rfl

lemma lMap_swap_rfR :
    Semiformula.lMap swap (rfR r H Q X) = rfR r (Semiformula.lMap swap H) (Semiformula.lMap swap Q) X := by
  unfold rfR rf1 rf2 rf3 rf4 rf5 rf6 rf7 rfBody pR2 pR3 pR4 pR5 pR6 pR7 pR8 pR9 pR10 pCc pH2 pH1
    pF1 pF2 pF3 pF4 pF5 pF6 pF7 pF8
  simp [lMap_swap_fact2S, lMap_swap_fact1S, lMap_swap_leS, lMap_swap_lengthS, lMap_swap_eqS, lMap_swap_renN,
    lMap_swap_cMulA, lMap_swap_mulVarT, lMap_swap_Box_g]

lemma lMap_swap_pRefl (T : ℕ) :
    Semiformula.lMap swap (pRefl r H Q X T) =
      pRefl r (Semiformula.lMap swap H) (Semiformula.lMap swap Q) X T := by
  unfold pRefl
  rw [lMap_swap_fact2S, lMap_swap_rfR, lMap_swap_stdNumA]
  rfl

variable (d₂ i d b a l n m k t : V)

lemma hwP : IsSemitermVec LAct ((10 : ℕ) : V) 0 (numVec [d₂, i, d, b, a, l, n, m, k, t]) :=
  numVec_semitermVec 0 [d₂, i, d, b, a, l, n, m, k, t]

theorem inst_pF1 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pF1⌝ : V) =
    lengthFact (binNumeral l) (binNumeral n) := by
  unfold pF1
  rw [subst_quote_fact2S lengthS _ _ (hwP d₂ i d b a l n m k t), termSubst_bvar_numVec _ 5 (by simp),
    termSubst_bvar_numVec _ 6 (by simp)]
  rfl

theorem inst_pF2 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pF2⌝ : V) =
    lengthFact (binNumeral a) (binNumeral m) := by
  unfold pF2
  rw [subst_quote_fact2S lengthS _ _ (hwP d₂ i d b a l n m k t), termSubst_bvar_numVec _ 4 (by simp),
    termSubst_bvar_numVec _ 7 (by simp)]
  rfl

theorem inst_pF3 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pF3⌝ : V) =
    lengthFact (binNumeral b) (binNumeral l) := by
  unfold pF3
  rw [subst_quote_fact2S lengthS _ _ (hwP d₂ i d b a l n m k t), termSubst_bvar_numVec _ 3 (by simp),
    termSubst_bvar_numVec _ 5 (by simp)]
  rfl

theorem inst_pF4 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pF4 r⌝ : V) =
    eqFact (binNumeral (r : V) ^* binNumeral a) (binNumeral d) := by
  unfold pF4
  rw [subst_quote_fact2S eqS _ _ (hwP d₂ i d b a l n m k t), termSubst_renN_numVec _ 4 _ (by simp),
    termSubst_bvar_numVec _ 2 (by simp)]
  show subst LAct (termSubst LAct (binNumeral a ∷ (0 : V)) _ ∷ binNumeral d ∷ 0) _ = _
  rw [termSubst_cMulA]
  rfl

theorem inst_pF5 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pF5⌝ : V) =
    leFact (binNumeral d) (binNumeral b) := by
  unfold pF5
  rw [subst_quote_fact2S leS _ _ (hwP d₂ i d b a l n m k t), termSubst_bvar_numVec _ 2 (by simp),
    termSubst_bvar_numVec _ 3 (by simp)]
  rfl

theorem inst_pF6 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pF6⌝ : V) =
    lengthFact (binNumeral i) (binNumeral k) := by
  unfold pF6
  rw [subst_quote_fact2S lengthS _ _ (hwP d₂ i d b a l n m k t), termSubst_bvar_numVec _ 1 (by simp),
    termSubst_bvar_numVec _ 8 (by simp)]
  rfl

theorem inst_pF7 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pF7⌝ : V) =
    eqFact (binNumeral t ^* binNumeral b) (binNumeral d₂) := by
  unfold pF7
  rw [subst_quote_fact2S eqS _ _ (hwP d₂ i d b a l n m k t), termSubst_mulVarT_numVec _ 9 3 (by simp) (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  rfl

theorem inst_pF8 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pF8⌝ : V) =
    leFact (binNumeral d₂) (binNumeral i) := by
  unfold pF8
  rw [subst_quote_fact2S leS _ _ (hwP d₂ i d b a l n m k t), termSubst_bvar_numVec _ 0 (by simp),
    termSubst_bvar_numVec _ 1 (by simp)]
  rfl

theorem inst_pH1 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pH1 H⌝ : V) = inst2 (⌜H⌝ : V) m k := by
  unfold pH1
  rw [subst_quote_fact2S H _ _ (hwP d₂ i d b a l n m k t), termSubst_bvar_numVec _ 7 (by simp),
    termSubst_bvar_numVec _ 8 (by simp)]
  rfl

theorem inst_pH2 : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pH2 X⌝ : V) =
    instB (⌜Box_g X⌝ : V) n := by
  unfold pH2
  exact subst_fact1S_bvar_numVec (Box_g X) [d₂, i, d, b, a, l, n, m, k, t] rfl 6 (by simp)

theorem inst_pCc : subst LAct (numVec [d₂, i, d, b, a, l, n, m, k, t]) (⌜pCc Q⌝ : V) = inst2 (⌜Q⌝ : V) m k := by
  unfold pCc
  rw [subst_quote_fact2S Q _ _ (hwP d₂ i d b a l n m k t), termSubst_bvar_numVec _ 7 (by simp),
    termSubst_bvar_numVec _ 8 (by simp)]
  rfl

end family

/-! ### 2. The box of the family yields the conclusion, with its cost -/

section box

/-- **The window, on values**: `r·‖m‖ ≤ ‖‖n‖‖` (the padding covers the level `m`), `T·‖‖n‖‖ ≤ ‖k‖` (the cost of
one inner necessitation at the budget `‖n‖³` fits in `k`), and the threshold `T ≤ ‖k‖`. -/
def ReflWin (r T : ℕ) (k m n : V) : Prop :=
  (r : V) * ‖m‖ ≤ ‖‖n‖‖ ∧ (T : V) * ‖‖n‖‖ ≤ ‖k‖ ∧ (T : V) ≤ ‖k‖

lemma le_pow16_add_one (x : V) : x ≤ x ^ 16 + 1 := by
  rcases (Arithmetic.zero_le x).eq_or_lt with h | h
  · rw [← h]; simp
  · exact le_trans (le_self_pow₀ (pos_iff_one_le.mp h) (by norm_num)) le_self_add

lemma sq_le_cube_pow (l : V) : l * l ≤ (l * l * l) ^ 16 + 1 := by
  rcases (Arithmetic.zero_le l).eq_or_lt with h | h
  · rw [← h]; simp
  · exact le_trans (le_mul_of_one_le_right (by simp) (pos_iff_one_le.mp h)) (le_pow16_add_one _)

lemma sq_add_le4 (x y : V) : (x + y) * (x + y) ≤ 4 * (x * x) + 4 * (y * y) := by
  rcases le_total x y with h | h
  · calc (x + y) * (x + y) ≤ (y + y) * (y + y) := mul_le_mul' (add_le_add h le_rfl) (add_le_add h le_rfl)
      _ = 4 * (y * y) := by ring
      _ ≤ 4 * (x * x) + 4 * (y * y) := le_add_self
  · calc (x + y) * (x + y) ≤ (x + x) * (x + x) := mul_le_mul' (add_le_add le_rfl h) (add_le_add le_rfl h)
      _ = 4 * (x * x) := by ring
      _ ≤ 4 * (x * x) + 4 * (y * y) := le_self_add

/-- **The box of the reflection family yields the two guards at every triple of the window**, given a proof of
`χ(n)` within `‖n‖³`: at the cost `A·((‖n‖³)¹⁶ + 1) + B·(‖k‖ + 2)²` beyond the proof of the family — ONE pair
`(A, B)` for every constant `T ≥ 1` of the window. -/
def ReflBoxes (r : ℕ) (H q : Semisentence LAct 2) (A B : ℕ) : Prop :=
  ∀ T : ℕ, 1 ≤ T → ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m n N : V), ReflWin r T k m n →
    LenBoxUnbounded TAct (gBudget n) (instB (⌜chi r H⌝ : V) n) →
    LenBoxUnbounded TAct N (instB (⌜pRefl r H (q ⋏ Semiformula.lMap swap q) (chi r H) T⌝ : V) k) →
    LenBoxUnbounded TAct (N + (A : V) * (gBudget n ^ 16 + 1) + (B : V) * ((‖k‖ + 2) * (‖k‖ + 2)))
      (inst2 (⌜q⌝ : V) m k) ∧
    LenBoxUnbounded TAct (N + (A : V) * (gBudget n ^ 16 + 1) + (B : V) * ((‖k‖ + 2) * (‖k‖ + 2)))
      (inst2 (⌜Semiformula.lMap swap q⌝ : V) m k)

set_option maxHeartbeats 1600000 in
/-- Eight quantifiers instantiated, eight closed numeral facts cut away; then the reflection instance, obtained
from the proof of `χ(n)` (`exists_use_chi`); then the box hypothesis, by ONE inner necessitation at the budget
`‖n‖³` (`boundedInnerNec_sixteen` at `χ`, unchanged). -/
theorem exists_reflBoxes (r : ℕ) (hr : 1 ≤ r) (H q : Semisentence LAct 2) :
    ∃ A B : ℕ, ReflBoxes r H q A B := by
  obtain ⟨Cn, hnec⟩ := boundedInnerNec_sixteen.nec (chi r H)
  obtain ⟨Su, huse⟩ := exists_use_chi r hr H
  obtain ⟨K, hK⟩ := exists_lengthFact_proofs_quad'
  obtain ⟨Sm, hSm⟩ := exists_mulFact_small
  obtain ⟨Sle, hle⟩ := exists_leFact_proofs_quad
  obtain ⟨Sa, hand⟩ := exists_inst2_and_lin q (Semiformula.lMap swap q)
  obtain ⟨I₁, hI₁⟩ := exists_inst_step_lin (n := 2) (rf1 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨I₂, hI₂⟩ := exists_inst_step_lin (n := 3) (rf2 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨I₃, hI₃⟩ := exists_inst_step_lin (n := 4) (rf3 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨I₄, hI₄⟩ := exists_inst_step_lin (n := 5) (rf4 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨I₅, hI₅⟩ := exists_inst_step_lin (n := 6) (rf5 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨I₆, hI₆⟩ := exists_inst_step_lin (n := 7) (rf6 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨I₇, hI₇⟩ := exists_inst_step_lin (n := 8) (rf7 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨I₈, hI₈⟩ := exists_inst_step_lin (n := 9) (rfBody r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₁, hM₁⟩ := exists_mp_step_lin pF1 (pR2 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₂, hM₂⟩ := exists_mp_step_lin pF2 (pR3 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₃, hM₃⟩ := exists_mp_step_lin pF3 (pR4 r H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₄, hM₄⟩ := exists_mp_step_lin (pF4 r) (pR5 H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₅, hM₅⟩ := exists_mp_step_lin pF5 (pR6 H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₆, hM₆⟩ := exists_mp_step_lin pF6 (pR7 H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₇, hM₇⟩ := exists_mp_step_lin pF7 (pR8 H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₈, hM₈⟩ := exists_mp_step_lin pF8 (pR9 H (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₉, hM₉⟩ := exists_mp_step_lin (pH1 H) (pR10 (q ⋏ Semiformula.lMap swap q) (chi r H))
  obtain ⟨M₁₀, hM₁₀⟩ := exists_mp_step_lin (pH2 (chi r H)) (pCc (q ⋏ Semiformula.lMap swap q))
  obtain ⟨St, hSt⟩ : ∃ St : ℕ, St = I₁ + I₂ + I₃ + I₄ + I₅ + I₆ + I₇ + I₈ + K + M₁ + K + M₂ + K + M₃ + Sm + M₄
      + Sle + M₅ + K + M₆ + Sm + M₇ + Sle + M₈ + Su + M₉ + M₁₀ + Sa := ⟨_, rfl⟩
  refine ⟨4 * (St * (r + 2) * (r + 2)) + 1 + Cn, 4 * (St * (r + 2) * (r + 2)),
    fun T hT1 V _ _ k m n N hwin hχ h ↦ ?_⟩
  obtain ⟨hrel, hTb, hTk⟩ := hwin
  rw [instB_pRefl] at h
  obtain ⟨s, hsdef⟩ : ∃ s : V, s = ((r + 2 : ℕ) : V) * (‖n‖ + ‖k‖ + 2) := ⟨_, rfl⟩
  have hr' : (1 : V) ≤ (r : V) := by
    have : ((1 : ℕ) : V) ≤ (r : V) := Nat.cast_le.mpr hr
    simpa using this
  have hT1' : (1 : V) ≤ (T : V) := by
    have : ((1 : ℕ) : V) ≤ (T : V) := Nat.cast_le.mpr hT1
    simpa using this
  have hX : ‖n‖ + ‖k‖ + 2 ≤ s := hsdef ▸ scale_ge r
  have hs : (1 : V) ≤ s := le_trans (le_trans (by norm_num) le_add_self) hX
  have hss : s ≤ s * s := le_mul_of_one_le_right (by simp) hs
  -- the values and their order
  have ha_d : ‖m‖ ≤ (r : V) * ‖m‖ := le_mul_of_one_le_left (by simp) hr'
  have hb_l : ‖‖n‖‖ ≤ ‖n‖ := length_le _
  have hl_n : ‖n‖ ≤ n := length_le _
  have hb_d2 : ‖‖n‖‖ ≤ (T : V) * ‖‖n‖‖ := le_mul_of_one_le_left (by simp) hT1'
  have hb_k : ‖‖n‖‖ ≤ ‖k‖ := le_trans hb_d2 hTb
  have hn_s : ‖n‖ ≤ s := le_trans (le_trans le_self_add le_self_add) hX
  have hk_s : ‖k‖ ≤ s := le_trans (le_trans le_add_self le_self_add) hX
  have hn1 : ‖n‖ + 1 ≤ s := le_trans (by
    calc ‖n‖ + 1 ≤ ‖n‖ + (‖k‖ + 2) := add_le_add le_rfl (le_trans one_le_two le_add_self)
      _ = ‖n‖ + ‖k‖ + 2 := by ring) hX
  have hk1 : ‖k‖ + 1 ≤ s := le_trans (by
    calc ‖k‖ + 1 ≤ ‖n‖ + (‖k‖ + 2) := le_trans (add_le_add le_rfl one_le_two) le_add_self
      _ = ‖n‖ + ‖k‖ + 2 := by ring) hX
  have hm_n : ‖m‖ ≤ ‖n‖ := le_trans ha_d (le_trans hrel hb_l)
  have hm1 : ‖m‖ + 1 ≤ s := le_trans (add_le_add hm_n le_rfl) hn1
  have hle_n : ∀ y : V, y ≤ n → termLen LAct (binNumeral y) ≤ 7 * s := fun y hy ↦
    termLen_binNumeral_le_scale hs (le_trans (length_monotone hy) hn_s)
  have hle_k : ∀ y : V, y ≤ k → termLen LAct (binNumeral y) ≤ 7 * s := fun y hy ↦
    termLen_binNumeral_le_scale hs (le_trans (length_monotone hy) hk_s)
  have tn := termLen_binNumeral_le_scale hs hn_s
  have tk := termLen_binNumeral_le_scale hs hk_s
  have tm := termLen_binNumeral_le_scale hs (le_trans hm_n hn_s)
  have tl := hle_n _ hl_n
  have tb := hle_n _ (le_trans hb_l hl_n)
  have ta := hle_n _ (le_trans (le_trans ha_d hrel) (le_trans hb_l hl_n))
  have td := hle_n _ (le_trans hrel (le_trans hb_l hl_n))
  have ti := hle_k _ (length_le k)
  have td2 := hle_k _ (le_trans hTb (length_le k))
  have tT := hle_k _ (le_trans hTk (length_le k))
  have hall : ∀ y ∈ [(T : V) * ‖‖n‖‖, ‖k‖, (r : V) * ‖m‖, ‖‖n‖‖, ‖m‖, ‖n‖, n, m, k, (T : V)],
      termLen LAct (binNumeral y) ≤ 7 * s := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [td2, ti, td, tb, ta, tl, tn, tm, tk, tT]
  -- the eight instantiations
  have h1 := hI₁ V [k, (T : V)] m s N rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h
  have h2 := hI₂ V [m, k, (T : V)] n s _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h1
  have h3 := hI₃ V [n, m, k, (T : V)] ‖n‖ s _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h2
  have h4 := hI₄ V [‖n‖, n, m, k, (T : V)] ‖m‖ s _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h3
  have h5 := hI₅ V [‖m‖, ‖n‖, n, m, k, (T : V)] ‖‖n‖‖ s _ rfl hs
    (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h4
  have h6 := hI₆ V [‖‖n‖‖, ‖m‖, ‖n‖, n, m, k, (T : V)] ((r : V) * ‖m‖) s _ rfl hs
    (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h5
  have h7 := hI₇ V [(r : V) * ‖m‖, ‖‖n‖‖, ‖m‖, ‖n‖, n, m, k, (T : V)] ‖k‖ s _ rfl hs
    (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h6
  have h8 := hI₈ V [‖k‖, (r : V) * ‖m‖, ‖‖n‖‖, ‖m‖, ‖n‖, n, m, k, (T : V)] ((T : V) * ‖‖n‖‖) s _ rfl hs hall h7
  -- the eight facts
  have hs1 : ∀ u : V, u + 1 ≤ s → (u + 1) * (u + 1) ≤ s * s := fun u hu ↦ mul_le_mul' hu hu
  have p1 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖n‖) (binNumeral n)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ hn1)) (hK V n)
  have p2 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖m‖) (binNumeral m)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ hm1)) (hK V m)
  have p3 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖‖n‖‖) (binNumeral ‖n‖)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ (le_trans (add_le_add hb_l le_rfl) hn1))) (hK V ‖n‖)
  have hz1 : ‖‖n‖‖ + (r : V) + 1 ≤ s := by
    have := scale_ge' (V := V) r (X := ‖n‖ + ‖k‖ + 2) (u := ‖n‖) (by
      rw [add_assoc]; exact add_le_add le_rfl le_add_self)
    rw [← hsdef] at this
    refine le_trans ?_ this
    calc ‖‖n‖‖ + (r : V) + 1 ≤ ‖n‖ + (r : V) + 1 := add_le_add (add_le_add hb_l le_rfl) le_rfl
      _ ≤ (r : V) * ‖n‖ + (r : V) + 1 :=
        add_le_add (add_le_add (le_mul_of_one_le_left (by simp) hr') le_rfl) le_rfl
  have p4 : LenBoxUnbounded TAct ((Sm : V) * (s * s)) (mulFact (r : V) ‖m‖) := by
    refine lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (mul_le_mul' hz1 hz1))
      (hSm V (r : V) ‖m‖ (‖‖n‖‖ + (r : V)) (le_trans (le_trans ha_d hrel) le_self_add) ?_)
    calc (r : V) * ‖m‖ + (r : V) + ‖m‖ ≤ ‖‖n‖‖ + (r : V) + ‖‖n‖‖ :=
          add_le_add (add_le_add hrel le_rfl) (le_trans ha_d hrel)
      _ ≤ ‖‖n‖‖ + (r : V) + ‖‖n‖‖ + ((r : V) + ‖‖n‖‖ + (r : V) + ‖‖n‖‖ + (r : V)) := le_self_add
      _ = 2 * (2 * (‖‖n‖‖ + (r : V))) := by ring
  have p5 : LenBoxUnbounded TAct ((Sle : V) * (s * s))
      (leFact (binNumeral ((r : V) * ‖m‖)) (binNumeral ‖‖n‖‖)) :=
    hle V _ _ s hrel (le_trans (add_le_add (length_le _) le_rfl) (le_trans (add_le_add hb_l le_rfl) hn1))
  have p6 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖k‖) (binNumeral k)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ hk1)) (hK V k)
  have p7 : LenBoxUnbounded TAct ((Sm : V) * (s * s)) (mulFact (T : V) ‖‖n‖‖) := by
    refine lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (mul_le_mul' hk1 hk1))
      (hSm V (T : V) ‖‖n‖‖ ‖k‖ hb_k ?_)
    calc (T : V) * ‖‖n‖‖ + (T : V) + ‖‖n‖‖ ≤ ‖k‖ + ‖k‖ + ‖k‖ := add_le_add (add_le_add hTb hTk) hb_k
      _ ≤ ‖k‖ + ‖k‖ + ‖k‖ + ‖k‖ := le_self_add
      _ = 2 * (2 * ‖k‖) := by ring
  have p8 : LenBoxUnbounded TAct ((Sle : V) * (s * s))
      (leFact (binNumeral ((T : V) * ‖‖n‖‖)) (binNumeral ‖k‖)) :=
    hle V _ _ s hTb (le_trans (add_le_add (length_le _) le_rfl) hk1)
  -- the reflection instance, from the proof of `χ(n)`
  have pH1 : LenBoxUnbounded TAct (gBudget n + (Su : V) * (s * s)) (inst2 (⌜H⌝ : V) m k) :=
    lenBoxUnbounded_mono_V (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' hX hX)))
      (huse V m n k (gBudget n) hrel hχ)
  -- the box hypothesis, by one inner necessitation
  obtain ⟨e, he, hbox⟩ := hnec V n hχ
  have pH2 : LenBoxUnbounded TAct ((Cn : V) * (gBudget n ^ 16 + 1)) (instB (⌜Box_g (chi r H)⌝ : V) n) :=
    lenBoxUnbounded_mono_V he hbox
  -- the ten cuts
  have g1 := hM₁ V _ s _ _ rfl hs hall h8 (by rw [inst_pF1]; exact p1)
  have g2 := hM₂ V _ s _ _ rfl hs hall g1 (by rw [inst_pF2]; exact p2)
  have g3 := hM₃ V _ s _ _ rfl hs hall g2 (by rw [inst_pF3]; exact p3)
  have g4 := hM₄ V _ s _ _ rfl hs hall g3 (by rw [inst_pF4]; exact p4)
  have g5 := hM₅ V _ s _ _ rfl hs hall g4 (by rw [inst_pF5]; exact p5)
  have g6 := hM₆ V _ s _ _ rfl hs hall g5 (by rw [inst_pF6]; exact p6)
  have g7 := hM₇ V _ s _ _ rfl hs hall g6 (by rw [inst_pF7]; exact p7)
  have g8 := hM₈ V _ s _ _ rfl hs hall g7 (by rw [inst_pF8]; exact p8)
  have g9 := hM₉ V _ s _ _ rfl hs hall g8 (by rw [inst_pH1]; exact pH1)
  have g10 := hM₁₀ V _ s _ _ rfl hs hall g9 (by rw [inst_pH2]; exact pH2)
  rw [inst_pCc] at g10
  obtain ⟨c1, c2⟩ := hand V k m s _ hs tm tk g10
  -- the bookkeeping
  have hXX : (‖n‖ + ‖k‖ + 2) * (‖n‖ + ‖k‖ + 2) ≤ 4 * (gBudget n ^ 16 + 1) + 4 * ((‖k‖ + 2) * (‖k‖ + 2)) := by
    have e : ‖n‖ + ‖k‖ + 2 = ‖n‖ + (‖k‖ + 2) := by ring
    rw [e]
    refine le_trans (sq_add_le4 _ _) (add_le_add (mul_le_mul' le_rfl ?_) le_rfl)
    exact sq_le_cube_pow ‖n‖
  have hgG : gBudget n ≤ gBudget n ^ 16 + 1 := le_pow16_add_one _
  have hfin : N + (I₁ : V) * s + (I₂ : V) * s + (I₃ : V) * s + (I₄ : V) * s + (I₅ : V) * s + (I₆ : V) * s
        + (I₇ : V) * s + (I₈ : V) * s + (K : V) * (s * s) + (M₁ : V) * s + (K : V) * (s * s) + (M₂ : V) * s
        + (K : V) * (s * s) + (M₃ : V) * s + (Sm : V) * (s * s) + (M₄ : V) * s + (Sle : V) * (s * s) + (M₅ : V) * s
        + (K : V) * (s * s) + (M₆ : V) * s + (Sm : V) * (s * s) + (M₇ : V) * s + (Sle : V) * (s * s) + (M₈ : V) * s
        + (gBudget n + (Su : V) * (s * s)) + (M₉ : V) * s + (Cn : V) * (gBudget n ^ 16 + 1) + (M₁₀ : V) * s
        + (Sa : V) * s ≤
      N + ((4 * (St * (r + 2) * (r + 2)) + 1 + Cn : ℕ) : V) * (gBudget n ^ 16 + 1)
        + ((4 * (St * (r + 2) * (r + 2)) : ℕ) : V) * ((‖k‖ + 2) * (‖k‖ + 2)) := by
    calc _ ≤ N + (I₁ : V) * (s * s) + (I₂ : V) * (s * s) + (I₃ : V) * (s * s) + (I₄ : V) * (s * s)
          + (I₅ : V) * (s * s) + (I₆ : V) * (s * s) + (I₇ : V) * (s * s) + (I₈ : V) * (s * s)
          + (K : V) * (s * s) + (M₁ : V) * (s * s) + (K : V) * (s * s) + (M₂ : V) * (s * s)
          + (K : V) * (s * s) + (M₃ : V) * (s * s) + (Sm : V) * (s * s) + (M₄ : V) * (s * s)
          + (Sle : V) * (s * s) + (M₅ : V) * (s * s) + (K : V) * (s * s) + (M₆ : V) * (s * s)
          + (Sm : V) * (s * s) + (M₇ : V) * (s * s) + (Sle : V) * (s * s) + (M₈ : V) * (s * s)
          + (gBudget n + (Su : V) * (s * s)) + (M₉ : V) * (s * s) + (Cn : V) * (gBudget n ^ 16 + 1)
          + (M₁₀ : V) * (s * s) + (Sa : V) * (s * s) := by gcongr
      _ = N + ((St * (r + 2) * (r + 2) : ℕ) : V) * ((‖n‖ + ‖k‖ + 2) * (‖n‖ + ‖k‖ + 2)) + gBudget n
          + (Cn : V) * (gBudget n ^ 16 + 1) := by rw [hsdef, hSt]; push_cast; ring
      _ ≤ N + ((St * (r + 2) * (r + 2) : ℕ) : V)
            * (4 * (gBudget n ^ 16 + 1) + 4 * ((‖k‖ + 2) * (‖k‖ + 2))) + (gBudget n ^ 16 + 1)
          + (Cn : V) * (gBudget n ^ 16 + 1) := by gcongr
      _ = _ := by push_cast; ring
  exact ⟨lenBoxUnbounded_mono_V hfin c1, lenBoxUnbounded_mono_V hfin c2⟩

end box

/-! ### 3. Reflection for Cupod's guard, and the semantic step -/

section semantics

lemma lMap_swap_box2 (χ : Semisentence LAct 2) : Semiformula.lMap swap (box2 χ) = box2 χ := by
  unfold box2
  rw [Semiformula.lMap_subst]
  unfold box2CoreA
  rw [lMap_swap_emb]
  congr 1
  funext i; fin_cases i
  · exact term_lMap_swap_emb _
  · rfl
  · rfl

/-- "If Cupod `m`'s guard against Dupoc `k` has a proof within `m` then `G₁`; if its τ-twin has one then `G₂`"
(`#0 = m`, `#1 = k`). -/
noncomputable def rflPair (G₁ G₂ : Semisentence LAct 2) : Semisentence LAct 2 :=
  (box2 qCD 🡒 G₁) ⋏ (box2 (Semiformula.lMap swap qCD) 🡒 G₂)

/-- **Reflection for Cupod's guard at its own budget**: `rfl2 (m, k)` says that if the sentence "`DupocBot k`
defects against `CupodBot m`" has a `TAct`-proof within `m` then it is true — and the same for its τ-twin. TRUE at
ℕ in both readings (`TAct` is sound); what is asked of it is a SHORT PROOF. -/
noncomputable def rfl2 : Semisentence LAct 2 := rflPair qCD (Semiformula.lMap swap qCD)

lemma lMap_swap_rflPair (G₁ G₂ : Semisentence LAct 2) :
    Semiformula.lMap swap (rflPair G₁ G₂) = rflPair (Semiformula.lMap swap G₁) (Semiformula.lMap swap G₂) := by
  unfold rflPair
  simp [lMap_swap_box2]

lemma lMap_swap_rfl2 : Semiformula.lMap swap rfl2 = rflPair (Semiformula.lMap swap qCD) qCD := by
  unfold rfl2
  rw [lMap_swap_rflPair, lMap_swap_swap]

theorem eval_rflPair_iff (G₁ G₂ : Semisentence LAct 2) (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (rflPair G₁ G₂) ↔
      (LenBoxUnbounded TAct m (inst2 (⌜qCD⌝ : V) m k) →
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim G₁) ∧
      (LenBoxUnbounded TAct m (inst2 (⌜Semiformula.lMap swap qCD⌝ : V) m k) →
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim G₂) := by
  unfold rflPair
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.arrow_eq]
  rw [eval_box2_iff _ (stdReadingV V) (stdReadingV_lMap_emb V), eval_box2_iff _ (stdReadingV V) (stdReadingV_lMap_emb V)]

/-- `qCD(m, k)` in the standard reading: `DupocBot k` plays D against `CupodBot m`. -/
theorem eval_qCD_iff (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim qCD ↔
      ∃ n, EvalGraph n (SV gDu 0 k) (SV gCu 1 m) (SV gDu 0 k) 1 := by
  have hme : revalue ((uS gCu 1).val (s := stdReadingV V) ![] Empty.elim)
      ((wS gCu 1).val (s := stdReadingV V) ![] Empty.elim)
      ((ren 0 (TS gCu 1)).val (s := stdReadingV V) ![m, k] Empty.elim) = SV gCu 1 m := by
    rw [val_ren]; exact desc_SV gCu 1 (Or.inr rfl) m
  rw [qCD, eval_qT2_plays_opp_self .D _ _ _ _ _ _ ![m, k] hme (desc_k m k), actCode_D_cast]

lemma qCD_swap :
    Semiformula.lMap swap qCD =
      qT2 gDu (ren 0 (Semiterm.lMap swap (TS gCu 1))) (Semiterm.lMap swap (uS gCu 1)) (Semiterm.lMap swap (wS gCu 1))
        (ren 1 (Semiterm.lMap swap (TS gDu 0))) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0)) := by
  unfold qCD
  rw [lMap_swap_qT2, lMap_swap_gCu, lMap_swap_ren, lMap_swap_ren]

/-- `τ qCD (m, k)` in the standard reading: `CupodBot k` plays C against `DupocBot m`. -/
theorem eval_qCDT_iff (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap qCD) ↔
      ∃ n, EvalGraph n (SV gCu 1 k) (SV gDu 0 m) (SV gCu 1 k) 0 := by
  have hme : revalue ((Semiterm.lMap swap (uS gCu 1)).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap (wS gCu 1)).val (s := stdReadingV V) ![] Empty.elim)
      ((ren 0 (Semiterm.lMap swap (TS gCu 1))).val (s := stdReadingV V) ![m, k] Empty.elim) = SV gDu 0 m := by
    rw [val_ren]
    have := descT_SV gCu 1 (Or.inr rfl) m
    rwa [lMap_swap_gCu] at this
  rw [qCD_swap, eval_qT2_plays_opp_self .C _ _ _ _ _ _ ![m, k] hme (descT_k m k), actCode_C_cast]

/-- The τ-twin of Dupoc's guard: Cupod's guard at budget `k` against Dupoc at budget `m` is the `(m, k)`-instance
of `τ qDC`. -/
theorem guardCode_DCT (m k : V) :
    guardCode (⌜gCu⌝ : V) (SV gCu 1 k) (SV gDu 0 m) = inst2 (⌜Semiformula.lMap swap qDC⌝ : V) m k := by
  have := guardCode_qT2_swap_eq_inst2 gDu m k _ _ _ _ _ _ (hX_k m k) (hU_SV gDu 0 (Or.inl rfl) k)
    (hW_SV gDu 0 (Or.inl rfl) k) (by rw [termSubst_ren_zero]; exact hX_SV gCu 1 (Or.inr rfl) m)
    (hU_SV gCu 1 (Or.inr rfl) m) (hW_SV gCu 1 (Or.inr rfl) m)
  rwa [transposeCode_SV gDu 0 (Or.inl rfl), transposeCode_SV gCu 1 (Or.inr rfl), lMap_swap_gDu, lMap_swap_gCu] at this

/-- Dupoc found its guard ⇒ Dupoc cooperates ⇒ Cupod's guard is FALSE. -/
theorem not_qCD_of_found {m k : V} (b1 : LenBox TAct k (inst2 (⌜qDC⌝ : V) m k)) :
    ¬ Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim qCD := by
  rw [eval_qCD_iff]
  rintro ⟨N, hN⟩
  rw [← guardCode_DC] at b1
  exact not_found_of_SV_play hN (by simp) b1

/-- The same for the τ-twins. -/
theorem not_qCDT_of_found {m k : V} (b2 : LenBox TAct k (inst2 (⌜Semiformula.lMap swap qDC⌝ : V) m k)) :
    ¬ Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap qCD) := by
  rw [eval_qCDT_iff]
  rintro ⟨N, hN⟩
  rw [← guardCode_DCT] at b2
  exact not_found_of_SV_play hN (by simp) b2

/-- Cupod's guard is not found ⇒ Cupod cooperates. -/
theorem qDC_of_not_box {m k : V} (h : ¬ LenBoxUnbounded TAct m (inst2 (⌜qCD⌝ : V) m k)) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim qDC := by
  rw [lenBoxUnbounded_iff_lenBox, ← guardCode_CD] at h
  rw [eval_qDC_iff]
  exact ⟨2, by simpa using SV_else_V gCu 1 m (SV gDu 0 k) h⟩

/-- The same for the τ-twins. -/
theorem qDCT_of_not_box {m k : V} (h : ¬ LenBoxUnbounded TAct m (inst2 (⌜Semiformula.lMap swap qCD⌝ : V) m k)) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap qDC) := by
  rw [lenBoxUnbounded_iff_lenBox, ← guardCode_CDT] at h
  rw [eval_qDCT_iff]
  exact ⟨2, by simpa using SV_else_V gDu 0 m (SV gCu 1 k) h⟩

end semantics

/-! ### 4. The Löb premise, and the family found -/

section loeb

/-- **The two guards within the budget `k`**, from a proof of the family that fits the slack. -/
theorem reflBoxes_lenBox {r : ℕ} {H q : Semisentence LAct 2} {A B T : ℕ} (hAB : ReflBoxes r H q A B)
    (hT1 : 1 ≤ T) (hTA : 52 + A ≤ T) {k m n N : V} (hfit : QuadFits T B k N)
    (h1 : (r : V) * ‖m‖ ≤ ‖‖n‖‖) (h2 : (T : V) * ‖‖n‖‖ ≤ ‖k‖)
    (hχ : LenBoxUnbounded TAct (gBudget n) (instB (⌜chi r H⌝ : V) n))
    (hp : LenBoxUnbounded TAct N (instB (⌜pRefl r H (q ⋏ Semiformula.lMap swap q) (chi r H) T⌝ : V) k)) :
    LenBox TAct k (inst2 (⌜q⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q⌝ : V) m k) := by
  obtain ⟨hNN, hTk1, hBk⟩ := hfit
  have hTk : (T : V) ≤ ‖k‖ := le_trans (Nat.cast_le.mpr (Nat.le_succ T)) hTk1
  have hcost : 4 * ((A : V) * (gBudget n ^ 16 + 1)) ≤ k := nec_cost_le hTA h2 hTk1
  have hle : N + (A : V) * (gBudget n ^ 16 + 1) + (B : V) * ((‖k‖ + 2) * (‖k‖ + 2)) ≤ k :=
    quarter_add hNN hcost hBk
  obtain ⟨c1, c2⟩ := hAB T hT1 V k m n N ⟨h1, h2, hTk⟩ hχ hp
  exact ⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle c1),
    (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle c2)⟩

/-- **The Löb premise of the reflection family.** In every model: from a proof of the family that fits, at every
`m` and every padding `n` of the window for which the reflection instance HOLDS and `χ(n)` HAS a proof within
`‖n‖³`, Dupoc (and its τ-twin) find their guards; so they play their then-action; so Cupod's guard is false; so,
by the reflection instance, it has no proof within `m`; so Cupod plays its else-action: the guards are TRUE. -/
theorem loebSoundOn_refl (r : ℕ) {A B T : ℕ} (hAB : ReflBoxes r rfl2 qDC A B) (hT1 : 1 ≤ T)
    (hTA : 52 + A ≤ T) :
    LoebSoundOn (pRefl r rfl2 (qDC ⋏ Semiformula.lMap swap qDC) (chi r rfl2) T)
      (fun _ _ _ k N ↦ QuadFits T B k N) := by
  intro V _ _ k N hfit hp
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have key : ∀ (G₁ G₂ : Semisentence LAct 2),
      ((G₁ = qCD ∧ G₂ = Semiformula.lMap swap qCD) ∨ (G₁ = Semiformula.lMap swap qCD ∧ G₂ = qCD)) →
      ∀ m n : V, (r : V) * ‖m‖ ≤ ‖‖n‖‖ → (T : V) * ‖‖n‖‖ ≤ ‖k‖ →
      Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (rflPair G₁ G₂) →
      LenBoxUnbounded TAct (gBudget n) (instB (⌜chi r rfl2⌝ : V) n) →
      Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim qDC ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap qDC) := by
    intro G₁ G₂ hG m n h1 h2 hH hχ
    obtain ⟨b1, b2⟩ := reflBoxes_lenBox hAB hT1 hTA hfit h1 h2 hχ hp
    have n1 := not_qCD_of_found b1
    have n2 := not_qCDT_of_found b2
    obtain ⟨r1, r2⟩ := (eval_rflPair_iff G₁ G₂ m k).mp hH
    rcases hG with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨qDC_of_not_box fun hb ↦ n1 (r1 hb), qDCT_of_not_box fun hb ↦ n2 (r2 hb)⟩
    · exact ⟨qDC_of_not_box fun hb ↦ n2 (r1 hb), qDCT_of_not_box fun hb ↦ n1 (r2 hb)⟩
  constructor
  · rw [← stdReadingV_eq_stdReading, eval_pRefl_iff]
    intro m n l a b d i d₂ e1 e2 e3 e4 e5 e6 e7 e8 hH hX
    subst e1; subst e2; subst e3; subst e4; subst e6; subst e7
    obtain ⟨t1, t2⟩ := key qCD (Semiformula.lMap swap qCD) (Or.inl ⟨rfl, rfl⟩) m n e5 e8 hH hX
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    exact ⟨t1, t2⟩
  · rw [eval_swappedReading, ← stdReadingV_eq_stdReading, lMap_swap_pRefl, eval_pRefl_iff]
    intro m n l a b d i d₂ e1 e2 e3 e4 e5 e6 e7 e8 hH hX
    subst e1; subst e2; subst e3; subst e4; subst e6; subst e7
    rw [lMap_swap_rfl2] at hH
    obtain ⟨t1, t2⟩ := key (Semiformula.lMap swap qCD) qCD (Or.inr ⟨rfl, rfl⟩) m n e5 e8 hH hX
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, lMap_swap_swap]
    exact ⟨t2, t1⟩

/-- **The reflection family is found, with the slack to spare**, for all large `k : ℕ`. Löb in the one variable
`k`; necessitation unchanged. -/
theorem found_refl (r : ℕ) {A B T : ℕ} (hAB : ReflBoxes r rfl2 qDC A B) (hT1 : 1 ≤ T) (hTA : 52 + A ≤ T) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∃ N : ℕ, QuadFits (V := ℕ) T B k N ∧
      LenBoxUnbounded TAct N
        (instB (⌜pRefl r rfl2 (qDC ⋏ Semiformula.lMap swap qDC) (chi r rfl2) T⌝ : ℕ) k) :=
  family_found_on _ boundedInnerNec_sixteen (eventuallyFits_quad T B) (loebSoundOn_refl r hAB hT1 hTA)

end loeb

end ArithS
