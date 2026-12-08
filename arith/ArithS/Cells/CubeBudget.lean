import ArithS.Cells.QuadLength

/-!
# ArithS.Cells.CubeBudget — the two-budget window `‖m‖³ ≤ k` (2026-11-30)

`Cells/WideBudget` takes the window `k ≤ m`, `‖m‖⁵ ≤ k`. Its fifth power is the degree of the cost of handling the
numerals of `m`, plus one; and that degree, four, was an artefact of the provers at hand: the two comparisons and
the bit length were cubic, and the product facts — about numbers of bit length `O(log ‖m‖)` — were bounded at the
scale of `m` itself, quartically. With the QUADRATIC comparison (`Cells/QuadCompare`), the QUADRATIC length proof
(`Cells/QuadLength`) and the products bounded at their own scale (`length_mul_le`, `cube_scale_pow`), the cost is
`S·(‖m‖ + 2)²` and the window

    k ≤ m   and   ‖m‖³ ≤ k            (every `m` from `k` up to about `2^(k^(1/3))`).

The device is `WideBudget`'s, with one auxiliary value less:

    pCube Q (k) := ∀ m l a d,  k ≤ m → l = ‖m‖ → l·l = a → a·l = d → d ≤ k → Q(m, k).

1. `length_mul_le`: `‖a·b‖ ≤ ‖a‖ + ‖b‖`; the scale of the product facts.
2. The family: `cA1 … cA5`, `cR`, `cubeBody`, `pCube`; the six instance equations; **`exists_cube_box`**; truth and
   τ (`eval_pCube_iff`, `lMap_swap_pCube`).
3. The four-guard family `pCC q₁ q₂ := pCube (Q4 q₁ q₂)`: `exists_fourBoxesCube`, `cube_cost_le`.
4. `loebSoundOn_pCube_of` and **`found_pCube`**: for all large `k` and every `m ≥ k` with `(size m)³ ≤ k`, the four
   guards are found within the SMALL budget `k`.

The square is the floor of this method (a bit recursion on a numeral of `‖m‖` bits: `‖m‖` steps, each writing about
`‖m‖` symbols); the cube is the square plus the power that absorbs the constant.
`Cells/WideBudget` is kept: it is the step that introduced the device, and its kit (`numVec`, `fact2S`) is used here.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The bit length of a product -/

section lengthMul

/-- **`‖a·b‖ ≤ ‖a‖ + ‖b‖`**, in every model of `𝗜𝚺₁`. -/
lemma length_mul_le (a b : V) : ‖a * b‖ ≤ ‖a‖ + ‖b‖ := by
  have ha : a < Exp.exp ‖a‖ := lt_exp_len_self (exponential_exp ‖a‖)
  have hb : b < Exp.exp ‖b‖ := lt_exp_len_self (exponential_exp ‖b‖)
  have hab : a * b < Exp.exp (‖a‖ + ‖b‖) := by
    rw [exp_add]
    exact mul_lt_mul'' ha hb (by simp) (by simp)
  exact ((exponential_exp (‖a‖ + ‖b‖)).lt_iff_len_le).mp hab

/-- The scale of the product facts about a number `l ≥ 1` and its first three powers: `3·‖l‖ + 2`, and the
fourth power of that scale is at most `5625·l²` (`‖l‖² ≤ 3l`). -/
lemma length_cube_scale {l z : V} (hl : 1 ≤ l) (hz : z ≤ 2 * (2 * (l * l * l))) : ‖z‖ ≤ 3 * ‖l‖ + 2 := by
  have hpos : 0 < l * l * l := by
    have : (1 : V) ≤ l * l * l := by
      calc (1 : V) = 1 * 1 * 1 := by ring
        _ ≤ l * l * l := mul_le_mul' (mul_le_mul' hl hl) hl
    exact lt_of_lt_of_le _root_.zero_lt_one this
  calc ‖z‖ ≤ ‖2 * (2 * (l * l * l))‖ := length_monotone hz
    _ = ‖l * l * l‖ + 2 := by
      rw [length_two_mul_of_pos (by simpa using hpos), length_two_mul_of_pos hpos, add_assoc, one_add_one_eq_two]
    _ ≤ (‖l‖ + ‖l‖ + ‖l‖) + 2 :=
      add_le_add (le_trans (length_mul_le _ _) (add_le_add (length_mul_le _ _) le_rfl)) le_rfl
    _ = 3 * ‖l‖ + 2 := by ring

lemma cube_scale_pow {l s : V} (hl : 1 ≤ l) (hls : l ≤ s) : (3 * ‖l‖ + 2) ^ 4 ≤ 5625 * (s * s) := by
  have hl1 : 1 ≤ ‖l‖ := pos_iff_one_le.mp (length_pos_iff.mpr (lt_of_lt_of_le _root_.zero_lt_one hl))
  have h5 : 3 * ‖l‖ + 2 ≤ 5 * ‖l‖ := by
    calc 3 * ‖l‖ + 2 ≤ 3 * ‖l‖ + 2 * ‖l‖ := add_le_add le_rfl (le_mul_of_one_le_right (by simp) hl1)
      _ = 5 * ‖l‖ := by ring
  have hsq := sq_len_le_three_mul l
  calc (3 * ‖l‖ + 2) ^ 4 ≤ (5 * ‖l‖) ^ 4 := by gcongr
    _ = 625 * (‖l‖ ^ 2 * ‖l‖ ^ 2) := by ring
    _ ≤ 625 * ((3 * l) * (3 * l)) := by gcongr
    _ = 5625 * (l * l) := by ring
    _ ≤ 5625 * (s * s) := by gcongr

end lengthMul

/-! ### 2. The cube window family -/

section cube

/-! The five-variable context: `#0 = d`, `#1 = a`, `#2 = l`, `#3 = m` (the second budget), `#4 = k` (the
family's budget). -/

/-- `k ≤ m`. -/
noncomputable def cA1 : Semisentence LAct 5 := fact2S leS #4 #3
/-- `l = ‖m‖`. -/
noncomputable def cA2 : Semisentence LAct 5 := fact2S lengthS #2 #3
/-- `l·l = a`. -/
noncomputable def cA3 : Semisentence LAct 5 := fact2S eqS (mulVarT 2 2) #1
/-- `a·l = d`. -/
noncomputable def cA4 : Semisentence LAct 5 := fact2S eqS (mulVarT 1 2) #0
/-- `d ≤ k`. -/
noncomputable def cA5 : Semisentence LAct 5 := fact2S leS #0 #4
/-- `Q(m, k)`, re-indexed into the five-variable context. -/
noncomputable def cR (Q : Semisentence LAct 2) : Semisentence LAct 5 := fact2S Q #3 #4

noncomputable def cR5 (Q : Semisentence LAct 2) : Semisentence LAct 5 := cA5 🡒 cR Q
noncomputable def cR4 (Q : Semisentence LAct 2) : Semisentence LAct 5 := cA4 🡒 cR5 Q
noncomputable def cR3 (Q : Semisentence LAct 2) : Semisentence LAct 5 := cA3 🡒 cR4 Q
noncomputable def cR2 (Q : Semisentence LAct 2) : Semisentence LAct 5 := cA2 🡒 cR3 Q
/-- The body: `k ≤ m → l = ‖m‖ → l·l = a → a·l = d → d ≤ k → Q(m, k)`. -/
noncomputable def cubeBody (Q : Semisentence LAct 2) : Semisentence LAct 5 := cA1 🡒 cR2 Q

noncomputable def cube3 (Q : Semisentence LAct 2) : Semisentence LAct 4 := ∀¹ cubeBody Q
noncomputable def cube2 (Q : Semisentence LAct 2) : Semisentence LAct 3 := ∀¹ cube3 Q
noncomputable def cube1 (Q : Semisentence LAct 2) : Semisentence LAct 2 := ∀¹ cube2 Q

/-- **The cube window family of a two-variable `Q`**: `Cells/WideBudget.pWide` with the window `k ≤ m`, `‖m‖³ ≤ k`,
spelled out as FIVE closed facts between the second budget and three auxiliary values:
`pCube Q (k) := ∀ m l a d, k ≤ m → l = ‖m‖ → l·l = a → a·l = d → d ≤ k → Q(m, k)`. -/
noncomputable def pCube (Q : Semisentence LAct 2) : Semisentence LAct 1 := ∀¹ cube1 Q

variable (d a l m k : V)

lemma hw5 : IsSemitermVec LAct ((5 : ℕ) : V) 0 (numVec [d, a, l, m, k]) :=
  numVec_semitermVec 0 [d, a, l, m, k]

theorem inst_cA1 : subst LAct (numVec [d, a, l, m, k]) (⌜cA1⌝ : V) = leFact (binNumeral k) (binNumeral m) := by
  unfold cA1
  rw [subst_quote_fact2S leS _ _ (hw5 d a l m k), termSubst_bvar_numVec _ 4 (by simp),
    termSubst_bvar_numVec _ 3 (by simp)]
  rfl

theorem inst_cA2 :
    subst LAct (numVec [d, a, l, m, k]) (⌜cA2⌝ : V) = lengthFact (binNumeral l) (binNumeral m) := by
  unfold cA2
  rw [subst_quote_fact2S lengthS _ _ (hw5 d a l m k), termSubst_bvar_numVec _ 2 (by simp),
    termSubst_bvar_numVec _ 3 (by simp)]
  rfl

theorem inst_cA3 :
    subst LAct (numVec [d, a, l, m, k]) (⌜cA3⌝ : V) = eqFact (binNumeral l ^* binNumeral l) (binNumeral a) := by
  unfold cA3
  rw [subst_quote_fact2S eqS _ _ (hw5 d a l m k), termSubst_mulVarT_numVec _ 2 2 (by simp) (by simp),
    termSubst_bvar_numVec _ 1 (by simp)]
  rfl

theorem inst_cA4 :
    subst LAct (numVec [d, a, l, m, k]) (⌜cA4⌝ : V) = eqFact (binNumeral a ^* binNumeral l) (binNumeral d) := by
  unfold cA4
  rw [subst_quote_fact2S eqS _ _ (hw5 d a l m k), termSubst_mulVarT_numVec _ 1 2 (by simp) (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  rfl

theorem inst_cA5 : subst LAct (numVec [d, a, l, m, k]) (⌜cA5⌝ : V) = leFact (binNumeral d) (binNumeral k) := by
  unfold cA5
  rw [subst_quote_fact2S leS _ _ (hw5 d a l m k), termSubst_bvar_numVec _ 0 (by simp),
    termSubst_bvar_numVec _ 4 (by simp)]
  rfl

theorem inst_cR (Q : Semisentence LAct 2) :
    subst LAct (numVec [d, a, l, m, k]) (⌜cR Q⌝ : V) = inst2 (⌜Q⌝ : V) m k := by
  unfold cR
  rw [subst_quote_fact2S Q _ _ (hw5 d a l m k), termSubst_bvar_numVec _ 3 (by simp),
    termSubst_bvar_numVec _ 4 (by simp)]
  rfl

end cube

section cubeBox

/-- **The cube window, on values**: `1 ≤ k ≤ m` and `‖m‖³ ≤ k`, the cube written as the family computes it. -/
def CubeWin (k m : V) : Prop := 1 ≤ k ∧ k ≤ m ∧ ‖m‖ * ‖m‖ * ‖m‖ ≤ k

/-- **The cube family's box yields every instance of the cube window, at a QUADRATIC cost in the bit length of the
second budget**: a proof of the `k`-instance of `pCube Q` of length `N` gives a proof of the `(m, k)`-instance of
`Q` of length `N + S·(‖m‖ + 2)²`. Four quantifiers instantiated (`m`, `‖m‖`, `‖m‖²`, `‖m‖³`), five closed numeral
facts cut away: two comparisons (`Cells/QuadCompare`) and the bit length (`Cells/QuadLength`), quadratic; two
products of numbers of bit length `O(log ‖m‖)`, far below. -/
theorem exists_cube_box (Q : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m N : V), CubeWin k m →
      LenBoxUnbounded TAct N (instB (⌜pCube Q⌝ : V) k) →
      LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜Q⌝ : V) m k) := by
  obtain ⟨Sle, hle⟩ := exists_leFact_proofs_quad
  obtain ⟨Slen, hlen⟩ := exists_lengthFact_proofs_quad
  obtain ⟨Smul, hmul⟩ := exists_mulFact_proofs
  obtain ⟨I₁, hI₁⟩ := exists_inst_step_lin (n := 1) (cube1 Q)
  obtain ⟨I₂, hI₂⟩ := exists_inst_step_lin (n := 2) (cube2 Q)
  obtain ⟨I₃, hI₃⟩ := exists_inst_step_lin (n := 3) (cube3 Q)
  obtain ⟨I₄, hI₄⟩ := exists_inst_step_lin (n := 4) (cubeBody Q)
  obtain ⟨M₁, hM₁⟩ := exists_mp_step_lin cA1 (cR2 Q)
  obtain ⟨M₂, hM₂⟩ := exists_mp_step_lin cA2 (cR3 Q)
  obtain ⟨M₃, hM₃⟩ := exists_mp_step_lin cA3 (cR4 Q)
  obtain ⟨M₄, hM₄⟩ := exists_mp_step_lin cA4 (cR5 Q)
  obtain ⟨M₅, hM₅⟩ := exists_mp_step_lin cA5 (cR Q)
  refine ⟨I₁ + I₂ + I₃ + I₄ + Sle + M₁ + Slen + M₂ + Smul * 5625 + M₃ + Smul * 5625 + M₄ + Sle + M₅,
    fun V _ _ k m N hwin h ↦ ?_⟩
  obtain ⟨hk, hkm, hdk⟩ := hwin
  -- the values and their order: `l ≤ a ≤ d ≤ k ≤ m`
  have hm1 : 1 ≤ m := le_trans hk hkm
  have hmpos : 0 < m := lt_of_lt_of_le _root_.zero_lt_one hm1
  have hl1 : 1 ≤ ‖m‖ := pos_iff_one_le.mp (length_pos_iff.mpr hmpos)
  have hla : ‖m‖ ≤ ‖m‖ * ‖m‖ := le_mul_of_one_le_right (by simp) hl1
  have had : ‖m‖ * ‖m‖ ≤ ‖m‖ * ‖m‖ * ‖m‖ := le_mul_of_one_le_right (by simp) hl1
  have hdm : ‖m‖ * ‖m‖ * ‖m‖ ≤ m := le_trans hdk hkm
  have ham : ‖m‖ * ‖m‖ ≤ m := le_trans had hdm
  have hlm : ‖m‖ ≤ m := length_le m
  -- the scale `s := ‖m‖ + 2`
  have hs : (1 : V) ≤ ‖m‖ + 2 := le_trans (by norm_num) le_add_self
  have hss : ‖m‖ + 2 ≤ (‖m‖ + 2) * (‖m‖ + 2) := le_mul_of_one_le_right (by simp) hs
  have hnum : ∀ y : V, y ≤ m → termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := fun y hy ↦
    calc termLen LAct (binNumeral y) ≤ 6 * ‖y‖ + 1 := termLen_binNumeral_le_V y
      _ ≤ 6 * (‖m‖ + 2) + (‖m‖ + 2) := add_le_add (mul_le_mul' le_rfl (le_trans (length_monotone hy) le_self_add)) hs
      _ = 7 * (‖m‖ + 2) := by ring
  have hall : ∀ y ∈ [‖m‖ * ‖m‖ * ‖m‖, ‖m‖ * ‖m‖, ‖m‖, m, k], termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact hnum _ hdm
    · exact hnum _ ham
    · exact hnum _ hlm
    · exact hnum _ le_rfl
    · exact hnum _ hkm
  -- the four instantiations
  have h1 := hI₁ V [k] m (‖m‖ + 2) N rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h
  have h2 := hI₂ V [m, k] ‖m‖ (‖m‖ + 2) _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h1
  have h3 := hI₃ V [‖m‖, m, k] (‖m‖ * ‖m‖) (‖m‖ + 2) _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h2
  have h4 := hI₄ V [‖m‖ * ‖m‖, ‖m‖, m, k] (‖m‖ * ‖m‖ * ‖m‖) (‖m‖ + 2) _ rfl hs hall h3
  -- the five numeral facts
  have p1 : LenBoxUnbounded TAct ((Sle : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (leFact (binNumeral k) (binNumeral m)) :=
    hle V k m (‖m‖ + 2) hkm (add_le_add le_rfl one_le_two)
  have p2 : LenBoxUnbounded TAct ((Slen : V) * ((‖m‖ + 2) * (‖m‖ + 2)))
      (lengthFact (binNumeral ‖m‖) (binNumeral m)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (mul_le_mul' (add_le_add le_rfl one_le_two)
      (add_le_add le_rfl one_le_two))) (hlen V m hm1)
  -- the two products: numbers of bit length `O(log ‖m‖)`
  have ht1 : (1 : V) ≤ 3 * ‖‖m‖‖ + 2 := le_trans (by norm_num) le_add_self
  have hty : ‖‖m‖‖ + 1 ≤ 3 * ‖‖m‖‖ + 2 :=
    add_le_add (le_mul_of_one_le_left (by simp) (by norm_num)) one_le_two
  have hcube1 : ‖m‖ ≤ ‖m‖ * ‖m‖ * ‖m‖ := le_trans hla had
  have hmulc : (Smul : V) * (3 * ‖‖m‖‖ + 2) ^ 4 ≤ ((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)) := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (cube_scale_pow hl1 le_self_add)
  have p3 : LenBoxUnbounded TAct (((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (mulFact ‖m‖ ‖m‖) := by
    refine lenBoxUnbounded_mono_V hmulc (hmul V ‖m‖ ‖m‖ (3 * ‖‖m‖‖ + 2) ht1 hty (length_cube_scale hl1 ?_))
    calc ‖m‖ * ‖m‖ + ‖m‖ + ‖m‖ ≤ ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ :=
          add_le_add (add_le_add had hcube1) hcube1
      _ ≤ ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ := le_self_add
      _ = 2 * (2 * (‖m‖ * ‖m‖ * ‖m‖)) := by ring
  have p4 : LenBoxUnbounded TAct (((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)))
      (mulFact (‖m‖ * ‖m‖) ‖m‖) := by
    refine lenBoxUnbounded_mono_V hmulc (hmul V (‖m‖ * ‖m‖) ‖m‖ (3 * ‖‖m‖‖ + 2) ht1 hty (length_cube_scale hl1 ?_))
    calc ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ + ‖m‖ ≤ ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ :=
          add_le_add (add_le_add le_rfl had) hcube1
      _ ≤ ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ := le_self_add
      _ = 2 * (2 * (‖m‖ * ‖m‖ * ‖m‖)) := by ring
  have p5 : LenBoxUnbounded TAct ((Sle : V) * ((‖m‖ + 2) * (‖m‖ + 2)))
      (leFact (binNumeral (‖m‖ * ‖m‖ * ‖m‖)) (binNumeral k)) :=
    hle V _ k (‖m‖ + 2) hdk (add_le_add (length_monotone hkm) one_le_two)
  -- the five cuts
  have g1 := hM₁ V _ (‖m‖ + 2) _ _ rfl hs hall h4 (by rw [inst_cA1]; exact p1)
  have g2 := hM₂ V _ (‖m‖ + 2) _ _ rfl hs hall g1 (by rw [inst_cA2]; exact p2)
  have g3 := hM₃ V _ (‖m‖ + 2) _ _ rfl hs hall g2 (by rw [inst_cA3]; exact p3)
  have g4 := hM₄ V _ (‖m‖ + 2) _ _ rfl hs hall g3 (by rw [inst_cA4]; exact p4)
  have g5 := hM₅ V _ (‖m‖ + 2) _ _ rfl hs hall g4 (by rw [inst_cA5]; exact p5)
  rw [inst_cR] at g5
  refine lenBoxUnbounded_mono_V ?_ g5
  calc _ ≤ N + (I₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (I₂ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + (I₃ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (I₄ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + (Sle : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + (Slen : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₂ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + ((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₃ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + ((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₄ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + (Sle : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₅ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) := by gcongr
    _ = _ := by push_cast; ring

end cubeBox

section cubeTruth

theorem eval_pCube_iff (Q : Semisentence LAct 2) (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (pCube Q) ↔
      ∀ m l a d : V, k ≤ m → l = ‖m‖ → l * l = a → a * l = d → d ≤ k →
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim Q := by
  unfold pCube cube1 cube2 cube3 cubeBody cR2 cR3 cR4 cR5 cR cA1 cA2 cA3 cA4 cA5
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
    eval_fact2S, eval_leS, eval_lengthS, eval_eqS, val_mulVarT, Semiterm.val_bvar]
  exact Iff.rfl

lemma lMap_swap_pCube (Q : Semisentence LAct 2) :
    Semiformula.lMap swap (pCube Q) = pCube (Semiformula.lMap swap Q) := by
  unfold pCube cube1 cube2 cube3 cubeBody cR2 cR3 cR4 cR5 cR cA1 cA2 cA3 cA4 cA5
  simp [lMap_swap_fact2S, lMap_swap_leS, lMap_swap_lengthS, lMap_swap_eqS, lMap_swap_mulVarT]

end cubeTruth

/-! ### 3. The four-guard cube family of two searchers -/

section pCubeCube

/-- **∧-elimination on a two-numeral instance, at a cost `S·s`** in a scale above the two numerals' lengths. -/
theorem exists_inst2_and_lin (φ ψ : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m s N : V), 1 ≤ s →
      termLen LAct (binNumeral m) ≤ 7 * s → termLen LAct (binNumeral k) ≤ 7 * s →
      LenBoxUnbounded TAct N (inst2 (⌜φ ⋏ ψ⌝ : V) m k) →
      LenBoxUnbounded TAct (N + (S : V) * s) (inst2 (⌜φ⌝ : V) m k) ∧
      LenBoxUnbounded TAct (N + (S : V) * s) (inst2 (⌜ψ⌝ : V) m k) := by
  refine ⟨8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
    formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7, fun V _ _ k m s N hs htm htk h ↦ ?_⟩
  have hx := PLE_inst2 φ hs htm htk
  have hy := PLE_inst2 ψ hs htm htk
  have hc : PLE s
      (8 * (formulaLen LAct (inst2 (⌜φ⌝ : V) m k) + formulaLen LAct (inst2 (⌜ψ⌝ : V) m k)) + 7)
      (8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
        formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7) 1 :=
    (PLE.mono hs (PLE.mul (PLE.literal 8) (hx.add hy)) le_rfl (by omega)).add
      (PLE.mono hs (PLE.literal 7) le_rfl (by omega))
  rw [inst2_quote_and] at h
  have hfx := isFormula_inst2_quote φ m k
  have hfy := isFormula_inst2_quote ψ m k
  have hle : N + 8 * (formulaLen LAct (inst2 (⌜φ⌝ : V) m k) + formulaLen LAct (inst2 (⌜ψ⌝ : V) m k)) + 7 ≤
      N + ((8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
        formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7 : ℕ) : V) * s := by
    rw [add_assoc]; exact add_le_add le_rfl (le_trans hc (le_of_eq (by rw [pow_one])))
  exact ⟨lenBoxUnbounded_mono_V hle (lenBoxUnbounded_andL_V hfx hfy h),
    lenBoxUnbounded_mono_V hle (lenBoxUnbounded_andR_V hfx hfy h)⟩

/-- **The cube window family of a two-searcher cell**: the four guards at every `(m, k)` of the cube window. -/
noncomputable def pCC (q₁ q₂ : Semisentence LAct 2) : Semisentence LAct 1 := pCube (Q4 q₁ q₂)

/-- **The box of the cube family yields the four guards at every pair of the cube window**, each at the cost
`S·(‖m‖ + 2)²` beyond the proof of the family. -/
def FourBoxesCube (q₁ q₂ : Semisentence LAct 2) (S : ℕ) : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m N : V), CubeWin k m →
    LenBoxUnbounded TAct N (instB (⌜pCC q₁ q₂⌝ : V) k) →
    (LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜q₁⌝ : V) m k) ∧
      LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k)) ∧
    (LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜q₂⌝ : V) m k) ∧
      LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k))

theorem exists_fourBoxesCube (q₁ q₂ : Semisentence LAct 2) : ∃ S : ℕ, FourBoxesCube q₁ q₂ S := by
  obtain ⟨S₁, h₁⟩ := exists_cube_box (Q4 q₁ q₂)
  obtain ⟨S₂, h₂⟩ := exists_inst2_and_lin (q₁ ⋏ Semiformula.lMap swap q₁) (q₂ ⋏ Semiformula.lMap swap q₂)
  obtain ⟨S₃, h₃⟩ := exists_inst2_and_lin q₁ (Semiformula.lMap swap q₁)
  obtain ⟨S₄, h₄⟩ := exists_inst2_and_lin q₂ (Semiformula.lMap swap q₂)
  refine ⟨S₁ + S₂ + S₃ + S₄, fun V _ _ k m N hwin h ↦ ?_⟩
  obtain ⟨hk, hkm, -⟩ := id hwin
  have hs : (1 : V) ≤ ‖m‖ + 2 := le_trans (by norm_num) le_add_self
  have hss : ‖m‖ + 2 ≤ (‖m‖ + 2) * (‖m‖ + 2) := le_mul_of_one_le_right (by simp) hs
  have hnum : ∀ y : V, y ≤ m → termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := fun y hy ↦
    calc termLen LAct (binNumeral y) ≤ 6 * ‖y‖ + 1 := termLen_binNumeral_le_V y
      _ ≤ 6 * (‖m‖ + 2) + (‖m‖ + 2) :=
        add_le_add (mul_le_mul' le_rfl (le_trans (length_monotone hy) le_self_add)) hs
      _ = 7 * (‖m‖ + 2) := by ring
  have hQ : LenBoxUnbounded TAct (N + (S₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2)))
      (inst2 (⌜(q₁ ⋏ Semiformula.lMap swap q₁) ⋏ (q₂ ⋏ Semiformula.lMap swap q₂)⌝ : V) m k) :=
    h₁ V k m N hwin h
  obtain ⟨hL, hR⟩ := h₂ V k m _ _ hs (hnum m le_rfl) (hnum k hkm) hQ
  obtain ⟨b1, b2⟩ := h₃ V k m _ _ hs (hnum m le_rfl) (hnum k hkm) hL
  obtain ⟨b3, b4⟩ := h₄ V k m _ _ hs (hnum m le_rfl) (hnum k hkm) hR
  have e₃ : N + (S₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (S₂ : V) * (‖m‖ + 2) + (S₃ : V) * (‖m‖ + 2) ≤
      N + ((S₁ + S₂ + S₃ + S₄ : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)) := by
    calc _ ≤ N + (S₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (S₂ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
          + (S₃ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) := by gcongr
      _ ≤ _ := slack3 N _ (by omega)
  have e₄ : N + (S₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (S₂ : V) * (‖m‖ + 2) + (S₄ : V) * (‖m‖ + 2) ≤
      N + ((S₁ + S₂ + S₃ + S₄ : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)) := by
    calc _ ≤ N + (S₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (S₂ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
          + (S₄ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) := by gcongr
      _ ≤ _ := slack3 N _ (by omega)
  exact ⟨⟨lenBoxUnbounded_mono_V e₃ b1, lenBoxUnbounded_mono_V e₃ b2⟩,
    ⟨lenBoxUnbounded_mono_V e₄ b3, lenBoxUnbounded_mono_V e₄ b4⟩⟩

/-- **The cost fits below half the budget in the cube window**: with `‖m‖³ ≤ k` and `18·S ≤ ‖k‖`,
`S·(‖m‖ + 2)² + S·(‖m‖ + 2)² ≤ k` — one power of `‖m‖` absorbs the constant. -/
lemma cube_cost_le {S : ℕ} {k m : V} (hwin : CubeWin k m) (hT : ((18 * S : ℕ) : V) ≤ ‖k‖) :
    (S : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2)) ≤ k := by
  obtain ⟨hk, hkm, hdk⟩ := hwin
  have hmpos : 0 < m := lt_of_lt_of_le _root_.zero_lt_one (le_trans hk hkm)
  have hl1 : 1 ≤ ‖m‖ := pos_iff_one_le.mp (length_pos_iff.mpr hmpos)
  have hTl : ((18 * S : ℕ) : V) ≤ ‖m‖ := le_trans hT (length_monotone hkm)
  have h3 : ‖m‖ + 2 ≤ 3 * ‖m‖ := by
    calc ‖m‖ + 2 ≤ ‖m‖ + 2 * ‖m‖ := add_le_add le_rfl (le_mul_of_one_le_right (by simp) hl1)
      _ = 3 * ‖m‖ := by ring
  calc (S : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))
      ≤ (S : V) * ((3 * ‖m‖) * (3 * ‖m‖)) + (S : V) * ((3 * ‖m‖) * (3 * ‖m‖)) := by gcongr
    _ = ((18 * S : ℕ) : V) * (‖m‖ * ‖m‖) := by push_cast; ring
    _ ≤ ‖m‖ * (‖m‖ * ‖m‖) := by gcongr
    _ = ‖m‖ * ‖m‖ * ‖m‖ := by ring
    _ ≤ k := hdk

end pCubeCube

/-! ### 4. The Löb premise at half the budget, and the cube `family_found` -/

section cubeLoeb

/-- **The four guards within the SMALL budget `k`**, from a proof of the cube family that leaves half the budget
(above the threshold `18·S + 1` on the bit length). -/
theorem fourBoxesCube_lenBox {q₁ q₂ : Semisentence LAct 2} {S : ℕ} (hS : FourBoxesCube q₁ q₂ S) {k m N : V}
    (hwin : CubeWin k m) (hfit : HalfFits (18 * S + 1) k N)
    (h : LenBoxUnbounded TAct N (instB (⌜pCC q₁ q₂⌝ : V) k)) :
    (LenBox TAct k (inst2 (⌜q₁⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k)) ∧
    (LenBox TAct k (inst2 (⌜q₂⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k)) := by
  have hT : ((18 * S : ℕ) : V) ≤ ‖k‖ := le_trans (Nat.cast_le.mpr (Nat.le_succ _)) hfit.2
  have hle : N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2)) ≤ k := half_add hfit.1 (cube_cost_le hwin hT)
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hS V k m N hwin h
  exact ⟨⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b1),
      (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b2)⟩,
    ⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b3),
      (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b4)⟩⟩

/-- **The Löb premise of the cube family, from one semantic fact**: whenever the four guards at a pair `(m, k)` of
the cube window are provable within the SMALL budget `k`, the four are TRUE in the standard reading. -/
theorem loebSoundOn_pCube_of (q₁ q₂ : Semisentence LAct 2) {S : ℕ} (hS : FourBoxesCube q₁ q₂ S)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m : V), CubeWin k m →
      LenBox TAct k (inst2 (⌜q₁⌝ : V) m k) → LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k) →
      LenBox TAct k (inst2 (⌜q₂⌝ : V) m k) → LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k) →
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₂))) :
    LoebSoundOn (pCC q₁ q₂) (fun _ _ _ k N ↦ HalfFits (18 * S + 1) k N) := by
  intro V _ _ k N hfit hp
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have hk := one_le_of_halfFits hfit
  have key : ∀ m : V, k ≤ m → ‖m‖ * ‖m‖ * ‖m‖ ≤ k →
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₂)) := fun m hkm hd ↦ by
    have hwin : CubeWin k m := ⟨hk, hkm, hd⟩
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := fourBoxesCube_lenBox hS hwin hfit hp
    exact h V k m hwin b1 b2 b3 b4
  constructor
  · rw [← stdReadingV_eq_stdReading]
    unfold pCC
    rw [eval_pCube_iff]
    intro m l a d hkm hl ha hd hdk
    subst hl; subst ha; subst hd
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := key m hkm hdk
    unfold Q4
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    exact ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩
  · rw [eval_swappedReading, ← stdReadingV_eq_stdReading]
    unfold pCC
    rw [lMap_swap_pCube, eval_pCube_iff]
    intro m l a d hkm hl ha hd hdk
    subst hl; subst ha; subst hd
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := key m hkm hdk
    unfold Q4
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, lMap_swap_swap]
    exact ⟨⟨t2, t1⟩, ⟨t4, t3⟩⟩

/-- **The four guards of every pair of the CUBE window are found within the SMALL budget**, for all large
`k : ℕ`: every `m ≥ k` whose bit length satisfies `(size m)³ ≤ k`. Löb in the one variable `k`
(`family_found_on` at half the budget), then four quantifiers instantiated and five numeral facts cut away
(`fourBoxesCube_lenBox` at `V = ℕ`). -/
theorem found_pCube (q₁ q₂ : Semisentence LAct 2) {S : ℕ} (hS : FourBoxesCube q₁ q₂ S)
    (hs : LoebSoundOn (pCC q₁ q₂) (fun _ _ _ k N ↦ HalfFits (18 * S + 1) k N)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → Nat.size m ^ 3 ≤ k →
      (LenBox TAct k (inst2 (⌜q₁⌝ : ℕ) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : ℕ) m k)) ∧
      (LenBox TAct k (inst2 (⌜q₂⌝ : ℕ) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : ℕ) m k)) := by
  obtain ⟨k₀, hf⟩ := family_found_on (pCC q₁ q₂) boundedInnerNec_sixteen (eventuallyFits_half (18 * S + 1)) hs
  refine ⟨k₀, fun k hk m hkm hpow ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hk1 : 1 = k ∨ 1 < k := by omega
  have hkm' : k = m ∨ k < m := by omega
  have e : Nat.size m * Nat.size m * Nat.size m = Nat.size m ^ 3 := by ring
  have hp3 : Nat.size m * Nat.size m * Nat.size m = k ∨ Nat.size m * Nat.size m * Nat.size m < k := by
    rw [e]; exact Nat.eq_or_lt_of_le hpow
  obtain ⟨N, hfit, hp⟩ := hf k hk
  have hwin : CubeWin (V := ℕ) k m := by
    refine ⟨le_def.mpr hk1, le_def.mpr hkm', ?_⟩
    rw [← size_eq_length]
    exact le_def.mpr hp3
  exact fourBoxesCube_lenBox (V := ℕ) hS hwin hfit hp

end cubeLoeb

end ArithS
