import ArithS.Cells.CubeBudget

/-!
# ArithS.Cells.SquareBudget — the two-budget window `T·‖m‖² ≤ k` (2026-11-30)

`Cells/CubeBudget` pays the numerals of the second budget `m` at a cost `S·(‖m‖ + 2)²` and takes the window
`‖m‖³ ≤ k`: one power of `‖m‖` more than the cost, to absorb the constant `S`. The natural window, `T·‖m‖² ≤ k`
with a constant `T ≥ 18·S`, seemed out of reach: `S` is made of the lengths of the family's formulas, and a formula
that mentions `T` gets longer with `T`.

**The constant is data, not syntax.** The window's constant is a VARIABLE `t` of ONE formula

    sqR Q (k, t) := ∀ m l a d,  k ≤ m → l = ‖m‖ → l·l = a → t·a = d → d ≤ k → Q(m, k),

and the family at `T` is that formula with the numeral of `T` for `t` (`pSq Q T`). In the model, its `k`-instance
is the `(k, T)`-instance of `sqR Q` (`instB_pSq`): the numeral of `T` sits in the instance vector, beside those of
`k` and `m`, and the proof steps are charged by the length of `sqR Q` — the same for every `T`. So:

    exists_sq_box Q : ∃ S, ∀ T ≥ 1, … cost `S·(‖m‖ + 2)²`        (ONE `S` for all `T`),

and `T := 18·S + 1` is chosen AFTER `S`. The one place where the size of `T` matters — its numeral and the product
`T·‖m‖²` must be small — is a threshold: `T ≤ ‖m‖`, true for all large `k` (`T + 1 ≤ ‖k‖ ≤ ‖m‖`, from the slack
`HalfFits (T + 1)`); then `T·‖m‖² ≤ ‖m‖³` and the bounds of `Cells/CubeBudget` apply as they are.

1. `stdNumA T`, the numeral of a standard number as a one-variable term.
2. The family: `sA1 … sA5`, `sR`, `sqBody`, `sqR`, `pSq`; `instB_pSq`; the six instance equations;
   **`exists_sq_box`**; truth and τ (`eval_pSq_iff`, `lMap_swap_pSq`).
3. The four-guard family `pSS q₁ q₂ T`: `exists_fourBoxesSq`, `sq_cost_le`.
4. `loebSoundOn_pSq_of` and **`found_pSq`**: for `T ≥ max 1 (18·S)`, for all large `k` and every `m ≥ k` with
   `T·(size m)² ≤ k`, the four guards are found within the SMALL budget `k`.

The square is the floor of the method: a bit recursion on a numeral of `‖m‖` bits has `‖m‖` steps, each writing a
formula of about `‖m‖` symbols.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. A standard constant as a one-variable term -/

section stdNum

/-- The binary numeral of the standard number `T`, as a one-variable term over `LAct`. -/
noncomputable def stdNumA (T : ℕ) : Semiterm LAct Empty 1 := Semiterm.lMap emb (Rew.bShift (binNumeralMeta T))

lemma termSubst_stdNumA (w : V) (T : ℕ) :
    termSubst LAct w (⌜(Rew.emb (stdNumA T) : SyntacticSemiterm LAct 1)⌝ : V) = binNumeral (T : V) := by
  unfold stdNumA
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, quote_emb_bShift, ← Semiterm.empty_quote_def, quote_binNumeralMeta,
    termSubst_closed _ (binNumeral_term_LAct _)]

lemma val_stdNumA (T : ℕ) (b : Fin 1 → V) : (stdNumA T).val (s := stdReadingV V) b Empty.elim = (T : V) := by
  unfold stdNumA
  rw [Semiterm.val_lMap, stdReadingV_lMap_emb, val_bShift₁_V, val_binNumeralMeta_V]

lemma lMap_swap_stdNumA (T : ℕ) : Semiterm.lMap swap (stdNumA T) = stdNumA T := term_lMap_swap_emb _

end stdNum

/-! ### 2. The square window family -/

section square

/-! The six-variable context: `#0 = d`, `#1 = a`, `#2 = l`, `#3 = m` (the second budget), `#4 = k` (the
family's budget), `#5 = t` (the constant of the window — a VARIABLE of these formulas). -/

/-- `k ≤ m`. -/
noncomputable def sA1 : Semisentence LAct 6 := fact2S leS #4 #3
/-- `l = ‖m‖`. -/
noncomputable def sA2 : Semisentence LAct 6 := fact2S lengthS #2 #3
/-- `l·l = a`. -/
noncomputable def sA3 : Semisentence LAct 6 := fact2S eqS (mulVarT 2 2) #1
/-- `t·a = d`. -/
noncomputable def sA4 : Semisentence LAct 6 := fact2S eqS (mulVarT 5 1) #0
/-- `d ≤ k`. -/
noncomputable def sA5 : Semisentence LAct 6 := fact2S leS #0 #4
/-- `Q(m, k)`, re-indexed into the six-variable context. -/
noncomputable def sR (Q : Semisentence LAct 2) : Semisentence LAct 6 := fact2S Q #3 #4

noncomputable def sR5 (Q : Semisentence LAct 2) : Semisentence LAct 6 := sA5 🡒 sR Q
noncomputable def sR4 (Q : Semisentence LAct 2) : Semisentence LAct 6 := sA4 🡒 sR5 Q
noncomputable def sR3 (Q : Semisentence LAct 2) : Semisentence LAct 6 := sA3 🡒 sR4 Q
noncomputable def sR2 (Q : Semisentence LAct 2) : Semisentence LAct 6 := sA2 🡒 sR3 Q
/-- The body: `k ≤ m → l = ‖m‖ → l·l = a → t·a = d → d ≤ k → Q(m, k)`. -/
noncomputable def sqBody (Q : Semisentence LAct 2) : Semisentence LAct 6 := sA1 🡒 sR2 Q

noncomputable def sq3 (Q : Semisentence LAct 2) : Semisentence LAct 5 := ∀¹ sqBody Q
noncomputable def sq2 (Q : Semisentence LAct 2) : Semisentence LAct 4 := ∀¹ sq3 Q
noncomputable def sq1 (Q : Semisentence LAct 2) : Semisentence LAct 3 := ∀¹ sq2 Q

/-- **The square window, with its constant as a VARIABLE** (`#0 = k`, `#1 = t`):
`sqR Q (k, t) := ∀ m l a d, k ≤ m → l = ‖m‖ → l·l = a → t·a = d → d ≤ k → Q(m, k)`. The cost of using this formula
depends on its length, and its length does not depend on the value given to `t`. -/
noncomputable def sqR (Q : Semisentence LAct 2) : Semisentence LAct 2 := ∀¹ sq1 Q

/-- **The square window family of a two-variable `Q`, at the standard constant `T`**: `sqR Q` with the numeral of
`T` for `t` — the window `k ≤ m`, `T·‖m‖² ≤ k`. -/
noncomputable def pSq (Q : Semisentence LAct 2) (T : ℕ) : Semisentence LAct 1 := fact2S (sqR Q) #0 (stdNumA T)

/-- **The constant is DATA**: the `k`-instance of the family at `T` is the `(k, T)`-instance of the ONE formula
`sqR Q`. -/
theorem instB_pSq (Q : Semisentence LAct 2) (T : ℕ) (k : V) :
    instB (⌜pSq Q T⌝ : V) k = subst LAct (numVec [k, (T : V)]) (⌜sqR Q⌝ : V) := by
  have hw : IsSemitermVec LAct ((1 : ℕ) : V) 0 (numVec [k]) := numVec_semitermVec 0 [k]
  rw [instB_eq_numVec]
  unfold pSq
  rw [subst_quote_fact2S (sqR Q) _ _ hw, termSubst_bvar_numVec _ 0 (by simp), termSubst_stdNumA]
  rfl

variable (d a l m k t : V)

lemma hw6s : IsSemitermVec LAct ((6 : ℕ) : V) 0 (numVec [d, a, l, m, k, t]) :=
  numVec_semitermVec 0 [d, a, l, m, k, t]

theorem inst_sA1 : subst LAct (numVec [d, a, l, m, k, t]) (⌜sA1⌝ : V) = leFact (binNumeral k) (binNumeral m) := by
  unfold sA1
  rw [subst_quote_fact2S leS _ _ (hw6s d a l m k t), termSubst_bvar_numVec _ 4 (by simp),
    termSubst_bvar_numVec _ 3 (by simp)]
  rfl

theorem inst_sA2 :
    subst LAct (numVec [d, a, l, m, k, t]) (⌜sA2⌝ : V) = lengthFact (binNumeral l) (binNumeral m) := by
  unfold sA2
  rw [subst_quote_fact2S lengthS _ _ (hw6s d a l m k t), termSubst_bvar_numVec _ 2 (by simp),
    termSubst_bvar_numVec _ 3 (by simp)]
  rfl

theorem inst_sA3 :
    subst LAct (numVec [d, a, l, m, k, t]) (⌜sA3⌝ : V) = eqFact (binNumeral l ^* binNumeral l) (binNumeral a) := by
  unfold sA3
  rw [subst_quote_fact2S eqS _ _ (hw6s d a l m k t), termSubst_mulVarT_numVec _ 2 2 (by simp) (by simp),
    termSubst_bvar_numVec _ 1 (by simp)]
  rfl

theorem inst_sA4 :
    subst LAct (numVec [d, a, l, m, k, t]) (⌜sA4⌝ : V) = eqFact (binNumeral t ^* binNumeral a) (binNumeral d) := by
  unfold sA4
  rw [subst_quote_fact2S eqS _ _ (hw6s d a l m k t), termSubst_mulVarT_numVec _ 5 1 (by simp) (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  rfl

theorem inst_sA5 : subst LAct (numVec [d, a, l, m, k, t]) (⌜sA5⌝ : V) = leFact (binNumeral d) (binNumeral k) := by
  unfold sA5
  rw [subst_quote_fact2S leS _ _ (hw6s d a l m k t), termSubst_bvar_numVec _ 0 (by simp),
    termSubst_bvar_numVec _ 4 (by simp)]
  rfl

theorem inst_sR (Q : Semisentence LAct 2) :
    subst LAct (numVec [d, a, l, m, k, t]) (⌜sR Q⌝ : V) = inst2 (⌜Q⌝ : V) m k := by
  unfold sR
  rw [subst_quote_fact2S Q _ _ (hw6s d a l m k t), termSubst_bvar_numVec _ 3 (by simp),
    termSubst_bvar_numVec _ 4 (by simp)]
  rfl

end square

section squareBox

/-- **The square window, on values**: `1 ≤ k ≤ m`, `T·‖m‖² ≤ k`, and `T ≤ ‖m‖` (a threshold: it holds for all
large `k`, since `‖k‖ ≤ ‖m‖`). -/
def SqWin (T : ℕ) (k m : V) : Prop := 1 ≤ k ∧ k ≤ m ∧ (T : V) ≤ ‖m‖ ∧ (T : V) * (‖m‖ * ‖m‖) ≤ k

/-- **The square family's box yields every instance of the square window, at a quadratic cost — with a constant
that does NOT depend on the constant of the window**: ONE `S` for every `T ≥ 1`. A proof of the `k`-instance of
`pSq Q T` of length `N` gives a proof of the `(m, k)`-instance of `Q` of length `N + S·(‖m‖ + 2)²`. -/
theorem exists_sq_box (Q : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ T : ℕ, 1 ≤ T → ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m N : V), SqWin T k m →
      LenBoxUnbounded TAct N (instB (⌜pSq Q T⌝ : V) k) →
      LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜Q⌝ : V) m k) := by
  obtain ⟨Sle, hle⟩ := exists_leFact_proofs_quad
  obtain ⟨Slen, hlen⟩ := exists_lengthFact_proofs_quad
  obtain ⟨Smul, hmul⟩ := exists_mulFact_proofs
  obtain ⟨I₁, hI₁⟩ := exists_inst_step_lin (n := 2) (sq1 Q)
  obtain ⟨I₂, hI₂⟩ := exists_inst_step_lin (n := 3) (sq2 Q)
  obtain ⟨I₃, hI₃⟩ := exists_inst_step_lin (n := 4) (sq3 Q)
  obtain ⟨I₄, hI₄⟩ := exists_inst_step_lin (n := 5) (sqBody Q)
  obtain ⟨M₁, hM₁⟩ := exists_mp_step_lin sA1 (sR2 Q)
  obtain ⟨M₂, hM₂⟩ := exists_mp_step_lin sA2 (sR3 Q)
  obtain ⟨M₃, hM₃⟩ := exists_mp_step_lin sA3 (sR4 Q)
  obtain ⟨M₄, hM₄⟩ := exists_mp_step_lin sA4 (sR5 Q)
  obtain ⟨M₅, hM₅⟩ := exists_mp_step_lin sA5 (sR Q)
  refine ⟨I₁ + I₂ + I₃ + I₄ + Sle + M₁ + Slen + M₂ + Smul * 5625 + M₃ + Smul * 5625 + M₄ + Sle + M₅,
    fun T hT1 V _ _ k m N hwin h ↦ ?_⟩
  obtain ⟨hk, hkm, hTl, hdk⟩ := hwin
  rw [instB_pSq] at h
  have hT1' : (1 : V) ≤ (T : V) := by
    have : ((1 : ℕ) : V) ≤ (T : V) := Nat.cast_le.mpr hT1
    simpa using this
  -- the values and their order
  have hm1 : 1 ≤ m := le_trans hk hkm
  have hmpos : 0 < m := lt_of_lt_of_le _root_.zero_lt_one hm1
  have hl1 : 1 ≤ ‖m‖ := pos_iff_one_le.mp (length_pos_iff.mpr hmpos)
  have hla : ‖m‖ ≤ ‖m‖ * ‖m‖ := le_mul_of_one_le_right (by simp) hl1
  have had : ‖m‖ * ‖m‖ ≤ (T : V) * (‖m‖ * ‖m‖) := le_mul_of_one_le_left (by simp) hT1'
  have hdm : (T : V) * (‖m‖ * ‖m‖) ≤ m := le_trans hdk hkm
  have ham : ‖m‖ * ‖m‖ ≤ m := le_trans had hdm
  have hlm : ‖m‖ ≤ m := length_le m
  have hTm : (T : V) ≤ m := le_trans hTl hlm
  have hcube : ‖m‖ * ‖m‖ ≤ ‖m‖ * ‖m‖ * ‖m‖ := le_mul_of_one_le_right (by simp) hl1
  have hcube1 : ‖m‖ ≤ ‖m‖ * ‖m‖ * ‖m‖ := le_trans hla hcube
  have hdcube : (T : V) * (‖m‖ * ‖m‖) ≤ ‖m‖ * ‖m‖ * ‖m‖ := by
    calc (T : V) * (‖m‖ * ‖m‖) ≤ ‖m‖ * (‖m‖ * ‖m‖) := mul_le_mul' hTl le_rfl
      _ = ‖m‖ * ‖m‖ * ‖m‖ := by ring
  -- the scale `s := ‖m‖ + 2`
  have hs : (1 : V) ≤ ‖m‖ + 2 := le_trans (by norm_num) le_add_self
  have hss : ‖m‖ + 2 ≤ (‖m‖ + 2) * (‖m‖ + 2) := le_mul_of_one_le_right (by simp) hs
  have hnum : ∀ y : V, y ≤ m → termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := fun y hy ↦
    calc termLen LAct (binNumeral y) ≤ 6 * ‖y‖ + 1 := termLen_binNumeral_le_V y
      _ ≤ 6 * (‖m‖ + 2) + (‖m‖ + 2) := add_le_add (mul_le_mul' le_rfl (le_trans (length_monotone hy) le_self_add)) hs
      _ = 7 * (‖m‖ + 2) := by ring
  have hall : ∀ y ∈ [(T : V) * (‖m‖ * ‖m‖), ‖m‖ * ‖m‖, ‖m‖, m, k, (T : V)],
      termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnum _ hdm
    · exact hnum _ ham
    · exact hnum _ hlm
    · exact hnum _ le_rfl
    · exact hnum _ hkm
    · exact hnum _ hTm
  -- the four instantiations
  have h1 := hI₁ V [k, (T : V)] m (‖m‖ + 2) N rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h
  have h2 := hI₂ V [m, k, (T : V)] ‖m‖ (‖m‖ + 2) _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h1
  have h3 := hI₃ V [‖m‖, m, k, (T : V)] (‖m‖ * ‖m‖) (‖m‖ + 2) _ rfl hs
    (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h2
  have h4 := hI₄ V [‖m‖ * ‖m‖, ‖m‖, m, k, (T : V)] ((T : V) * (‖m‖ * ‖m‖)) (‖m‖ + 2) _ rfl hs hall h3
  -- the five numeral facts
  have p1 : LenBoxUnbounded TAct ((Sle : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (leFact (binNumeral k) (binNumeral m)) :=
    hle V k m (‖m‖ + 2) hkm (add_le_add le_rfl one_le_two)
  have p2 : LenBoxUnbounded TAct ((Slen : V) * ((‖m‖ + 2) * (‖m‖ + 2)))
      (lengthFact (binNumeral ‖m‖) (binNumeral m)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (mul_le_mul' (add_le_add le_rfl one_le_two)
      (add_le_add le_rfl one_le_two))) (hlen V m hm1)
  -- the two products: numbers below `‖m‖³`, of bit length `O(log ‖m‖)`
  have ht1 : (1 : V) ≤ 3 * ‖‖m‖‖ + 2 := le_trans (by norm_num) le_add_self
  have hll1 : (1 : V) ≤ ‖‖m‖‖ := pos_iff_one_le.mp (length_pos_iff.mpr (lt_of_lt_of_le _root_.zero_lt_one hl1))
  have hty : ‖‖m‖‖ + 1 ≤ 3 * ‖‖m‖‖ + 2 :=
    add_le_add (le_mul_of_one_le_left (by simp) (by norm_num)) one_le_two
  have hty2 : ‖‖m‖ * ‖m‖‖ + 1 ≤ 3 * ‖‖m‖‖ + 2 := by
    calc ‖‖m‖ * ‖m‖‖ + 1 ≤ (‖‖m‖‖ + ‖‖m‖‖) + 1 := add_le_add (length_mul_le _ _) le_rfl
      _ ≤ (‖‖m‖‖ + ‖‖m‖‖ + ‖‖m‖‖) + 2 := add_le_add le_self_add one_le_two
      _ = 3 * ‖‖m‖‖ + 2 := by ring
  have hmulc : (Smul : V) * (3 * ‖‖m‖‖ + 2) ^ 4 ≤ ((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)) := by
    push_cast
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (cube_scale_pow hl1 le_self_add)
  have p3 : LenBoxUnbounded TAct (((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (mulFact ‖m‖ ‖m‖) := by
    refine lenBoxUnbounded_mono_V hmulc (hmul V ‖m‖ ‖m‖ (3 * ‖‖m‖‖ + 2) ht1 hty (length_cube_scale hl1 ?_))
    calc ‖m‖ * ‖m‖ + ‖m‖ + ‖m‖ ≤ ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ :=
          add_le_add (add_le_add hcube hcube1) hcube1
      _ ≤ ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ := le_self_add
      _ = 2 * (2 * (‖m‖ * ‖m‖ * ‖m‖)) := by ring
  have p4 : LenBoxUnbounded TAct (((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)))
      (mulFact (T : V) (‖m‖ * ‖m‖)) := by
    refine lenBoxUnbounded_mono_V hmulc
      (hmul V (T : V) (‖m‖ * ‖m‖) (3 * ‖‖m‖‖ + 2) ht1 hty2 (length_cube_scale hl1 ?_))
    calc (T : V) * (‖m‖ * ‖m‖) + (T : V) + ‖m‖ * ‖m‖
        ≤ ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ :=
          add_le_add (add_le_add hdcube (le_trans hTl hcube1)) hcube
      _ ≤ ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ + ‖m‖ * ‖m‖ * ‖m‖ := le_self_add
      _ = 2 * (2 * (‖m‖ * ‖m‖ * ‖m‖)) := by ring
  have p5 : LenBoxUnbounded TAct ((Sle : V) * ((‖m‖ + 2) * (‖m‖ + 2)))
      (leFact (binNumeral ((T : V) * (‖m‖ * ‖m‖))) (binNumeral k)) :=
    hle V _ k (‖m‖ + 2) hdk (add_le_add (length_monotone hkm) one_le_two)
  -- the five cuts
  have g1 := hM₁ V _ (‖m‖ + 2) _ _ rfl hs hall h4 (by rw [inst_sA1]; exact p1)
  have g2 := hM₂ V _ (‖m‖ + 2) _ _ rfl hs hall g1 (by rw [inst_sA2]; exact p2)
  have g3 := hM₃ V _ (‖m‖ + 2) _ _ rfl hs hall g2 (by rw [inst_sA3]; exact p3)
  have g4 := hM₄ V _ (‖m‖ + 2) _ _ rfl hs hall g3 (by rw [inst_sA4]; exact p4)
  have g5 := hM₅ V _ (‖m‖ + 2) _ _ rfl hs hall g4 (by rw [inst_sA5]; exact p5)
  rw [inst_sR] at g5
  refine lenBoxUnbounded_mono_V ?_ g5
  calc _ ≤ N + (I₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (I₂ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + (I₃ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (I₄ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + (Sle : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + (Slen : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₂ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + ((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₃ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + ((Smul * 5625 : ℕ) : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₄ : V) * ((‖m‖ + 2) * (‖m‖ + 2))
        + (Sle : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (M₅ : V) * ((‖m‖ + 2) * (‖m‖ + 2)) := by gcongr
    _ = _ := by push_cast; ring

end squareBox

section squareTruth

theorem eval_sqR_iff (Q : Semisentence LAct 2) (k t : V) :
    Semiformula.Eval (s := stdReadingV V) ![k, t] Empty.elim (sqR Q) ↔
      ∀ m l a d : V, k ≤ m → l = ‖m‖ → l * l = a → t * a = d → d ≤ k →
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim Q := by
  unfold sqR sq1 sq2 sq3 sqBody sR2 sR3 sR4 sR5 sR sA1 sA2 sA3 sA4 sA5
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
    eval_fact2S, eval_leS, eval_lengthS, eval_eqS, val_mulVarT, Semiterm.val_bvar]
  exact Iff.rfl

theorem eval_pSq_iff (Q : Semisentence LAct 2) (T : ℕ) (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (pSq Q T) ↔
      ∀ m l a d : V, k ≤ m → l = ‖m‖ → l * l = a → (T : V) * a = d → d ≤ k →
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim Q := by
  unfold pSq
  rw [eval_fact2S, val_stdNumA, ← eval_sqR_iff]
  rfl

lemma lMap_swap_sqR (Q : Semisentence LAct 2) :
    Semiformula.lMap swap (sqR Q) = sqR (Semiformula.lMap swap Q) := by
  unfold sqR sq1 sq2 sq3 sqBody sR2 sR3 sR4 sR5 sR sA1 sA2 sA3 sA4 sA5
  simp [lMap_swap_fact2S, lMap_swap_leS, lMap_swap_lengthS, lMap_swap_eqS, lMap_swap_mulVarT]

lemma lMap_swap_pSq (Q : Semisentence LAct 2) (T : ℕ) :
    Semiformula.lMap swap (pSq Q T) = pSq (Semiformula.lMap swap Q) T := by
  unfold pSq
  rw [lMap_swap_fact2S, lMap_swap_sqR, lMap_swap_stdNumA]
  rfl

end squareTruth

/-! ### 3. The four-guard square family of two searchers -/

section pSqSq

/-- **The square window family of a two-searcher cell**, at the constant `T`. -/
noncomputable def pSS (q₁ q₂ : Semisentence LAct 2) (T : ℕ) : Semisentence LAct 1 := pSq (Q4 q₁ q₂) T

/-- **The box of the square family yields the four guards at every pair of the square window**, each at the cost
`S·(‖m‖ + 2)²` beyond the proof of the family — ONE `S` for every constant `T ≥ 1` of the window. -/
def FourBoxesSq (q₁ q₂ : Semisentence LAct 2) (S : ℕ) : Prop :=
  ∀ T : ℕ, 1 ≤ T → ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m N : V), SqWin T k m →
    LenBoxUnbounded TAct N (instB (⌜pSS q₁ q₂ T⌝ : V) k) →
    (LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜q₁⌝ : V) m k) ∧
      LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k)) ∧
    (LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜q₂⌝ : V) m k) ∧
      LenBoxUnbounded TAct (N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k))

theorem exists_fourBoxesSq (q₁ q₂ : Semisentence LAct 2) : ∃ S : ℕ, FourBoxesSq q₁ q₂ S := by
  obtain ⟨S₁, h₁⟩ := exists_sq_box (Q4 q₁ q₂)
  obtain ⟨S₂, h₂⟩ := exists_inst2_and_lin (q₁ ⋏ Semiformula.lMap swap q₁) (q₂ ⋏ Semiformula.lMap swap q₂)
  obtain ⟨S₃, h₃⟩ := exists_inst2_and_lin q₁ (Semiformula.lMap swap q₁)
  obtain ⟨S₄, h₄⟩ := exists_inst2_and_lin q₂ (Semiformula.lMap swap q₂)
  refine ⟨S₁ + S₂ + S₃ + S₄, fun T hT1 V _ _ k m N hwin h ↦ ?_⟩
  obtain ⟨hk, hkm, -, -⟩ := id hwin
  have hs : (1 : V) ≤ ‖m‖ + 2 := le_trans (by norm_num) le_add_self
  have hss : ‖m‖ + 2 ≤ (‖m‖ + 2) * (‖m‖ + 2) := le_mul_of_one_le_right (by simp) hs
  have hnum : ∀ y : V, y ≤ m → termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := fun y hy ↦
    calc termLen LAct (binNumeral y) ≤ 6 * ‖y‖ + 1 := termLen_binNumeral_le_V y
      _ ≤ 6 * (‖m‖ + 2) + (‖m‖ + 2) :=
        add_le_add (mul_le_mul' le_rfl (le_trans (length_monotone hy) le_self_add)) hs
      _ = 7 * (‖m‖ + 2) := by ring
  have hQ : LenBoxUnbounded TAct (N + (S₁ : V) * ((‖m‖ + 2) * (‖m‖ + 2)))
      (inst2 (⌜(q₁ ⋏ Semiformula.lMap swap q₁) ⋏ (q₂ ⋏ Semiformula.lMap swap q₂)⌝ : V) m k) :=
    h₁ T hT1 V k m N hwin h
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

/-- **The cost fits below half the budget in the square window, when the window's constant is at least `18·S`**:
`S·(‖m‖ + 2)² + S·(‖m‖ + 2)² ≤ 18·S·‖m‖² ≤ T·‖m‖² ≤ k`. No power of `‖m‖` is spent on the constant. -/
lemma sq_cost_le {S T : ℕ} (hTS : 18 * S ≤ T) {k m : V} (hwin : SqWin T k m) :
    (S : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2)) ≤ k := by
  obtain ⟨hk, hkm, -, hdk⟩ := hwin
  have hmpos : 0 < m := lt_of_lt_of_le _root_.zero_lt_one (le_trans hk hkm)
  have hl1 : 1 ≤ ‖m‖ := pos_iff_one_le.mp (length_pos_iff.mpr hmpos)
  have hTS' : ((18 * S : ℕ) : V) ≤ (T : V) := Nat.cast_le.mpr hTS
  have h3 : ‖m‖ + 2 ≤ 3 * ‖m‖ := by
    calc ‖m‖ + 2 ≤ ‖m‖ + 2 * ‖m‖ := add_le_add le_rfl (le_mul_of_one_le_right (by simp) hl1)
      _ = 3 * ‖m‖ := by ring
  calc (S : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2))
      ≤ (S : V) * ((3 * ‖m‖) * (3 * ‖m‖)) + (S : V) * ((3 * ‖m‖) * (3 * ‖m‖)) := by gcongr
    _ = ((18 * S : ℕ) : V) * (‖m‖ * ‖m‖) := by push_cast; ring
    _ ≤ (T : V) * (‖m‖ * ‖m‖) := mul_le_mul' hTS' le_rfl
    _ ≤ k := hdk

end pSqSq

/-! ### 4. The Löb premise at half the budget, and the square `family_found` -/

section squareLoeb

/-- The square window from the slack: the threshold `T + 1 ≤ ‖k‖` gives `T ≤ ‖m‖`. -/
lemma sqWin_of {T : ℕ} {k m N : V} (hk : 1 ≤ k) (hkm : k ≤ m) (hfit : HalfFits (T + 1) k N)
    (hd : (T : V) * (‖m‖ * ‖m‖) ≤ k) : SqWin T k m :=
  ⟨hk, hkm, le_trans (le_trans (Nat.cast_le.mpr (Nat.le_succ T)) hfit.2) (length_monotone hkm), hd⟩

/-- **The four guards within the SMALL budget `k`**, from a proof of the square family that leaves half the
budget. -/
theorem fourBoxesSq_lenBox {q₁ q₂ : Semisentence LAct 2} {S T : ℕ} (hS : FourBoxesSq q₁ q₂ S) (hT1 : 1 ≤ T)
    (hTS : 18 * S ≤ T) {k m N : V} (hwin : SqWin T k m) (hfit : N + N ≤ k)
    (h : LenBoxUnbounded TAct N (instB (⌜pSS q₁ q₂ T⌝ : V) k)) :
    (LenBox TAct k (inst2 (⌜q₁⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k)) ∧
    (LenBox TAct k (inst2 (⌜q₂⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k)) := by
  have hle : N + (S : V) * ((‖m‖ + 2) * (‖m‖ + 2)) ≤ k := half_add hfit (sq_cost_le hTS hwin)
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hS T hT1 V k m N hwin h
  exact ⟨⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b1),
      (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b2)⟩,
    ⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b3),
      (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b4)⟩⟩

/-- **The Löb premise of the square family, from one semantic fact**: whenever the four guards at a pair `(m, k)`
of the square window are provable within the SMALL budget `k`, the four are TRUE in the standard reading. The
threshold `T + 1 ≤ ‖k‖` of the slack gives `T ≤ ‖m‖`. -/
theorem loebSoundOn_pSq_of (q₁ q₂ : Semisentence LAct 2) {S T : ℕ} (hS : FourBoxesSq q₁ q₂ S) (hT1 : 1 ≤ T)
    (hTS : 18 * S ≤ T)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m : V), SqWin T k m →
      LenBox TAct k (inst2 (⌜q₁⌝ : V) m k) → LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k) →
      LenBox TAct k (inst2 (⌜q₂⌝ : V) m k) → LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k) →
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₂))) :
    LoebSoundOn (pSS q₁ q₂ T) (fun _ _ _ k N ↦ HalfFits (T + 1) k N) := by
  intro V _ _ k N hfit hp
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have hk := one_le_of_halfFits hfit
  have key : ∀ m : V, k ≤ m → (T : V) * (‖m‖ * ‖m‖) ≤ k →
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₂)) := fun m hkm hd ↦ by
    have hwin : SqWin T k m := sqWin_of hk hkm hfit hd
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := fourBoxesSq_lenBox hS hT1 hTS hwin hfit.1 hp
    exact h V k m hwin b1 b2 b3 b4
  constructor
  · rw [← stdReadingV_eq_stdReading]
    unfold pSS
    rw [eval_pSq_iff]
    intro m l a d hkm hl ha hd hdk
    subst hl; subst ha; subst hd
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := key m hkm hdk
    unfold Q4
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    exact ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩
  · rw [eval_swappedReading, ← stdReadingV_eq_stdReading]
    unfold pSS
    rw [lMap_swap_pSq, eval_pSq_iff]
    intro m l a d hkm hl ha hd hdk
    subst hl; subst ha; subst hd
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := key m hkm hdk
    unfold Q4
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, lMap_swap_swap]
    exact ⟨⟨t2, t1⟩, ⟨t4, t3⟩⟩

/-- **The four guards of every pair of the SQUARE window are found within the SMALL budget**, for all large
`k : ℕ`: every `m ≥ k` whose bit length satisfies `T·(size m)² ≤ k`. -/
theorem found_pSq (q₁ q₂ : Semisentence LAct 2) {S T : ℕ} (hS : FourBoxesSq q₁ q₂ S) (hT1 : 1 ≤ T)
    (hTS : 18 * S ≤ T) (hs : LoebSoundOn (pSS q₁ q₂ T) (fun _ _ _ k N ↦ HalfFits (T + 1) k N)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → T * Nat.size m ^ 2 ≤ k →
      (LenBox TAct k (inst2 (⌜q₁⌝ : ℕ) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : ℕ) m k)) ∧
      (LenBox TAct k (inst2 (⌜q₂⌝ : ℕ) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : ℕ) m k)) := by
  obtain ⟨k₀, hf⟩ := family_found_on (pSS q₁ q₂ T) boundedInnerNec_sixteen (eventuallyFits_half (T + 1)) hs
  refine ⟨k₀, fun k hk m hkm hpow ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hk1 : 1 = k ∨ 1 < k := by omega
  have hkm' : k = m ∨ k < m := by omega
  have e : T * (Nat.size m * Nat.size m) = T * Nat.size m ^ 2 := by ring
  have hp2 : T * (Nat.size m * Nat.size m) = k ∨ T * (Nat.size m * Nat.size m) < k := by
    rw [e]; exact Nat.eq_or_lt_of_le hpow
  obtain ⟨N, hfit, hp⟩ := hf k hk
  have hwin : SqWin (V := ℕ) T k m := sqWin_of (V := ℕ) (le_def.mpr hk1) (le_def.mpr hkm') hfit (by
    rw [← size_eq_length, natCast_nat]
    exact le_def.mpr hp2)
  exact fourBoxesSq_lenBox (V := ℕ) hS hT1 hTS hwin hfit.1 hp

end squareLoeb

end ArithS
