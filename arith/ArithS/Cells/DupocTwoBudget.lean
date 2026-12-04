import ArithS.Cells.TwoBudget

/-!
# ArithS.Cells.DupocTwoBudget — DupocBot `k` × DupocBot `m` = `(C, C)` for `k ≤ m ≤ 2k` (2026-11-29)

The first cell at two INDEPENDENT budgets: for all large `k` and EVERY `m` with `k ≤ m ≤ 2k` (one threshold
for all of them), the engine's `DupocBot k` and `DupocBot m` cooperate with each other, and `CupodBot k` and
`CupodBot m` defect against each other. Unconditional; on the engine's own codes; necessitation unchanged.
`Cells/DupocDouble` (`m = 2k`) is the right edge of the window, `Cells/DupocEngine` (`m = k`) the left one.

**The argument.** Write `A = DupocBot k` (small), `B = DupocBot m` (big), `G_A` = "`B` plays C against `A`" (what
`A` searches for, within `k`), `G_B` = "`A` plays C against `B`" (what `B` searches for, within `m`). The family
is `P(k) := ∀ m, k ≤ m ≤ 2k → G_A ∧ G_B` (and the transposed copies). Its Löb premise, at the SMALL budget:
from a proof of `P(k)` with the slack to spare, every pair of the window gets its two guards within `k`
(`TwoBudget.fourBoxes_lenBox`); `A` finds `G_A` within `k` and cooperates; `B` finds `G_B` within `k ≤ m` (the box
is monotone in its budget) and cooperates; so both guards are true, for every `m` of the window: `P(k)`.
`family_found_poly` then finds the proof, and the same instantiation at `ℕ` gives the cell (`found_pWW`).

1. The guards `qDuKM` (of `A`) and `qDuMK` (of `B`) on the renamed one-variable descriptions
   (`ren 1 (TS gDu 0)` at `k`, `ren 0 (TS gDu 0)` at `m`), the four instance equations and truth equations.
2. `DuKM_plays_V`, `loeb_DupocBot_twoBudget_core`, and the headlines `loeb_DupocBot_vs_DupocBot_twoBudget`,
   `loeb_CupodBot_vs_CupodBot_twoBudget`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The two guards -/

section guards

/-- The SMALL player's guard: "`DupocBot m` plays C against `DupocBot k`" (me-triple at `#1` = `k`, opp-triple at
`#0` = `m`). -/
noncomputable def qDuKM : Semisentence LAct 2 :=
  qT2 gDu (ren 1 (TS gDu 0)) (uS gDu 0) (wS gDu 0) (ren 0 (TS gDu 0)) (uS gDu 0) (wS gDu 0)

/-- The BIG player's guard: "`DupocBot k` plays C against `DupocBot m`". -/
noncomputable def qDuMK : Semisentence LAct 2 :=
  qT2 gDu (ren 0 (TS gDu 0)) (uS gDu 0) (wS gDu 0) (ren 1 (TS gDu 0)) (uS gDu 0) (wS gDu 0)

lemma qDuKM_swap :
    Semiformula.lMap swap qDuKM =
      qT2 gCu (ren 1 (Semiterm.lMap swap (TS gDu 0))) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0))
        (ren 0 (Semiterm.lMap swap (TS gDu 0))) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0)) := by
  unfold qDuKM
  rw [lMap_swap_qT2, lMap_swap_gDu, lMap_swap_ren, lMap_swap_ren]

lemma qDuMK_swap :
    Semiformula.lMap swap qDuMK =
      qT2 gCu (ren 0 (Semiterm.lMap swap (TS gDu 0))) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0))
        (ren 1 (Semiterm.lMap swap (TS gDu 0))) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0)) := by
  unfold qDuMK
  rw [lMap_swap_qT2, lMap_swap_gDu, lMap_swap_ren, lMap_swap_ren]

/-! #### The description hypotheses at the two variables -/

lemma hX_k (m k : V) :
    termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V))
      (⌜(Rew.emb (ren 1 (TS gDu 0)) : SyntacticSemiterm LAct 2)⌝ : V) = codeTerm (canonical (SV gDu 0 k)) := by
  rw [termSubst_ren_one]; exact hX_SV gDu 0 (Or.inl rfl) k

lemma hX_m (m k : V) :
    termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V))
      (⌜(Rew.emb (ren 0 (TS gDu 0)) : SyntacticSemiterm LAct 2)⌝ : V) = codeTerm (canonical (SV gDu 0 m)) := by
  rw [termSubst_ren_zero]; exact hX_SV gDu 0 (Or.inl rfl) m

/-! #### The four instance equations -/

/-- The small Dupoc's guard code against the big one is the `(m, k)`-instance of `⌜qDuKM⌝`. -/
theorem guardCode_DuKM (m k : V) :
    guardCode (⌜gDu⌝ : V) (SV gDu 0 k) (SV gDu 0 m) = inst2 (⌜qDuKM⌝ : V) m k :=
  guardCode_qT2_eq_inst2 gDu m k _ _ _ _ _ _ (hX_k m k) (hU_SV gDu 0 (Or.inl rfl) k) (hW_SV gDu 0 (Or.inl rfl) k)
    (hX_m m k) (hU_SV gDu 0 (Or.inl rfl) m) (hW_SV gDu 0 (Or.inl rfl) m)

/-- The big Dupoc's guard code against the small one is the `(m, k)`-instance of `⌜qDuMK⌝`. -/
theorem guardCode_DuMK (m k : V) :
    guardCode (⌜gDu⌝ : V) (SV gDu 0 m) (SV gDu 0 k) = inst2 (⌜qDuMK⌝ : V) m k :=
  guardCode_qT2_eq_inst2 gDu m k _ _ _ _ _ _ (hX_m m k) (hU_SV gDu 0 (Or.inl rfl) m) (hW_SV gDu 0 (Or.inl rfl) m)
    (hX_k m k) (hU_SV gDu 0 (Or.inl rfl) k) (hW_SV gDu 0 (Or.inl rfl) k)

/-- The transposed equation: the small Cupod's guard code against the big one. -/
theorem guardCode_DuKMT (m k : V) :
    guardCode (⌜gCu⌝ : V) (SV gCu 1 k) (SV gCu 1 m) = inst2 (⌜Semiformula.lMap swap qDuKM⌝ : V) m k := by
  have := guardCode_qT2_swap_eq_inst2 gDu m k _ _ _ _ _ _ (hX_k m k) (hU_SV gDu 0 (Or.inl rfl) k)
    (hW_SV gDu 0 (Or.inl rfl) k) (hX_m m k) (hU_SV gDu 0 (Or.inl rfl) m) (hW_SV gDu 0 (Or.inl rfl) m)
  rwa [transposeCode_SV gDu 0 (Or.inl rfl), transposeCode_SV gDu 0 (Or.inl rfl), lMap_swap_gDu] at this

/-- The transposed equation: the big Cupod's guard code against the small one. -/
theorem guardCode_DuMKT (m k : V) :
    guardCode (⌜gCu⌝ : V) (SV gCu 1 m) (SV gCu 1 k) = inst2 (⌜Semiformula.lMap swap qDuMK⌝ : V) m k := by
  have := guardCode_qT2_swap_eq_inst2 gDu m k _ _ _ _ _ _ (hX_m m k) (hU_SV gDu 0 (Or.inl rfl) m)
    (hW_SV gDu 0 (Or.inl rfl) m) (hX_k m k) (hU_SV gDu 0 (Or.inl rfl) k) (hW_SV gDu 0 (Or.inl rfl) k)
  rwa [transposeCode_SV gDu 0 (Or.inl rfl), transposeCode_SV gDu 0 (Or.inl rfl), lMap_swap_gDu] at this

/-! #### The descriptions, on values -/

lemma desc_k (m k : V) :
    revalue ((uS gDu 0).val (s := stdReadingV V) ![] Empty.elim) ((wS gDu 0).val (s := stdReadingV V) ![] Empty.elim)
      ((ren 1 (TS gDu 0)).val (s := stdReadingV V) ![m, k] Empty.elim) = SV gDu 0 k := by
  rw [val_ren]; exact desc_SV gDu 0 (Or.inl rfl) k

lemma desc_m (m k : V) :
    revalue ((uS gDu 0).val (s := stdReadingV V) ![] Empty.elim) ((wS gDu 0).val (s := stdReadingV V) ![] Empty.elim)
      ((ren 0 (TS gDu 0)).val (s := stdReadingV V) ![m, k] Empty.elim) = SV gDu 0 m := by
  rw [val_ren]; exact desc_SV gDu 0 (Or.inl rfl) m

lemma descT_k (m k : V) :
    revalue ((Semiterm.lMap swap (uS gDu 0)).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap (wS gDu 0)).val (s := stdReadingV V) ![] Empty.elim)
      ((ren 1 (Semiterm.lMap swap (TS gDu 0))).val (s := stdReadingV V) ![m, k] Empty.elim) = SV gCu 1 k := by
  rw [val_ren]; exact desc_DuT k

lemma descT_m (m k : V) :
    revalue ((Semiterm.lMap swap (uS gDu 0)).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap (wS gDu 0)).val (s := stdReadingV V) ![] Empty.elim)
      ((ren 0 (Semiterm.lMap swap (TS gDu 0))).val (s := stdReadingV V) ![m, k] Empty.elim) = SV gCu 1 m := by
  rw [val_ren]; exact desc_DuT m

/-! #### The four truth equations -/

/-- `qDuKM(m, k)` in the standard reading: `DupocBot m` plays C against `DupocBot k`. -/
theorem eval_qDuKM_iff (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim qDuKM ↔
      ∃ n, EvalGraph n (SV gDu 0 m) (SV gDu 0 k) (SV gDu 0 m) 0 := by
  rw [qDuKM, eval_qT2_plays_opp_self .C _ _ _ _ _ _ ![m, k] (desc_k m k) (desc_m m k), actCode_C_cast]

/-- `qDuMK(m, k)` in the standard reading: `DupocBot k` plays C against `DupocBot m`. -/
theorem eval_qDuMK_iff (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim qDuMK ↔
      ∃ n, EvalGraph n (SV gDu 0 k) (SV gDu 0 m) (SV gDu 0 k) 0 := by
  rw [qDuMK, eval_qT2_plays_opp_self .C _ _ _ _ _ _ ![m, k] (desc_m m k) (desc_k m k), actCode_C_cast]

/-- `τ qDuKM (m, k)` in the standard reading: `CupodBot m` plays D against `CupodBot k`. -/
theorem eval_qDuKMT_iff (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap qDuKM) ↔
      ∃ n, EvalGraph n (SV gCu 1 m) (SV gCu 1 k) (SV gCu 1 m) 1 := by
  rw [qDuKM_swap, eval_qT2_plays_opp_self .D _ _ _ _ _ _ ![m, k] (descT_k m k) (descT_m m k), actCode_D_cast]

/-- `τ qDuMK (m, k)` in the standard reading: `CupodBot k` plays D against `CupodBot m`. -/
theorem eval_qDuMKT_iff (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap qDuMK) ↔
      ∃ n, EvalGraph n (SV gCu 1 k) (SV gCu 1 m) (SV gCu 1 k) 1 := by
  rw [qDuMK_swap, eval_qT2_plays_opp_self .D _ _ _ _ _ _ ![m, k] (descT_m m k) (descT_k m k), actCode_D_cast]

end guards

/-! ### 2. The cell -/

section cell

/-- **The four searchers commit** (fuel 2), in every model: given the four guards within the SMALL budget `k`,
`DupocBot k` and `DupocBot m` cooperate with each other, `CupodBot k` and `CupodBot m` defect against each
other. The big players search at `m ≥ k`: the box is monotone in its budget. -/
theorem DuKM_plays_V {k m : V} (hkm : k ≤ m)
    (h1 : LenBox TAct k (inst2 (⌜qDuKM⌝ : V) m k))
    (h2 : LenBox TAct k (inst2 (⌜Semiformula.lMap swap qDuKM⌝ : V) m k))
    (h3 : LenBox TAct k (inst2 (⌜qDuMK⌝ : V) m k))
    (h4 : LenBox TAct k (inst2 (⌜Semiformula.lMap swap qDuMK⌝ : V) m k)) :
    (EvalGraph 2 (SV gDu 0 k) (SV gDu 0 m) (SV gDu 0 k) 0 ∧
      EvalGraph 2 (SV gDu 0 m) (SV gDu 0 k) (SV gDu 0 m) 0) ∧
    (EvalGraph 2 (SV gCu 1 k) (SV gCu 1 m) (SV gCu 1 k) 1 ∧
      EvalGraph 2 (SV gCu 1 m) (SV gCu 1 k) (SV gCu 1 m) 1) := by
  rw [← guardCode_DuKM] at h1
  rw [← guardCode_DuKMT] at h2
  rw [← guardCode_DuMK] at h3
  rw [← guardCode_DuMKT] at h4
  have e1 := SV_search_V gDu 0 k (SV gDu 0 m) h1
  have e2 := SV_search_V gCu 1 k (SV gCu 1 m) h2
  have e3 := SV_search_V gDu 0 m (SV gDu 0 k) (lenBox_mono_V hkm h3)
  have e4 := SV_search_V gCu 1 m (SV gCu 1 k) (lenBox_mono_V hkm h4)
  rw [Nat.cast_zero] at e1 e3
  rw [Nat.cast_one] at e2 e4
  exact ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩

/-- **The two-budget cells, packaged**: for all large `k` and EVERY `m` with `k ≤ m ≤ 2k`, the engine's
`DupocBot k` and `DupocBot m` cooperate with each other, and `CupodBot k` and `CupodBot m` defect against each
other (fuel 2). -/
theorem loeb_DupocBot_twoBudget_core :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → m ≤ 2 * k →
      (EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) 0 ∧
        EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) 0) ∧
      (EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) 1 ∧
        EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) 1) := by
  obtain ⟨S, hS⟩ := exists_fourBoxes qDuKM qDuMK
  have hs : LoebSoundPoly (pWW qDuKM qDuMK) (S + 1) 3 :=
    loebSoundPoly_pWW_of qDuKM qDuMK hS fun V _ _ k m _ hkm _ h1 h2 h3 h4 ↦ by
      obtain ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩ := DuKM_plays_V hkm h1 h2 h3 h4
      rw [eval_qDuKM_iff, eval_qDuKMT_iff, eval_qDuMK_iff, eval_qDuMKT_iff]
      exact ⟨⟨⟨2, e3⟩, ⟨2, e4⟩⟩, ⟨⟨2, e1⟩, ⟨2, e2⟩⟩⟩
  obtain ⟨k₀, hf⟩ := found_pWW qDuKM qDuMK hS hs
  refine ⟨k₀, fun k hk m hkm hmk ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hkm' : k = m ∨ k < m := by omega
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hf k hk m hkm hmk
  have h := DuKM_plays_V (V := ℕ) (le_def.mpr hkm') h1 h2 h3 h4
  rw [progCode_DupocBot_SV, progCode_DupocBot_SV, progCode_CupodBot_SV, progCode_CupodBot_SV]
  exact h

/-- **DupocBot `k` × DupocBot `m` is `(C, C)` in PA-`S'`**, for all large `k` and every `m` with `k ≤ m ≤ 2k`,
unconditional, on the engine's own codes: two INDEPENDENT budgets within a factor two of each other. -/
theorem loeb_DupocBot_vs_DupocBot_twoBudget :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → m ≤ 2 * k →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .C) := by
  obtain ⟨k₀, h⟩ := loeb_DupocBot_twoBudget_core
  exact ⟨k₀, fun k hk m hkm hmk ↦ (h k hk m hkm hmk).1⟩

/-- **CupodBot `k` × CupodBot `m` is `(D, D)` in PA-`S'`**, for all large `k` and every `m` with `k ≤ m ≤ 2k`
(the τ half of `loeb_DupocBot_vs_DupocBot_twoBudget`). -/
theorem loeb_CupodBot_vs_CupodBot_twoBudget :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → m ≤ 2 * k →
      EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) (actCode .D) := by
  obtain ⟨k₀, h⟩ := loeb_DupocBot_twoBudget_core
  exact ⟨k₀, fun k hk m hkm hmk ↦ (h k hk m hkm hmk).2⟩

end cell

end ArithS
