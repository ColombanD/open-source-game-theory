import ArithS.Cells.WideBudget
import ArithS.Cells.DupocTwoBudget

/-!
# ArithS.Cells.DupocWideBudget — DupocBot `k` × DupocBot `m` = `(C, C)` whenever `‖m‖⁵ ≤ k ≤ m` (2026-11-30)

The two-budget cell on the WIDE window: for all large `k` and EVERY `m ≥ k` whose bit length satisfies
`(size m)⁵ ≤ k` — every `m` up to about `2^(k^(1/5))`, one threshold for all of them — the engine's `DupocBot k` and
`DupocBot m` cooperate with each other, and `CupodBot k` and `CupodBot m` defect against each other. Unconditional;
on the engine's own codes; necessitation unchanged. It contains the factor-two window of `Cells/DupocTwoBudget`
(for large `k`, `m ≤ 2k` gives `(size m)⁵ ≤ k`) and reaches budgets exponentially far apart.

The guards, their instance equations and truth equations, and `DuKM_plays_V` are `Cells/DupocTwoBudget`'s,
unchanged: they speak of a pair `(m, k)`, not of a window. Only the family changes — `WideBudget.pWW'` instead of
`TwoBudget.pWW` — and with it the slack of the Löb premise (half the budget, `Assembly/FamilyPoly.HalfFits`).

**Why the fifth power.** After the box, a searcher pays for the numerals of `m`: instantiations and cuts linear in
`‖m‖`, comparisons and the bit length cubic, the three products quartic in the scale. The total is `S·(‖m‖ + 2)⁴`
with a constant `S` that depends on the family — which the window, a formula of the family, cannot mention. One
more power of `‖m‖` absorbs it: `2·S·(‖m‖ + 2)⁴ ≤ ‖m‖⁵ ≤ k` once `‖m‖ ≥ 162·S`, and `‖m‖ ≥ ‖k‖`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

/-- **The two-budget cells on the wide window, packaged**: for all large `k` and EVERY `m ≥ k` with
`(size m)⁵ ≤ k`, the engine's `DupocBot k` and `DupocBot m` cooperate with each other, and `CupodBot k` and
`CupodBot m` defect against each other (fuel 2). -/
theorem loeb_DupocBot_wideBudget_core :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → Nat.size m ^ 5 ≤ k →
      (EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) 0 ∧
        EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) 0) ∧
      (EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) 1 ∧
        EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) 1) := by
  obtain ⟨S, hS⟩ := exists_fourBoxesWide qDuKM qDuMK
  have hs := loebSoundOn_pWide_of qDuKM qDuMK hS fun V _ _ k m hwin h1 h2 h3 h4 ↦ by
    obtain ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩ := DuKM_plays_V hwin.2.1 h1 h2 h3 h4
    rw [eval_qDuKM_iff, eval_qDuKMT_iff, eval_qDuMK_iff, eval_qDuMKT_iff]
    exact ⟨⟨⟨2, e3⟩, ⟨2, e4⟩⟩, ⟨⟨2, e1⟩, ⟨2, e2⟩⟩⟩
  obtain ⟨k₀, hf⟩ := found_pWide qDuKM qDuMK hS hs
  refine ⟨k₀, fun k hk m hkm hpow ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hkm' : k = m ∨ k < m := by omega
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hf k hk m hkm hpow
  have h := DuKM_plays_V (V := ℕ) (le_def.mpr hkm') h1 h2 h3 h4
  rw [progCode_DupocBot_SV, progCode_DupocBot_SV, progCode_CupodBot_SV, progCode_CupodBot_SV]
  exact h

/-- **DupocBot `k` × DupocBot `m` is `(C, C)` in PA-`S'`** for all large `k` and every `m ≥ k` with
`(size m)⁵ ≤ k`, unconditional, on the engine's own codes: two budgets up to exponentially far apart. -/
theorem loeb_DupocBot_vs_DupocBot_wideBudget :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → Nat.size m ^ 5 ≤ k →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .C) := by
  obtain ⟨k₀, h⟩ := loeb_DupocBot_wideBudget_core
  exact ⟨k₀, fun k hk m hkm hp ↦ (h k hk m hkm hp).1⟩

/-- **CupodBot `k` × CupodBot `m` is `(D, D)` in PA-`S'`** on the same wide window (the τ half). -/
theorem loeb_CupodBot_vs_CupodBot_wideBudget :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → Nat.size m ^ 5 ≤ k →
      EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) (actCode .D) := by
  obtain ⟨k₀, h⟩ := loeb_DupocBot_wideBudget_core
  exact ⟨k₀, fun k hk m hkm hp ↦ (h k hk m hkm hp).2⟩

end ArithS
