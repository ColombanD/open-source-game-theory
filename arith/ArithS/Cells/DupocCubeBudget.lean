import ArithS.Cells.CubeBudget
import ArithS.Cells.DupocTwoBudget

/-!
# ArithS.Cells.DupocCubeBudget — DupocBot `k` × DupocBot `m` = `(C, C)` whenever `‖m‖³ ≤ k ≤ m` (2026-11-30)

The two-budget cell on the CUBE window: for all large `k` and EVERY `m ≥ k` whose bit length satisfies
`(size m)³ ≤ k` — every `m` up to about `2^(k^(1/3))`, one threshold for all of them — the engine's `DupocBot k` and
`DupocBot m` cooperate with each other, and `CupodBot k` and `CupodBot m` defect against each other. Unconditional;
on the engine's own codes; necessitation unchanged. It contains the wide window of `Cells/DupocWideBudget`
(`(size m)⁵ ≤ k`), which is kept as the step it was.

The guards, their instance equations and truth equations, and `DuKM_plays_V` are `Cells/DupocTwoBudget`'s,
unchanged. Only the family changes — `CubeBudget.pCC` instead of `WideBudget.pWW'`.

**Why the cube.** After the box, a searcher pays for the numerals of `m`: instantiations and cuts linear in `‖m‖`,
the two comparisons and the bit length QUADRATIC (`Cells/QuadCompare`, `Cells/QuadLength` — they were cubic), the
two products negligible (numbers of bit length `O(log ‖m‖)`; they were bounded quartically). The total is
`S·(‖m‖ + 2)²` with a constant `S` the window cannot mention; one more power of `‖m‖` absorbs it:
`2·S·(‖m‖ + 2)² ≤ ‖m‖³ ≤ k` once `‖m‖ ≥ 18·S`. The square is the floor of the method: a bit recursion on a
numeral of `‖m‖` bits has `‖m‖` steps, each writing a formula of about `‖m‖` symbols.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

/-- **The two-budget cells on the cube window, packaged**: for all large `k` and EVERY `m ≥ k` with
`(size m)³ ≤ k`, the engine's `DupocBot k` and `DupocBot m` cooperate with each other, and `CupodBot k` and
`CupodBot m` defect against each other (fuel 2). -/
theorem loeb_DupocBot_cubeBudget_core :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → Nat.size m ^ 3 ≤ k →
      (EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) 0 ∧
        EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) 0) ∧
      (EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) 1 ∧
        EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) 1) := by
  obtain ⟨S, hS⟩ := exists_fourBoxesCube qDuKM qDuMK
  have hs := loebSoundOn_pCube_of qDuKM qDuMK hS fun V _ _ k m hwin h1 h2 h3 h4 ↦ by
    obtain ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩ := DuKM_plays_V hwin.2.1 h1 h2 h3 h4
    rw [eval_qDuKM_iff, eval_qDuKMT_iff, eval_qDuMK_iff, eval_qDuMKT_iff]
    exact ⟨⟨⟨2, e3⟩, ⟨2, e4⟩⟩, ⟨⟨2, e1⟩, ⟨2, e2⟩⟩⟩
  obtain ⟨k₀, hf⟩ := found_pCube qDuKM qDuMK hS hs
  refine ⟨k₀, fun k hk m hkm hpow ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hkm' : k = m ∨ k < m := by omega
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hf k hk m hkm hpow
  have h := DuKM_plays_V (V := ℕ) (le_def.mpr hkm') h1 h2 h3 h4
  rw [progCode_DupocBot_SV, progCode_DupocBot_SV, progCode_CupodBot_SV, progCode_CupodBot_SV]
  exact h

/-- **DupocBot `k` × DupocBot `m` is `(C, C)` in PA-`S'`** for all large `k` and every `m ≥ k` with
`(size m)³ ≤ k`, unconditional, on the engine's own codes. -/
theorem loeb_DupocBot_vs_DupocBot_cubeBudget :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → Nat.size m ^ 3 ≤ k →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .C) := by
  obtain ⟨k₀, h⟩ := loeb_DupocBot_cubeBudget_core
  exact ⟨k₀, fun k hk m hkm hp ↦ (h k hk m hkm hp).1⟩

/-- **CupodBot `k` × CupodBot `m` is `(D, D)` in PA-`S'`** on the same cube window (the τ half). -/
theorem loeb_CupodBot_vs_CupodBot_cubeBudget :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → Nat.size m ^ 3 ≤ k →
      EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) (actCode .D) := by
  obtain ⟨k₀, h⟩ := loeb_DupocBot_cubeBudget_core
  exact ⟨k₀, fun k hk m hkm hp ↦ (h k hk m hkm hp).2⟩

end ArithS
