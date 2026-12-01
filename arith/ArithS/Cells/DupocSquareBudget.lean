import ArithS.Cells.SquareBudget
import ArithS.Cells.DupocTwoBudget

/-!
# ArithS.Cells.DupocSquareBudget — DupocBot `k` × DupocBot `m` = `(C, C)` whenever `T·‖m‖² ≤ k ≤ m` (2026-11-30)

The two-budget cell on the SQUARE window: there is a standard constant `T` such that, for all large `k` and EVERY
`m ≥ k` whose bit length satisfies `T·(size m)² ≤ k` — every `m` up to about `2^√(k/T)`, one threshold for all of
them — the engine's `DupocBot k` and `DupocBot m` cooperate with each other, and `CupodBot k` and `CupodBot m`
defect against each other. Unconditional; on the engine's own codes; necessitation unchanged. For large `k` it
contains the cube window of `Cells/DupocCubeBudget` (`T ≤ size m` then), which is kept as the step it was.

The guards, their instance equations and truth equations, and `DuKM_plays_V` are `Cells/DupocTwoBudget`'s,
unchanged. Only the family changes — `SquareBudget.pSS … T` — and the order of the choices: the cost constant `S`
of the family first, for every `T` at once; then `T := 18·S + 1`.

`T` is EXISTENTIAL, like every threshold here (it carries the constants of the numeral provers): never quote it.
The square is the floor of the method (`docs/notes/TWO_BUDGETS.md` §3).
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

/-- **The two-budget cells on the square window, packaged**: a standard `T`, and for all large `k` and EVERY
`m ≥ k` with `T·(size m)² ≤ k`, the engine's `DupocBot k` and `DupocBot m` cooperate with each other, and
`CupodBot k` and `CupodBot m` defect against each other (fuel 2). -/
theorem loeb_DupocBot_squareBudget_core :
    ∃ T k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → T * Nat.size m ^ 2 ≤ k →
      (EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) 0 ∧
        EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) 0) ∧
      (EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) 1 ∧
        EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) 1) := by
  -- the cost constant first, for every constant of the window; then the constant of the window
  obtain ⟨S, hS⟩ := exists_fourBoxesSq qDuKM qDuMK
  have hT1 : 1 ≤ 18 * S + 1 := Nat.le_add_left 1 _
  have hTS : 18 * S ≤ 18 * S + 1 := Nat.le_succ _
  have hs := loebSoundOn_pSq_of qDuKM qDuMK hS hT1 hTS fun V _ _ k m hwin h1 h2 h3 h4 ↦ by
    obtain ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩ := DuKM_plays_V hwin.2.1 h1 h2 h3 h4
    rw [eval_qDuKM_iff, eval_qDuKMT_iff, eval_qDuMK_iff, eval_qDuMKT_iff]
    exact ⟨⟨⟨2, e3⟩, ⟨2, e4⟩⟩, ⟨⟨2, e1⟩, ⟨2, e2⟩⟩⟩
  obtain ⟨k₀, hf⟩ := found_pSq qDuKM qDuMK hS hT1 hTS hs
  refine ⟨18 * S + 1, k₀, fun k hk m hkm hpow ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hkm' : k = m ∨ k < m := by omega
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hf k hk m hkm hpow
  have h := DuKM_plays_V (V := ℕ) (le_def.mpr hkm') h1 h2 h3 h4
  rw [progCode_DupocBot_SV, progCode_DupocBot_SV, progCode_CupodBot_SV, progCode_CupodBot_SV]
  exact h

/-- **DupocBot `k` × DupocBot `m` is `(C, C)` in PA-`S'`** for all large `k` and every `m ≥ k` with
`T·(size m)² ≤ k`, for one standard `T`; unconditional, on the engine's own codes. -/
theorem loeb_DupocBot_vs_DupocBot_squareBudget :
    ∃ T k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → T * Nat.size m ^ 2 ≤ k →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .C) := by
  obtain ⟨T, k₀, h⟩ := loeb_DupocBot_squareBudget_core
  exact ⟨T, k₀, fun k hk m hkm hp ↦ (h k hk m hkm hp).1⟩

/-- **CupodBot `k` × CupodBot `m` is `(D, D)` in PA-`S'`** on the same square window (the τ half). -/
theorem loeb_CupodBot_vs_CupodBot_squareBudget :
    ∃ T k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → T * Nat.size m ^ 2 ≤ k →
      EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) (actCode .D) := by
  obtain ⟨T, k₀, h⟩ := loeb_DupocBot_squareBudget_core
  exact ⟨T, k₀, fun k hk m hkm hp ↦ (h k hk m hkm hp).2⟩

end ArithS
