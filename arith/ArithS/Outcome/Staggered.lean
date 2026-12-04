import ArithS.Outcome.Spec
import ArithS.Cells.DupocDouble
import ArithS.Cells.DupocTwoBudget
import ArithS.Cells.DupocWideBudget
import ArithS.Cells.DupocCubeBudget
import ArithS.Cells.DupocSquareBudget
import ArithS.Cells.DupocRegimes
import ArithS.Cells.DupocCupodFar

/-!
# ArithS.Outcome.Staggered — outcomes at two DIFFERENT budgets (2026-11-27 … 2026-11-30)

The matrix (`Outcome/Matrix/`) states every cell at one SHARED budget: both players are functions of the
same `k`. `OutcomeSpecA` itself does not require that — `L R : ℕ → ℕ` are arbitrary budget-indexed codes — so
a pair at two budgets is the same template with a staggered lambda, exactly as on the engine side.

These theorems are NOT cells: they are outside `Outcome/Matrix/`, untagged, and named `staggered_…`, so the
census (`Outcome/Check.lean`) and the exporter ignore them. The ledger is unchanged.

* `staggered_DupocBot_vs_DupocBot_double`: `DupocBot k × DupocBot (2k) = (C, C)` for all large `k`.
* `staggered_CupodBot_vs_CupodBot_double`: `CupodBot k × CupodBot (2k) = (D, D)` for all large `k`.
* `staggered_DupocBot_vs_DupocBot_window`: `DupocBot k × DupocBot (f k) = (C, C)` for all large `k`, for EVERY
  stagger `f` with `k ≤ f k ≤ 2k` — two independent budgets within a factor two (`f k = k + 1`, `k + 17`,
  `2k − 1`, …; one threshold serves them all). `staggered_DupocBot_window_vs_DupocBot` is the same pair in the
  other order, `staggered_CupodBot_vs_CupodBot_window` the transposed pair, `(D, D)`.

* `staggered_DupocBot_vs_DupocBot_wide`: the same for EVERY stagger `f` with `k ≤ f k` and `(size (f k))⁵ ≤ k`
  — budgets up to exponentially far apart (`f k = k²`, `k¹⁰⁰`, `2^⌊k^(1/5)⌋ − 1`, …). The factor-two window is
  contained in it for large `k`. `staggered_DupocBot_wide_vs_DupocBot` and `staggered_CupodBot_vs_CupodBot_wide`
  as above.

* `staggered_DupocBot_vs_DupocBot_cube`: the same for EVERY stagger `f` with `k ≤ f k` and `(size (f k))³ ≤ k`
  (`f k = 2^⌊k^(1/3)⌋ − 1`, …); it contains the previous one.
  `staggered_DupocBot_cube_vs_DupocBot` and `staggered_CupodBot_vs_CupodBot_cube` as above.

* `staggered_DupocBot_vs_DupocBot_square`: there is a standard constant `T` such that the same holds for EVERY
  stagger `f` with `k ≤ f k` and `T·(size (f k))² ≤ k` — the widest window proved (for large `k` it contains the
  cube window). `T` is existential. `staggered_DupocBot_square_vs_DupocBot`, `staggered_CupodBot_vs_CupodBot_square`.

* `staggered_DupocBot_vs_DupocBot_far`: `DupocBot k × DupocBot (f k) = (D, D)` at EVERY `k` (a UNIVERSAL
  statement), for every stagger with `k ≤ size (f k)` — budgets too far apart for the small one to write its guard
  (`f k = 2^k`). `staggered_CupodBot_vs_CupodBot_far`: the transposed pair, `(C, C)`. Between the square window and
  this regime the outcome is `(C, C)` or `(D, D)`, on one hinge (`Cells/DupocRegimes.dich_DupocBot_twoBudgets`).

* DupocBot against CupodBot (the red cell, `(D, C)` at equal budgets, at two budgets):
  `staggered_DupocBot_vs_CupodBot_tinyCupod` — `DupocBot k × CupodBot (f k) = (C, C)` for all large `k`, for every
  stagger with `f k ≤ size k`; `staggered_DupocBot_tiny_vs_CupodBot` — `DupocBot (f m) × CupodBot m = (D, D)` for
  all large `m`, for every stagger with `f m ≤ size m` (`Cells/DupocCupodFar`). All three outcomes occur.

The mathematics is in `Cells/DupocDouble.lean` (Löb at the SMALLER budget, then monotonicity of the box) and,
for the windows, in `Cells/TwoBudget.lean`, `Cells/WideBudget.lean`, `Cells/CubeBudget.lean` and
`Cells/SquareBudget.lean` (the second budget universally quantified inside the family).
-/

namespace ArithS

open PD.Bots

/-- **`DupocBot k × DupocBot (2k) = (C, C)` in PA-`S'`**, for all large `k`, unconditional
(`loeb_DupocBot_vs_DupocBot_double`, `Cells/DupocDouble.lean`). -/
theorem staggered_DupocBot_vs_DupocBot_double :
    OutcomeSpecA .eventual (bot DupocBot) (bot fun k ↦ DupocBot (2 * k)) (some (.C, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_DupocBot_vs_DupocBot_double
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk).1 (h k hk).2⟩)

/-- **`CupodBot k × CupodBot (2k) = (D, D)` in PA-`S'`**, for all large `k`, unconditional
(`loeb_CupodBot_vs_CupodBot_double`, the τ half of the same family). -/
theorem staggered_CupodBot_vs_CupodBot_double :
    OutcomeSpecA .eventual (bot CupodBot) (bot fun k ↦ CupodBot (2 * k)) (some (.D, .D)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_CupodBot_vs_CupodBot_double
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk).1 (h k hk).2⟩)

/-- **`DupocBot k × DupocBot (f k) = (C, C)` in PA-`S'`**, for all large `k`, for every stagger with
`k ≤ f k ≤ 2k`, unconditional (`loeb_DupocBot_vs_DupocBot_twoBudget`, `Cells/DupocTwoBudget.lean`). -/
theorem staggered_DupocBot_vs_DupocBot_window (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ f k ≤ 2 * k) :
    OutcomeSpecA .eventual (bot DupocBot) (bot fun k ↦ DupocBot (f k)) (some (.C, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_DupocBot_vs_DupocBot_twoBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).1
      (h k hk (f k) (hf k).1 (hf k).2).2⟩)

/-- The same pair with the LARGER budget on the left. -/
theorem staggered_DupocBot_window_vs_DupocBot (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ f k ≤ 2 * k) :
    OutcomeSpecA .eventual (bot fun k ↦ DupocBot (f k)) (bot DupocBot) (some (.C, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_DupocBot_vs_DupocBot_twoBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).2
      (h k hk (f k) (hf k).1 (hf k).2).1⟩)

/-- **`CupodBot k × CupodBot (f k) = (D, D)` in PA-`S'`**, for all large `k`, for every stagger with
`k ≤ f k ≤ 2k` (the τ half of the same family). -/
theorem staggered_CupodBot_vs_CupodBot_window (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ f k ≤ 2 * k) :
    OutcomeSpecA .eventual (bot CupodBot) (bot fun k ↦ CupodBot (f k)) (some (.D, .D)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_CupodBot_vs_CupodBot_twoBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).1
      (h k hk (f k) (hf k).1 (hf k).2).2⟩)

/-- **`DupocBot k × DupocBot (f k) = (C, C)` in PA-`S'`**, for all large `k`, for every stagger with `k ≤ f k`
and `(size (f k))⁵ ≤ k`, unconditional (`loeb_DupocBot_vs_DupocBot_wideBudget`, `Cells/DupocWideBudget.lean`). -/
theorem staggered_DupocBot_vs_DupocBot_wide (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ Nat.size (f k) ^ 5 ≤ k) :
    OutcomeSpecA .eventual (bot DupocBot) (bot fun k ↦ DupocBot (f k)) (some (.C, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_DupocBot_vs_DupocBot_wideBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).1
      (h k hk (f k) (hf k).1 (hf k).2).2⟩)

/-- The same pair with the LARGER budget on the left. -/
theorem staggered_DupocBot_wide_vs_DupocBot (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ Nat.size (f k) ^ 5 ≤ k) :
    OutcomeSpecA .eventual (bot fun k ↦ DupocBot (f k)) (bot DupocBot) (some (.C, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_DupocBot_vs_DupocBot_wideBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).2
      (h k hk (f k) (hf k).1 (hf k).2).1⟩)

/-- **`CupodBot k × CupodBot (f k) = (D, D)` in PA-`S'`** on the same wide window (the τ half). -/
theorem staggered_CupodBot_vs_CupodBot_wide (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ Nat.size (f k) ^ 5 ≤ k) :
    OutcomeSpecA .eventual (bot CupodBot) (bot fun k ↦ CupodBot (f k)) (some (.D, .D)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_CupodBot_vs_CupodBot_wideBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).1
      (h k hk (f k) (hf k).1 (hf k).2).2⟩)

/-- **`DupocBot k × DupocBot (f k) = (C, C)` in PA-`S'`**, for all large `k`, for every stagger with `k ≤ f k`
and `(size (f k))³ ≤ k`, unconditional (`loeb_DupocBot_vs_DupocBot_cubeBudget`, `Cells/DupocCubeBudget.lean`). -/
theorem staggered_DupocBot_vs_DupocBot_cube (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ Nat.size (f k) ^ 3 ≤ k) :
    OutcomeSpecA .eventual (bot DupocBot) (bot fun k ↦ DupocBot (f k)) (some (.C, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_DupocBot_vs_DupocBot_cubeBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).1
      (h k hk (f k) (hf k).1 (hf k).2).2⟩)

/-- The same pair with the LARGER budget on the left. -/
theorem staggered_DupocBot_cube_vs_DupocBot (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ Nat.size (f k) ^ 3 ≤ k) :
    OutcomeSpecA .eventual (bot fun k ↦ DupocBot (f k)) (bot DupocBot) (some (.C, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_DupocBot_vs_DupocBot_cubeBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).2
      (h k hk (f k) (hf k).1 (hf k).2).1⟩)

/-- **`CupodBot k × CupodBot (f k) = (D, D)` in PA-`S'`** on the same cube window (the τ half). -/
theorem staggered_CupodBot_vs_CupodBot_cube (f : ℕ → ℕ) (hf : ∀ k, k ≤ f k ∧ Nat.size (f k) ^ 3 ≤ k) :
    OutcomeSpecA .eventual (bot CupodBot) (bot fun k ↦ CupodBot (f k)) (some (.D, .D)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := loeb_CupodBot_vs_CupodBot_cubeBudget
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).1
      (h k hk (f k) (hf k).1 (hf k).2).2⟩)

/-- **`DupocBot k × DupocBot (f k) = (C, C)` in PA-`S'`**, for all large `k`, for every stagger with `k ≤ f k`
and `T·(size (f k))² ≤ k`, for ONE standard constant `T`; unconditional
(`loeb_DupocBot_vs_DupocBot_squareBudget`, `Cells/DupocSquareBudget.lean`). -/
theorem staggered_DupocBot_vs_DupocBot_square :
    ∃ T : ℕ, ∀ f : ℕ → ℕ, (∀ k, k ≤ f k ∧ T * Nat.size (f k) ^ 2 ≤ k) →
      OutcomeSpecA .eventual (bot DupocBot) (bot fun k ↦ DupocBot (f k)) (some (.C, .C)) := by
  obtain ⟨T, k₀, h⟩ := loeb_DupocBot_vs_DupocBot_squareBudget
  exact ⟨T, fun f hf ↦ OutcomeSpecA.eventual_of
    ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).1
      (h k hk (f k) (hf k).1 (hf k).2).2⟩⟩

/-- The same pair with the LARGER budget on the left. -/
theorem staggered_DupocBot_square_vs_DupocBot :
    ∃ T : ℕ, ∀ f : ℕ → ℕ, (∀ k, k ≤ f k ∧ T * Nat.size (f k) ^ 2 ≤ k) →
      OutcomeSpecA .eventual (bot fun k ↦ DupocBot (f k)) (bot DupocBot) (some (.C, .C)) := by
  obtain ⟨T, k₀, h⟩ := loeb_DupocBot_vs_DupocBot_squareBudget
  exact ⟨T, fun f hf ↦ OutcomeSpecA.eventual_of
    ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).2
      (h k hk (f k) (hf k).1 (hf k).2).1⟩⟩

/-- **`CupodBot k × CupodBot (f k) = (D, D)` in PA-`S'`** on the same square window (the τ half). -/
theorem staggered_CupodBot_vs_CupodBot_square :
    ∃ T : ℕ, ∀ f : ℕ → ℕ, (∀ k, k ≤ f k ∧ T * Nat.size (f k) ^ 2 ≤ k) →
      OutcomeSpecA .eventual (bot CupodBot) (bot fun k ↦ CupodBot (f k)) (some (.D, .D)) := by
  obtain ⟨T, k₀, h⟩ := loeb_CupodBot_vs_CupodBot_squareBudget
  exact ⟨T, fun f hf ↦ OutcomeSpecA.eventual_of
    ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k).1 (hf k).2).1
      (h k hk (f k) (hf k).1 (hf k).2).2⟩⟩

/-- **`DupocBot k × DupocBot (f k) = (D, D)` in PA-`S'`**, at EVERY `k`, for every stagger with `k ≤ size (f k)`
(`far_DupocBot_twoBudgets`, `Cells/DupocRegimes.lean`): the small searcher's guard is longer than its budget. -/
theorem staggered_DupocBot_vs_DupocBot_far (f : ℕ → ℕ) (hf : ∀ k, k ≤ Nat.size (f k)) :
    OutcomeSpecA .universal (bot DupocBot) (bot fun k ↦ DupocBot (f k)) (some (.D, .D)) :=
  OutcomeSpecA.universal_of fun k ↦
    OutcomeAtA.of_evalGraph₂ (far_DupocBot_twoBudgets k (f k) (hf k)).1 (far_DupocBot_twoBudgets k (f k) (hf k)).2

/-- **`CupodBot k × CupodBot (f k) = (C, C)` in PA-`S'`**, at every `k`, for every stagger with
`k ≤ size (f k)` (`far_CupodBot_twoBudgets`). -/
theorem staggered_CupodBot_vs_CupodBot_far (f : ℕ → ℕ) (hf : ∀ k, k ≤ Nat.size (f k)) :
    OutcomeSpecA .universal (bot CupodBot) (bot fun k ↦ CupodBot (f k)) (some (.C, .C)) :=
  OutcomeSpecA.universal_of fun k ↦
    OutcomeAtA.of_evalGraph₂ (far_CupodBot_twoBudgets k (f k) (hf k)).1 (far_CupodBot_twoBudgets k (f k) (hf k)).2

/-- **`DupocBot k × CupodBot (f k) = (C, C)` in PA-`S'`**, for all large `k`, for every stagger with
`f k ≤ size k` (`far_DupocBot_vs_CupodBot_CC`, `Cells/DupocCupodFar.lean`): Cupod cannot write its guard, Dupoc
proves it. -/
theorem staggered_DupocBot_vs_CupodBot_tinyCupod (f : ℕ → ℕ) (hf : ∀ k, f k ≤ Nat.size k) :
    OutcomeSpecA .eventual (bot DupocBot) (bot fun k ↦ CupodBot (f k)) (some (.C, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨k₀, h⟩ := far_DupocBot_vs_CupodBot_CC
    exact ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (h k hk (f k) (hf k)).1 (h k hk (f k) (hf k)).2⟩)

/-- **`DupocBot (f m) × CupodBot m = (D, D)` in PA-`S'`**, for all large `m`, for every stagger with
`f m ≤ size m` (`far_DupocBot_vs_CupodBot_DD`): Dupoc cannot write its guard, Cupod proves it. -/
theorem staggered_DupocBot_tiny_vs_CupodBot (f : ℕ → ℕ) (hf : ∀ m, f m ≤ Nat.size m) :
    OutcomeSpecA .eventual (bot fun m ↦ DupocBot (f m)) (bot CupodBot) (some (.D, .D)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨m₀, h⟩ := far_DupocBot_vs_CupodBot_DD
    exact ⟨m₀, fun m hm ↦ OutcomeAtA.of_evalGraph₂ (h m hm (f m) (hf m)).1 (h m hm (f m) (hf m)).2⟩)

end ArithS
