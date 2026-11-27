import ArithS.Outcome.Spec
import ArithS.Cells.DupocDouble

/-!
# ArithS.Outcome.Staggered — outcomes at two DIFFERENT budgets (2026-11-27)

The matrix (`Outcome/Matrix/`) states every cell at one SHARED budget: both players are functions of the
same `k`. `OutcomeSpecA` itself does not require that — `L R : ℕ → ℕ` are arbitrary budget-indexed codes — so
a pair at two budgets is the same template with a staggered lambda, exactly as on the engine side.

These theorems are NOT cells: they are outside `Outcome/Matrix/`, untagged, and named `staggered_…`, so the
census (`Outcome/Check.lean`) and the exporter ignore them. The ledger is unchanged.

* `staggered_DupocBot_vs_DupocBot_double`: `DupocBot k × DupocBot (2k) = (C, C)` for all large `k`.
* `staggered_CupodBot_vs_CupodBot_double`: `CupodBot k × CupodBot (2k) = (D, D)` for all large `k`.

The mathematics is in `Cells/DupocDouble.lean`: Löb at the SMALLER budget, then monotonicity of the box.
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

end ArithS
