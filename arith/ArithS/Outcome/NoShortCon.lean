import ArithS.Outcome.Floors
import ArithS.Cells.NestedReduction
import ArithS.Cells.OffLadderReductions

/-!
# ArithS.Outcome.NoShortCon — the 28 floors, conditional on ONE proposition

`Cells/ConReduction` and `Cells/NestedReduction` prove, for every hinge of the nine floors of the 12-bot ladder:
found within `k` ⇒ `TAct` proves `Con_TAct(k − C₀ − C₁·size k)` within `k + D₀ + D₁·size k + D₂·(size k)²`.
This module names the proposition that makes all those hinges fail,

    NoShortCon : for all constants, for all large `k`, `TAct` has NO such proof,

and draws the consequence: under `NoShortCon` each of the nine floors is an eventual CELL at its engine-side value.
§4–5 do the same for the nineteen floors OFF the ladder (JustBot, GuardianBot, WaryBot, PrudentBot), whose hinges
are reduced in `Cells/OffLadderReductions`. So ALL 28 floors of the ledger are eventual cells at their engine-side
values under the one hypothesis `NoShortCon`.

`NoShortCon` is a HYPOTHESIS of the theorems below and nothing else: it is not assumed anywhere, it is not an
axiom, and no cell of the matrix depends on it. Its status is open — it says that the shortest `TAct`-proof of
"no contradiction of length `≤ k`" is longer than about `k`, which lies inside the gap between the known lower
bound (`k^ε`; `k/(log k)²` for a calculus with the C-rule) and the known linear/polynomial upper bound
(`docs/notes/BOUNDED_CONSISTENCY_ROADMAP.md`, `docs/readings/PUDLAK_FINITE_CONSISTENCY.md`). The theorems are
named `noShortCon_<L>_vs_<R>`: not cell-shaped, so the outcome census ignores them.

The converse direction is not here: `¬ NoShortCon` does not by itself decide a floor (three floors have a
two-way reduction, on the twin sentence of `Cells/FloorDichotomy` §5, not on `conBelow`).
-/

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open LAct
open PD.Bots

/-- **The target of the bounded-consistency programme (negative side)**: whatever the slack constants, for all
large `k` there is no `TAct`-proof of length `≤ k + D₀ + D₁·size k + D₂·(size k)²` of
`Con_TAct(k − C₀ − C₁·size k)`. OPEN; a hypothesis, never an axiom. -/
def NoShortCon : Prop :=
  ∀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
    ¬ LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
      (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ)

/-- Under `NoShortCon`, a hinge that reduces to bounded consistency (the conclusion shape of
`hinge_con_reduction`) is not found, for all large `k`. -/
theorem NoShortCon.hinge_not_found (h : NoShortCon) {H : ℕ → ℕ}
    (red : ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ)) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ < k → ¬ LenBox TAct k (H k) := by
  obtain ⟨k₀, C₀, C₁, D₀, D₁, D₂, red⟩ := red
  obtain ⟨k₁, hk₁⟩ := h C₀ C₁ D₀ D₁ D₂
  exact ⟨k₀ + k₁, fun k hk hA ↦ hk₁ k (by omega) (red k (by omega) hA)⟩

/-! ### 1. The three Dupoc floors (their reduction is two-way elsewhere; only this direction is used) -/

/-- Dupoc × DBot is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_DupocBot_vs_DBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot DupocBot) (const DBot) (some (.D, .C)) :=
  outcome_DupocBot_vs_DBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiDu) (progCode (DupocBot k)) (progCode DBot) k)
      hinge_reduces_to_literal_consistency_DupocBot_vs_DBot)

/-- Dupoc × EBot is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_DupocBot_vs_EBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot DupocBot) (const EBot) (some (.D, .C)) :=
  outcome_DupocBot_vs_EBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiDu) (progCode (DupocBot k)) (progCode EBot) k)
      hinge_reduces_to_literal_consistency_DupocBot_vs_EBot)

/-- Dupoc × CupodTroll is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_DupocBot_vs_CupodTrollBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot DupocBot) (bot CupodTrollBot) (some (.D, .C)) :=
  outcome_DupocBot_vs_CupodTrollBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiDu) (progCode (DupocBot k)) (progCode (CupodTrollBot k)) k)
      hinge_reduces_to_literal_consistency_DupocBot_vs_CupodTrollBot)

/-! ### 2. The four single-hinge CIMCIC floors -/

/-- CIMCIC × DBot is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_CIMCIC_vs_DBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot CIMCIC) (const DBot) (some (.D, .C)) :=
  outcome_CIMCIC_vs_DBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiC) (progCode (CIMCIC k)) (progCode DBot) k)
      hinge_reduces_to_bounded_consistency_CIMCIC_vs_DBot)

/-- CIMCIC × EBot is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_CIMCIC_vs_EBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot CIMCIC) (const EBot) (some (.D, .C)) :=
  outcome_CIMCIC_vs_EBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiC) (progCode (CIMCIC k)) (progCode EBot) k)
      hinge_reduces_to_bounded_consistency_CIMCIC_vs_EBot)

/-- CIMCIC × CupodTroll is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_CIMCIC_vs_CupodTrollBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot CIMCIC) (bot CupodTrollBot) (some (.D, .C)) :=
  outcome_CIMCIC_vs_CupodTrollBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiC) (progCode (CIMCIC k)) (progCode (CupodTrollBot k)) k)
      hinge_reduces_to_bounded_consistency_CIMCIC_vs_CupodTrollBot)

/-- DupocTroll × CIMCIC is `(C, D)` for all large `k`, under `NoShortCon` (the hinge is CIMCIC's guard against the
troll). -/
theorem noShortCon_DupocTrollBot_vs_CIMCIC (h : NoShortCon) :
    OutcomeSpecA .eventual (bot DupocTrollBot) (bot CIMCIC) (some (.C, .D)) :=
  outcome_DupocTrollBot_vs_CIMCIC_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiC) (progCode (CIMCIC k)) (progCode (DupocTrollBot k)) k)
      hinge_reduces_to_bounded_consistency_CIMCIC_vs_DupocTrollBot)

/-! ### 3. The nested floor and its transposition: both hinges fail -/

/-- CIMCIC × Cupod is `(D, C)` for all large `k`, under `NoShortCon`: neither CIMCIC's guard nor Cupod's is found. -/
theorem noShortCon_CIMCIC_vs_CupodBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot CIMCIC) (bot CupodBot) (some (.D, .C)) := by
  obtain ⟨k₁, h₁⟩ := h.hinge_not_found
    (H := fun k ↦ guardCodeB (templateCode phiC) (progCode (CIMCIC k)) (progCode (CupodBot k)) k)
    hinge_reduces_to_bounded_consistency_CIMCIC_vs_CupodBot
  obtain ⟨k₂, h₂⟩ := h.hinge_not_found
    (H := fun k ↦ guardCodeB (templateCode phiCu) (progCode (CupodBot k)) (progCode (CIMCIC k)) k)
    hinge_reduces_to_bounded_consistency_CupodBot_vs_CIMCIC
  exact outcome_CIMCIC_vs_CupodBot_floor.eventual_of_not_hinge
    ⟨k₁ + k₂, fun k hk ↦ not_or.mpr ⟨h₁ k (by omega), h₂ k (by omega)⟩⟩

/-- DIMDID × Dupoc is `(C, D)` for all large `k`, under `NoShortCon` (the transposition of CIMCIC × Cupod). -/
theorem noShortCon_DIMDID_vs_DupocBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot DIMDID) (bot DupocBot) (some (.C, .D)) := by
  obtain ⟨k₁, h₁⟩ := h.hinge_not_found
    (H := fun k ↦ guardCodeB (templateCode phiDd) (progCode (DIMDID k)) (progCode (DupocBot k)) k)
    hinge_reduces_to_bounded_consistency_DIMDID_vs_DupocBot
  obtain ⟨k₂, h₂⟩ := h.hinge_not_found
    (H := fun k ↦ guardCodeB (templateCode phiDu) (progCode (DupocBot k)) (progCode (DIMDID k)) k)
    hinge_reduces_to_bounded_consistency_DupocBot_vs_DIMDID
  exact outcome_DIMDID_vs_DupocBot_floor.eventual_of_not_hinge
    ⟨k₁ + k₂, fun k hk ↦ not_or.mpr ⟨h₁ k (by omega), h₂ k (by omega)⟩⟩

/-! ### 4. Off the ladder: JustBot, GuardianBot, WaryBot (`Cells/OffLadderReductions`) -/

/-- Under `NoShortCon`, two hinges that both reduce to bounded consistency both fail, for all large `k`. -/
theorem NoShortCon.two_hinges_not_found (h : NoShortCon) {H₁ H₂ : ℕ → ℕ}
    (red₁ : ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H₁ k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ))
    (red₂ : ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H₂ k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ)) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ < k → ¬ (LenBox TAct k (H₁ k) ∨ LenBox TAct k (H₂ k)) := by
  obtain ⟨k₁, h₁⟩ := h.hinge_not_found red₁
  obtain ⟨k₂, h₂⟩ := h.hinge_not_found red₂
  exact ⟨k₁ + k₂, fun k hk ↦ not_or.mpr ⟨h₁ k (by omega), h₂ k (by omega)⟩⟩

/-- JustBot × DBot is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_JustBot_vs_DBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot JustBot) (const DBot) (some (.D, .C)) :=
  outcome_JustBot_vs_DBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (DBot)) k)
      hinge_reduces_to_bounded_consistency_JustBot_vs_DBot)

/-- JustBot × EBot is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_JustBot_vs_EBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot JustBot) (const EBot) (some (.D, .C)) :=
  outcome_JustBot_vs_EBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (EBot)) k)
      hinge_reduces_to_bounded_consistency_JustBot_vs_EBot)

/-- JustBot × CupodTrollBot is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_JustBot_vs_CupodTrollBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot JustBot) (bot CupodTrollBot) (some (.D, .C)) :=
  outcome_JustBot_vs_CupodTrollBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (CupodTrollBot k)) k)
      hinge_reduces_to_bounded_consistency_JustBot_vs_CupodTrollBot)

/-- GuardianBot × CIMCIC is `(C, D)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_GuardianBot_vs_CIMCIC (h : NoShortCon) :
    OutcomeSpecA .eventual (bot GuardianBot) (bot CIMCIC) (some (.C, .D)) :=
  outcome_GuardianBot_vs_CIMCIC_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiC) (progCode (CIMCIC k)) (progCode (GuardianBot k)) k)
      hinge_reduces_to_bounded_consistency_CIMCIC_vs_GuardianBot)

/-- GuardianBot × DupocBot is `(C, D)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_GuardianBot_vs_DupocBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot GuardianBot) (bot DupocBot) (some (.C, .D)) :=
  outcome_GuardianBot_vs_DupocBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiDu) (progCode (DupocBot k)) (progCode (GuardianBot k)) k)
      hinge_reduces_to_bounded_consistency_DupocBot_vs_GuardianBot)

/-- GuardianBot × JustBot is `(C, D)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_GuardianBot_vs_JustBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot GuardianBot) (bot JustBot) (some (.C, .D)) :=
  outcome_GuardianBot_vs_JustBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (GuardianBot k)) k)
      hinge_reduces_to_bounded_consistency_JustBot_vs_GuardianBot)

/-- WaryBot × DupocBot is `(C, D)` for all large `k`, under `NoShortCon`: neither hinge is found. -/
theorem noShortCon_WaryBot_vs_DupocBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot WaryBot) (bot DupocBot) (some (.C, .D)) :=
  outcome_WaryBot_vs_DupocBot_floor.eventual_of_not_hinge
    (h.two_hinges_not_found
      (H₁ := fun k ↦ guardCodeB (templateCode phiW) (progCode (WaryBot k)) (progCode (DupocBot k)) k)
      (H₂ := fun k ↦ guardCodeB (templateCode phiDu) (progCode (DupocBot k)) (progCode (WaryBot k)) k)
      hinge_reduces_to_bounded_consistency_WaryBot_vs_DupocBot
      hinge_reduces_to_bounded_consistency_DupocBot_vs_WaryBot)

/-- WaryBot × JustBot is `(C, D)` for all large `k`, under `NoShortCon`: neither hinge is found. -/
theorem noShortCon_WaryBot_vs_JustBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot WaryBot) (bot JustBot) (some (.C, .D)) :=
  outcome_WaryBot_vs_JustBot_floor.eventual_of_not_hinge
    (h.two_hinges_not_found
      (H₁ := fun k ↦ guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (WaryBot k)) k)
      (H₂ := fun k ↦ guardCodeB (templateCode phiW) (progCode (WaryBot k)) (progCode (JustBot k)) k)
      hinge_reduces_to_bounded_consistency_JustBot_vs_WaryBot
      hinge_reduces_to_bounded_consistency_WaryBot_vs_JustBot)

/-- JustBot × CupodBot is `(D, C)` for all large `k`, under `NoShortCon`: neither hinge is found. -/
theorem noShortCon_JustBot_vs_CupodBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot JustBot) (bot CupodBot) (some (.D, .C)) :=
  outcome_JustBot_vs_CupodBot_floor.eventual_of_not_hinge
    (h.two_hinges_not_found
      (H₁ := fun k ↦ guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (CupodBot k)) k)
      (H₂ := fun k ↦ guardCodeB (templateCode phiCu) (progCode (CupodBot k)) (progCode (JustBot k)) k)
      hinge_reduces_to_bounded_consistency_JustBot_vs_CupodBot
      hinge_reduces_to_bounded_consistency_CupodBot_vs_JustBot)

/-! ### 5. Off the ladder: the ten floors with PrudentBot (`Cells/OffLadderReductions` §6–9) -/

/-- PrudentBot × DupocBot is `(D, D)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_PrudentBot_vs_DupocBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot PrudentBot) (bot DupocBot) (some (.D, .D)) :=
  outcome_PrudentBot_vs_DupocBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (DupocBot k)) k)
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_DupocBot)

/-- PrudentBot × PrudentBot is `(D, D)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_PrudentBot_vs_PrudentBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot PrudentBot) (bot PrudentBot) (some (.D, .D)) :=
  outcome_PrudentBot_vs_PrudentBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (PrudentBot k)) k)
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_PrudentBot)

/-- JustBot × PrudentBot is `(D, D)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_JustBot_vs_PrudentBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot JustBot) (bot PrudentBot) (some (.D, .D)) :=
  outcome_JustBot_vs_PrudentBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (PrudentBot k)) k)
      hinge_reduces_to_bounded_consistency_JustBot_vs_PrudentBot)

/-- CIMCIC × PrudentBot is `(D, D)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_CIMCIC_vs_PrudentBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot CIMCIC) (bot PrudentBot) (some (.D, .D)) :=
  outcome_CIMCIC_vs_PrudentBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (CIMCIC k)) k)
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_CIMCIC)

/-- PrudentBot × EBot is `(D, C)` for all large `k`, under `NoShortCon`. -/
theorem noShortCon_PrudentBot_vs_EBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot PrudentBot) (const EBot) (some (.D, .C)) :=
  outcome_PrudentBot_vs_EBot_floor.eventual_of_not_hinge
    (h.hinge_not_found
      (H := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (EBot)) k)
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_EBot)

/-- GuardianBot × PrudentBot is `(C, D)` for all large `k`, under `NoShortCon`: neither hinge is found. -/
theorem noShortCon_GuardianBot_vs_PrudentBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot GuardianBot) (bot PrudentBot) (some (.C, .D)) :=
  outcome_GuardianBot_vs_PrudentBot_floor.eventual_of_not_hinge
    (h.two_hinges_not_found
      (H₁ := fun k ↦ guardCodeB (templateCode phiG) (progCode (GuardianBot k)) (progCode (PrudentBot k)) k)
      (H₂ := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (GuardianBot k)) k)
      hinge_reduces_to_bounded_consistency_GuardianBot_vs_PrudentBot
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_GuardianBot)

/-- WaryBot × PrudentBot is `(C, D)` for all large `k`, under `NoShortCon`: neither hinge is found. -/
theorem noShortCon_WaryBot_vs_PrudentBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot WaryBot) (bot PrudentBot) (some (.C, .D)) :=
  outcome_WaryBot_vs_PrudentBot_floor.eventual_of_not_hinge
    (h.two_hinges_not_found
      (H₁ := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (WaryBot k)) k)
      (H₂ := fun k ↦ guardCodeB (templateCode phiW) (progCode (WaryBot k)) (progCode (PrudentBot k)) k)
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_WaryBot
      hinge_reduces_to_bounded_consistency_WaryBot_vs_PrudentBot)

/-- CupodBot × PrudentBot is `(C, D)` for all large `k`, under `NoShortCon`: neither hinge is found. -/
theorem noShortCon_CupodBot_vs_PrudentBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot CupodBot) (bot PrudentBot) (some (.C, .D)) :=
  outcome_CupodBot_vs_PrudentBot_floor.eventual_of_not_hinge
    (h.two_hinges_not_found
      (H₁ := fun k ↦ guardCodeB (templateCode phiCu) (progCode (CupodBot k)) (progCode (PrudentBot k)) k)
      (H₂ := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (CupodBot k)) k)
      hinge_reduces_to_bounded_consistency_CupodBot_vs_PrudentBot
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_CupodBot)

/-- PrudentBot × CupodBot is `(D, C)` for all large `k`, under `NoShortCon`: neither hinge is found. -/
theorem noShortCon_PrudentBot_vs_CupodBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot PrudentBot) (bot CupodBot) (some (.D, .C)) :=
  outcome_PrudentBot_vs_CupodBot_floor.eventual_of_not_hinge
    (h.two_hinges_not_found
      (H₁ := fun k ↦ guardCodeB (templateCode phiCu) (progCode (CupodBot k)) (progCode (PrudentBot k)) k)
      (H₂ := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (CupodBot k)) k)
      hinge_reduces_to_bounded_consistency_CupodBot_vs_PrudentBot
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_CupodBot)

/-- DIMDID × PrudentBot is `(C, D)` for all large `k`, under `NoShortCon`: neither hinge is found. -/
theorem noShortCon_DIMDID_vs_PrudentBot (h : NoShortCon) :
    OutcomeSpecA .eventual (bot DIMDID) (bot PrudentBot) (some (.C, .D)) :=
  outcome_DIMDID_vs_PrudentBot_floor.eventual_of_not_hinge
    (h.two_hinges_not_found
      (H₁ := fun k ↦ guardCodeB (templateCode phiDd) (progCode (DIMDID k)) (progCode (PrudentBot k)) k)
      (H₂ := fun k ↦ guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (DIMDID k)) k)
      hinge_reduces_to_bounded_consistency_DIMDID_vs_PrudentBot
      hinge_reduces_to_bounded_consistency_PrudentBot_vs_DIMDID)

end ArithS
