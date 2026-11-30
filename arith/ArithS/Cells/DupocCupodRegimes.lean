import ArithS.Cells.DupocRegimes
import ArithS.Cells.RedCellEngine
import ArithS.Cells.SelfDual

/-!
# ArithS.Cells.DupocCupodRegimes — DupocBot `k` × CupodBot `m`: three cases, one duality (2026-11-30)

The red cell (`Cells/RedCellEngine`: `DupocBot k × CupodBot k = (D, C)` at every `k`) at two DIFFERENT budgets.
Unlike the self-play (`Cells/DupocRegimes`), this pair is GÖDELIAN: Dupoc's guard says "Cupod cooperates with
me", and Cupod cooperates only when its search FAILS; Cupod's guard says "Dupoc defects against me", and Dupoc
defects only when its search FAILS. Each must certify the other's failure.

What soundness and transposition give, at EVERY pair of budgets, with no Löb and no threshold:

* **Three cases** (`tri_DupocBot_vs_CupodBot`), on two hinges that cannot both hold
  (`not_dupocSees_and_cupodSees`): `DupocSees k m` ⇒ `(C, C)`; `CupodSees k m` ⇒ `(D, D)`; neither ⇒ `(D, C)`.
  The outcome `(C, D)` never occurs (`DupocBot_vs_CupodBot_never_CD`).
* **The duality** (`dupocSees_iff_cupodSees_swap`): `DupocBot k` sees through `CupodBot m` iff `CupodBot k` sees
  through `DupocBot m` — the pair `(k, m)` is `(C, C)` exactly when the pair `(m, k)` is `(D, D)`. At `k = m` it
  forces "neither": the red cell (`not_dupocSees_self`). For `k ≠ m` it only says that at most one of the two
  Dupocs sees through the other's Cupod (`not_dupocSees_both`).
* **Symbol counting** (`not_cupodSees_of_tiny`, `not_dupocSees_of_tiny`): a bot whose budget is below the bit
  length of the other's cannot write its guard.

The two extreme regimes in full are `Cells/DupocCupodFar`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open LAct
open PD.Bots

/-! ### 1. The two hinges, and the three cases -/

section cases

/-- **`DupocBot k` sees through `CupodBot m`**: it finds, within `k`, a proof that `CupodBot m` cooperates with
it — a proof that `CupodBot m`'s search FAILS. -/
def DupocSees (k m : ℕ) : Prop :=
  LenBox TAct k (guardCode (templateCode phiDu) (progCode (DupocBot k)) (progCode (CupodBot m)))

/-- **`CupodBot m` sees through `DupocBot k`**: it finds, within `m`, a proof that `DupocBot k` defects against
it — a proof that `DupocBot k`'s search FAILS. -/
def CupodSees (k m : ℕ) : Prop :=
  LenBox TAct m (guardCode (templateCode phiCu) (progCode (CupodBot m)) (progCode (DupocBot k)))

/-- **Not both**: if Dupoc finds its guard, Cupod really cooperates (soundness), so Cupod did not find its own. -/
theorem not_dupocSees_and_cupodSees (k m : ℕ) : DupocSees k m → ¬ CupodSees k m := by
  intro hX hY
  obtain ⟨N, hN⟩ := opp_plays_of_found .C (properPlayer_DupocBot k) (properPlayer_CupodBot m) hX
  have e : (actCode PD.Action.C : ℕ) = 1 := EvalGraph.unique' hN (cupod_D_of_found hY)
  simp [actCode] at e

/-- **The three cases, at EVERY pair of budgets**: Dupoc sees through Cupod ⇒ `(C, C)`; Cupod sees through
Dupoc ⇒ `(D, D)`; neither ⇒ `(D, C)`. No threshold, no order between `k` and `m`, no hypothesis. -/
theorem tri_DupocBot_vs_CupodBot (k m : ℕ) :
    (DupocSees k m →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .C)) ∧
    (CupodSees k m →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .D)) ∧
    (¬ DupocSees k m → ¬ CupodSees k m →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .C)) :=
  ⟨fun hX ↦ ⟨dupoc_C_of_found hX, cupod_C_of_not_found (not_dupocSees_and_cupodSees k m hX)⟩,
    fun hY ↦ ⟨dupoc_D_of_not_found fun hX ↦ not_dupocSees_and_cupodSees k m hX hY, cupod_D_of_found hY⟩,
    fun hX hY ↦ ⟨dupoc_D_of_not_found hX, cupod_C_of_not_found hY⟩⟩

/-- **The outcome `(C, D)` never occurs**: Dupoc cooperating and Cupod defecting would need both guards found. -/
theorem DupocBot_vs_CupodBot_never_CD (k m : ℕ) {N N' : ℕ}
    (hA : EvalGraph N (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .C))
    (hB : EvalGraph N' (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .D)) :
    False := by
  by_cases hX : DupocSees k m
  · have e : (actCode PD.Action.D : ℕ) = 0 :=
      EvalGraph.unique' hB (cupod_C_of_not_found (not_dupocSees_and_cupodSees k m hX))
    simp [actCode] at e
  · have e : (actCode PD.Action.C : ℕ) = 1 := EvalGraph.unique' hA (dupoc_D_of_not_found hX)
    simp [actCode] at e

end cases

/-! ### 2. The duality between the pairs `(k, m)` and `(m, k)` -/

section duality

/-- **τ exchanges the two hinges across the two pairs**: `DupocBot k` sees through `CupodBot m` iff `CupodBot k`
sees through `DupocBot m` — the same proofs, transposed, at the same budget `k`. -/
theorem dupocSees_iff_cupodSees_swap (k m : ℕ) : DupocSees k m ↔ CupodSees m k :=
  lenBox_guardCode_transpose (fragP_DupocBot k) (fragP_CupodBot m) phiDu rfl rfl rfl k

/-- **The duality of outcomes**: the pair `(DupocBot k, CupodBot m)` is `(C, C)` exactly when the pair
`(DupocBot m, CupodBot k)` is `(D, D)` — stated on the hinges that decide them. -/
theorem cupodSees_iff_dupocSees_swap (k m : ℕ) : CupodSees k m ↔ DupocSees m k :=
  (dupocSees_iff_cupodSees_swap m k).symm

/-- At equal budgets the duality forbids both, and "not both" forbids one: neither hinge holds — the red cell. -/
theorem not_dupocSees_self (k : ℕ) : ¬ DupocSees k k := fun h ↦
  not_dupocSees_and_cupodSees k k h ((dupocSees_iff_cupodSees_swap k k).mp h)

theorem not_cupodSees_self (k : ℕ) : ¬ CupodSees k k := fun h ↦
  not_dupocSees_self k ((dupocSees_iff_cupodSees_swap k k).mpr h)

/-- For two different budgets, AT MOST ONE of `DupocBot k`, `DupocBot m` sees through the other's Cupod. -/
theorem not_dupocSees_both (k m : ℕ) : DupocSees k m → ¬ DupocSees m k := fun h h' ↦
  not_dupocSees_and_cupodSees k m h ((cupodSees_iff_dupocSees_swap k m).mpr h')

end duality

/-! ### 3. What symbol counting gives, at every budget -/

section tiny

/-- **A tiny Cupod cooperates**: if `m ≤ size k`, `CupodBot m` cannot write its guard — it carries the numeral of
`k` — and takes its else-branch. Every `k`. -/
theorem not_cupodSees_of_tiny (k m : ℕ) (h : m ≤ Nat.size k) : ¬ CupodSees k m := by
  unfold CupodSees
  refine oppSelf_guard_not_found_of_long .D (le_trans h ?_)
  rw [progCode_DupocBot_search k]
  exact size_le_size_canonical_pSearch _ _ _ _

/-- **A tiny Dupoc defects**: if `k ≤ size m`, `DupocBot k` cannot write its guard. Every `m`. -/
theorem not_dupocSees_of_tiny (k m : ℕ) (h : k ≤ Nat.size m) : ¬ DupocSees k m := by
  unfold DupocSees
  refine oppSelf_guard_not_found_of_long .C (le_trans h ?_)
  rw [progCode_CupodBot m]
  exact size_le_size_canonical_pSearch _ _ _ _

end tiny

end ArithS
