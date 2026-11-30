import ArithS.Assembly.Family
import ArithS.Necessitation.NumSteps

/-!
# ArithS.Assembly.NumeralCompare — a true comparison of binary numerals has a short proof (2026-11-29)

The STATEMENT the results tier needs from the numeral provers of `Necessitation/NumSteps` (the bit recursion
bounded inner necessitation is built on), with the construction left behind — the discipline of
`Necessitation/Package`: in every model of `𝗜𝚺₁`, for `a ≤ b`, the closed fact `binNumeral a ≤ binNumeral b`
(`leFact`, the canonical `≤` fact of `Necessitation/Chain`) has a `TAct`-proof code of length cubic in the bit
length of `b`:

    exists_leFact_proofs : ∃ S, ∀ V a b s, 1 ≤ s → a ≤ b → ‖b‖ ≤ s → □_{S·s³} (binNumeral a ≤ binNumeral b).

The consumer is `Cells/TwoBudget`: a searcher at budget `k` facing one at budget `m` discharges the window
`k ≤ m ≤ 2k` of the two-budget family with two such proofs. The constant is EXISTENTIAL (it carries the
library table's `(N, B)`).
-/

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The cost of one comparison of binary numerals of bit length `≤ s` (`NumSteps.leCode`): cubic in `s`. -/
noncomputable def cmpCost (N B s : V) : V :=
  (s + 1) * (s + 2) * nodeCost N B (12 * s + 3) + nodeCost N B (12 * s + 3)

/-- **A true comparison of binary numerals has a short proof**, in every model: `a ≤ b` with `‖b‖ ≤ s`
is proved within `cmpCost N B s` (the bit recursion of `Necessitation/NumSteps`). -/
theorem lenBoxUnbounded_leFact {tbl N B : V} (htbl : NumTableOK tbl N B) {a b s : V} (hab : a ≤ b)
    (hb : ‖b‖ ≤ s) :
    LenBoxUnbounded TAct (cmpCost N B s) (leFact (binNumeral a) (binNumeral b)) := by
  refine ⟨leCode tbl a b, ?_, ?_⟩
  · unfold Proof
    rw [singleton_eq_insert]
    exact leCode_proof htbl hab
  · have ha : ‖a‖ ≤ s := le_trans (length_monotone hab) hb
    have h1 := proofLen_addCode_le htbl a (b - a)
    rw [add_tsub_cancel_of_le hab] at h1
    refine le_trans (proofLen_leCode_le htbl hab) ?_
    calc proofLen TAct (addCode tbl a (b - a)) + nodeCost N B (12 * ‖b‖ + 3)
        ≤ (‖a‖ + 1) * (‖b‖ + 2) * nodeCost N B (12 * ‖b‖ + 3) + nodeCost N B (12 * ‖b‖ + 3) := by gcongr
      _ ≤ cmpCost N B s := by
        unfold cmpCost nodeCost
        gcongr

/-- The comparison cost is cubic in the bit length, uniformly in the model. -/
theorem cmpCost_PLE (N B : ℕ) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s : V), 1 ≤ s →
      PLE s (cmpCost (N : V) (B : V) s) S 3 :=
  ⟨_, fun V _ _ s hs ↦
    have hv : PLE s s 1 1 := PLE.var
    have h1 : PLE s (s + 1) (1 + 1) 1 := hv.add (PLE.mono hs PLE.one le_rfl (Nat.zero_le 1))
    have h2 : PLE s (s + 2) (1 + 2) 1 := hv.add (PLE.mono hs (PLE.literal 2) le_rfl (Nat.zero_le 1))
    have hE : PLE s (12 * s + 3) (12 * 1 + 3) 1 :=
      (PLE.mono hs (PLE.mul (PLE.literal 12) hv) le_rfl (by omega)).add
        (PLE.mono hs (PLE.literal 3) le_rfl (Nat.zero_le 1))
    have hBE : PLE s ((B : V) * (12 * s + 3)) (B * (12 * 1 + 3)) 1 :=
      PLE.mono hs (PLE.mul (PLE.const B) hE) le_rfl (by omega)
    have h800 : PLE s (800 * ((B : V) * (12 * s + 3))) (800 * (B * (12 * 1 + 3))) 1 :=
      PLE.mono hs (PLE.mul (PLE.literal 800) hBE) le_rfl (by omega)
    have hnc : PLE s (nodeCost (N : V) (B : V) (12 * s + 3)) (N + 800 * (B * (12 * 1 + 3))) 1 :=
      (PLE.mono hs (PLE.const N) le_rfl (Nat.zero_le 1)).add h800
    (PLE.mono hs ((h1.mul h2).mul hnc) le_rfl (by omega)).add (PLE.mono hs hnc le_rfl (by omega))⟩

/-- **A true comparison of binary numerals has a proof cubic in the bit length**, with ONE standard constant for
every model: for `a ≤ b` and `‖b‖ ≤ s` (`s ≥ 1`), `binNumeral a ≤ binNumeral b` is proved within `S·s³`. -/
theorem exists_leFact_proofs :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b s : V), 1 ≤ s → a ≤ b → ‖b‖ ≤ s →
      LenBoxUnbounded TAct ((S : V) * s ^ 3) (leFact (binNumeral a) (binNumeral b)) := by
  obtain ⟨N, B, htab⟩ := exists_numTable
  obtain ⟨S, hS⟩ := cmpCost_PLE N B
  refine ⟨S, fun V _ _ a b s hs hab hb ↦ ?_⟩
  obtain ⟨tbl, htbl⟩ := htab V
  exact lenBoxUnbounded_mono_V (hS V s hs) (lenBoxUnbounded_leFact htbl hab hb)

end ArithS
