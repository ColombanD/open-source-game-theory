import ArithS.Cells.QuadCompare
import ArithS.Outcome.NoShortCon

/-!
# ArithS.Outcome.NoShortConBand — DupocBot `k` × CupodBot `m` near the diagonal, under `NoShortCon` (2026-11-30)

`Cells/DupocCupodRegimes` decides the pair on two hinges ("Dupoc sees through Cupod", "Cupod sees through Dupoc");
`Cells/DupocCupodReduction` shows that Dupoc's hinge yields a short `TAct`-proof of bounded consistency at Cupod's
budget — of the sentence `con2 C (m, k)`, whose slack mentions BOTH budgets. `NoShortCon` (`Outcome/NoShortCon`,
the one open proposition behind the 28 floors) speaks of the one-budget sentence `conBelow C₀ C₁ (m)` and allows
an overhead quadratic in the bit length, nothing more. This file closes the distance and draws the consequences.

* **The bridge** (§1): `TAct ⊢ ∀ k m, k ≤ 2m → con2 C (m, k) → conBelow (2C) (2C) (m)` (`tact_bridge`) — with
  `k ≤ 2m` the bit length of `k` is at most that of `m` plus one. Instantiated at the two numerals, the premise
  `k ≤ 2m` is a closed comparison of binary numerals, proved within `O(‖m‖²)` by `Cells/QuadCompare`
  (`exists_bridge_box`). A CUBIC comparison (`Assembly/NumeralCompare.exists_leFact_proofs`) would exceed what
  `NoShortCon` allows: this is why the quadratic prover was written.
* **At ℕ** (§2): `hinge_reduces_to_conBelow_DupocBot_vs_CupodBot` — if `DupocBot k` sees through `CupodBot m` and
  `k ≤ 2m`, `TAct` proves `Con_TAct(m − C₀ − C₁·size m)` within `k + E·(size m + 2)²`.
* **Under `NoShortCon`** (§3; a HYPOTHESIS of each theorem, never an axiom):
  `NoShortCon.not_dupocSees_near` — for every `E`, for large `m`, `DupocBot k` does not see through `CupodBot m`
  for any `k ≤ m + E·(size m)²`; `noShortCon_DupocBot_blind_below`, `noShortCon_CupodBot_blind_below` — the
  SMALLER bot never sees through the larger one; `noShortCon_DupocBot_vs_CupodBot_order` — `(C, C)` needs
  `m < k`, `(D, D)` needs `k < m`; **`noShortCon_DupocBot_vs_CupodBot_band`** — `(D, C)` whenever the two budgets
  differ by at most `E` times the squared bit length of the smaller one.
* **On the template** (§4): `noShortCon_staggered_DupocBot_vs_CupodBot_shift`, `…_shift_vs_CupodBot` — a constant
  stagger in either direction leaves the red cell `(D, C)`.

Not cells: two budgets, and conditional. What stays open is the width of the band beyond `(size)²` — the proof
length of bounded consistency itself (`docs/notes/TWO_BUDGETS.md` §5).
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. From the two-budget consistency sentence to the one-budget one -/

section bridge

/-- The `k`-instance of `⊥` is `⊥`, in every model. -/
lemma instB_botF (k : V) : instB (⌜botF⌝ : V) k = (⌜(⊥ : Sentence LAct)⌝ : V) := by
  unfold instB botF
  simp [Sentence.quote_def]

lemma length_two_mul_le (m : V) : ‖2 * m‖ ≤ ‖m‖ + 1 := by
  rcases (Arithmetic.zero_le m).eq_or_lt with h | h
  · rw [← h]; simp
  · exact le_of_eq (length_two_mul_of_pos h)

/-- **The bridging fact**: `k ≤ 2·m` (`#1` = `k`, `#0` = `m`). It gives `‖k‖ ≤ ‖m‖ + 1`. -/
noncomputable def wB : Semisentence LAct 2 := cmpF leS idA dblA

theorem inst2_wB {m : V} (hm : 1 ≤ m) (k : V) :
    inst2 (⌜wB⌝ : V) m k = leFact (binNumeral k) (binNumeral (2 * m)) := by
  unfold wB
  rw [inst2_cmpF, termSubst_idA, termSubst_dblA hm]
  rfl

/-- `conBelow C₀ C₁` at the second budget `m`, in the two-variable context. -/
noncomputable def conB (C₀ C₁ : ℕ) : Semisentence LAct 2 := conBelow C₀ C₁ ⇜ ![#0]

theorem eval_conB_iff (S : Structure LAct V) (hS : Structure.lMap emb S = standardModel V) (C₀ C₁ : ℕ) (m k : V) :
    Semiformula.Eval (s := S) ![m, k] Empty.elim (conB C₀ C₁) ↔
      ∀ j : V, j + (C₀ : V) + (C₁ : V) * ‖m‖ ≤ m → ¬ LenBoxUnbounded TAct j (instB (⌜botF⌝ : V) m) := by
  unfold conB
  rw [Semiformula.eval_substs]
  have hv : (Semiterm.val (s := S) ![m, k] Empty.elim ∘ ![(#0 : Semiterm LAct Empty 2)]) = ![m] := by
    funext i; fin_cases i; rfl
  rw [hv]
  exact eval_conBelow_iff S hS C₀ C₁ m

/-- The `(m, k)`-instance of `conB` is the `m`-instance of `conBelow`: the sentence `NoShortCon` speaks of. -/
theorem inst2_conB (C₀ C₁ : ℕ) (m k : V) :
    inst2 (⌜conB C₀ C₁⌝ : V) m k = instB (⌜conBelow C₀ C₁⌝ : V) m := by
  have hv : IsSemitermVec LAct 1 2 ((⌜(Rew.emb (#0 : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]
    exact (IsSemitermVec.nil 2).adjoin (semiterm_quote_emb₂ _)
  have hq : (⌜conB C₀ C₁⌝ : V) =
      subst LAct ((⌜(Rew.emb (#0 : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) ∷ (0 : V))
        (⌜conBelow C₀ C₁⌝ : V) := by
    unfold conB
    rw [Sentence.quote_def, Semiformula.coe_subst_eq_subst_coe, Semiformula.quote_def,
      Semiformula.typed_quote_substs, Bootstrapping.Semiformula.val_substs, ← Semiformula.quote_def,
      ← Sentence.quote_def]
    congr 1
  unfold inst2 instB
  rw [hq, substs_substs (l := 1) (Sentence.quote_isSemiformul₁ _) (binNumeral2_semitermVec m k) hv,
    termSubstVec_cons₁ (semiterm_quote_emb₂ _).isUTerm]
  congr 2
  have e : (⌜(Rew.emb (#0 : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) = ^#0 := by simp [Rew.emb]
  rw [e, termSubst_bvar, nth_adjoin_zero]

end bridge

section bridgeThm

/-- **`TAct ⊢ ∀ k m, k ≤ 2m → Con(m − C·(‖k‖ + ‖m‖ + 1)) → Con(m − 2C − 2C·‖m‖)`**: with `k ≤ 2m` the slack
`C·(‖k‖ + ‖m‖ + 1)` is at most `2C + 2C·‖m‖`, and both sentences speak of proofs of `⊥`. -/
theorem tact_bridge (C : ℕ) : TAct ⊢ (∀¹ ∀¹ (wB 🡒 (con2 C 🡒 conB (2 * C) (2 * C))) : Sentence LAct) := by
  refine TAct_complete_of_readings _ fun M _ _ ↦ ?_
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have core : ∀ (k m : M), k ≤ 2 * m →
      (∀ j : M, j + (C : M) * (‖k‖ + ‖m‖ + 1) ≤ m → ¬ LenBoxUnbounded TAct j (inst2 (⌜botF2⌝ : M) m k)) →
      ∀ j : M, j + ((2 * C : ℕ) : M) + ((2 * C : ℕ) : M) * ‖m‖ ≤ m →
        ¬ LenBoxUnbounded TAct j (instB (⌜botF⌝ : M) m) := by
    intro k m hkm hcon j hj
    rw [instB_botF, ← inst2_botF2 m k]
    refine hcon j (le_trans ?_ hj)
    have hlk : ‖k‖ ≤ ‖m‖ + 1 := le_trans (length_monotone hkm) (length_two_mul_le m)
    push_cast
    calc j + (C : M) * (‖k‖ + ‖m‖ + 1) ≤ j + (C : M) * (‖m‖ + 1 + ‖m‖ + 1) := by gcongr
      _ = j + 2 * (C : M) + 2 * (C : M) * ‖m‖ := by ring
  have hwB : ∀ (k m : M), Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim wB → k ≤ 2 * m := by
    intro k m h
    unfold wB at h
    rw [eval_cmpF, eval_leS, val_idA, val_dblA] at h
    exact h
  constructor
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro k m hw hc
    have hw' : Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim wB := by
      rw [stdReadingV_eq_stdReading]; exact hw
    exact (eval_conB_iff (stdReading M) stdReading_lMap_emb _ _ m k).mpr
      (core k m (hwB k m hw') ((eval_con2_iff (stdReading M) stdReading_lMap_emb C m k).mp hc))
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro k m hw hc
    have hw' : Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim wB := by
      have e : Semiformula.lMap swap wB = wB :=
        lMap_swap_cmpF _ _ _ lMap_swap_leS lMap_swap_idA lMap_swap_dblA
      rw [stdReadingV_eq_stdReading, ← e]
      exact (Semiformula.eval_lMap (s₂ := stdReading M) (Φ := swap)).mpr hw
    exact (eval_conB_iff (swappedReading M) swappedReading_lMap_emb _ _ m k).mpr
      (core k m (hwB k m hw') ((eval_con2_iff (swappedReading M) swappedReading_lMap_emb C m k).mp hc))

/-- **The bridge, with its cost**: for `1 ≤ m` and `k ≤ 2m`, a proof of `Con(m − C·(‖k‖ + ‖m‖ + 1))` (the sentence
of `Cells/DupocCupodReduction`) of length `b` gives a proof of `Con(m − 2C − 2C·‖m‖)` — `conBelow`, the sentence
`NoShortCon` speaks of — of length `b + E·(‖m‖ + 2)²`. The comparison `k ≤ 2m` between numerals is QUADRATIC
(`Cells/QuadCompare`), which is what `NoShortCon`'s overhead allows. -/
theorem exists_bridge_box (C : ℕ) :
    ∃ E : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m b : V), 1 ≤ m → k ≤ 2 * m →
      LenBoxUnbounded TAct b (inst2 (⌜con2 C⌝ : V) m k) →
      LenBoxUnbounded TAct (b + (E : V) * ((‖m‖ + 2) * (‖m‖ + 2))) (instB (⌜conBelow (2 * C) (2 * C)⌝ : V) m) := by
  obtain ⟨Sq, hSq⟩ := exists_leFact_proofs_quad
  obtain ⟨Ct, hCt⟩ := exists_transfer2 wB (con2 C 🡒 conB (2 * C) (2 * C)) (tact_bridge C)
  set f1 := formulaLenMeta (con2 C : Semiproposition LAct 2) with hf1
  set f2 := formulaLenMeta (conB (2 * C) (2 * C) : Semiproposition LAct 2) with hf2
  refine ⟨Sq + 2 * Ct + 5 * (f1 * (7 * 1)) + 10 * (f2 * (7 * 1)) + 9, fun V _ _ k m b hm hkm hb ↦ ?_⟩
  have hmpos : 0 < m := lt_of_lt_of_le _root_.zero_lt_one hm
  have h2m : ‖2 * m‖ = ‖m‖ + 1 := length_two_mul_of_pos hmpos
  have hlk : ‖k‖ ≤ ‖m‖ + 1 := by rw [← h2m]; exact length_monotone hkm
  have ht : (1 : V) ≤ ‖m‖ + 2 := le_trans (by norm_num) le_add_self
  have htm : termLen LAct (binNumeral m) ≤ 7 * (‖m‖ + 2) :=
    calc termLen LAct (binNumeral m) ≤ 6 * ‖m‖ + 1 := termLen_binNumeral_le_V m
      _ ≤ 6 * (‖m‖ + 2) + (‖m‖ + 2) := add_le_add (mul_le_mul' le_rfl le_self_add) ht
      _ = 7 * (‖m‖ + 2) := by ring
  have htk : termLen LAct (binNumeral k) ≤ 7 * (‖m‖ + 2) :=
    calc termLen LAct (binNumeral k) ≤ 6 * ‖k‖ + 1 := termLen_binNumeral_le_V k
      _ ≤ 6 * (‖m‖ + 2) + (‖m‖ + 2) :=
        add_le_add (mul_le_mul' le_rfl (le_trans hlk (add_le_add le_rfl one_le_two))) ht
      _ = 7 * (‖m‖ + 2) := by ring
  -- the comparison `k ≤ 2m`, quadratic
  have h1 := hSq V k (2 * m) (‖m‖ + 2) hkm (by rw [h2m, add_assoc, one_add_one_eq_two])
  rw [← inst2_wB hm k] at h1
  -- the bridge, instantiated, then cut against the given proof
  have h2 := hCt V k m _ h1
  rw [inst2_quote_imp] at h2
  have h3 := lenBoxUnbounded_mp (isFormula_inst2_quote (con2 C) m k)
    (isFormula_inst2_quote (conB (2 * C) (2 * C)) m k) h2 hb
  rw [inst2_conB] at h3
  refine lenBoxUnbounded_mono_V ?_ h3
  -- bookkeeping, in the scale `t = ‖m‖ + 2`
  have hs2 : ‖k‖ + ‖m‖ + 1 ≤ 2 * (‖m‖ + 2) := by
    calc ‖k‖ + ‖m‖ + 1 ≤ (‖m‖ + 1) + ‖m‖ + 1 := by gcongr
      _ ≤ 2 * (‖m‖ + 2) := by
        have : (‖m‖ + 1) + ‖m‖ + 1 + 2 = 2 * (‖m‖ + 2) := by ring
        rw [← this]; exact le_self_add
  have hx1 := PLE_inst2 (con2 C) ht htm htk
  have hx2' : formulaLen LAct (instB (⌜conBelow (2 * C) (2 * C)⌝ : V) m) ≤ ((f2 * (7 * 1) : ℕ) : V) * (‖m‖ + 2) ^ 1 := by
    have := PLE_inst2 (conB (2 * C) (2 * C)) ht htm htk
    rwa [inst2_conB] at this
  have up : ∀ {x : V} {A : ℕ}, PLE (‖m‖ + 2) x A 1 → PLE (‖m‖ + 2) x A 2 := fun h ↦
    PLE.mono ht h le_rfl (by omega)
  have smul : ∀ (n : ℕ) [n.AtLeastTwo] {x : V} {A : ℕ}, PLE (‖m‖ + 2) x A 2 →
      PLE (‖m‖ + 2) ((OfNat.ofNat n : V) * x) (n * A) 2 := fun n _ x A h ↦
    PLE.mono ht (PLE.mul (PLE.literal n) h) le_rfl (by omega)
  have hq : PLE (‖m‖ + 2) ((Sq : V) * ((‖m‖ + 2) * (‖m‖ + 2))) Sq 2 := by
    unfold PLE; rw [pow_two]
  have hct : PLE (‖m‖ + 2) ((Ct : V) * (2 * (‖m‖ + 2))) (2 * Ct) 2 := by
    refine PLE.mono ht (show PLE (‖m‖ + 2) ((Ct : V) * (2 * (‖m‖ + 2))) (2 * Ct) 1 from ?_) le_rfl (by omega)
    unfold PLE; push_cast; rw [pow_one]; exact le_of_eq (by ring)
  have hc : PLE (‖m‖ + 2)
      ((Sq : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (Ct : V) * (2 * (‖m‖ + 2))
        + 5 * formulaLen LAct (inst2 (⌜con2 C⌝ : V) m k)
        + 10 * formulaLen LAct (instB (⌜conBelow (2 * C) (2 * C)⌝ : V) m) + 9)
      (Sq + 2 * Ct + 5 * (f1 * (7 * 1)) + 10 * (f2 * (7 * 1)) + 9) 2 :=
    ((((hq.add hct).add (smul 5 (up hx1))).add (smul 10 (up hx2'))).add
      (PLE.mono ht (PLE.literal 9) le_rfl (by omega)))
  calc _ ≤ (Sq : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (Ct : V) * (2 * (‖m‖ + 2)) + b
        + 5 * formulaLen LAct (inst2 (⌜con2 C⌝ : V) m k)
        + 10 * formulaLen LAct (instB (⌜conBelow (2 * C) (2 * C)⌝ : V) m) + 9 := by gcongr
    _ = b + ((Sq : V) * ((‖m‖ + 2) * (‖m‖ + 2)) + (Ct : V) * (2 * (‖m‖ + 2))
        + 5 * formulaLen LAct (inst2 (⌜con2 C⌝ : V) m k)
        + 10 * formulaLen LAct (instB (⌜conBelow (2 * C) (2 * C)⌝ : V) m) + 9) := by ring
    _ ≤ _ := add_le_add le_rfl (le_trans hc (le_of_eq (by rw [pow_two])))

end bridgeThm

/-! ### 2. At ℕ: the hinge, with budgets within a factor two, reduces to `NoShortCon`'s sentence -/

section atNat

lemma size_le_succ_of_le_two_mul {k m : ℕ} (h : k ≤ 2 * m) : Nat.size k ≤ Nat.size m + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self m
  rw [pow_succ]
  omega

/-- A quadratic function of the bit length is eventually below its argument (`poly_size_le_eventually` at ℕ). -/
lemma quad_size_le_eventually (E : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → E * Nat.size n * Nat.size n ≤ n := by
  obtain ⟨kHat, h⟩ := poly_size_le_eventually E 2
  refine ⟨kHat, fun n hn ↦ ?_⟩
  have hn' : kHat = n ∨ kHat < n := Or.inr hn
  have h1 := h ℕ n (le_def.mpr (by rw [natCast_nat]; exact hn'))
  rw [← size_eq_length, natCast_nat] at h1
  have h2 : E * Nat.size n ^ 2 ≤ n := by
    rcases le_def.mp h1 with e | e
    · exact Nat.le_of_eq e
    · exact Nat.le_of_lt e
  have e2 : E * Nat.size n ^ 2 = E * Nat.size n * Nat.size n := by ring
  rwa [e2] at h2

/-- **The reduction to `NoShortCon`'s own sentence.** If `DupocBot k` sees through `CupodBot m` and `k ≤ 2m`, then
`TAct` proves `Con_TAct(m − C₀ − C₁·size m)` — bounded consistency at CUPOD's budget, the one-variable sentence
`conBelow` — within `k + E·(size m + 2)²`. The overhead is quadratic in the bit length: the two-budget sentence of
`Cells/DupocCupodReduction` mentions `k`, and getting rid of it costs one comparison of numerals. -/
theorem hinge_reduces_to_conBelow_DupocBot_vs_CupodBot :
    ∃ C₀ C₁ E : ℕ, ∀ k m : ℕ, 1 ≤ m → k ≤ 2 * m → DupocSees k m →
      LenBox TAct (k + E * ((Nat.size m + 2) * (Nat.size m + 2)))
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta m)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨C, D, hD⟩ := hinge_reduces_to_literal_consistency_DupocBot_vs_CupodBot
  obtain ⟨E, hE⟩ := exists_bridge_box C
  refine ⟨2 * C, 2 * C, 2 * D + E, fun k m hm hkm h ↦ ?_⟩
  -- the arithmetic, on `Nat`'s order only
  have hsz := size_le_succ_of_le_two_mul hkm
  have hbd : k + D * (Nat.size k + Nat.size m + 1) + E * ((Nat.size m + 2) * (Nat.size m + 2))
      ≤ k + (2 * D + E) * ((Nat.size m + 2) * (Nat.size m + 2)) := by
    have hXX : Nat.size m + 2 ≤ (Nat.size m + 2) * (Nat.size m + 2) := Nat.le_mul_self _
    have h1 : Nat.size k + Nat.size m + 1 ≤ 2 * ((Nat.size m + 2) * (Nat.size m + 2)) := by
      generalize (Nat.size m + 2) * (Nat.size m + 2) = Y at hXX ⊢
      omega
    have h2 := Nat.mul_le_mul_left D h1
    linarith
  have hbd' := Nat.eq_or_lt_of_le hbd
  have hm' : 1 = m ∨ 1 < m := Nat.eq_or_lt_of_le hm
  have hkm' : k = 2 * m ∨ k < 2 * m := Nat.eq_or_lt_of_le hkm
  have h1 := (lenBoxUnbounded_iff_lenBox _ _).mpr (hD k m h)
  have h2 := hE ℕ k m _ (le_def.mpr hm') (le_def.mpr hkm') h1
  rw [← size_eq_length, natCast_nat] at h2
  have h3 := lenBoxUnbounded_mono_V (le_def.mpr hbd') h2
  have hq : instB (⌜conBelow (2 * C) (2 * C)⌝ : ℕ) m =
      ⌜(conBelow (2 * C) (2 * C) ⇜ ![Semiterm.lMap emb (binNumeralMeta m)] : Sentence LAct)⌝ := by
    have := quote_instB (V := ℕ) (conBelow (2 * C) (2 * C)) m
    rwa [natCast_nat] at this
  rw [← hq]
  exact (lenBoxUnbounded_iff_lenBox _ _).mp h3

end atNat

/-! ### 3. Under `NoShortCon`: no bot sees through a bot whose budget is at least its own, up to a quadratic margin -/

section band

/-- **Under `NoShortCon`, `DupocBot k` does not see through `CupodBot m` unless its budget exceeds Cupod's by more
than any fixed multiple of `(size m)²`**: for every `E`, for all large `m` and every `k ≤ m + E·(size m)²`. Seeing
through would be a proof of `Con_TAct(m − O(log m))` within `m + O((log m)²)`. -/
theorem NoShortCon.not_dupocSees_near (h : NoShortCon) (E : ℕ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ < m → ∀ k : ℕ, k ≤ m + E * Nat.size m * Nat.size m → ¬ DupocSees k m := by
  obtain ⟨C₀, C₁, E', red⟩ := hinge_reduces_to_conBelow_DupocBot_vs_CupodBot
  obtain ⟨m₁, h₁⟩ := h C₀ C₁ (4 * E') (4 * E') (E' + E)
  obtain ⟨m₂, h₂⟩ := quad_size_le_eventually E
  refine ⟨m₁ + m₂, fun m hm k hk hS ↦ h₁ m (by omega) ?_⟩
  have hq := h₂ m (by omega)
  have h3 := red k m (by omega) (by omega) hS
  have hbd : k + E' * ((Nat.size m + 2) * (Nat.size m + 2))
      ≤ m + 4 * E' + 4 * E' * Nat.size m + (E' + E) * Nat.size m * Nat.size m := by
    have e : E' * ((Nat.size m + 2) * (Nat.size m + 2))
        = 4 * E' + 4 * E' * Nat.size m + E' * Nat.size m * Nat.size m := by ring
    have e' : (E' + E) * Nat.size m * Nat.size m
        = E' * Nat.size m * Nat.size m + E * Nat.size m * Nat.size m := by ring
    rw [e, e']
    omega
  exact lenBox_mono_V (le_def.mpr (Nat.eq_or_lt_of_le hbd)) h3

/-- **Under `NoShortCon`, the smaller `DupocBot` never sees through the larger `CupodBot`** (large `m`, every
`k ≤ m`). -/
theorem noShortCon_DupocBot_blind_below (h : NoShortCon) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ < m → ∀ k : ℕ, k ≤ m → ¬ DupocSees k m := by
  obtain ⟨m₀, h₀⟩ := h.not_dupocSees_near 0
  exact ⟨m₀, fun m hm k hk ↦ h₀ m hm k (le_trans hk (Nat.le_add_right _ _))⟩

/-- **Under `NoShortCon`, the smaller `CupodBot` never sees through the larger `DupocBot`** (large `k`, every
`m ≤ k`) — the transposed statement. -/
theorem noShortCon_CupodBot_blind_below (h : NoShortCon) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, m ≤ k → ¬ CupodSees k m := by
  obtain ⟨k₀, h₀⟩ := noShortCon_DupocBot_blind_below h
  exact ⟨k₀, fun k hk m hm hc ↦ h₀ k hk m hm ((cupodSees_iff_dupocSees_swap k m).mp hc)⟩

/-- **The `(D, C)` band around the diagonal, under `NoShortCon`.** For every `E`, for all large `k` and `m` whose
difference is at most `E` times the squared bit length of the smaller one, `DupocBot k × CupodBot m = (D, C)`:
neither bot sees through the other. At `k = m` this is the red cell, a theorem with no hypothesis
(`Cells/DupocCupodRegimes.not_dupocSees_self`); off the diagonal it is one question, the proof length of bounded
consistency. -/
theorem noShortCon_DupocBot_vs_CupodBot_band (h : NoShortCon) (E : ℕ) :
    ∃ n₀ : ℕ, ∀ k m : ℕ, n₀ < k → n₀ < m →
      k ≤ m + E * Nat.size m * Nat.size m → m ≤ k + E * Nat.size k * Nat.size k →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .C) := by
  obtain ⟨n₀, h₀⟩ := h.not_dupocSees_near E
  exact ⟨n₀, fun k m hk hm h1 h2 ↦ (tri_DupocBot_vs_CupodBot k m).2.2 (h₀ m hm k h1)
    (fun hc ↦ h₀ k hk m h2 ((cupodSees_iff_dupocSees_swap k m).mp hc))⟩

/-- **Under `NoShortCon`, `(C, C)` needs a Dupoc budget ABOVE Cupod's and `(D, D)` a Cupod budget above Dupoc's**:
for large budgets, `k ≤ m` leaves only `(D, C)` and `(D, D)`, and `m ≤ k` only `(D, C)` and `(C, C)`. -/
theorem noShortCon_DupocBot_vs_CupodBot_order (h : NoShortCon) :
    ∃ n₀ : ℕ, ∀ k m : ℕ, n₀ < k → n₀ < m →
      (DupocSees k m → m < k) ∧ (CupodSees k m → k < m) := by
  obtain ⟨n₀, h₀⟩ := noShortCon_DupocBot_blind_below h
  refine ⟨n₀, fun k m hk hm ↦ ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩⟩
  · by_contra hc
    exact h₀ m hm k (by omega) hS
  · by_contra hc
    exact h₀ k hk m (by omega) ((cupodSees_iff_dupocSees_swap k m).mp hS)

end band

/-! ### 4. On the template: a constant stagger does not break the red cell -/

section template

/-- **`DupocBot k × CupodBot (k + c) = (D, C)` for all large `k`, under `NoShortCon`**, for every constant `c`. Not
a cell: two budgets (the convention of `Outcome/Staggered`), and a hypothesis. -/
theorem noShortCon_staggered_DupocBot_vs_CupodBot_shift (h : NoShortCon) (c : ℕ) :
    OutcomeSpecA .eventual (bot DupocBot) (bot fun k ↦ CupodBot (k + c)) (some (.D, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨n₀, h₀⟩ := noShortCon_DupocBot_vs_CupodBot_band h 1
    refine ⟨n₀ + 2 ^ c, fun k hk ↦ ?_⟩
    have hk1 : n₀ < k := lt_of_le_of_lt (Nat.le_add_right _ _) hk
    have hc : c < Nat.size k := Nat.lt_size.mpr (le_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hk))
    have hcc : c ≤ 1 * Nat.size k * Nat.size k := by
      rw [one_mul]; exact le_trans hc.le (Nat.le_mul_self _)
    have := h₀ k (k + c) (by omega) (by omega) (by omega) (by omega)
    exact OutcomeAtA.of_evalGraph₂ this.1 this.2)

/-- **`DupocBot (k + c) × CupodBot k = (D, C)` for all large `k`, under `NoShortCon`**, for every constant `c`. -/
theorem noShortCon_staggered_DupocBot_shift_vs_CupodBot (h : NoShortCon) (c : ℕ) :
    OutcomeSpecA .eventual (bot fun k ↦ DupocBot (k + c)) (bot CupodBot) (some (.D, .C)) :=
  OutcomeSpecA.eventual_of (by
    obtain ⟨n₀, h₀⟩ := noShortCon_DupocBot_vs_CupodBot_band h 1
    refine ⟨n₀ + 2 ^ c, fun k hk ↦ ?_⟩
    have hk1 : n₀ < k := lt_of_le_of_lt (Nat.le_add_right _ _) hk
    have hc : c < Nat.size k := Nat.lt_size.mpr (le_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hk))
    have hcc : c ≤ 1 * Nat.size k * Nat.size k := by
      rw [one_mul]; exact le_trans hc.le (Nat.le_mul_self _)
    have := h₀ (k + c) k (by omega) (by omega) (by omega) (by omega)
    exact OutcomeAtA.of_evalGraph₂ this.1 this.2)

end template

end ArithS
