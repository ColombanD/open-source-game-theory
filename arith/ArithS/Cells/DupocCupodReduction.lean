import ArithS.Cells.DupocCupodFar

/-!
# ArithS.Cells.DupocCupodReduction — DupocBot `k` × CupodBot `m`: the hinge IS bounded consistency at the other budget (2026-12-02)

`Cells/DupocCupodRegimes` reduces the pair to two hinges; `Cells/DupocCupodFar` decides them when one budget is below
the bit length of the other. This module says what the hinge IS in between, in both directions, at EVERY pair of
budgets — the two-budget form of `Cells/FloorDichotomy` §5 (DupocBot × DBot at one budget).

`DupocSees k m` — "`DupocBot k` proves within `k` that `CupodBot m` cooperates with it". Cupod cooperates exactly
when its search FAILS, and the evaluator's search clause holds in every model, so `TAct` proves, uniformly:

    tact_qDC_imp_negTwin2  : ∀ k m, qDC(m, k) → (¬□_m σ(m, k) ∨ ¬□_m τσ(m, k))
    tact_conjTwin2_imp_qDC : ∀ k m, (¬□_m σ(m, k) ∧ ¬□_m τσ(m, k)) → qDC(m, k)

with `σ(m, k)` = Cupod's guard "`DupocBot k` plays D against `CupodBot m`" (`qCD`) and `□_m` the box at the SECOND
budget as a formula (`box2`). The τ-twin is there because `TAct` cannot tell its two readings apart; at ℕ the two
twins are equivalent and each side says exactly `¬ CupodSees k m` (`negTwin2_true_iff`, `conjTwin2_true_iff`).
Instantiating at the two numerals costs a length LINEAR in the two bit lengths (`exists_transfer2`), so:

* **`hinge_reduces_to_bounded_consistency_DupocBot_vs_CupodBot`**: `DupocSees k m` ⇒ `TAct` proves within
  `k + C·(size k + size m + 1)` that Cupod's guard has no proof within `m`.
* **`bounded_consistency_reduces_to_hinge_DupocBot_vs_CupodBot`**: a proof of that within `j`, with
  `j + C·(size k + size m + 1) ≤ k`, ⇒ `DupocSees k m`.

So, up to an additive `O(size k + size m)`: **`DupocBot k` sees through `CupodBot m` iff `TAct` proves, at length
`k`, the consistency of length-`m` proofs for one sentence.** By the duality (`cupodSees_iff_dupocSees_swap`) the
other hinge is the same statement with `k` and `m` exchanged. The pair measures the proof length of bounded
consistency: `(C, C)` when `k` reaches it for `m`, `(D, D)` when `m` reaches it for `k`, `(D, C)` in between.

And literally (one direction, as in `Cells/ConReduction`): **`hinge_reduces_to_literal_consistency_…`** —
`DupocSees k m` ⇒ `TAct` proves `Con_TAct(m − C·(size k + size m + 1))` (no proof of `⊥`; `con2`, `con2_true_iff`)
within `k + D·(size k + size m + 1)`.

NOT here: the band `(D, C)` around `k = m` from `Outcome/NoShortCon`. That hypothesis speaks of the ONE-variable
sentence `conBelow C₀ C₁ (m)`; `con2 C (m, k)` is a different sentence (its slack carries `size k`), and turning one
into the other inside a proof needs `k ≤ m` between numerals, whose proof (cubic) exceeds the quadratic overhead
`NoShortCon` allows.

1. `box2 χ`: `□_m χ(m, k)` as a formula (`inst2Graph`, `eval_box2_iff`).
2. `qCD`, its instance equations (`guardCode_CD`, `guardCode_CDT`), `negTwin2`, `conjTwin2`.
3. The two uniform theorems.
4. `exists_transfer2`: a `TAct`-theorem `∀ k m, A → R` transfers proofs at every pair of numerals at a linear cost.
5. At ℕ: the reduction, its converse, the truth lemmas.
6. Literal consistency: `con2`, `tact_qDC_imp_con2`, the reduction.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The box at the second budget: `□_m χ(m, k)` as a formula -/

section box2

/-- The Σ₁ graph of `inst2` (`y n m k`): the two numerals, the two-entry vector, the substitution. -/
noncomputable def inst2Graph : 𝚺₁.Semisentence 4 := .mkSigma
  “y n m k. ∃ tm, !binNumeralGraph tm m ∧ ∃ tk, !binNumeralGraph tk k ∧ ∃ v, !adjoinDef v tk 0 ∧
    ∃ w, !adjoinDef w tm v ∧ !(substsGraph LAct) y w n”

instance inst2.defined : 𝚺₁-Function₃ (inst2 : V → V → V → V) via inst2Graph := .mk fun v ↦ by
  simp [inst2Graph, inst2]

/-- `box2Core (n, m, k)`: the `(m, k)`-instance of the code `n` is provable within the budget `m`. -/
noncomputable def box2Core : Semisentence ℒₒᵣ 3 :=
  “n m k. ∃ g, !inst2Graph g n m k ∧ !(lenBoxUnboundedDef TAct) m g”

lemma eval_box2Core (n m k : V) :
    Semiformula.Eval (s := standardModel V) ![n, m, k] Empty.elim box2Core ↔
      LenBoxUnbounded TAct m (inst2 n m k) := by
  simp [box2Core, inst2.defined.iff, (LenBoxUnbounded.defined (V := V) TAct).iff]

noncomputable def box2CoreA : Semisentence LAct 3 := Semiformula.lMap emb box2Core

/-- **`box2 χ (m, k) := □_m χ(m, k)`**: the `(m, k)`-instance of `χ` is provable within the budget `m` (`#0`), the
code `⌜χ⌝` as Foundation's Gödel numeral (a constant, never evaluated). -/
noncomputable def box2 (χ : Semisentence LAct 2) : Semisentence LAct 2 :=
  box2CoreA ⇜ ![Semiterm.lMap emb (⌜χ⌝ : ArithmeticSemiterm Empty 2), #0, #1]

/-- **The semantics of `box2`** in every `LAct`-structure on `V` whose `ℒₒᵣ`-reduct is standard:
reading-independent. -/
theorem eval_box2_iff (χ : Semisentence LAct 2) (S : Structure LAct V)
    (hS : Structure.lMap emb S = standardModel V) (m k : V) :
    Semiformula.Eval (s := S) ![m, k] Empty.elim (box2 χ) ↔ LenBoxUnbounded TAct m (inst2 (⌜χ⌝ : V) m k) := by
  unfold box2
  rw [Semiformula.eval_substs]
  have hv : (Semiterm.val (s := S) ![m, k] Empty.elim ∘
      ![Semiterm.lMap emb (⌜χ⌝ : ArithmeticSemiterm Empty 2), #0, #1]) = ![(⌜χ⌝ : V), m, k] := by
    funext i; fin_cases i
    · exact val_lMap_gödel S hS χ _
    · rfl
    · rfl
  rw [hv]
  unfold box2CoreA
  rw [Semiformula.eval_lMap, hS]
  exact eval_box2Core _ _ _

end box2

/-! ### 2. Cupod's guard at two budgets, and the two twin statements -/

section twins

/-- Cupod's guard against Dupoc at two budgets: "`DupocBot k` plays D against `CupodBot m`" (me-triple at
`#0` = `m`, opp-triple at `#1` = `k`) — the sentence `σ` whose search within `m` must FAIL for Cupod to cooperate. -/
noncomputable def qCD : Semisentence LAct 2 :=
  qT2 gCu (ren 0 (TS gCu 1)) (uS gCu 1) (wS gCu 1) (ren 1 (TS gDu 0)) (uS gDu 0) (wS gDu 0)

lemma hX_m_Cu (m k : V) :
    termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V))
      (⌜(Rew.emb (ren 0 (TS gCu 1)) : SyntacticSemiterm LAct 2)⌝ : V) = codeTerm (canonical (SV gCu 1 m)) := by
  rw [termSubst_ren_zero]; exact hX_SV gCu 1 (Or.inr rfl) m

/-- Cupod's guard code against Dupoc is the `(m, k)`-instance of `⌜qCD⌝`. -/
theorem guardCode_CD (m k : V) :
    guardCode (⌜gCu⌝ : V) (SV gCu 1 m) (SV gDu 0 k) = inst2 (⌜qCD⌝ : V) m k :=
  guardCode_qT2_eq_inst2 gCu m k _ _ _ _ _ _ (hX_m_Cu m k) (hU_SV gCu 1 (Or.inr rfl) m)
    (hW_SV gCu 1 (Or.inr rfl) m) (hX_k m k) (hU_SV gDu 0 (Or.inl rfl) k) (hW_SV gDu 0 (Or.inl rfl) k)

/-- The τ-twin: Dupoc's guard at budget `m` against Cupod at budget `k` is the `(m, k)`-instance of `τ qCD`. -/
theorem guardCode_CDT (m k : V) :
    guardCode (⌜gDu⌝ : V) (SV gDu 0 m) (SV gCu 1 k) = inst2 (⌜Semiformula.lMap swap qCD⌝ : V) m k := by
  have := guardCode_qT2_swap_eq_inst2 gCu m k _ _ _ _ _ _ (hX_m_Cu m k) (hU_SV gCu 1 (Or.inr rfl) m)
    (hW_SV gCu 1 (Or.inr rfl) m) (hX_k m k) (hU_SV gDu 0 (Or.inl rfl) k) (hW_SV gDu 0 (Or.inl rfl) k)
  rwa [transposeCode_SV gCu 1 (Or.inr rfl), transposeCode_SV gDu 0 (Or.inl rfl), lMap_swap_gCu, lMap_swap_gDu] at this

/-- "Cupod's guard, or its τ-twin, is NOT provable within `m`". -/
noncomputable def negTwin2 : Semisentence LAct 2 := ∼ box2 qCD ⋎ ∼ box2 (Semiformula.lMap swap qCD)

/-- "NEITHER Cupod's guard nor its τ-twin is provable within `m`". -/
noncomputable def conjTwin2 : Semisentence LAct 2 := ∼ box2 qCD ⋏ ∼ box2 (Semiformula.lMap swap qCD)

theorem eval_negTwin2_iff (S : Structure LAct V) (hS : Structure.lMap emb S = standardModel V) (m k : V) :
    Semiformula.Eval (s := S) ![m, k] Empty.elim negTwin2 ↔
      (¬ LenBoxUnbounded TAct m (inst2 (⌜qCD⌝ : V) m k) ∨
        ¬ LenBoxUnbounded TAct m (inst2 (⌜Semiformula.lMap swap qCD⌝ : V) m k)) := by
  unfold negTwin2
  simp only [LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.or_eq,
    LogicalConnective.Prop.neg_eq]
  rw [eval_box2_iff _ S hS, eval_box2_iff _ S hS]

theorem eval_conjTwin2_iff (S : Structure LAct V) (hS : Structure.lMap emb S = standardModel V) (m k : V) :
    Semiformula.Eval (s := S) ![m, k] Empty.elim conjTwin2 ↔
      (¬ LenBoxUnbounded TAct m (inst2 (⌜qCD⌝ : V) m k) ∧
        ¬ LenBoxUnbounded TAct m (inst2 (⌜Semiformula.lMap swap qCD⌝ : V) m k)) := by
  unfold conjTwin2
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.and_eq,
    LogicalConnective.Prop.neg_eq]
  rw [eval_box2_iff _ S hS, eval_box2_iff _ S hS]

end twins

/-! ### 3. The two uniform theorems -/

section uniformThms

/-- **`TAct ⊢ ∀ k m, qDC(m, k) → negTwin2(m, k)`**: in every model and both readings, if Cupod cooperates with
Dupoc then Cupod's guard (standard reading) or its τ-twin (swapped reading) was not found within `m`. -/
theorem tact_qDC_imp_negTwin2 : TAct ⊢ (∀¹ ∀¹ (qDC 🡒 negTwin2) : Sentence LAct) := by
  refine TAct_complete_of_readings _ fun M _ _ ↦ ?_
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  constructor
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro k m hr
    have hr' : Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim qDC := by
      rw [stdReadingV_eq_stdReading]; exact hr
    rw [eval_qDC_iff] at hr'
    obtain ⟨n, hn⟩ := hr'
    refine (eval_negTwin2_iff (stdReading M) stdReading_lMap_emb m k).mpr (Or.inl ?_)
    rw [lenBoxUnbounded_iff_lenBox, ← guardCode_CD]
    exact not_found_of_SV_play hn (by simp)
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro k m hr
    have hr' : Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim (Semiformula.lMap swap qDC) := by
      rw [stdReadingV_eq_stdReading]
      exact (Semiformula.eval_lMap (s₂ := stdReading M) (Φ := swap)).mpr hr
    rw [eval_qDCT_iff] at hr'
    obtain ⟨n, hn⟩ := hr'
    refine (eval_negTwin2_iff (swappedReading M) swappedReading_lMap_emb m k).mpr (Or.inr ?_)
    rw [lenBoxUnbounded_iff_lenBox, ← guardCode_CDT]
    exact not_found_of_SV_play hn (by simp)

/-- **`TAct ⊢ ∀ k m, conjTwin2(m, k) → qDC(m, k)`**: neither guard found ⇒ the else-branch ⇒ Cupod cooperates
(Dupoc defects, in the swapped reading). -/
theorem tact_conjTwin2_imp_qDC : TAct ⊢ (∀¹ ∀¹ (conjTwin2 🡒 qDC) : Sentence LAct) := by
  refine TAct_complete_of_readings _ fun M _ _ ↦ ?_
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  constructor
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro k m h
    obtain ⟨h1, _⟩ := (eval_conjTwin2_iff (stdReading M) stdReading_lMap_emb m k).mp h
    rw [lenBoxUnbounded_iff_lenBox, ← guardCode_CD] at h1
    have hq : Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim qDC := by
      rw [eval_qDC_iff]
      exact ⟨2, by simpa using SV_else_V gCu 1 m (SV gDu 0 k) h1⟩
    rw [stdReadingV_eq_stdReading] at hq
    exact hq
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro k m h
    obtain ⟨_, h2⟩ := (eval_conjTwin2_iff (swappedReading M) swappedReading_lMap_emb m k).mp h
    rw [lenBoxUnbounded_iff_lenBox, ← guardCode_CDT] at h2
    have hq : Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim (Semiformula.lMap swap qDC) := by
      rw [eval_qDCT_iff]
      exact ⟨2, by simpa using SV_else_V gDu 0 m (SV gCu 1 k) h2⟩
    rw [stdReadingV_eq_stdReading] at hq
    exact (Semiformula.eval_lMap (s₂ := stdReading M) (Φ := swap)).mp hq

end uniformThms

/-! ### 4. A provable implication transfers proofs at two numerals, at a linear cost -/

section transfer

/-- The two numerals have at most `7·(‖k‖ + ‖m‖ + 1)` symbols. -/
lemma numeral_scale (k m : V) :
    termLen LAct (binNumeral m) ≤ 7 * (‖k‖ + ‖m‖ + 1) ∧ termLen LAct (binNumeral k) ≤ 7 * (‖k‖ + ‖m‖ + 1) := by
  constructor
  · calc termLen LAct (binNumeral m) ≤ 6 * ‖m‖ + 1 := termLen_binNumeral_le_V m
      _ ≤ 6 * (‖k‖ + ‖m‖ + 1) + (‖k‖ + ‖m‖ + 1) :=
        add_le_add (mul_le_mul' le_rfl (le_trans le_add_self le_self_add)) le_add_self
      _ = 7 * (‖k‖ + ‖m‖ + 1) := by ring
  · calc termLen LAct (binNumeral k) ≤ 6 * ‖k‖ + 1 := termLen_binNumeral_le_V k
      _ ≤ 6 * (‖k‖ + ‖m‖ + 1) + (‖k‖ + ‖m‖ + 1) :=
        add_le_add (mul_le_mul' le_rfl (le_trans le_self_add le_self_add)) le_add_self
      _ = 7 * (‖k‖ + ‖m‖ + 1) := by ring

/-- **A `TAct`-theorem `∀ k m, A(m, k) → R(m, k)` transfers proofs at every pair of numerals, at a cost linear in
the two bit lengths**, in every model: two instantiations and one modus ponens. -/
theorem exists_transfer2 (A R : Semisentence LAct 2) (h : TAct ⊢ (∀¹ ∀¹ (A 🡒 R) : Sentence LAct)) :
    ∃ C : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m b : V),
      LenBoxUnbounded TAct b (inst2 (⌜A⌝ : V) m k) →
      LenBoxUnbounded TAct (b + (C : V) * (‖k‖ + ‖m‖ + 1)) (inst2 (⌜R⌝ : V) m k) := by
  obtain ⟨N₀, hN₀⟩ := exists_lenBoxUnbounded_V_of_proof _ h
  set fφ := formulaLenMeta ((A 🡒 R : Semisentence LAct 2) : Semiproposition LAct 2) with hfφ
  set fχ := fφ + 1 with hfχ
  set fA := formulaLenMeta (A : Semiproposition LAct 2) with hfA
  set fR := formulaLenMeta (R : Semiproposition LAct 2) with hfR
  refine ⟨N₀ + 5 * (fχ * (7 * 1)) + 3 * fχ + 7 * 1 + 7 + 8 * (fφ * (7 * 1)) + 7 * 1 + 7
    + 5 * (fA * (7 * 1)) + 10 * (fR * (7 * 1)) + 9, fun V _ _ k m b hb ↦ ?_⟩
  obtain ⟨htm, htk⟩ := numeral_scale k m
  have hs : (1 : V) ≤ ‖k‖ + ‖m‖ + 1 := le_add_self
  -- the universal theorem, instantiated at `k`, then at `m`
  have h0 := hN₀ V
  rw [quote_all_sentence] at h0
  have h1 := lenBoxUnbounded_instB_V' (k := k) (Sentence.quote_isSemiformul₁ (∀¹ (A 🡒 R) : Semisentence LAct 1)) h0
  rw [instB_eq_numVec, quote_allₙ (n := 1)] at h1
  have hp : IsSemiformula LAct ((([k] : List V).length : V) + 1) (⌜(A 🡒 R : Semisentence LAct 2)⌝ : V) := by
    have := isSemiformula_quote₂ (V := V) (A 🡒 R)
    simpa [one_add_one_eq_two] using this
  have hB : ∀ y ∈ [m, k], termLen LAct (binNumeral y) ≤ 7 * (‖k‖ + ‖m‖ + 1) := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact htm
    · exact htk
  have h2 := inst_step hp m hB h1
  rw [← inst2_eq_numVec, inst2_quote_imp] at h2
  have h3 := lenBoxUnbounded_mp (isFormula_inst2_quote A m k) (isFormula_inst2_quote R m k) h2 hb
  refine lenBoxUnbounded_mono_V ?_ h3
  rw [formulaLen_all (isSemiformula_quote₂ (A 🡒 R)).isUFormula, formulaLen_quoteₙ, ← hfφ, ← Nat.cast_succ,
    show fφ.succ = fχ from rfl]
  -- the bookkeeping: everything beyond `b` is linear in the scale
  have hxA := PLE_inst2 A hs htm htk
  have hxR := PLE_inst2 R hs htm htk
  have h7 : PLE (‖k‖ + ‖m‖ + 1) (7 * (‖k‖ + ‖m‖ + 1)) (7 * 1) 1 :=
    PLE.mono hs (PLE.mul (PLE.literal 7) PLE.var) le_rfl (by omega)
  have cst : ∀ a : ℕ, PLE (‖k‖ + ‖m‖ + 1) (a : V) a 1 := fun a ↦ PLE.mono hs (PLE.const a) le_rfl (Nat.zero_le 1)
  have litc : ∀ (n : ℕ) [n.AtLeastTwo], PLE (‖k‖ + ‖m‖ + 1) (OfNat.ofNat n : V) n 1 := fun n _ ↦
    PLE.mono hs (PLE.literal n) le_rfl (Nat.zero_le 1)
  have smul : ∀ (n : ℕ) [n.AtLeastTwo] {x : V} {a : ℕ}, PLE (‖k‖ + ‖m‖ + 1) x a 1 →
      PLE (‖k‖ + ‖m‖ + 1) ((OfNat.ofNat n : V) * x) (n * a) 1 := fun n _ x a hx ↦
    PLE.mono hs (PLE.mul (PLE.literal n) hx) le_rfl (by omega)
  have cmul : ∀ (c : ℕ) {x : V} {a : ℕ}, PLE (‖k‖ + ‖m‖ + 1) x a 1 →
      PLE (‖k‖ + ‖m‖ + 1) ((c : V) * x) (c * a) 1 := fun c x a hx ↦
    PLE.mono hs (PLE.mul (PLE.const c) hx) le_rfl (by omega)
  have hc : PLE (‖k‖ + ‖m‖ + 1)
      ((N₀ : V) + 5 * ((fχ : V) * (7 * (‖k‖ + ‖m‖ + 1))) + 3 * (fχ : V) + 7 * (‖k‖ + ‖m‖ + 1) + 7
        + 8 * ((fφ : V) * (7 * (‖k‖ + ‖m‖ + 1))) + 7 * (‖k‖ + ‖m‖ + 1) + 7
        + 5 * formulaLen LAct (inst2 (⌜A⌝ : V) m k) + 10 * formulaLen LAct (inst2 (⌜R⌝ : V) m k) + 9)
      (N₀ + 5 * (fχ * (7 * 1)) + 3 * fχ + 7 * 1 + 7 + 8 * (fφ * (7 * 1)) + 7 * 1 + 7
        + 5 * (fA * (7 * 1)) + 10 * (fR * (7 * 1)) + 9) 1 :=
    ((((((((((cst N₀).add (smul 5 (cmul fχ h7))).add (smul 3 (cst fχ))).add h7).add (litc 7)).add
      (smul 8 (cmul fφ h7))).add h7).add (litc 7)).add (smul 5 hxA)).add (smul 10 hxR)).add (litc 9)
  have hc' := le_trans hc (le_of_eq (by rw [pow_one]))
  calc _ ≤ (N₀ : V) + 5 * ((fχ : V) * (7 * (‖k‖ + ‖m‖ + 1))) + 3 * (fχ : V) + 7 * (‖k‖ + ‖m‖ + 1) + 7
        + 8 * ((fφ : V) * (7 * (‖k‖ + ‖m‖ + 1))) + 7 * (‖k‖ + ‖m‖ + 1) + 7 + b
        + 5 * formulaLen LAct (inst2 (⌜A⌝ : V) m k) + 10 * formulaLen LAct (inst2 (⌜R⌝ : V) m k) + 9 := by gcongr
    _ = b + ((N₀ : V) + 5 * ((fχ : V) * (7 * (‖k‖ + ‖m‖ + 1))) + 3 * (fχ : V) + 7 * (‖k‖ + ‖m‖ + 1) + 7
        + 8 * ((fφ : V) * (7 * (‖k‖ + ‖m‖ + 1))) + 7 * (‖k‖ + ‖m‖ + 1) + 7
        + 5 * formulaLen LAct (inst2 (⌜A⌝ : V) m k) + 10 * formulaLen LAct (inst2 (⌜R⌝ : V) m k) + 9) := by ring
    _ ≤ _ := add_le_add le_rfl hc'

end transfer

/-! ### 5. At ℕ: the reduction, its converse, and what the conclusion says -/

section atNat

/-- Dupoc's hinge is a statement about the `(m, k)`-instance of `qDC`. -/
theorem dupocSees_iff_lenBox (k m : ℕ) : DupocSees k m ↔ LenBox TAct k (inst2 (⌜qDC⌝ : ℕ) m k) := by
  unfold DupocSees
  rw [progCode_DupocBot_SV, progCode_CupodBot_SV, templateCode_eq_quote_template phiDu rfl, ← guardCode_DC (V := ℕ)]
  exact Iff.rfl

/-- Cupod's hinge is a statement about the `(m, k)`-instance of `qCD`. -/
theorem cupodSees_iff_lenBox (k m : ℕ) : CupodSees k m ↔ LenBox TAct m (inst2 (⌜qCD⌝ : ℕ) m k) := by
  unfold CupodSees
  rw [progCode_DupocBot_SV, progCode_CupodBot_SV, templateCode_eq_quote_template phiCu rfl, ← guardCode_CD (V := ℕ)]
  exact Iff.rfl

/-- The τ-twin of Cupod's guard is found within `m` exactly when Cupod's guard is (the duality of
`Cells/DupocCupodRegimes`, on the instances). -/
theorem lenBox_qCD_swap_iff (k m : ℕ) :
    LenBox TAct m (inst2 (⌜Semiformula.lMap swap qCD⌝ : ℕ) m k) ↔ CupodSees k m := by
  rw [cupodSees_iff_dupocSees_swap k m]
  unfold DupocSees
  rw [progCode_DupocBot_SV, progCode_CupodBot_SV, templateCode_eq_quote_template phiDu rfl, ← guardCode_CDT (V := ℕ)]
  exact Iff.rfl

/-- **At ℕ, `negTwin2(m, k)` says exactly "`CupodBot m` does NOT find its guard against `DupocBot k`"**: the two
disjuncts are equivalent by the τ-symmetry of `TAct`'s proofs. -/
theorem negTwin2_true_iff (k m : ℕ) :
    Semiformula.Eval (s := stdReadingV ℕ) ![m, k] Empty.elim negTwin2 ↔ ¬ CupodSees k m := by
  rw [eval_negTwin2_iff (stdReadingV ℕ) (stdReadingV_lMap_emb ℕ), lenBoxUnbounded_iff_lenBox, lenBoxUnbounded_iff_lenBox,
    lenBox_qCD_swap_iff, ← cupodSees_iff_lenBox, or_self]

/-- **At ℕ, `conjTwin2(m, k)` says the same.** -/
theorem conjTwin2_true_iff (k m : ℕ) :
    Semiformula.Eval (s := stdReadingV ℕ) ![m, k] Empty.elim conjTwin2 ↔ ¬ CupodSees k m := by
  rw [eval_conjTwin2_iff (stdReadingV ℕ) (stdReadingV_lMap_emb ℕ), lenBoxUnbounded_iff_lenBox, lenBoxUnbounded_iff_lenBox,
    lenBox_qCD_swap_iff, ← cupodSees_iff_lenBox, and_self]

/-- **THE REDUCTION, at two budgets.** If `DupocBot k` sees through `CupodBot m` — it proves within `k` that
`CupodBot m` cooperates with it — then `TAct` proves, within `k + C·(size k + size m + 1)`, that `CupodBot m`'s
guard is NOT provable within `m` (`negTwin2`; `negTwin2_true_iff`): bounded consistency for one sentence at level
`m`, proved at length `≈ k`. One standard `C`, every `k`, `m`. -/
theorem hinge_reduces_to_bounded_consistency_DupocBot_vs_CupodBot :
    ∃ C : ℕ, ∀ k m : ℕ, DupocSees k m →
      LenBox TAct (k + C * (Nat.size k + Nat.size m + 1)) (inst2 (⌜negTwin2⌝ : ℕ) m k) := by
  obtain ⟨C, hC⟩ := exists_transfer2 qDC negTwin2 tact_qDC_imp_negTwin2
  refine ⟨C, fun k m h ↦ ?_⟩
  have h1 := hC ℕ k m k ((lenBoxUnbounded_iff_lenBox _ _).mpr ((dupocSees_iff_lenBox k m).mp h))
  rw [← size_eq_length, ← size_eq_length, natCast_nat] at h1
  exact (lenBoxUnbounded_iff_lenBox _ _).mp h1

/-- **THE CONVERSE.** A `TAct`-proof within `j` of "neither `CupodBot m`'s guard nor its τ-twin is provable within
`m`" yields Dupoc's guard within `j + C·(size k + size m + 1)` — the evaluator's else-clause inside `TAct`. So if
that fits in `k`, `DupocBot k` sees through `CupodBot m`. -/
theorem bounded_consistency_reduces_to_hinge_DupocBot_vs_CupodBot :
    ∃ C : ℕ, ∀ k m j : ℕ, LenBox TAct j (inst2 (⌜conjTwin2⌝ : ℕ) m k) →
      j + C * (Nat.size k + Nat.size m + 1) ≤ k → DupocSees k m := by
  obtain ⟨C, hC⟩ := exists_transfer2 conjTwin2 qDC tact_conjTwin2_imp_qDC
  refine ⟨C, fun k m j h hle ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hle' : j + C * (Nat.size k + Nat.size m + 1) = k ∨ j + C * (Nat.size k + Nat.size m + 1) < k := by omega
  have h1 := hC ℕ k m j ((lenBoxUnbounded_iff_lenBox _ _).mpr h)
  rw [← size_eq_length, ← size_eq_length, natCast_nat] at h1
  exact (dupocSees_iff_lenBox k m).mpr
    ((lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V (le_def.mpr hle') h1))

end atNat

/-! ### 6. Literal consistency: a found hinge proves `Con_TAct(m − O(log))` in about `k` symbols -/

section literal

/-- `⊥` as a two-variable formula (so that it has `(m, k)`-instances like every guard). -/
noncomputable def botF2 : Semisentence LAct 2 := ⊥

theorem tact_botF2_imp (θ : Semisentence LAct 2) : TAct ⊢ (∀¹ ∀¹ (botF2 🡒 θ) : Sentence LAct) := by
  refine TAct_complete_of_readings _ fun M _ _ ↦ ⟨?_, ?_⟩ <;> simp [botF2]

/-- The box at an arbitrary budget `j` of the `(m, k)`-instance of the code `n`. -/
def bew2 (j n m k : V) : Prop := LenBoxUnbounded TAct j (inst2 n m k)

noncomputable def bew2Def : 𝚺₁.Semisentence 4 := .mkSigma
  “j n m k. ∃ g, !inst2Graph g n m k ∧ !(lenBoxUnboundedDef TAct) j g”

instance bew2.defined : 𝚺₁-Relation₄[V] bew2 via bew2Def := .mk fun v ↦ by
  simp [bew2Def, bew2, inst2.defined.iff, (LenBoxUnbounded.defined (V := V) TAct).iff]

/-- `con2Core (n, m, k, c)`: "for every `j` with `j + c·(‖k‖ + ‖m‖ + 1) ≤ m`, the `(m, k)`-instance of the code `n`
has no `TAct`-proof of length `≤ j`". -/
noncomputable def con2Core : Semisentence ℒₒᵣ 4 :=
  “n m k c. ∀ j, ∀ l₁, ∀ l₂, !lengthDef l₁ k → !lengthDef l₂ m → j + c * (l₁ + l₂ + 1) ≤ m → ¬ !bew2Def j n m k”

lemma eval_con2Core (n m k c : V) :
    Semiformula.Eval (s := standardModel V) ![n, m, k, c] Empty.elim con2Core ↔
      ∀ j : V, j + c * (‖k‖ + ‖m‖ + 1) ≤ m → ¬ LenBoxUnbounded TAct j (inst2 n m k) := by
  simp [con2Core, length_defined.iff, bew2.defined.iff, bew2]

noncomputable def con2CoreA : Semisentence LAct 4 := Semiformula.lMap emb con2Core

/-- **`con2 C (m, k)` — bounded consistency of `TAct` below `m`, with a slack in the two bit lengths**: "`⊥` has
no `TAct`-proof of length `≤ j`, for every `j` with `j + C·(‖k‖ + ‖m‖ + 1) ≤ m`", i.e.
`Con_TAct(m − C·(‖k‖ + ‖m‖ + 1))`. -/
noncomputable def con2 (C : ℕ) : Semisentence LAct 2 :=
  con2CoreA ⇜ ![Semiterm.lMap emb (⌜botF2⌝ : ArithmeticSemiterm Empty 2), #0, #1,
    Semiterm.lMap emb ((C : ℕ) : ArithmeticSemiterm Empty 2)]

theorem eval_con2_iff (S : Structure LAct V) (hS : Structure.lMap emb S = standardModel V) (C : ℕ) (m k : V) :
    Semiformula.Eval (s := S) ![m, k] Empty.elim (con2 C) ↔
      ∀ j : V, j + (C : V) * (‖k‖ + ‖m‖ + 1) ≤ m → ¬ LenBoxUnbounded TAct j (inst2 (⌜botF2⌝ : V) m k) := by
  unfold con2
  rw [Semiformula.eval_substs]
  have hv : (Semiterm.val (s := S) ![m, k] Empty.elim ∘
      ![Semiterm.lMap emb (⌜botF2⌝ : ArithmeticSemiterm Empty 2), #0, #1,
        Semiterm.lMap emb ((C : ℕ) : ArithmeticSemiterm Empty 2)]) = ![(⌜botF2⌝ : V), m, k, (C : V)] := by
    funext i; fin_cases i
    · exact val_lMap_gödel S hS botF2 _
    · rfl
    · rfl
    · show Semiterm.val (s := S) ![m, k] Empty.elim (Semiterm.lMap emb ((C : ℕ) : ArithmeticSemiterm Empty 2)) = (C : V)
      rw [Semiterm.val_lMap, hS]
      simp [numeral_eq_natCast]
  rw [hv]
  unfold con2CoreA
  rw [Semiformula.eval_lMap, hS]
  exact eval_con2Core _ _ _ _

/-- **`TAct ⊢ ∀ k m, qDC(m, k) → Con_TAct(m − C·(‖k‖ + ‖m‖ + 1))`**, for a standard `C`: if Cupod cooperates with
Dupoc, one of the two twin guards is not found within `m`; a proof of `⊥` with that much slack would prove both
(ex falso at the two numerals, `exists_transfer2`). -/
theorem tact_qDC_imp_con2 : ∃ C : ℕ, TAct ⊢ (∀¹ ∀¹ (qDC 🡒 con2 C) : Sentence LAct) := by
  obtain ⟨C₁, h₁⟩ := exists_transfer2 botF2 qCD (tact_botF2_imp qCD)
  obtain ⟨C₂, h₂⟩ := exists_transfer2 botF2 (Semiformula.lMap swap qCD) (tact_botF2_imp _)
  refine ⟨C₁ + C₂, TAct_complete_of_readings _ fun M _ _ ↦ ?_⟩
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have hsum : ∀ (k m j : M), j + ((C₁ + C₂ : ℕ) : M) * (‖k‖ + ‖m‖ + 1) ≤ m →
      j + (C₁ : M) * (‖k‖ + ‖m‖ + 1) ≤ m ∧ j + (C₂ : M) * (‖k‖ + ‖m‖ + 1) ≤ m := fun k m j hj ↦ by
    push_cast at hj
    constructor
    · refine le_trans ?_ hj
      rw [add_mul, ← add_assoc]; exact le_self_add
    · refine le_trans ?_ hj
      rw [add_mul, add_comm ((C₁ : M) * _), ← add_assoc]; exact le_self_add
  constructor
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro k m hr
    have hr' : Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim qDC := by
      rw [stdReadingV_eq_stdReading]; exact hr
    rw [eval_qDC_iff] at hr'
    obtain ⟨n, hn⟩ := hr'
    have hnf : ¬ LenBox TAct m (guardCode (⌜gCu⌝ : M) (SV gCu 1 m) (SV gDu 0 k)) :=
      not_found_of_SV_play hn (by simp)
    refine (eval_con2_iff (stdReading M) stdReading_lMap_emb (C₁ + C₂) m k).mpr fun j hj hbot ↦ ?_
    refine hnf ?_
    rw [guardCode_CD]
    exact (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V (hsum k m j hj).1 (h₁ M k m j hbot))
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro k m hr
    have hr' : Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim (Semiformula.lMap swap qDC) := by
      rw [stdReadingV_eq_stdReading]
      exact (Semiformula.eval_lMap (s₂ := stdReading M) (Φ := swap)).mpr hr
    rw [eval_qDCT_iff] at hr'
    obtain ⟨n, hn⟩ := hr'
    have hnf : ¬ LenBox TAct m (guardCode (⌜gDu⌝ : M) (SV gDu 0 m) (SV gCu 1 k)) :=
      not_found_of_SV_play hn (by simp)
    refine (eval_con2_iff (swappedReading M) swappedReading_lMap_emb (C₁ + C₂) m k).mpr fun j hj hbot ↦ ?_
    refine hnf ?_
    rw [guardCode_CDT]
    exact (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V (hsum k m j hj).2 (h₂ M k m j hbot))

/-- The `(m, k)`-instance of `⊥` is `⊥`. -/
lemma inst2_botF2 (m k : V) : inst2 (⌜botF2⌝ : V) m k = (⌜(⊥ : Sentence LAct)⌝ : V) := by
  unfold inst2 botF2
  simp [Sentence.quote_def]

/-- **At ℕ, `con2 C (m, k)` says exactly "`⊥` has no `TAct`-proof of length `≤ j`, for every `j` with
`j + C·(size k + size m + 1) ≤ m`"** — literal bounded consistency just below `m`. True (`TAct` is sound); the
question is whether `TAct` proves it within about `k`. -/
theorem con2_true_iff (C k m : ℕ) :
    Semiformula.Eval (s := stdReadingV ℕ) ![m, k] Empty.elim (con2 C) ↔
      ∀ j : ℕ, j + C * (Nat.size k + Nat.size m + 1) ≤ m → ¬ LenBox TAct j (⌜(⊥ : Sentence LAct)⌝ : ℕ) := by
  rw [eval_con2_iff (stdReadingV ℕ) (stdReadingV_lMap_emb ℕ) C m k]
  simp only [natCast_nat, ← size_eq_length, inst2_botF2, lenBoxUnbounded_iff_lenBox]
  constructor
  · intro h j hj
    exact h j (le_def.mpr (Nat.eq_or_lt_of_le hj))
  · intro h j hj
    refine h j ?_
    rcases le_def.mp hj with e | e
    · exact Nat.le_of_eq e
    · exact Nat.le_of_lt e

/-- **A found hinge proves literal consistency.** If `DupocBot k` sees through `CupodBot m`, then `TAct` proves
`Con_TAct(m − C·(size k + size m + 1))` within `k + D·(size k + size m + 1)`: consistency at the level of the
OTHER budget, at the length of one's own. Standard `C`, `D`; every `k`, `m`. -/
theorem hinge_reduces_to_literal_consistency_DupocBot_vs_CupodBot :
    ∃ C D : ℕ, ∀ k m : ℕ, DupocSees k m →
      LenBox TAct (k + D * (Nat.size k + Nat.size m + 1)) (inst2 (⌜con2 C⌝ : ℕ) m k) := by
  obtain ⟨C, hC⟩ := tact_qDC_imp_con2
  obtain ⟨D, hD⟩ := exists_transfer2 qDC (con2 C) hC
  refine ⟨C, D, fun k m h ↦ ?_⟩
  have h1 := hD ℕ k m k ((lenBoxUnbounded_iff_lenBox _ _).mpr ((dupocSees_iff_lenBox k m).mp h))
  rw [← size_eq_length, ← size_eq_length, natCast_nat] at h1
  exact (lenBoxUnbounded_iff_lenBox _ _).mp h1

end literal

end ArithS
