import ArithS.Cells.GuardLength
import ArithS.Cells.DupocCupodRegimes
import ArithS.Cells.DupocWideBudget

/-!
# ArithS.Cells.DupocCupodFar — DupocBot `k` × CupodBot `m`: the two extreme regimes (2026-11-30)

* **`far_DupocBot_vs_CupodBot_CC`**: `(C, C)` for all large `k` and every `m ≤ size k`. Cupod is too small to
  write its guard, so it cooperates; Dupoc PROVES that, within `k`, and cooperates.
* **`far_DupocBot_vs_CupodBot_DD`**: `(D, D)` for all large `m` and every `k ≤ size m`. The transposition.

Together with the red cell (`(D, C)` at `k = m`), all three outcomes of `Cells/DupocCupodRegimes` occur.

**The method is the POSITIVE one — no Löb.** The half "the tiny bot's search fails" is symbol counting. The
other half is a proof the big bot must FIND: that the tiny bot's search fails. It is found because the counting
argument is itself a theorem of `TAct`, uniformly:

    tact_proves_pFar : TAct ⊢ ∀ k m l, l = ‖k‖ → m ≤ l → "CupodBot m plays C against DupocBot k"

(completeness over the two readings; in every model, `GuardLength.oppGuard_not_found_V`). The big Dupoc
instantiates it at the numerals of `k`, `m`, `‖k‖` and cuts the two numeral facts away
(`Cells/WideBudget.exists_inst_step`/`exists_mp_step`, `Assembly/NumeralCompare`), at a cost polynomial in the
bit length of `k` (`exists_far_box`, `exists_dupocSees_V`).

What this does NOT reach: budgets that are apart but not that far apart (`size k < m < k`), where the certificate
"the other's search fails" is a genuine bounded-consistency statement, not symbol counting.

1. `SV_else_V`: the else-branch of a searcher, in every model.
2. The guard `qDC`, its instance equation and truth equations (both readings).
3. The far family `pFar` and `tact_proves_pFar`.
4. `exists_far_box`, `exists_pFar_instance`, `exists_dupocSees_V`.
5. `dupocSees_of_tiny_cupod`, `far_DupocBot_vs_CupodBot_CC`, `far_DupocBot_vs_CupodBot_DD`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The else-branch of a searcher, in every model -/

section elseBranch

/-- **The search clause of the generic engine searcher in every model** (fuel 2): NOT found ⇒ the else-branch. -/
theorem SV_else_V (g : Semisentence LAct 6) (a : ℕ) (k opp : V)
    (h : ¬ LenBox TAct k (guardCode (⌜g⌝ : V) (SV g a k) opp)) :
    EvalGraph 2 (SV g a k) opp (SV g a k) ((1 - a : ℕ) : V) := by
  rw [show (2 : V) = 1 + 1 from one_add_one_eq_two.symm]
  show EvalGraph (1 + 1) (SV g a k) opp (pSearch k (⌜g⌝ : V) (pConst (a : V)) (pConst ((1 - a : ℕ) : V)))
    ((1 - a : ℕ) : V)
  rw [EvalGraph.search_iff₆ (isSemiformula_quote₆ g)]
  right
  refine ⟨h, ?_⟩
  have e : EvalGraph (0 + 1) (SV g a k) opp (pConst ((1 - a : ℕ) : V)) ((1 - a : ℕ) : V) :=
    EvalGraph.const_iff.mpr rfl
  rwa [zero_add] at e

end elseBranch

/-! ### 2. The guard of the big Dupoc against the small Cupod -/

section guard

/-- Dupoc's guard against Cupod at two budgets: "`CupodBot m` plays C against `DupocBot k`" (me-triple at
`#1` = `k`, opp-triple at `#0` = `m`). -/
noncomputable def qDC : Semisentence LAct 2 :=
  qT2 gDu (ren 1 (TS gDu 0)) (uS gDu 0) (wS gDu 0) (ren 0 (TS gCu 1)) (uS gCu 1) (wS gCu 1)

lemma qDC_swap :
    Semiformula.lMap swap qDC =
      qT2 gCu (ren 1 (Semiterm.lMap swap (TS gDu 0))) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0))
        (ren 0 (Semiterm.lMap swap (TS gCu 1))) (Semiterm.lMap swap (uS gCu 1)) (Semiterm.lMap swap (wS gCu 1)) := by
  unfold qDC
  rw [lMap_swap_qT2, lMap_swap_gDu, lMap_swap_ren, lMap_swap_ren]

/-- The instance equation: Dupoc's guard code against Cupod is the `(m, k)`-instance of `⌜qDC⌝`. -/
theorem guardCode_DC (m k : V) :
    guardCode (⌜gDu⌝ : V) (SV gDu 0 k) (SV gCu 1 m) = inst2 (⌜qDC⌝ : V) m k :=
  guardCode_qT2_eq_inst2 gDu m k _ _ _ _ _ _ (hX_k m k) (hU_SV gDu 0 (Or.inl rfl) k) (hW_SV gDu 0 (Or.inl rfl) k)
    (by rw [termSubst_ren_zero]; exact hX_SV gCu 1 (Or.inr rfl) m) (hU_SV gCu 1 (Or.inr rfl) m)
    (hW_SV gCu 1 (Or.inr rfl) m)

/-- `qDC(m, k)` in the standard reading: `CupodBot m` plays C against `DupocBot k`. -/
theorem eval_qDC_iff (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim qDC ↔
      ∃ n, EvalGraph n (SV gCu 1 m) (SV gDu 0 k) (SV gCu 1 m) 0 := by
  have hopp : revalue ((uS gCu 1).val (s := stdReadingV V) ![] Empty.elim)
      ((wS gCu 1).val (s := stdReadingV V) ![] Empty.elim)
      ((ren 0 (TS gCu 1)).val (s := stdReadingV V) ![m, k] Empty.elim) = SV gCu 1 m := by
    rw [val_ren]; exact desc_SV gCu 1 (Or.inr rfl) m
  rw [qDC, eval_qT2_plays_opp_self .C _ _ _ _ _ _ ![m, k] (desc_k m k) hopp, actCode_C_cast]

/-- `τ qDC (m, k)` in the standard reading: `DupocBot m` plays D against `CupodBot k`. -/
theorem eval_qDCT_iff (m k : V) :
    Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap qDC) ↔
      ∃ n, EvalGraph n (SV gDu 0 m) (SV gCu 1 k) (SV gDu 0 m) 1 := by
  have hopp : revalue ((Semiterm.lMap swap (uS gCu 1)).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap (wS gCu 1)).val (s := stdReadingV V) ![] Empty.elim)
      ((ren 0 (Semiterm.lMap swap (TS gCu 1))).val (s := stdReadingV V) ![m, k] Empty.elim) = SV gDu 0 m := by
    rw [val_ren]
    have := descT_SV gCu 1 (Or.inr rfl) m
    rwa [lMap_swap_gCu] at this
  rw [qDC_swap, eval_qT2_plays_opp_self .D _ _ _ _ _ _ ![m, k] (descT_k m k) hopp, actCode_D_cast]

end guard

/-! ### 3. The uniform sentence, true in every model: a tiny Cupod cooperates with every Dupoc -/

section uniform

/-! The three-variable context: `#0 = l`, `#1 = m`, `#2 = k`. -/

/-- `l = ‖k‖`. -/
noncomputable def fA1 : Semisentence LAct 3 := fact2S lengthS #0 #2
/-- `m ≤ l`. -/
noncomputable def fA2 : Semisentence LAct 3 := fact2S leS #1 #0
/-- `qDC(m, k)`, re-indexed. -/
noncomputable def fR : Semisentence LAct 3 := fact2S qDC #1 #2
noncomputable def fR2 : Semisentence LAct 3 := fA2 🡒 fR
/-- The body: `l = ‖k‖ → m ≤ l → CupodBot m plays C against DupocBot k`. -/
noncomputable def farBody : Semisentence LAct 3 := fA1 🡒 fR2
noncomputable def far1 : Semisentence LAct 2 := ∀¹ farBody
/-- **The far family**: `pFar (k) := ∀ m l, l = ‖k‖ → m ≤ l → "CupodBot m plays C against DupocBot k"`. Its
universal closure is a THEOREM of `TAct` (`tact_proves_pFar`): no Löb, the positive method. -/
noncomputable def pFar : Semisentence LAct 1 := ∀¹ far1

/-- **`TAct ⊢ ∀ k m, m ≤ ‖k‖ → "CupodBot m plays C against DupocBot k"`** — by completeness over the two
readings. In every model a Cupod of budget `m ≤ ‖k‖` cannot find its guard about a Dupoc of budget `k`
(`oppGuard_not_found_V`: the guard writes the numeral of `k`), so it takes its else-branch; the transposed
reading is the same fact about a tiny Dupoc. -/
theorem tact_proves_pFar : TAct ⊢ (∀¹ pFar : Sentence LAct) := by
  refine TAct_complete_of_readings _ fun M _ _ ↦ ?_
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  constructor
  · rw [← stdReadingV_eq_stdReading]
    unfold pFar far1 farBody fR2 fR fA2 fA1
    simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
      eval_fact2S, eval_leS, eval_lengthS, Semiterm.val_bvar]
    intro k m l hl hml
    show Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim qDC
    have hl' : l = ‖k‖ := hl
    have hml' : m ≤ l := hml
    subst hl'
    rw [eval_qDC_iff]
    have h := SV_else_V gCu 1 m (SV gDu 0 k) (oppGuard_not_found_V .self .D gDu 0 (Or.inl rfl) _ hml')
    exact ⟨2, by simpa using h⟩
  · have e : Semiformula.lMap swap (∀¹ pFar : Sentence LAct) =
        ∀¹ ∀¹ ∀¹ (fA1 🡒 (fA2 🡒 fact2S (Semiformula.lMap swap qDC) #1 #2)) := by
      unfold pFar far1 farBody fR2 fR fA2 fA1
      simp [lMap_swap_fact2S, lMap_swap_lengthS, lMap_swap_leS]
    rw [← Semiformula.eval_lMap (s₂ := stdReading M) (Φ := swap), e, ← stdReadingV_eq_stdReading]
    unfold fA2 fA1
    simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
      eval_fact2S, eval_leS, eval_lengthS, Semiterm.val_bvar]
    intro k m l hl hml
    show Semiformula.Eval (s := stdReadingV M) ![m, k] Empty.elim (Semiformula.lMap swap qDC)
    have hl' : l = ‖k‖ := hl
    have hml' : m ≤ l := hml
    subst hl'
    rw [eval_qDCT_iff]
    have h := SV_else_V gDu 0 m (SV gCu 1 k) (oppGuard_not_found_V .self .C gCu 1 (Or.inr rfl) _ hml')
    exact ⟨2, by simpa using h⟩

end uniform

/-! ### 4. From the uniform sentence to the guard, within the budget -/

section found

variable (l m k : V)

lemma hw3 : IsSemitermVec LAct ((3 : ℕ) : V) 0 (numVec [l, m, k]) := numVec_semitermVec 0 [l, m, k]

theorem inst_fA1 :
    subst LAct (numVec [l, m, k]) (⌜fA1⌝ : V) = lengthFact (binNumeral l) (binNumeral k) := by
  unfold fA1
  rw [subst_quote_fact2S lengthS _ _ (hw3 l m k), termSubst_bvar_numVec _ 0 (by simp),
    termSubst_bvar_numVec _ 2 (by simp)]
  rfl

theorem inst_fA2 : subst LAct (numVec [l, m, k]) (⌜fA2⌝ : V) = leFact (binNumeral m) (binNumeral l) := by
  unfold fA2
  rw [subst_quote_fact2S leS _ _ (hw3 l m k), termSubst_bvar_numVec _ 1 (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  rfl

theorem inst_fR : subst LAct (numVec [l, m, k]) (⌜fR⌝ : V) = inst2 (⌜qDC⌝ : V) m k := by
  unfold fR
  rw [subst_quote_fact2S qDC _ _ (hw3 l m k), termSubst_bvar_numVec _ 1 (by simp),
    termSubst_bvar_numVec _ 2 (by simp)]
  rfl

end found

section foundThm

/-- **From the `k`-instance of the far family to the guard at `(m, k)`**, for `m ≤ ‖k‖`, at a cost
`S·(‖k‖ + 1)⁴`: two quantifiers instantiated (`m`, `‖k‖`), two numeral facts cut away. -/
theorem exists_far_box :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m N : V), m ≤ ‖k‖ →
      LenBoxUnbounded TAct N (instB (⌜pFar⌝ : V) k) →
      LenBoxUnbounded TAct (N + (S : V) * (‖k‖ + 1) ^ 4) (inst2 (⌜qDC⌝ : V) m k) := by
  obtain ⟨Sle, hle⟩ := exists_leFact_proofs
  obtain ⟨Slen, hlen⟩ := exists_lengthFact_proofs
  obtain ⟨I₁, hI₁⟩ := exists_inst_step (n := 1) far1
  obtain ⟨I₂, hI₂⟩ := exists_inst_step (n := 2) farBody
  obtain ⟨M₁, hM₁⟩ := exists_mp_step fA1 fR2 Slen
  obtain ⟨M₂, hM₂⟩ := exists_mp_step fA2 fR Sle
  refine ⟨I₁ + I₂ + M₁ + M₂, fun V _ _ k m N hmk h ↦ ?_⟩
  have hs : (1 : V) ≤ ‖k‖ + 1 := le_add_self
  have hlk : ‖k‖ ≤ k := length_le k
  have hnum : ∀ y : V, y ≤ k → termLen LAct (binNumeral y) ≤ 7 * (‖k‖ + 1) := fun y hy ↦
    calc termLen LAct (binNumeral y) ≤ 6 * ‖y‖ + 1 := termLen_binNumeral_le_V y
      _ ≤ 6 * (‖k‖ + 1) + (‖k‖ + 1) :=
        add_le_add (mul_le_mul' le_rfl (le_trans (length_monotone hy) le_self_add)) hs
      _ = 7 * (‖k‖ + 1) := by ring
  have hall : ∀ y ∈ [‖k‖, m, k], termLen LAct (binNumeral y) ≤ 7 * (‖k‖ + 1) := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hnum _ hlk
    · exact hnum _ (le_trans hmk hlk)
    · exact hnum _ le_rfl
  have s34 : (‖k‖ + 1) ^ 3 ≤ (‖k‖ + 1) ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have h1 := hI₁ V [k] m (‖k‖ + 1) N rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h
  have h2 := hI₂ V [m, k] ‖k‖ (‖k‖ + 1) _ rfl hs hall h1
  have p1 : LenBoxUnbounded TAct ((Slen : V) * (‖k‖ + 1) ^ 4) (lengthFact (binNumeral ‖k‖) (binNumeral k)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl s34) (hlen V k (‖k‖ + 1) hs le_self_add)
  have p2 : LenBoxUnbounded TAct ((Sle : V) * (‖k‖ + 1) ^ 4) (leFact (binNumeral m) (binNumeral ‖k‖)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl s34)
      (hle V m ‖k‖ (‖k‖ + 1) hs hmk (le_trans (length_le _) le_self_add))
  have g1 := hM₁ V _ (‖k‖ + 1) _ rfl hs hall h2 (by rw [inst_fA1]; exact p1)
  have g2 := hM₂ V _ (‖k‖ + 1) _ rfl hs hall g1 (by rw [inst_fA2]; exact p2)
  rw [inst_fR] at g2
  refine lenBoxUnbounded_mono_V (le_of_eq ?_) g2
  push_cast
  ring

/-- **The `k`-instance of the far family has a proof linear in the bit length**, in every model: the universal
theorem `tact_proves_pFar`, instantiated at `binNumeral k`. -/
theorem exists_pFar_instance :
    ∃ S₀ : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : V),
      LenBoxUnbounded TAct ((S₀ : V) * (‖k‖ + 1)) (instB (⌜pFar⌝ : V) k) := by
  obtain ⟨N₀, hN₀⟩ := exists_lenBoxUnbounded_V_of_proof _ tact_proves_pFar
  refine ⟨N₀ + 5 * (formulaLenMeta (pFar : Semiproposition LAct 1) * (7 * 1)) +
    3 * formulaLenMeta (pFar : Semiproposition LAct 1) + 7 * 1 + 7, fun V _ _ k ↦ ?_⟩
  have h := hN₀ V
  rw [quote_all_sentence] at h
  refine lenBoxUnbounded_mono_V ?_ (lenBoxUnbounded_instB_V' (k := k) (Sentence.quote_isSemiformul₁ pFar) h)
  have hs : (1 : V) ≤ ‖k‖ + 1 := le_add_self
  have ht : termLen LAct (binNumeral k) ≤ 7 * (‖k‖ + 1) :=
    calc termLen LAct (binNumeral k) ≤ 6 * ‖k‖ + 1 := termLen_binNumeral_le_V k
      _ ≤ 6 * (‖k‖ + 1) + (‖k‖ + 1) := add_le_add (mul_le_mul' le_rfl le_self_add) hs
      _ = 7 * (‖k‖ + 1) := by ring
  rw [formulaLen_quote_semisentence_V]
  have h7 : PLE (‖k‖ + 1) (7 * (‖k‖ + 1)) (7 * 1) 1 :=
    PLE.mono hs (PLE.mul (PLE.literal 7) PLE.var) le_rfl (by omega)
  have hc : PLE (‖k‖ + 1)
      ((N₀ : V) + 5 * (((formulaLenMeta (pFar : Semiproposition LAct 1) : ℕ) : V) * (7 * (‖k‖ + 1)))
        + 3 * ((formulaLenMeta (pFar : Semiproposition LAct 1) : ℕ) : V) + 7 * (‖k‖ + 1) + 7)
      (N₀ + 5 * (formulaLenMeta (pFar : Semiproposition LAct 1) * (7 * 1)) +
        3 * formulaLenMeta (pFar : Semiproposition LAct 1) + 7 * 1 + 7) 1 :=
    (((((PLE.mono hs (PLE.const N₀) le_rfl (Nat.zero_le 1)).add
      (PLE.mono hs (PLE.mul (PLE.literal 5) (PLE.mul (PLE.const _) h7)) le_rfl (by omega))).add
      (PLE.mono hs (PLE.mul (PLE.literal 3) (PLE.const _)) le_rfl (by omega))).add h7).add
      (PLE.mono hs (PLE.literal 7) le_rfl (Nat.zero_le 1)))
  refine le_trans ?_ (le_trans hc (le_of_eq (by rw [pow_one])))
  gcongr

/-- **A Dupoc finds its guard against every Cupod of budget `m ≤ ‖k‖`**, for all `k` above a standard threshold,
in every model. -/
theorem exists_dupocSees_V :
    ∃ kHat : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m : V), (kHat : V) ≤ k → m ≤ ‖k‖ →
      LenBox TAct k (inst2 (⌜qDC⌝ : V) m k) := by
  obtain ⟨S₀, h₀⟩ := exists_pFar_instance
  obtain ⟨S, hS⟩ := exists_far_box
  obtain ⟨kHat, hfit⟩ := slack_fits_eventually (2 * S₀) 1 S 4
  refine ⟨kHat + 1, fun V _ _ k m hk hmk ↦ ?_⟩
  have hk₀ : (kHat : V) ≤ k := le_trans (by push_cast; exact le_self_add) hk
  have hs1 : 1 ≤ ‖k‖ := by
    have h1 : (1 : V) ≤ k := le_trans (by push_cast; exact le_add_self) hk
    have := length_monotone h1
    rwa [length_one] at this
  have ha : (S₀ : V) * (‖k‖ + 1) ≤ ((2 * S₀ : ℕ) : V) * ‖k‖ ^ 1 := by
    push_cast
    rw [pow_one]
    calc (S₀ : V) * (‖k‖ + 1) ≤ (S₀ : V) * (‖k‖ + ‖k‖) := by gcongr
      _ = 2 * (S₀ : V) * ‖k‖ := by ring
  have hf : (S₀ : V) * (‖k‖ + 1) + (S : V) * (‖k‖ + 1) ^ 4 ≤ k := hfit V k _ hk₀ ha
  exact (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hf (hS V k m _ hmk (h₀ V k)))

end foundThm

/-! ### 5. The two extreme regimes -/

section regimes

/-- **A large Dupoc sees through a tiny Cupod**: for all large `k` and every `m ≤ size k`, `DupocBot k` finds its
guard against `CupodBot m`. -/
theorem dupocSees_of_tiny_cupod :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, m ≤ Nat.size k → DupocSees k m := by
  obtain ⟨kHat, h⟩ := exists_dupocSees_V
  refine ⟨kHat, fun k hk m hm ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hk' : kHat = k ∨ kHat < k := by omega
  have hm' : m = Nat.size k ∨ m < Nat.size k := by omega
  have hb := h ℕ k m (le_def.mpr (by rw [natCast_nat]; exact hk')) (by rw [← size_eq_length]; exact le_def.mpr hm')
  rw [← guardCode_DC (V := ℕ)] at hb
  unfold DupocSees
  rw [progCode_DupocBot_SV, progCode_CupodBot_SV, templateCode_eq_quote_template phiDu rfl]
  exact hb

/-- **DupocBot `k` × CupodBot `m` = `(C, C)` when Cupod is tiny**: for all large `k` and every `m ≤ size k`.
Cupod cannot write its guard and cooperates; Dupoc proves that, and cooperates. -/
theorem far_DupocBot_vs_CupodBot_CC :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, m ≤ Nat.size k →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .C) := by
  obtain ⟨k₀, h⟩ := dupocSees_of_tiny_cupod
  exact ⟨k₀, fun k hk m hm ↦ (tri_DupocBot_vs_CupodBot k m).1 (h k hk m hm)⟩

/-- **DupocBot `k` × CupodBot `m` = `(D, D)` when Dupoc is tiny**: for all large `m` and every `k ≤ size m`.
Dupoc cannot write its guard and defects; Cupod proves that, and defects. The transposition of the previous
theorem (`cupodSees_iff_dupocSees_swap`). -/
theorem far_DupocBot_vs_CupodBot_DD :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ < m → ∀ k : ℕ, k ≤ Nat.size m →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .D) := by
  obtain ⟨m₀, h⟩ := dupocSees_of_tiny_cupod
  exact ⟨m₀, fun m hm k hk ↦
    (tri_DupocBot_vs_CupodBot k m).2.1 ((cupodSees_iff_dupocSees_swap k m).mpr (h m hm k hk))⟩

end regimes

end ArithS
