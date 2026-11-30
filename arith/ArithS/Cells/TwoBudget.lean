import ArithS.Cells.DupocDouble
import ArithS.Assembly.FamilyPoly
import ArithS.Assembly.NumeralCompare

/-!
# ArithS.Cells.TwoBudget — a SECOND budget, universally quantified inside the family (2026-11-29)

`Cells/DupocDouble.lean` proves `DupocBot k × DupocBot (2k) = (C, C)` by a syntactic coincidence: the binary
numeral of `2k` is a TERM in the numeral of `k`, so the guard is still one sentence with one budget hole. For
two INDEPENDENT budgets `(k, m)` that is not available — `binNumeral (k + 1)` is not a term in `binNumeral k` —
and a Löb theorem in two variables would need bounded inner necessitation for a two-numeral instance (a new pin
and a new closing block in `Necessitation/`).

This module takes the other road and leaves necessitation ALONE: Löb stays in the ONE variable `k`, and the
second budget is universally quantified INSIDE the family, over a window:

    pWin Q (k) := ∀ m, k ≤ m → (m ≤ 2k → Q(m, k)).

The family's box is found by the one-variable theorem. Each searcher of a pair `(k, m)` then obtains ITS guard —
a sentence carrying both numerals — from that one proof: instantiate the quantifier at `binNumeral m`
(`lenBoxUnbounded_inst_V`), cut the two edges of the window away with the short proofs of `k ≤ m` and `m ≤ 2k`
between binary numerals (`Assembly/NumeralCompare.exists_leFact_proofs` — `NumSteps.leCode`, the bit recursion that
necessitation already uses, cubic in the bit length), eliminate the conjunctions. The price is a slack POLYNOMIAL in the bit length instead of linear in the
instance: `Assembly/FamilyPoly` (`LoebSoundPoly`, `family_found_poly`).

Why the window is `k ≤ m ≤ 2k`: both edges must be facts between binary NUMERALS for `leCode`, and `2·binNumeral k`
is the numeral of `2k`. A wider window (`m ≤ 2^c·k`, `m ≤ k²`, a bound on the bit length) is a matter of which
closed numeral facts have short proofs in hand, not of the Löb argument: the cost that must fit below `k` is
polynomial in the bit length of `m`.

1. `inst2 φ m k`, the two-numeral instance; the `k`-instance of a quantified code and its instantiation at
   `binNumeral m` (`instB_all`, `substs1_mid`); lengths (`formulaLen_inst2_le`, `formulaLen_mid_le`).
2. `ren j X`: a one-variable description term read at the variable `#j` of the two-variable context
   (`#0` = `m`, `#1` = `k`), with its code, value and τ-equivariance — every existing one-variable description
   (`TS g a`, …) is reused through `termSubst_ren_one`/`termSubst_ren_zero`.
3. The window: `wLo`, `wHi`, their instances as numeral facts (`inst2_quote_wLo`, `inst2_quote_wHi`), truth
   (`eval_wLo`, `eval_wHi`), τ-invariance, and the short proofs (`exists_window_proofs`).
4. The window family `pWin Q` and **`exists_window_box`**: a proof of `pWin Q (k)` of length `a` gives a proof of
   `Q(m, k)` of length `a + S·(‖k‖ + 1)³`, for every `m` of the window, in every model. Truth in both readings
   (`eval_pWin_iff`, `lMap_swap_pWin`).
5. `qT2`, a template filled with two triples at two budgets: the instance equations
   (`guardCode_qT2_eq_inst2`, `guardCode_qT2_swap_eq_inst2`) and the truth equation
   (`eval_qT2_plays_opp_self`) — `Common/Templates.qT`, one more variable.
6. The four-guard family `pWW q₁ q₂ := pWin (Q4 q₁ q₂)` of a two-searcher cell, generic in the two guards:
   `exists_fourBoxes`, the Löb premise from one semantic fact (`loebSoundPoly_pWW_of`), and **`found_pWW`**: for
   all large `k` and every `m` with `k ≤ m ≤ 2k`, the four guards are found within the SMALL budget `k`.

Every threshold and constant is EXISTENTIAL; `simp` never sees a closed quote; `omega` is never asked about `V`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The two-numeral instance of a two-variable code -/

section inst2

/-- **The `(m, k)`-instance of a two-variable code**: `binNumeral m` for `#0`, `binNumeral k` for `#1`. -/
noncomputable def inst2 (φ m k : V) : V := subst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) φ

lemma two_eq : (2 : V) = 0 + 1 + 1 := by norm_num

lemma binNumeral2_semitermVec (m k : V) :
    IsSemitermVec LAct 2 0 (binNumeral m ∷ binNumeral k ∷ (0 : V)) := by
  rw [two_eq]
  exact ((IsSemitermVec.nil 0).adjoin (binNumeral_semiterm_LAct 0 k)).adjoin (binNumeral_semiterm_LAct 0 m)

/-- The vector under the quantifier: `#0` stays, `#1` is the budget `k`. -/
lemma midVec_semitermVec (k : V) : IsSemitermVec LAct 2 1 (^#0 ∷ binNumeral k ∷ (0 : V)) := by
  rw [two_eq]
  exact ((IsSemitermVec.nil 1).adjoin (binNumeral_semiterm_LAct 1 k)).adjoin (by simp)

lemma isSemiformula_mid {p : V} (hp : IsSemiformula LAct 2 p) (k : V) :
    IsSemiformula LAct 1 (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) p) := hp.subst (midVec_semitermVec k)

lemma isFormula_inst2 {p : V} (hp : IsSemiformula LAct 2 p) (m k : V) : IsFormula LAct (inst2 p m k) :=
  hp.subst (binNumeral2_semitermVec m k)

/-- **The `k`-instance of a universally quantified two-variable code**: the quantifier stays, the budget goes in
under it. -/
theorem instB_all {p : V} (hp : IsSemiformula LAct 2 p) (k : V) :
    instB (^∀ p) k = ^∀ (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) p) := by
  unfold instB
  rw [substs_all hp.isUFormula]
  congr 2
  unfold qVec
  rw [len_adjoin, len_nil, zero_add, termBShiftVec_cons₁ (binNumeral_term_LAct k).isUTerm,
    termBShift_eq_self_of_closed (binNumeral_term_LAct k)]

/-- **Instantiating the quantifier at `binNumeral m`** gives the two-numeral instance. -/
theorem substs1_mid {p : V} (hp : IsSemiformula LAct 2 p) (m k : V) :
    substs1 LAct (binNumeral m) (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) p) = inst2 p m k := by
  show subst LAct (binNumeral m ∷ (0 : V)) (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) p) = _
  rw [substs_substs (l := 2) hp (binNumeral_cons_semitermVec m) (midVec_semitermVec k)]
  unfold inst2
  congr 1
  rw [termSubstVec_cons₂ (by simp) (binNumeral_term_LAct k).isUTerm, termSubst_bvar, nth_adjoin_zero,
    termSubst_closed _ (binNumeral_term_LAct k)]

lemma inst2_and {x y : V} (hx : IsUFormula LAct x) (hy : IsUFormula LAct y) (m k : V) :
    inst2 (x ^⋏ y) m k = inst2 x m k ^⋏ inst2 y m k := substs_and hx hy

lemma inst2_imp {x y : V} (hx : IsSemiformula LAct 2 x) (hy : IsSemiformula LAct 2 y) (m k : V) :
    inst2 (Bootstrapping.imp LAct x y) m k = Bootstrapping.imp LAct (inst2 x m k) (inst2 y m k) := by
  unfold Bootstrapping.imp inst2
  rw [substs_or hx.isUFormula.neg hy.isUFormula, substs_neg hx (binNumeral2_semitermVec m k)]

lemma isSemiformula_quote₂ (φ : Semisentence LAct 2) : IsSemiformula LAct 2 (⌜φ⌝ : V) := by
  simpa using Sentence.quote_isSemiformula (V := V) φ

lemma isFormula_inst2_quote (φ : Semisentence LAct 2) (m k : V) : IsFormula LAct (inst2 (⌜φ⌝ : V) m k) :=
  isFormula_inst2 (isSemiformula_quote₂ φ) m k

lemma quote_all_semisentence₂ (φ : Semisentence LAct 2) :
    (⌜(∀¹ φ : Semisentence LAct 1)⌝ : V) = ^∀ (⌜φ⌝ : V) := by
  simp [Sentence.quote_def]

lemma inst2_quote_and (φ ψ : Semisentence LAct 2) (m k : V) :
    inst2 (⌜φ ⋏ ψ⌝ : V) m k = inst2 (⌜φ⌝ : V) m k ^⋏ inst2 (⌜ψ⌝ : V) m k := by
  rw [quote_and_sentence_V]
  exact inst2_and (isSemiformula_quote₂ φ).isUFormula (isSemiformula_quote₂ ψ).isUFormula m k

lemma inst2_quote_imp (φ ψ : Semisentence LAct 2) (m k : V) :
    inst2 (⌜φ 🡒 ψ⌝ : V) m k = Bootstrapping.imp LAct (inst2 (⌜φ⌝ : V) m k) (inst2 (⌜ψ⌝ : V) m k) := by
  rw [quote_imp_sentence_V]
  exact inst2_imp (isSemiformula_quote₂ φ) (isSemiformula_quote₂ ψ) m k

lemma lt_two_cases {i : V} (hi : i < 2) : i = 0 ∨ i = 1 := by
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · exact Or.inl rfl
  · right
    have : j < 1 := by
      have h2 : j + 1 < 1 + 1 := by rwa [one_add_one_eq_two]
      exact lt_of_add_lt_add_right h2
    rw [lt_one_iff_eq_zero.mp this, zero_add]

/-- The length of a two-numeral instance: `|p[m, k]| ≤ |p|·B` when both numerals have at most `B` symbols. -/
theorem formulaLen_inst2_le {p : V} (hp : IsSemiformula LAct 2 p) {m k B : V}
    (hm : termLen LAct (binNumeral m) ≤ B) (hk : termLen LAct (binNumeral k) ≤ B) :
    formulaLen LAct (inst2 p m k) ≤ formulaLen LAct p * B := by
  have hB : 1 ≤ B := le_trans (one_le_termLen (binNumeral_term_LAct k)) hk
  refine formulaLen_subst_le hB hp 0 _ (binNumeral2_semitermVec m k) fun i hi ↦ ?_
  have hi' : i < 2 := by simpa [(binNumeral2_semitermVec (V := V) m k).lh] using hi
  rcases lt_two_cases hi' with rfl | rfl
  · right; exact ⟨by simp [binNumeral_term_LAct m], by simp [hm]⟩
  · right; exact ⟨by simp [binNumeral_term_LAct k], by simp [hk]⟩

/-- The length of the code under the quantifier: `|p[#0, k]| ≤ |p|·B`. -/
theorem formulaLen_mid_le {p : V} (hp : IsSemiformula LAct 2 p) {k B : V}
    (hk : termLen LAct (binNumeral k) ≤ B) :
    formulaLen LAct (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) p) ≤ formulaLen LAct p * B := by
  have hB : 1 ≤ B := le_trans (one_le_termLen (binNumeral_term_LAct k)) hk
  refine formulaLen_subst_le hB hp 1 _ (midVec_semitermVec k) fun i hi ↦ ?_
  have hi' : i < 2 := by simpa [(midVec_semitermVec (V := V) k).lh] using hi
  rcases lt_two_cases hi' with rfl | rfl
  · left; simp
  · right; exact ⟨by simp [binNumeral_term_LAct k], by simp [hk]⟩

/-- The code length of a quoted two-variable semisentence is its meta length, in every model. -/
lemma formulaLen_quote_semisentence₂_V (χ : Semisentence LAct 2) :
    formulaLen LAct (⌜χ⌝ : V) = ((formulaLenMeta (χ : Semiproposition LAct 2) : ℕ) : V) := by
  rw [Sentence.quote_def, formulaLen_quote]

end inst2

/-! ### 2. A one-variable term, renamed into the two-variable context -/

section renameTerms

/-- **A one-variable term read at the variable `#j` of the two-variable context** (`#0` = the second budget `m`,
`#1` = the family's budget `k`). -/
noncomputable def ren (j : Fin 2) (X : Semiterm LAct Empty 1) : Semiterm LAct Empty 2 := Rew.subst ![#j] X

lemma emb_subst_term {n m : ℕ} (w : Fin n → Semiterm LAct Empty m) (t : Semiterm LAct Empty n) :
    (Rew.emb (Rew.subst w t) : SyntacticSemiterm LAct m) = Rew.subst (fun i ↦ Rew.emb (w i)) (Rew.emb t) := by
  induction t with
  | bvar x => simp
  | fvar x => exact x.elim
  | func f v ih =>
    simp only [Rew.func]
    congr 1
    funext a
    exact ih a

lemma semiterm_quote_emb₂ (t : Semiterm LAct Empty 2) :
    IsSemiterm LAct 2 (⌜(Rew.emb t : SyntacticSemiterm LAct 2)⌝ : V) := by
  rw [Semiterm.quote_def]
  simpa using (⌜(Rew.emb t : SyntacticSemiterm LAct 2)⌝ : Bootstrapping.Semiterm V LAct 2).isSemiterm

lemma quote_emb_ren (j : Fin 2) (X : Semiterm LAct Empty 1) :
    (⌜(Rew.emb (ren j X) : SyntacticSemiterm LAct 2)⌝ : V) =
      termSubst LAct (^#((j : ℕ) : V) ∷ (0 : V)) (⌜(Rew.emb X : SyntacticSemiterm LAct 1)⌝ : V) := by
  unfold ren
  rw [emb_subst_term, Semiterm.quote_def, Semiterm.typed_quote_substs, Bootstrapping.Semiterm.val_substs,
    ← Semiterm.quote_def]
  congr 1

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma val_ren (j : Fin 2) (X : Semiterm LAct Empty 1) (b : Fin 2 → V) :
    (ren j X).val (s := stdReadingV V) b Empty.elim = X.val (s := stdReadingV V) ![b j] Empty.elim := by
  unfold ren
  rw [Semiterm.val_substs]
  congr 1
  funext i; fin_cases i; simp

lemma lMap_swap_ren (j : Fin 2) (X : Semiterm LAct Empty 1) :
    Semiterm.lMap swap (ren j X) = ren j (Semiterm.lMap swap X) := by
  unfold ren
  induction X with
  | bvar x => simp
  | fvar x => exact x.elim
  | func f v ih =>
    simp only [Rew.func, Semiterm.lMap_func]
    congr 1
    funext a
    exact ih a

/-- **The term at `#1` is instantiated by the FAMILY's budget `k`.** -/
theorem termSubst_ren_one (X : Semiterm LAct Empty 1) (m k : V) :
    termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜(Rew.emb (ren 1 X) : SyntacticSemiterm LAct 2)⌝ : V) =
      termSubst LAct (binNumeral k ∷ (0 : V)) (⌜(Rew.emb X : SyntacticSemiterm LAct 1)⌝ : V) := by
  have hv : IsSemitermVec LAct 1 2 (^#1 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]
    exact (IsSemitermVec.nil 2).adjoin (by simp)
  have e := quote_emb_ren (V := V) 1 X
  simp only [Fin.val_one, Nat.cast_one] at e
  rw [e, termSubst_termSubst (l := 1) hv (semiterm_quote_emb₁ X)]
  congr 1
  rw [termSubstVec_cons₁ (by simp), termSubst_bvar]
  simp

/-- **The term at `#0` is instantiated by the SECOND budget `m`.** -/
theorem termSubst_ren_zero (X : Semiterm LAct Empty 1) (m k : V) :
    termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜(Rew.emb (ren 0 X) : SyntacticSemiterm LAct 2)⌝ : V) =
      termSubst LAct (binNumeral m ∷ (0 : V)) (⌜(Rew.emb X : SyntacticSemiterm LAct 1)⌝ : V) := by
  have hv : IsSemitermVec LAct 1 2 (^#0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]
    exact (IsSemitermVec.nil 2).adjoin (by simp)
  have e := quote_emb_ren (V := V) 0 X
  simp only [Fin.val_zero, Nat.cast_zero] at e
  rw [e, termSubst_termSubst (l := 1) hv (semiterm_quote_emb₁ X)]
  congr 1
  rw [termSubstVec_cons₁ (by simp), termSubst_bvar]
  simp

end renameTerms

/-! ### 3. The window `k ≤ m ≤ 2k`, and its short proofs -/

section window

/-- The one-variable term `2·#0`, over `LAct`. -/
noncomputable def dblA : Semiterm LAct Empty 1 := Semiterm.lMap emb dblT1

/-- **The lower edge of the window**: `k ≤ m` (`#0` = `m`, `#1` = `k`). -/
noncomputable def wLo : Semisentence LAct 2 := leS ⇜ ![ren 1 #0, ren 0 #0]

/-- **The upper edge of the window**: `m ≤ 2·k`. -/
noncomputable def wHi : Semisentence LAct 2 := leS ⇜ ![ren 0 #0, ren 1 dblA]

lemma quote_emb_bvar0_LAct : (⌜(Rew.emb (#0 : Semiterm LAct Empty 1) : SyntacticSemiterm LAct 1)⌝ : V) = ^#0 := by
  simp [Rew.emb]

/-- The code of a `≤` between two two-variable terms is the canonical `≤` fact of their codes. -/
theorem quote_leS_subst (t u : Semiterm LAct Empty 2) :
    (⌜(leS ⇜ ![t, u] : Semisentence LAct 2)⌝ : V) =
      leFact (⌜(Rew.emb t : SyntacticSemiterm LAct 2)⌝ : V) ⌜(Rew.emb u : SyntacticSemiterm LAct 2)⌝ := by
  rw [Sentence.quote_def, Semiformula.coe_subst_eq_subst_coe, Semiformula.quote_def,
    Semiformula.typed_quote_substs, Bootstrapping.Semiformula.val_substs, ← Semiformula.quote_def,
    ← Sentence.quote_def]
  unfold leFact Ple
  congr 1

/-- The two-numeral instance of a `≤` fact is the `≤` fact of the instances. -/
theorem inst2_leFact {a b : V} (ha : IsSemiterm LAct 2 a) (hb : IsSemiterm LAct 2 b) (m k : V) :
    inst2 (leFact a b) m k =
      leFact (termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) a)
        (termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) b) := by
  have hv : IsSemitermVec LAct 2 2 (a ∷ b ∷ (0 : V)) := by
    rw [two_eq]; exact ((IsSemitermVec.nil 2).adjoin hb).adjoin ha
  unfold inst2 leFact
  show subst LAct _ (subst LAct (a ∷ b ∷ (0 : V)) Ple) = _
  rw [substs_substs (l := 2) (by simpa using isSemiformula_Ple (V := V)) (binNumeral2_semitermVec m k) hv,
    termSubstVec_cons₂ ha.isUTerm hb.isUTerm]
  rfl

/-- **The `(m, k)`-instance of the lower edge is the numeral fact `k ≤ m`.** -/
theorem inst2_quote_wLo (m k : V) : inst2 (⌜wLo⌝ : V) m k = leFact (binNumeral k) (binNumeral m) := by
  unfold wLo
  rw [quote_leS_subst, inst2_leFact (semiterm_quote_emb₂ _) (semiterm_quote_emb₂ _), termSubst_ren_one,
    termSubst_ren_zero, quote_emb_bvar0_LAct, termSubst_bvar, termSubst_bvar, nth_adjoin_zero, nth_adjoin_zero]

/-- **The `(m, k)`-instance of the upper edge is the numeral fact `m ≤ 2k`** (`k ≥ 1`:
`binNumeral (2k) = 𝟐 ^* binNumeral k`, syntactically). -/
theorem inst2_quote_wHi {k : V} (hk : 1 ≤ k) (m : V) :
    inst2 (⌜wHi⌝ : V) m k = leFact (binNumeral m) (binNumeral (2 * k)) := by
  have htwo : IsSemiterm LAct 0 (𝟐 : V) := IsSemiterm.LAct_of_LOR qqTwo_semiterm
  unfold wHi
  rw [quote_leS_subst, inst2_leFact (semiterm_quote_emb₂ _) (semiterm_quote_emb₂ _), termSubst_ren_zero,
    termSubst_ren_one, quote_emb_bvar0_LAct, termSubst_bvar, nth_adjoin_zero]
  unfold dblA
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, quote_emb_dblT1, termSubst_qqMul _ htwo.isUTerm bvar_zero_uterm,
    termSubst_bvar, nth_adjoin_zero, termSubst_closed _ htwo, ← binNumeral_two_mul hk]

/-! #### Truth -/

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem eval_leS_subst (t u : Semiterm LAct Empty 2) (b : Fin 2 → V) :
    Semiformula.Eval (s := stdReadingV V) b Empty.elim (leS ⇜ ![t, u]) ↔
      t.val (s := stdReadingV V) b Empty.elim ≤ u.val (s := stdReadingV V) b Empty.elim := by
  rw [Semiformula.eval_substs]
  unfold leS
  rw [Semiformula.eval_lMap, stdReadingV_lMap_emb]
  simp only [Semiformula.eval_emb]
  have h0 : (Semiterm.val (s := stdReadingV V) b Empty.elim ∘ ![t, u]) =
      ![t.val (s := stdReadingV V) b Empty.elim, u.val (s := stdReadingV V) b Empty.elim] := by
    funext i; fin_cases i <;> rfl
  rw [h0]
  exact (Structure.le_iff_of_eq_of_lt (L := ℒₒᵣ) (M := V)).trans le_def.symm

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem eval_wLo (b : Fin 2 → V) :
    Semiformula.Eval (s := stdReadingV V) b Empty.elim wLo ↔ b 1 ≤ b 0 := by
  unfold wLo
  rw [eval_leS_subst, val_ren, val_ren]
  simp

theorem eval_wHi (b : Fin 2 → V) :
    Semiformula.Eval (s := stdReadingV V) b Empty.elim wHi ↔ b 0 ≤ 2 * b 1 := by
  unfold wHi dblA
  rw [eval_leS_subst, val_ren, val_ren, Semiterm.val_lMap, stdReadingV_lMap_emb, val_dblT1_V]
  simp

/-! #### τ-invariance -/

lemma lMap_swap_leS_subst (t u : Semiterm LAct Empty 2) :
    Semiformula.lMap swap (leS ⇜ ![t, u]) = leS ⇜ ![Semiterm.lMap swap t, Semiterm.lMap swap u] := by
  rw [Semiformula.lMap_subst]
  have e : Semiformula.lMap swap leS = leS := lMap_swap_emb _
  rw [e]
  congr 1
  funext i; fin_cases i <;> rfl

lemma lMap_swap_wLo : Semiformula.lMap swap wLo = wLo := by
  unfold wLo
  rw [lMap_swap_leS_subst, lMap_swap_ren, lMap_swap_ren]
  rfl

lemma lMap_swap_wHi : Semiformula.lMap swap wHi = wHi := by
  unfold wHi
  rw [lMap_swap_leS_subst, lMap_swap_ren, lMap_swap_ren]
  have e : Semiterm.lMap swap dblA = dblA := term_lMap_swap_emb _
  rw [e]
  rfl

/-! #### The short proofs -/

/-- **Both edges of the window have short proofs**: for `1 ≤ k ≤ m ≤ 2k`, in every model, the `(m, k)`-instances
of `wLo` and `wHi` are proved within `S·(‖k‖ + 1)³`. -/
theorem exists_window_proofs :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m : V), 1 ≤ k → k ≤ m → m ≤ 2 * k →
      LenBoxUnbounded TAct ((S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜wLo⌝ : V) m k) ∧
      LenBoxUnbounded TAct ((S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜wHi⌝ : V) m k) := by
  obtain ⟨S, hS⟩ := exists_leFact_proofs
  refine ⟨S, fun V _ _ k m hk hkm hmk ↦ ?_⟩
  have hpos : 0 < k := lt_of_lt_of_le _root_.zero_lt_one hk
  have h2k : ‖2 * k‖ = ‖k‖ + 1 := length_two_mul_of_pos hpos
  have hm : ‖m‖ ≤ ‖k‖ + 1 := by rw [← h2k]; exact length_monotone hmk
  rw [inst2_quote_wLo, inst2_quote_wHi hk]
  exact ⟨hS V k m (‖k‖ + 1) le_add_self hkm hm, hS V m (2 * k) (‖k‖ + 1) le_add_self hmk (le_of_eq h2k)⟩

end window

/-! ### 4. The window family `pWin Q := ∀ m, k ≤ m → m ≤ 2k → Q(m, k)` -/

section family

/-- The body of the window family: `k ≤ m → (m ≤ 2k → Q)`. -/
noncomputable def winBody (Q : Semisentence LAct 2) : Semisentence LAct 2 := wLo 🡒 (wHi 🡒 Q)

/-- **The window family of a two-variable `Q`**: ONE budget variable `k`, the second budget `m` universally
quantified over the window `k ≤ m ≤ 2k`. -/
noncomputable def pWin (Q : Semisentence LAct 2) : Semisentence LAct 1 := ∀¹ winBody Q

theorem instB_quote_pWin (Q : Semisentence LAct 2) (k : V) :
    instB (⌜pWin Q⌝ : V) k = ^∀ (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) (⌜winBody Q⌝ : V)) := by
  unfold pWin
  rw [quote_all_semisentence₂, instB_all (isSemiformula_quote₂ _)]

/-- The length of the proof `window_box_V` builds. -/
noncomputable def winLen (Q : Semisentence LAct 2) (a c m k : V) : V :=
  a + 5 * formulaLen LAct (inst2 (⌜winBody Q⌝ : V) m k)
      + 3 * formulaLen LAct (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) (⌜winBody Q⌝ : V))
      + termLen LAct (binNumeral m) + 7
    + c + 5 * formulaLen LAct (inst2 (⌜wLo⌝ : V) m k) + 10 * formulaLen LAct (inst2 (⌜wHi 🡒 Q⌝ : V) m k) + 9
    + c + 5 * formulaLen LAct (inst2 (⌜wHi⌝ : V) m k) + 10 * formulaLen LAct (inst2 (⌜Q⌝ : V) m k) + 9

/-- **From the box of the window family to the box of its `(m, k)`-instance**: instantiate the quantifier at
`binNumeral m`, then cut the two edges of the window away. -/
theorem window_box_V (Q : Semisentence LAct 2) {k m a c : V}
    (hLo : LenBoxUnbounded TAct c (inst2 (⌜wLo⌝ : V) m k))
    (hHi : LenBoxUnbounded TAct c (inst2 (⌜wHi⌝ : V) m k))
    (h : LenBoxUnbounded TAct a (instB (⌜pWin Q⌝ : V) k)) :
    LenBoxUnbounded TAct (winLen Q a c m k) (inst2 (⌜Q⌝ : V) m k) := by
  rw [instB_quote_pWin] at h
  have h1 := lenBoxUnbounded_inst_V (isSemiformula_mid (isSemiformula_quote₂ (winBody Q)) k)
    (binNumeral_term_LAct m) h
  rw [substs1_mid (isSemiformula_quote₂ _)] at h1
  obtain ⟨d₁, hd₁, hl₁⟩ := h1
  unfold winBody at hd₁
  rw [inst2_quote_imp] at hd₁
  have h2 := lenBoxUnbounded_mp (isFormula_inst2_quote wLo m k) (isFormula_inst2_quote (wHi 🡒 Q) m k)
    ⟨d₁, hd₁, hl₁⟩ hLo
  obtain ⟨d₂, hd₂, hl₂⟩ := h2
  rw [inst2_quote_imp] at hd₂
  exact lenBoxUnbounded_mp (isFormula_inst2_quote wHi m k) (isFormula_inst2_quote Q m k) ⟨d₂, hd₂, hl₂⟩ hHi

lemma PLE_inst2 (φ : Semisentence LAct 2) {m k s : V} (hs : 1 ≤ s)
    (hm : termLen LAct (binNumeral m) ≤ 7 * s) (hk : termLen LAct (binNumeral k) ≤ 7 * s) :
    PLE s (formulaLen LAct (inst2 (⌜φ⌝ : V) m k)) (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1)) 1 := by
  refine PLE.of_le (formulaLen_inst2_le (isSemiformula_quote₂ φ) hm hk) ?_
  rw [formulaLen_quote_semisentence₂_V]
  exact PLE.mono hs (PLE.mul (PLE.const _) (PLE.mul (PLE.literal 7) PLE.var)) le_rfl (by omega)

lemma PLE_mid (φ : Semisentence LAct 2) {k s : V} (hs : 1 ≤ s) (hk : termLen LAct (binNumeral k) ≤ 7 * s) :
    PLE s (formulaLen LAct (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) (⌜φ⌝ : V)))
      (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1)) 1 := by
  refine PLE.of_le (formulaLen_mid_le (isSemiformula_quote₂ φ) hk) ?_
  rw [formulaLen_quote_semisentence₂_V]
  exact PLE.mono hs (PLE.mul (PLE.const _) (PLE.mul (PLE.literal 7) PLE.var)) le_rfl (by omega)

/-- The bookkeeping of `winLen`: everything beyond `a` is cubic in `s`. -/
lemma winRest_PLE (n₁ n₂ nt n₃ n₄ n₅ n₆ S₀ : ℕ) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s x₁ x₂ t x₃ x₄ x₅ x₆ c : V), 1 ≤ s →
      PLE s x₁ n₁ 1 → PLE s x₂ n₂ 1 → PLE s t nt 1 → PLE s x₃ n₃ 1 → PLE s x₄ n₄ 1 → PLE s x₅ n₅ 1 →
      PLE s x₆ n₆ 1 → PLE s c S₀ 3 →
      PLE s (5 * x₁ + 3 * x₂ + t + 7 + c + 5 * x₃ + 10 * x₄ + 9 + c + 5 * x₅ + 10 * x₆ + 9) S 3 :=
  ⟨_, fun V _ _ s x₁ x₂ t x₃ x₄ x₅ x₆ c hs h₁ h₂ ht h₃ h₄ h₅ h₆ hc ↦
    have up : ∀ {x : V} {A : ℕ}, PLE s x A 1 → PLE s x A 3 := fun h ↦ PLE.mono hs h le_rfl (by omega)
    have smul : ∀ (n : ℕ) [n.AtLeastTwo] {x : V} {A : ℕ}, PLE s x A 3 →
        PLE s ((OfNat.ofNat n : V) * x) (n * A) 3 := fun n _ x A h ↦
      PLE.mono hs (PLE.mul (PLE.literal n) h) le_rfl (by omega)
    have litc : ∀ (n : ℕ) [n.AtLeastTwo], PLE s (OfNat.ofNat n : V) n 3 := fun n _ ↦
      PLE.mono hs (PLE.literal n) le_rfl (by omega)
    (((((((((((smul 5 (up h₁)).add (smul 3 (up h₂))).add (up ht)).add (litc 7)).add hc).add (smul 5 (up h₃))).add
      (smul 10 (up h₄))).add (litc 9)).add hc).add (smul 5 (up h₅))).add (smul 10 (up h₆))).add (litc 9)⟩

/-- **The window family's box yields every instance in the window, at a cubic cost**: there is a standard `S`
such that, in every model, for `1 ≤ k ≤ m ≤ 2k`, a proof of the `k`-instance of `pWin Q` of length `a` gives a
proof of the `(m, k)`-instance of `Q` of length `a + S·(‖k‖ + 1)³`. -/
theorem exists_window_box (Q : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m a : V), 1 ≤ k → k ≤ m → m ≤ 2 * k →
      LenBoxUnbounded TAct a (instB (⌜pWin Q⌝ : V) k) →
      LenBoxUnbounded TAct (a + (S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜Q⌝ : V) m k) := by
  obtain ⟨S₀, hwin⟩ := exists_window_proofs
  obtain ⟨S, hS⟩ := winRest_PLE (formulaLenMeta (winBody Q : Semiproposition LAct 2) * (7 * 1))
    (formulaLenMeta (winBody Q : Semiproposition LAct 2) * (7 * 1)) (7 * 1)
    (formulaLenMeta (wLo : Semiproposition LAct 2) * (7 * 1))
    (formulaLenMeta ((wHi 🡒 Q : Semisentence LAct 2) : Semiproposition LAct 2) * (7 * 1))
    (formulaLenMeta (wHi : Semiproposition LAct 2) * (7 * 1))
    (formulaLenMeta (Q : Semiproposition LAct 2) * (7 * 1)) S₀
  refine ⟨S, fun V _ _ k m a hk hkm hmk h ↦ ?_⟩
  obtain ⟨hLo, hHi⟩ := hwin V k m hk hkm hmk
  have hs : (1 : V) ≤ ‖k‖ + 1 := le_add_self
  have hpos : 0 < k := lt_of_lt_of_le _root_.zero_lt_one hk
  have hmlen : ‖m‖ ≤ ‖k‖ + 1 := by
    rw [← length_two_mul_of_pos hpos]; exact length_monotone hmk
  have htm : termLen LAct (binNumeral m) ≤ 7 * (‖k‖ + 1) :=
    calc termLen LAct (binNumeral m) ≤ 6 * ‖m‖ + 1 := termLen_binNumeral_le_V m
      _ ≤ 6 * (‖k‖ + 1) + (‖k‖ + 1) := by gcongr
      _ = 7 * (‖k‖ + 1) := by ring
  have htk : termLen LAct (binNumeral k) ≤ 7 * (‖k‖ + 1) :=
    calc termLen LAct (binNumeral k) ≤ 6 * ‖k‖ + 1 := termLen_binNumeral_le_V k
      _ ≤ 6 * (‖k‖ + 1) + (‖k‖ + 1) := by gcongr; exact le_self_add
      _ = 7 * (‖k‖ + 1) := by ring
  have hR := hS V (‖k‖ + 1) _ _ _ _ _ _ _ _ hs (PLE_inst2 (winBody Q) hs htm htk) (PLE_mid (winBody Q) hs htk)
    (PLE.of_le htm (PLE.mono hs (PLE.mul (PLE.literal 7) PLE.var) le_rfl (by omega)))
    (PLE_inst2 wLo hs htm htk) (PLE_inst2 (wHi 🡒 Q) hs htm htk) (PLE_inst2 wHi hs htm htk)
    (PLE_inst2 Q hs htm htk) (show PLE (‖k‖ + 1) ((S₀ : V) * (‖k‖ + 1) ^ 3) S₀ 3 from le_rfl)
  refine lenBoxUnbounded_mono_V ?_ (window_box_V Q hLo hHi h)
  unfold winLen
  calc _ = a + (5 * formulaLen LAct (inst2 (⌜winBody Q⌝ : V) m k)
        + 3 * formulaLen LAct (subst LAct (^#0 ∷ binNumeral k ∷ (0 : V)) (⌜winBody Q⌝ : V))
        + termLen LAct (binNumeral m) + 7
        + (S₀ : V) * (‖k‖ + 1) ^ 3 + 5 * formulaLen LAct (inst2 (⌜wLo⌝ : V) m k)
        + 10 * formulaLen LAct (inst2 (⌜wHi 🡒 Q⌝ : V) m k) + 9
        + (S₀ : V) * (‖k‖ + 1) ^ 3 + 5 * formulaLen LAct (inst2 (⌜wHi⌝ : V) m k)
        + 10 * formulaLen LAct (inst2 (⌜Q⌝ : V) m k) + 9) := by ring
    _ ≤ a + (S : V) * (‖k‖ + 1) ^ 3 := add_le_add le_rfl hR

/-! #### Truth, in both readings -/

theorem eval_pWin_iff (Q : Semisentence LAct 2) (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (pWin Q) ↔
      ∀ m : V, k ≤ m → m ≤ 2 * k → Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim Q := by
  unfold pWin winBody
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
    eval_wLo, eval_wHi]
  rfl

lemma lMap_swap_pWin (Q : Semisentence LAct 2) :
    Semiformula.lMap swap (pWin Q) = pWin (Semiformula.lMap swap Q) := by
  unfold pWin winBody
  simp [lMap_swap_wLo, lMap_swap_wHi]

end family

/-! ### 5. A template filled with two triples at TWO budgets -/

section qT2

/-- An arbitrary six-variable template filled with the triples `(X, U, W)` (me) and `(X', U', W')` (opp), the
description terms living in the two-variable context (`Templates.qT`, one more variable). -/
noncomputable def qT2 (g : Semisentence LAct 6) (X : Semiterm LAct Empty 2) (U W : ClosedSemiterm LAct 0)
    (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) : Semisentence LAct 2 :=
  g ⇜ ![X, cl U, cl W, X', cl U', cl W']

lemma lMap_swap_qT2 (g : Semisentence LAct 6) (X : Semiterm LAct Empty 2) (U W : ClosedSemiterm LAct 0)
    (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) :
    Semiformula.lMap swap (qT2 g X U W X' U' W') =
      qT2 (Semiformula.lMap swap g) (Semiterm.lMap swap X) (Semiterm.lMap swap U) (Semiterm.lMap swap W)
        (Semiterm.lMap swap X') (Semiterm.lMap swap U') (Semiterm.lMap swap W') := by
  unfold qT2
  rw [Semiformula.lMap_subst]
  congr 1
  funext i
  fin_cases i <;> simp [lMap_swap_cl]

/-- The code of a closed term cast into two bound variables is the code of the term. -/
lemma quote_emb_cl₂_V (t : ClosedSemiterm LAct 0) :
    (⌜(Rew.emb (cl t : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) =
    ⌜(Rew.emb t : SyntacticSemiterm LAct 0)⌝ := by
  induction t with
  | bvar x => exact x.elim0
  | fvar x => exact x.elim
  | func f v ih =>
    show (⌜(Rew.emb (Rew.castLE _ (Semiterm.func f v)) : SyntacticSemiterm LAct 2)⌝ : V) = _
    rw [Rew.func, Rew.func, Rew.func, Semiterm.quote_func, Semiterm.quote_func]
    congr 1
    unfold SemitermVec.val
    exact matrixToVec_congr (fun i ↦ ih i)

/-- The six codes of the substituted terms of `qT2`, as an internal vector. -/
noncomputable def gVec2 (X : Semiterm LAct Empty 2) (U W : ClosedSemiterm LAct 0)
    (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) : V :=
  (⌜(Rew.emb X : SyntacticSemiterm LAct 2)⌝ : V) ∷
    ⌜(Rew.emb (cl U : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ ∷
    ⌜(Rew.emb (cl W : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ ∷
    ⌜(Rew.emb X' : SyntacticSemiterm LAct 2)⌝ ∷
    ⌜(Rew.emb (cl U' : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ ∷
    ⌜(Rew.emb (cl W' : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ ∷ 0

lemma gVec2_semitermVec (X : Semiterm LAct Empty 2) (U W : ClosedSemiterm LAct 0)
    (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) :
    IsSemitermVec LAct 6 2 (gVec2 X U W X' U' W' : V) := by
  rw [six_eq, gVec2]
  exact ((((((IsSemitermVec.nil 2).adjoin (semiterm_quote_emb₂ _)).adjoin (semiterm_quote_emb₂ _)).adjoin
    (semiterm_quote_emb₂ _)).adjoin (semiterm_quote_emb₂ _)).adjoin (semiterm_quote_emb₂ _)).adjoin
    (semiterm_quote_emb₂ _)

/-- Substituting the two numerals into the six codes gives the description vector of `(me, opp)`, given that
the two triples describe `me` and `opp` on codes. -/
theorem termSubstVec_gVec2 (m k : V) (X : Semiterm LAct Empty 2) (U W : ClosedSemiterm LAct 0)
    (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) {me opp : V}
    (hX : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜(Rew.emb X : SyntacticSemiterm LAct 2)⌝ : V) =
      codeTerm (canonical me))
    (hU : (⌜U⌝ : V) = revalueU me) (hW : (⌜W⌝ : V) = revalueW me)
    (hX' : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜(Rew.emb X' : SyntacticSemiterm LAct 2)⌝ : V) =
      codeTerm (canonical opp))
    (hU' : (⌜U'⌝ : V) = revalueU opp) (hW' : (⌜W'⌝ : V) = revalueW opp) :
    termSubstVec LAct 6 (binNumeral m ∷ binNumeral k ∷ (0 : V)) (gVec2 X U W X' U' W') = descriptions me opp := by
  have h1 : IsUTerm LAct (⌜(Rew.emb X : SyntacticSemiterm LAct 2)⌝ : V) := (semiterm_quote_emb₂ _).isUTerm
  have h2 : IsUTerm LAct (⌜(Rew.emb (cl U : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) :=
    (semiterm_quote_emb₂ _).isUTerm
  have h3 : IsUTerm LAct (⌜(Rew.emb (cl W : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) :=
    (semiterm_quote_emb₂ _).isUTerm
  have h4 : IsUTerm LAct (⌜(Rew.emb X' : SyntacticSemiterm LAct 2)⌝ : V) := (semiterm_quote_emb₂ _).isUTerm
  have h5 : IsUTerm LAct (⌜(Rew.emb (cl U' : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) :=
    (semiterm_quote_emb₂ _).isUTerm
  have h6 : IsUTerm LAct (⌜(Rew.emb (cl W' : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) :=
    (semiterm_quote_emb₂ _).isUTerm
  have e0 : IsUTermVec LAct 0 (0 : V) := IsUTermVec.empty
  have e1 := e0.adjoin h6
  have e2 := e1.adjoin h5
  have e3 := e2.adjoin h4
  have e4 := e3.adjoin h3
  have e5 := e4.adjoin h2
  have sU : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V))
      (⌜(Rew.emb (cl U : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) = revalueU me := by
    rw [quote_emb_cl₂_V, termSubst_closed _ (semiterm_quote_emb₀ _), ← Semiterm.empty_quote_def, hU]
  have sW : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V))
      (⌜(Rew.emb (cl W : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) = revalueW me := by
    rw [quote_emb_cl₂_V, termSubst_closed _ (semiterm_quote_emb₀ _), ← Semiterm.empty_quote_def, hW]
  have sU' : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V))
      (⌜(Rew.emb (cl U' : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) = revalueU opp := by
    rw [quote_emb_cl₂_V, termSubst_closed _ (semiterm_quote_emb₀ _), ← Semiterm.empty_quote_def, hU']
  have sW' : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V))
      (⌜(Rew.emb (cl W' : Semiterm LAct Empty 2) : SyntacticSemiterm LAct 2)⌝ : V) = revalueW opp := by
    rw [quote_emb_cl₂_V, termSubst_closed _ (semiterm_quote_emb₀ _), ← Semiterm.empty_quote_def, hW']
  unfold gVec2 descriptions
  rw [six_eq, termSubstVec_cons h1 e5, termSubstVec_cons h2 e4, termSubstVec_cons h3 e3,
    termSubstVec_cons h4 e2, termSubstVec_cons h5 e1, termSubstVec_cons h6 e0, termSubstVec_nil,
    hX, sU, sW, hX', sU', sW']

theorem quote_qT2 (g : Semisentence LAct 6) (X : Semiterm LAct Empty 2) (U W : ClosedSemiterm LAct 0)
    (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) :
    (⌜qT2 g X U W X' U' W'⌝ : V) = subst LAct (gVec2 X U W X' U' W') (⌜g⌝ : V) := by
  unfold qT2
  rw [Sentence.quote_def, Semiformula.coe_subst_eq_subst_coe, Semiformula.quote_def,
    Semiformula.typed_quote_substs, Bootstrapping.Semiformula.val_substs, ← Semiformula.quote_def,
    ← Sentence.quote_def]
  congr 1

/-- **The instance equation on codes at two budgets**: the guard code of `me` against `opp` on `g` is the
`(m, k)`-instance of `⌜qT2 g …⌝` whenever the triples describe `me` and `opp` on codes. -/
theorem guardCode_qT2_eq_inst2 (g : Semisentence LAct 6) (m k : V) (X : Semiterm LAct Empty 2)
    (U W : ClosedSemiterm LAct 0) (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) {me opp : V}
    (hX : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜(Rew.emb X : SyntacticSemiterm LAct 2)⌝ : V) =
      codeTerm (canonical me))
    (hU : (⌜U⌝ : V) = revalueU me) (hW : (⌜W⌝ : V) = revalueW me)
    (hX' : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜(Rew.emb X' : SyntacticSemiterm LAct 2)⌝ : V) =
      codeTerm (canonical opp))
    (hU' : (⌜U'⌝ : V) = revalueU opp) (hW' : (⌜W'⌝ : V) = revalueW opp) :
    guardCode (⌜g⌝ : V) me opp = inst2 (⌜qT2 g X U W X' U' W'⌝ : V) m k := by
  show guardCode (⌜g⌝ : V) me opp =
    subst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜qT2 g X U W X' U' W'⌝ : V)
  rw [quote_qT2, substs_substs (p := (⌜g⌝ : V)) (l := 6)
    (by simpa using Sentence.quote_isSemiformula (V := V) g)
    (binNumeral2_semitermVec m k) (gVec2_semitermVec X U W X' U' W'),
    termSubstVec_gVec2 m k X U W X' U' W' hX hU hW hX' hU' hW']
  rfl

lemma coe_quote_sentence₂ (σ : Semisentence LAct 2) : ((⌜σ⌝ : ℕ) : V) = ⌜σ⌝ := by
  rw [Sentence.quote_def, Sentence.quote_def, Semiformula.coe_quote_eq_quote]

/-- The code-level τ of a two-variable code, in every model (as `Prep.revalueTemplate_quote_sentence_V`). -/
lemma revalueTemplate_quote_sentence₂_V (σ : Semisentence LAct 2) :
    revalueTemplate 1 0 (⌜σ⌝ : V) = ⌜Semiformula.lMap swap σ⌝ := by
  have h := DefinedFunction.shigmaOne_absolute_func V (revalueTemplate.defined (V := ℕ))
    (revalueTemplate.defined (V := V)) ![1, 0, (⌜σ⌝ : ℕ)]
  simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Nat.cast_one, Nat.cast_zero] at h
  rw [revalueTemplate_quote_sentence, coe_quote_sentence₂, coe_quote_sentence₂] at h
  exact h.symm

/-- The transposed instance equation at two budgets. -/
theorem guardCode_qT2_swap_eq_inst2 (g : Semisentence LAct 6) (m k : V) (X : Semiterm LAct Empty 2)
    (U W : ClosedSemiterm LAct 0) (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) {me opp : V}
    (hX : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜(Rew.emb X : SyntacticSemiterm LAct 2)⌝ : V) =
      codeTerm (canonical me))
    (hU : (⌜U⌝ : V) = revalueU me) (hW : (⌜W⌝ : V) = revalueW me)
    (hX' : termSubst LAct (binNumeral m ∷ binNumeral k ∷ (0 : V)) (⌜(Rew.emb X' : SyntacticSemiterm LAct 2)⌝ : V) =
      codeTerm (canonical opp))
    (hU' : (⌜U'⌝ : V) = revalueU opp) (hW' : (⌜W'⌝ : V) = revalueW opp) :
    guardCode (⌜Semiformula.lMap swap g⌝ : V) (transposeCode me) (transposeCode opp) =
      inst2 (⌜Semiformula.lMap swap (qT2 g X U W X' U' W')⌝ : V) m k := by
  have hg0 : IsSemiformula LAct 6 (⌜g⌝ : V) := by
    simpa using Sentence.quote_isSemiformula (V := V) g
  have hg1 : IsSemiformula LAct 6 (⌜Semiformula.lMap swap g⌝ : V) := by
    simpa using Sentence.quote_isSemiformula (V := V) (Semiformula.lMap swap g)
  rw [← substTemplate_of_template hg1, ← revalueTemplate_quote_sentence₆_V, ← revalueTemplate_substTemplate,
    substTemplate_of_template hg0, guardCode_qT2_eq_inst2 g m k X U W X' U' W' hX hU hW hX' hU' hW']
  unfold inst2
  rw [revalueTemplate_subst isAct_one isAct_zero (isSemiformula_quote₂ (qT2 g X U W X' U' W'))
    (binNumeral2_semitermVec m k), revalueTemplate_quote_sentence₂_V]
  congr 1
  rw [two_eq, termRelabelVec_cons (binNumeral_term_LAct m).isUTerm
      (IsUTermVec.empty.adjoin (binNumeral_term_LAct k).isUTerm),
    termRelabelVec_cons (binNumeral_term_LAct k).isUTerm IsUTermVec.empty,
    termRelabelVec_nil, termRelabel_binNumeral, termRelabel_binNumeral]

/-- **`qT2 (template (.plays .opp .self a')) …` at `(m, k)`**: "the program the opp-triple describes plays `a'`
against the one the me-triple describes". -/
theorem eval_qT2_plays_opp_self (a' : PD.Action) (X : Semiterm LAct Empty 2) (U W : ClosedSemiterm LAct 0)
    (X' : Semiterm LAct Empty 2) (U' W' : ClosedSemiterm LAct 0) (b : Fin 2 → V) {me opp : V}
    (hme : revalue (U.val (s := stdReadingV V) ![] Empty.elim) (W.val (s := stdReadingV V) ![] Empty.elim)
      (X.val (s := stdReadingV V) b Empty.elim) = me)
    (hopp : revalue (U'.val (s := stdReadingV V) ![] Empty.elim) (W'.val (s := stdReadingV V) ![] Empty.elim)
      (X'.val (s := stdReadingV V) b Empty.elim) = opp) :
    Semiformula.Eval (s := stdReadingV V) b Empty.elim (qT2 (template (.plays .opp .self a')) X U W X' U' W') ↔
      ∃ n, EvalGraph n opp me opp (actCode a' : V) := by
  unfold qT2
  rw [Semiformula.eval_substs]
  have h0 : (Semiterm.val (s := stdReadingV V) b Empty.elim ∘ ![X, cl U, cl W, X', cl U', cl W']) =
      ![X.val (s := stdReadingV V) b Empty.elim, U.val (s := stdReadingV V) ![] Empty.elim,
        W.val (s := stdReadingV V) ![] Empty.elim, X'.val (s := stdReadingV V) b Empty.elim,
        U'.val (s := stdReadingV V) ![] Empty.elim, W'.val (s := stdReadingV V) ![] Empty.elim] := by
    funext i; fin_cases i <;> simp [val_cl_V]
  rw [h0, eval_template_plays_opp_self_V]
  simp only [Matrix.cons_val]
  rw [hme, hopp]

end qT2

/-! ### 6. The four-guard window family of two searchers -/

section pWW

/-- The two numerals of a pair in the window have at most `7·(‖k‖ + 1)` symbols. -/
lemma numeral_lens {k m : V} (hk : 1 ≤ k) (hmk : m ≤ 2 * k) :
    termLen LAct (binNumeral m) ≤ 7 * (‖k‖ + 1) ∧ termLen LAct (binNumeral k) ≤ 7 * (‖k‖ + 1) := by
  have hs : (1 : V) ≤ ‖k‖ + 1 := le_add_self
  have hpos : 0 < k := lt_of_lt_of_le _root_.zero_lt_one hk
  have hmlen : ‖m‖ ≤ ‖k‖ + 1 := by
    rw [← length_two_mul_of_pos hpos]; exact length_monotone hmk
  constructor
  · calc termLen LAct (binNumeral m) ≤ 6 * ‖m‖ + 1 := termLen_binNumeral_le_V m
      _ ≤ 6 * (‖k‖ + 1) + (‖k‖ + 1) := by gcongr
      _ = 7 * (‖k‖ + 1) := by ring
  · calc termLen LAct (binNumeral k) ≤ 6 * ‖k‖ + 1 := termLen_binNumeral_le_V k
      _ ≤ 6 * (‖k‖ + 1) + (‖k‖ + 1) := by gcongr; exact le_self_add
      _ = 7 * (‖k‖ + 1) := by ring

/-- **∧-elimination on a two-numeral instance, at a cubic cost** (linear, in fact). -/
theorem exists_inst2_and (φ ψ : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m a : V), 1 ≤ k → m ≤ 2 * k →
      LenBoxUnbounded TAct a (inst2 (⌜φ ⋏ ψ⌝ : V) m k) →
      LenBoxUnbounded TAct (a + (S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜φ⌝ : V) m k) ∧
      LenBoxUnbounded TAct (a + (S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜ψ⌝ : V) m k) := by
  refine ⟨8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
    formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7, fun V _ _ k m a hk hmk h ↦ ?_⟩
  obtain ⟨htm, htk⟩ := numeral_lens hk hmk
  have hs : (1 : V) ≤ ‖k‖ + 1 := le_add_self
  have hx := PLE_inst2 φ hs htm htk
  have hy := PLE_inst2 ψ hs htm htk
  have hc : PLE (‖k‖ + 1)
      (8 * (formulaLen LAct (inst2 (⌜φ⌝ : V) m k) + formulaLen LAct (inst2 (⌜ψ⌝ : V) m k)) + 7)
      (8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
        formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7) 3 :=
    (PLE.mono hs (PLE.mul (PLE.literal 8) (hx.add hy)) le_rfl (by omega)).add
      (PLE.mono hs (PLE.literal 7) le_rfl (by omega))
  rw [inst2_quote_and] at h
  have hfx := isFormula_inst2_quote φ m k
  have hfy := isFormula_inst2_quote ψ m k
  have hle : a + 8 * (formulaLen LAct (inst2 (⌜φ⌝ : V) m k) + formulaLen LAct (inst2 (⌜ψ⌝ : V) m k)) + 7 ≤
      a + ((8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
        formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7 : ℕ) : V) * (‖k‖ + 1) ^ 3 := by
    rw [add_assoc]; exact add_le_add le_rfl hc
  exact ⟨lenBoxUnbounded_mono_V hle (lenBoxUnbounded_andL_V hfx hfy h),
    lenBoxUnbounded_mono_V hle (lenBoxUnbounded_andR_V hfx hfy h)⟩

/-- **The four guards of a two-searcher cell at two budgets**: each searcher's guard and its transposition. -/
noncomputable def Q4 (q₁ q₂ : Semisentence LAct 2) : Semisentence LAct 2 :=
  (q₁ ⋏ Semiformula.lMap swap q₁) ⋏ (q₂ ⋏ Semiformula.lMap swap q₂)

/-- **The window family of a two-searcher cell**: for every `m` with `k ≤ m ≤ 2k`, the four guards at `(m, k)`. -/
noncomputable def pWW (q₁ q₂ : Semisentence LAct 2) : Semisentence LAct 1 := pWin (Q4 q₁ q₂)

lemma slack3 (a x : V) {A B C T : ℕ} (h : A + B + C ≤ T) :
    a + (A : V) * x + (B : V) * x + (C : V) * x ≤ a + (T : V) * x := by
  have hc : ((A + B + C : ℕ) : V) ≤ (T : V) := Nat.cast_le.mpr h
  push_cast at hc
  calc a + (A : V) * x + (B : V) * x + (C : V) * x = a + ((A : V) + B + C) * x := by ring
    _ ≤ a + (T : V) * x := by gcongr

/-- **The box of the window family yields the four guards at every pair of the window**, each at the cost
`S·(‖k‖ + 1)³` beyond the proof of the family. -/
def FourBoxes (q₁ q₂ : Semisentence LAct 2) (S : ℕ) : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m a : V), 1 ≤ k → k ≤ m → m ≤ 2 * k →
    LenBoxUnbounded TAct a (instB (⌜pWW q₁ q₂⌝ : V) k) →
    (LenBoxUnbounded TAct (a + (S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜q₁⌝ : V) m k) ∧
      LenBoxUnbounded TAct (a + (S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k)) ∧
    (LenBoxUnbounded TAct (a + (S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜q₂⌝ : V) m k) ∧
      LenBoxUnbounded TAct (a + (S : V) * (‖k‖ + 1) ^ 3) (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k))

theorem exists_fourBoxes (q₁ q₂ : Semisentence LAct 2) : ∃ S : ℕ, FourBoxes q₁ q₂ S := by
  obtain ⟨S₁, h₁⟩ := exists_window_box (Q4 q₁ q₂)
  obtain ⟨S₂, h₂⟩ := exists_inst2_and (q₁ ⋏ Semiformula.lMap swap q₁) (q₂ ⋏ Semiformula.lMap swap q₂)
  obtain ⟨S₃, h₃⟩ := exists_inst2_and q₁ (Semiformula.lMap swap q₁)
  obtain ⟨S₄, h₄⟩ := exists_inst2_and q₂ (Semiformula.lMap swap q₂)
  refine ⟨S₁ + S₂ + S₃ + S₄, fun V _ _ k m a hk hkm hmk h ↦ ?_⟩
  have hQ : LenBoxUnbounded TAct (a + (S₁ : V) * (‖k‖ + 1) ^ 3)
      (inst2 (⌜(q₁ ⋏ Semiformula.lMap swap q₁) ⋏ (q₂ ⋏ Semiformula.lMap swap q₂)⌝ : V) m k) :=
    h₁ V k m a hk hkm hmk h
  obtain ⟨hL, hR⟩ := h₂ V k m _ hk hmk hQ
  obtain ⟨b1, b2⟩ := h₃ V k m _ hk hmk hL
  obtain ⟨b3, b4⟩ := h₄ V k m _ hk hmk hR
  have e₃ := slack3 a ((‖k‖ + 1) ^ 3) (show S₁ + S₂ + S₃ ≤ S₁ + S₂ + S₃ + S₄ by omega)
  have e₄ := slack3 a ((‖k‖ + 1) ^ 3) (show S₁ + S₂ + S₄ ≤ S₁ + S₂ + S₃ + S₄ by omega)
  exact ⟨⟨lenBoxUnbounded_mono_V e₃ b1, lenBoxUnbounded_mono_V e₃ b2⟩,
    ⟨lenBoxUnbounded_mono_V e₄ b3, lenBoxUnbounded_mono_V e₄ b4⟩⟩

/-- A positive slack constant forces `k ≥ 1`. -/
lemma one_le_of_slackFits {S e : ℕ} {k a : V} (h : SlackFits (S + 1) e k a) : 1 ≤ k := by
  unfold SlackFits at h
  have h1 : (1 : V) ≤ ((S + 1 : ℕ) : V) := by push_cast; exact le_add_self
  have h2 : (1 : V) ≤ (‖k‖ + 1) ^ e := one_le_pow₀ le_add_self
  exact le_trans (le_trans h1 (le_mul_of_one_le_right (by simp) h2)) (le_trans le_add_self h)

/-- **The four guards within the SMALL budget `k`**, from a proof of the family with the slack to spare. -/
theorem fourBoxes_lenBox {q₁ q₂ : Semisentence LAct 2} {S : ℕ} (hS : FourBoxes q₁ q₂ S) {k m a : V}
    (hkm : k ≤ m) (hmk : m ≤ 2 * k) (hfit : SlackFits (S + 1) 3 k a)
    (h : LenBoxUnbounded TAct a (instB (⌜pWW q₁ q₂⌝ : V) k)) :
    (LenBox TAct k (inst2 (⌜q₁⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k)) ∧
    (LenBox TAct k (inst2 (⌜q₂⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k)) := by
  have hk := one_le_of_slackFits hfit
  have hle : a + (S : V) * (‖k‖ + 1) ^ 3 ≤ k := hfit.add_le (Nat.le_succ S)
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hS V k m a hk hkm hmk h
  exact ⟨⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b1),
      (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b2)⟩,
    ⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b3),
      (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b4)⟩⟩

/-- **The Löb premise of the window family, from one semantic fact**: whenever the four guards at a pair
`(m, k)` of the window are provable within the SMALL budget `k`, the four are TRUE in the standard reading. -/
theorem loebSoundPoly_pWW_of (q₁ q₂ : Semisentence LAct 2) {S : ℕ} (hS : FourBoxes q₁ q₂ S)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m : V), 1 ≤ k → k ≤ m → m ≤ 2 * k →
      LenBox TAct k (inst2 (⌜q₁⌝ : V) m k) → LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k) →
      LenBox TAct k (inst2 (⌜q₂⌝ : V) m k) → LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k) →
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₂))) :
    LoebSoundPoly (pWW q₁ q₂) (S + 1) 3 := by
  intro V _ _ k a hfit hp
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have hk := one_le_of_slackFits hfit
  have key : ∀ m : V, k ≤ m → m ≤ 2 * k →
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₂)) := fun m hkm hmk ↦ by
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := fourBoxes_lenBox hS hkm hmk hfit hp
    exact h V k m hk hkm hmk b1 b2 b3 b4
  constructor
  · rw [← stdReadingV_eq_stdReading]
    unfold pWW
    rw [eval_pWin_iff]
    intro m hkm hmk
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := key m hkm hmk
    unfold Q4
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    exact ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩
  · rw [eval_swappedReading, ← stdReadingV_eq_stdReading]
    unfold pWW
    rw [lMap_swap_pWin, eval_pWin_iff]
    intro m hkm hmk
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := key m hkm hmk
    unfold Q4
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, lMap_swap_swap]
    exact ⟨⟨t2, t1⟩, ⟨t4, t3⟩⟩

/-- **The four guards of every pair of the window are found within the SMALL budget**, for all large `k : ℕ`
— the two-budget `family_found`: Löb in the one variable `k` (`family_found_poly`), then the quantifier
instantiated at `m` and the window cut away (`fourBoxes_lenBox` at `V = ℕ`). -/
theorem found_pWW (q₁ q₂ : Semisentence LAct 2) {S : ℕ} (hS : FourBoxes q₁ q₂ S)
    (hs : LoebSoundPoly (pWW q₁ q₂) (S + 1) 3) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → m ≤ 2 * k →
      (LenBox TAct k (inst2 (⌜q₁⌝ : ℕ) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : ℕ) m k)) ∧
      (LenBox TAct k (inst2 (⌜q₂⌝ : ℕ) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : ℕ) m k)) := by
  obtain ⟨k₀, hf⟩ := family_found_poly (pWW q₁ q₂) boundedInnerNec_sixteen hs
  refine ⟨k₀, fun k hk m hkm hmk ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hkm' : k = m ∨ k < m := by omega
  have hmk' : m = 2 * k ∨ m < 2 * k := by omega
  obtain ⟨a, hfit, hp⟩ := hf k hk
  exact fourBoxes_lenBox (V := ℕ) hS (le_def.mpr hkm') (le_def.mpr hmk') hfit hp

end pWW

end ArithS
