import ArithS.Cells.QuadCompare

/-!
# ArithS.Cells.QuadLength — the bit length of a binary numeral has a QUADRATIC proof (2026-11-30)

`Assembly/NumeralCompare.exists_lengthFact_proofs` proves `binNumeral ‖m‖ = ‖binNumeral m‖` within `O(‖m‖³)`: the
prover of `Necessitation/NumLength` recurses on the bits of `m` and pays, at each bit, a proof of `0 < m / 2` —
quadratic. This file proves the same fact within `O(‖m‖²)`, for the cube window of `Cells/CubeBudget`:

    exists_lengthFact_proofs_quad : ∃ K, ∀ V m, 1 ≤ m → □_{K·(‖m‖ + 1)²} (binNumeral ‖m‖ = ‖binNumeral m‖).

**The rows.** `‖2x‖ = ‖x‖ + 1` (for `x ≥ 1`) and `‖2x + 1‖ = ‖x‖ + 1`, as theorems of `TAct` in THREE variables
(`row_lenE`, `row_lenO`, by completeness):

    ∀ x l l',  l = ‖x‖ → 1 ≤ l → l + 1 = l' → l' = ‖2x‖        (and the same with `2x + 1`).

Three, because the numeral of `l + 1` is not a term in the numeral of `l`: the successor is a closed fact of its
own (`Assembly/NumeralCompare.exists_succFact_proofs`). And `1 ≤ l` instead of `0 < x`: both facts are then about
a number of bit length `O(log ‖x‖)`, and cost `O(‖x‖)` at most (`‖a‖² ≤ 3a`). One bit is three instantiations and
three cuts, linear in `‖x‖` (`exists_len_step`); `‖m‖` bits (`len_quad_aux`, a `Σ₁` order induction on `m`).

1. `renN`: a one-variable term read at a variable of an `n`-variable context (`Cells/TwoBudget.ren` for any `n`).
2. The terms `1` and `x + 1`.
3. The rows.
4. The proof steps of `Cells/WideBudget` at their true, LINEAR cost (`exists_inst_step_lin`, `exists_mp_step_lin`),
   and a `TAct`-theorem in three variables at three numerals (`exists_inst3`).
5. One more bit. 6. The induction.

No program, no evaluator: a fact about `TAct` and binary numerals.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. A one-variable term read at a variable of an `n`-variable context -/

section renN

/-- **A one-variable term read at the variable `#j` of the `n`-variable context** (`Cells/TwoBudget.ren`, any `n`). -/
noncomputable def renN {n : ℕ} (j : Fin n) (X : Semiterm LAct Empty 1) : Semiterm LAct Empty n := Rew.subst ![#j] X

lemma quote_emb_renN {n : ℕ} (j : Fin n) (X : Semiterm LAct Empty 1) :
    (⌜(Rew.emb (renN j X) : SyntacticSemiterm LAct n)⌝ : V) =
      termSubst LAct (^#((j : ℕ) : V) ∷ (0 : V)) (⌜(Rew.emb X : SyntacticSemiterm LAct 1)⌝ : V) := by
  unfold renN
  rw [emb_subst_term, Semiterm.quote_def, Semiterm.typed_quote_substs, Bootstrapping.Semiterm.val_substs,
    ← Semiterm.quote_def]
  congr 1

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma val_renN {n : ℕ} (j : Fin n) (X : Semiterm LAct Empty 1) (b : Fin n → V) :
    (renN j X).val (s := stdReadingV V) b Empty.elim = X.val (s := stdReadingV V) ![b j] Empty.elim := by
  unfold renN
  rw [Semiterm.val_substs]
  congr 1
  funext i; fin_cases i; simp

lemma lMap_swap_renN {n : ℕ} (j : Fin n) (X : Semiterm LAct Empty 1) :
    Semiterm.lMap swap (renN j X) = renN j (Semiterm.lMap swap X) := by
  unfold renN
  induction X with
  | bvar x => simp
  | fvar x => exact x.elim
  | func f v ih =>
    simp only [Rew.func, Semiterm.lMap_func]
    congr 1
    funext a
    exact ih a

/-- **The term at `#j` is instantiated by the numeral at position `j`.** -/
theorem termSubst_renN_numVec {n : ℕ} (xs : List V) (j : Fin n) (X : Semiterm LAct Empty 1)
    (h : (j : ℕ) < xs.length) :
    termSubst LAct (numVec xs) (⌜(Rew.emb (renN j X) : SyntacticSemiterm LAct n)⌝ : V) =
      termSubst LAct (binNumeral (xs[(j : ℕ)]) ∷ (0 : V)) (⌜(Rew.emb X : SyntacticSemiterm LAct 1)⌝ : V) := by
  have hj : ((j : ℕ) : V) < ((xs.length : ℕ) : V) := Nat.cast_lt.mpr h
  have hv : IsSemitermVec LAct 1 ((xs.length : ℕ) : V) (^#((j : ℕ) : V) ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]
    exact (IsSemitermVec.nil _).adjoin (by simp [hj])
  rw [quote_emb_renN, termSubst_termSubst (l := 1) hv (semiterm_quote_emb₁ X)]
  congr 1
  rw [termSubstVec_cons₁ (by simp), termSubst_bvar, nth_numVec xs j h]

end renN

/-! ### 2. The terms `1` and `x + 1` -/

section terms

/-- The constant `1`, as a one-variable term over `LAct`. -/
noncomputable def oneA : Semiterm LAct Empty 1 := Semiterm.lMap emb (Rew.bShift oneTT)

/-- The one-variable term `#0 + 1`, over `LAct`. -/
noncomputable def succA : Semiterm LAct Empty 1 := Semiterm.lMap emb (succT1 #0)

lemma termSubst_oneA (w : V) :
    termSubst LAct w (⌜(Rew.emb oneA : SyntacticSemiterm LAct 1)⌝ : V) = binNumeral 1 := by
  have hone : IsSemiterm LAct 0 (𝟏 : V) := IsSemiterm.LAct_of_LOR (one_semiterm (n := 0))
  unfold oneA
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, quote_emb_bShift, quote_emb_oneTT, termSubst_closed _ hone,
    binNumeral_one]

lemma termSubst_succA (x : V) :
    termSubst LAct (binNumeral x ∷ (0 : V)) (⌜(Rew.emb succA : SyntacticSemiterm LAct 1)⌝ : V) =
      binNumeral x ^+ 𝟏 := by
  have hone : IsSemiterm LAct 0 (𝟏 : V) := IsSemiterm.LAct_of_LOR (one_semiterm (n := 0))
  unfold succA
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, quote_emb_succT1, quote_emb_bvar_zero,
    termSubst_qqAdd _ bvar_zero_uterm hone.isUTerm, termSubst_bvar, nth_adjoin_zero, termSubst_closed _ hone]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma val_oneA (x : V) : oneA.val (s := stdReadingV V) ![x] Empty.elim = 1 := by
  unfold oneA
  rw [Semiterm.val_lMap, stdReadingV_lMap_emb, val_bShift₁_V, val_oneTT_V]

lemma val_succA (x : V) : succA.val (s := stdReadingV V) ![x] Empty.elim = x + 1 := by
  unfold succA
  rw [Semiterm.val_lMap, stdReadingV_lMap_emb, val_succT1_V]
  rfl

lemma lMap_swap_oneA : Semiterm.lMap swap oneA = oneA := term_lMap_swap_emb _
lemma lMap_swap_succA : Semiterm.lMap swap succA = succA := term_lMap_swap_emb _

end terms

/-! ### 3. The two bit rows of the length -/

section rows

/-! The three-variable context: `#0 = l'`, `#1 = l`, `#2 = x`. -/

/-- `l = ‖x‖`. -/
noncomputable def lA : Semisentence LAct 3 := fact2S lengthS #1 #2
/-- `1 ≤ l`. -/
noncomputable def lP : Semisentence LAct 3 := fact2S leS (renN 1 oneA) #1
/-- `l + 1 = l'`. -/
noncomputable def lS : Semisentence LAct 3 := fact2S eqS (renN 1 succA) #0
/-- `l' = ‖2x‖`. -/
noncomputable def lRE : Semisentence LAct 3 := fact2S lengthS #0 (renN 2 dblA)
/-- `l' = ‖2x + 1‖`. -/
noncomputable def lRO : Semisentence LAct 3 := fact2S lengthS #0 (renN 2 oddA)

noncomputable def lR3 (R : Semisentence LAct 3) : Semisentence LAct 3 := lS 🡒 R
noncomputable def lR2 (R : Semisentence LAct 3) : Semisentence LAct 3 := lP 🡒 lR3 R
/-- The body of a bit row: `l = ‖x‖ → 1 ≤ l → l + 1 = l' → R`. -/
noncomputable def lBody (R : Semisentence LAct 3) : Semisentence LAct 3 := lA 🡒 lR2 R

/-- **A bit row of the length**: `∀ x l l', l = ‖x‖ → 1 ≤ l → l + 1 = l' → R(l', l, x)`. The successor of the
length is a THIRD variable: `binNumeral (l + 1)` is not a term in `binNumeral l`. -/
noncomputable def lenRow (R : Semisentence LAct 3) : Sentence LAct := ∀¹ ∀¹ ∀¹ lBody R

/-- **A bit row is a theorem of `TAct`**, from its truth in every model of `𝗣𝗔` (an `ℒₒᵣ`-fact, the same in both
readings). -/
theorem tact_lenRow (R : Semisentence LAct 3) (hR : Semiformula.lMap swap R = R)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x l l' : M), l = ‖x‖ → 1 ≤ l → l + 1 = l' →
      Semiformula.Eval (s := stdReadingV M) ![l', l, x] Empty.elim R) :
    TAct ⊢ lenRow R := by
  refine TAct_complete_of_readings _ fun M _ _ ↦ ?_
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have key : Semiformula.Eval (s := stdReading M) ![] Empty.elim (lenRow R) := by
    unfold lenRow lBody lR2 lR3
    simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro x l l' hA hP hS
    have hA' : Semiformula.Eval (s := stdReadingV M) ![l', l, x] Empty.elim lA := by
      rw [stdReadingV_eq_stdReading]; exact hA
    have hP' : Semiformula.Eval (s := stdReadingV M) ![l', l, x] Empty.elim lP := by
      rw [stdReadingV_eq_stdReading]; exact hP
    have hS' : Semiformula.Eval (s := stdReadingV M) ![l', l, x] Empty.elim lS := by
      rw [stdReadingV_eq_stdReading]; exact hS
    unfold lA at hA'
    unfold lP at hP'
    unfold lS at hS'
    rw [eval_fact2S, eval_lengthS] at hA'
    rw [eval_fact2S, eval_leS, val_renN, val_oneA] at hP'
    rw [eval_fact2S, eval_eqS, val_renN, val_succA] at hS'
    have hc := h M x l l' hA' hP' hS'
    rw [stdReadingV_eq_stdReading] at hc
    exact hc
  refine ⟨key, ?_⟩
  have e : Semiformula.lMap swap (lenRow R) = lenRow R := by
    unfold lenRow lBody lR2 lR3 lA lP lS
    simp [lMap_swap_fact2S, lMap_swap_leS, lMap_swap_lengthS, lMap_swap_eqS, lMap_swap_renN, lMap_swap_oneA,
      lMap_swap_succA, hR]
  rw [← Semiformula.eval_lMap (s₂ := stdReading M) (Φ := swap), e]
  exact key

lemma lMap_swap_lRE : Semiformula.lMap swap lRE = lRE := by
  unfold lRE
  simp [lMap_swap_fact2S, lMap_swap_lengthS, lMap_swap_renN, lMap_swap_dblA]

lemma lMap_swap_lRO : Semiformula.lMap swap lRO = lRO := by
  unfold lRO
  simp [lMap_swap_fact2S, lMap_swap_lengthS, lMap_swap_renN, lMap_swap_oddA]

/-- `l = ‖x‖ → 1 ≤ l → l + 1 = l' → l' = ‖2x‖`. -/
theorem row_lenE : TAct ⊢ lenRow lRE :=
  tact_lenRow _ lMap_swap_lRE fun M _ _ x l l' hl h1 hs ↦ by
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    unfold lRE
    rw [eval_fact2S, eval_lengthS, val_renN, val_dblA]
    have hx : 0 < x := length_pos_iff.mp (lt_of_lt_of_le _root_.zero_lt_one (hl ▸ h1))
    show l' = ‖2 * x‖
    rw [length_two_mul_of_pos hx, ← hs, hl]

/-- `l = ‖x‖ → 1 ≤ l → l + 1 = l' → l' = ‖2x + 1‖`. -/
theorem row_lenO : TAct ⊢ lenRow lRO :=
  tact_lenRow _ lMap_swap_lRO fun M _ _ x l l' hl _ hs ↦ by
    have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    unfold lRO
    rw [eval_fact2S, eval_lengthS, val_renN, val_oddA]
    show l' = ‖2 * x + 1‖
    rw [length_two_mul_add_one, ← hs, hl]

end rows

/-! ### 4. Proof steps at a LINEAR cost -/

section linSteps

/-- **One quantifier instantiated at a numeral, at a cost `S·s`** in a scale `s` above the numerals' lengths
(`Cells/WideBudget.exists_inst_step`, with its true degree). -/
theorem exists_inst_step_lin {n : ℕ} (φ : Semisentence LAct (n + 1)) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (xs : List V) (x s N : V), xs.length = n →
      1 ≤ s → (∀ y ∈ x :: xs, termLen LAct (binNumeral y) ≤ 7 * s) →
      LenBoxUnbounded TAct N (subst LAct (numVec xs) (⌜(∀¹ φ : Semisentence LAct n)⌝ : V)) →
      LenBoxUnbounded TAct (N + (S : V) * s) (subst LAct (numVec (x :: xs)) (⌜φ⌝ : V)) := by
  refine ⟨8 * (formulaLenMeta (φ : Semiproposition LAct (n + 1)) * (7 * 1)) + 7 * 1 + 7,
    fun V _ _ xs x s N hn hs hB h ↦ ?_⟩
  subst hn
  rw [quote_allₙ] at h
  have hp : IsSemiformula LAct ((xs.length : V) + 1) (⌜φ⌝ : V) := by
    have := isSemiformula_quoteₙ (V := V) φ
    rwa [Nat.cast_succ] at this
  refine lenBoxUnbounded_mono_V ?_ (inst_step hp x hB h)
  rw [formulaLen_quoteₙ]
  have hc : PLE s (8 * (((formulaLenMeta (φ : Semiproposition LAct (xs.length + 1)) : ℕ) : V) * (7 * s)) + 7 * s + 7)
      (8 * (formulaLenMeta (φ : Semiproposition LAct (xs.length + 1)) * (7 * 1)) + 7 * 1 + 7) 1 :=
    ((PLE.mono hs (PLE.mul (PLE.literal 8) (PLE.mul (PLE.const _) (PLE.mul (PLE.literal 7) PLE.var))) le_rfl
      (by omega)).add (PLE.mono hs (PLE.mul (PLE.literal 7) PLE.var) le_rfl (by omega))).add
      (PLE.mono hs (PLE.literal 7) le_rfl (by omega))
  calc _ = N + (8 * (((formulaLenMeta (φ : Semiproposition LAct (xs.length + 1)) : ℕ) : V) * (7 * s)) + 7 * s + 7) := by
        ring
    _ ≤ _ := add_le_add le_rfl (le_trans hc (le_of_eq (by rw [pow_one])))

/-- **One antecedent cut away, at a cost `S·s`** beyond the two proofs. -/
theorem exists_mp_step_lin {n : ℕ} (A R : Semisentence LAct n) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (xs : List V) (s N c : V), xs.length = n →
      1 ≤ s → (∀ y ∈ xs, termLen LAct (binNumeral y) ≤ 7 * s) →
      LenBoxUnbounded TAct N (subst LAct (numVec xs) (⌜A 🡒 R⌝ : V)) →
      LenBoxUnbounded TAct c (subst LAct (numVec xs) (⌜A⌝ : V)) →
      LenBoxUnbounded TAct (N + c + (S : V) * s) (subst LAct (numVec xs) (⌜R⌝ : V)) := by
  refine ⟨5 * (formulaLenMeta (A : Semiproposition LAct n) * (7 * 1)) +
    10 * (formulaLenMeta (R : Semiproposition LAct n) * (7 * 1)) + 9, fun V _ _ xs s N c hn hs hB h hA ↦ ?_⟩
  have hw : IsSemitermVec LAct (n : V) 0 (numVec xs) := by
    have := numVec_semitermVec (V := V) 0 xs
    rwa [hn] at this
  have hfA : IsFormula LAct (subst LAct (numVec xs) (⌜A⌝ : V)) := (isSemiformula_quoteₙ A).subst hw
  have hfR : IsFormula LAct (subst LAct (numVec xs) (⌜R⌝ : V)) := (isSemiformula_quoteₙ R).subst hw
  obtain ⟨d, hd, hl⟩ := h
  rw [quote_imp_sentence_V, subst_imp (isSemiformula_quoteₙ A) (isSemiformula_quoteₙ R) hw] at hd
  refine lenBoxUnbounded_mono_V ?_ (lenBoxUnbounded_mp hfA hfR ⟨d, hd, hl⟩ hA)
  have hx := PLE_subst_numVec A hn hs hB
  have hy := PLE_subst_numVec R hn hs hB
  have hc : PLE s (5 * formulaLen LAct (subst LAct (numVec xs) (⌜A⌝ : V))
      + 10 * formulaLen LAct (subst LAct (numVec xs) (⌜R⌝ : V)) + 9)
      (5 * (formulaLenMeta (A : Semiproposition LAct n) * (7 * 1)) +
        10 * (formulaLenMeta (R : Semiproposition LAct n) * (7 * 1)) + 9) 1 :=
    ((PLE.mono hs (PLE.mul (PLE.literal 5) hx) le_rfl (by omega)).add
      (PLE.mono hs (PLE.mul (PLE.literal 10) hy) le_rfl (by omega))).add
      (PLE.mono hs (PLE.literal 9) le_rfl (by omega))
  calc _ = N + c + (5 * formulaLen LAct (subst LAct (numVec xs) (⌜A⌝ : V))
        + 10 * formulaLen LAct (subst LAct (numVec xs) (⌜R⌝ : V)) + 9) := by ring
    _ ≤ _ := add_le_add le_rfl (le_trans hc (le_of_eq (by rw [pow_one])))

/-- **A `TAct`-theorem `∀ x y z, φ` at three numerals, at a linear cost**, in every model. -/
theorem exists_inst3 (φ : Semisentence LAct 3) (h : TAct ⊢ (∀¹ ∀¹ ∀¹ φ : Sentence LAct)) :
    ∃ C : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y z s : V), 1 ≤ s →
      (∀ w ∈ [z, y, x], termLen LAct (binNumeral w) ≤ 7 * s) →
      LenBoxUnbounded TAct ((C : V) * s) (subst LAct (numVec [z, y, x]) (⌜φ⌝ : V)) := by
  obtain ⟨N₀, hN₀⟩ := exists_lenBoxUnbounded_V_of_proof _ h
  obtain ⟨I₁, hI₁⟩ := exists_inst_step_lin (n := 1) (∀¹ φ)
  obtain ⟨I₂, hI₂⟩ := exists_inst_step_lin (n := 2) φ
  set f := formulaLenMeta ((∀¹ ∀¹ φ : Semisentence LAct 1) : Semiproposition LAct 1) with hf
  refine ⟨N₀ + 5 * (f * (7 * 1)) + 3 * f + 7 * 1 + 7 + I₁ + I₂, fun V _ _ x y z s hs hB ↦ ?_⟩
  have hx : termLen LAct (binNumeral x) ≤ 7 * s := hB x (by simp)
  have h0 := hN₀ V
  rw [quote_all_sentence] at h0
  have h1 := lenBoxUnbounded_instB_V' (k := x) (Sentence.quote_isSemiformul₁ (∀¹ ∀¹ φ : Semisentence LAct 1)) h0
  rw [instB_eq_numVec] at h1
  have h2 := hI₁ V [x] y s _ rfl hs (fun w hw ↦ hB w (by simp at hw ⊢; tauto)) h1
  have h3 := hI₂ V [y, x] z s _ rfl hs hB h2
  refine lenBoxUnbounded_mono_V ?_ h3
  rw [formulaLen_quoteₙ, ← hf]
  have h7 : PLE s (7 * s) (7 * 1) 1 := PLE.mono hs (PLE.mul (PLE.literal 7) PLE.var) le_rfl (by omega)
  have cst : ∀ a : ℕ, PLE s (a : V) a 1 := fun a ↦ PLE.mono hs (PLE.const a) le_rfl (Nat.zero_le 1)
  have litc : ∀ (n : ℕ) [n.AtLeastTwo], PLE s (OfNat.ofNat n : V) n 1 := fun n _ ↦
    PLE.mono hs (PLE.literal n) le_rfl (Nat.zero_le 1)
  have smul : ∀ (n : ℕ) [n.AtLeastTwo] {u : V} {a : ℕ}, PLE s u a 1 → PLE s ((OfNat.ofNat n : V) * u) (n * a) 1 :=
    fun n _ u a hu ↦ PLE.mono hs (PLE.mul (PLE.literal n) hu) le_rfl (by omega)
  have cmul : ∀ (c : ℕ) {u : V} {a : ℕ}, PLE s u a 1 → PLE s ((c : V) * u) (c * a) 1 := fun c u a hu ↦
    PLE.mono hs (PLE.mul (PLE.const c) hu) le_rfl (by omega)
  have hc : PLE s ((N₀ : V) + 5 * ((f : V) * (7 * s)) + 3 * (f : V) + 7 * s + 7 + (I₁ : V) * s + (I₂ : V) * s)
      (N₀ + 5 * (f * (7 * 1)) + 3 * f + 7 * 1 + 7 + I₁ + I₂) 1 :=
    ((((((cst N₀).add (smul 5 (cmul f h7))).add (smul 3 (cst f))).add h7).add (litc 7)).add
      (show PLE s ((I₁ : V) * s) I₁ 1 from le_of_eq (by rw [pow_one]))).add
      (show PLE s ((I₂ : V) * s) I₂ 1 from le_of_eq (by rw [pow_one]))
  calc _ ≤ (N₀ : V) + 5 * ((f : V) * (7 * s)) + 3 * (f : V) + 7 * s + 7 + (I₁ : V) * s + (I₂ : V) * s := by gcongr
    _ ≤ _ := le_trans hc (le_of_eq (by rw [pow_one]))

end linSteps

/-! ### 5. One more bit -/

section steps

variable (l' l x : V)

lemma hwL3 : IsSemitermVec LAct ((3 : ℕ) : V) 0 (numVec [l', l, x]) := numVec_semitermVec 0 [l', l, x]

theorem inst_lA : subst LAct (numVec [l', l, x]) (⌜lA⌝ : V) = lengthFact (binNumeral l) (binNumeral x) := by
  unfold lA
  rw [subst_quote_fact2S lengthS _ _ (hwL3 l' l x), termSubst_bvar_numVec _ 1 (by simp),
    termSubst_bvar_numVec _ 2 (by simp)]
  rfl

theorem inst_lP : subst LAct (numVec [l', l, x]) (⌜lP⌝ : V) = leFact (binNumeral 1) (binNumeral l) := by
  unfold lP
  rw [subst_quote_fact2S leS _ _ (hwL3 l' l x), termSubst_renN_numVec _ 1 _ (by simp), termSubst_oneA,
    termSubst_bvar_numVec _ 1 (by simp)]
  rfl

theorem inst_lS : subst LAct (numVec [l', l, x]) (⌜lS⌝ : V) = eqFact (binNumeral l ^+ 𝟏) (binNumeral l') := by
  unfold lS
  rw [subst_quote_fact2S eqS _ _ (hwL3 l' l x), termSubst_renN_numVec _ 1 _ (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  show subst LAct (termSubst LAct (binNumeral l ∷ (0 : V)) _ ∷ binNumeral l' ∷ 0) _ = _
  rw [termSubst_succA]
  rfl

theorem inst_lRE {x : V} (hx : 1 ≤ x) :
    subst LAct (numVec [l', l, x]) (⌜lRE⌝ : V) = lengthFact (binNumeral l') (binNumeral (2 * x)) := by
  unfold lRE
  rw [subst_quote_fact2S lengthS _ _ (hwL3 l' l x), termSubst_renN_numVec _ 2 _ (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  show subst LAct (binNumeral l' ∷ termSubst LAct (binNumeral x ∷ (0 : V)) _ ∷ 0) _ = _
  rw [termSubst_dblA hx]
  rfl

theorem inst_lRO {x : V} (hx : 1 ≤ x) :
    subst LAct (numVec [l', l, x]) (⌜lRO⌝ : V) = lengthFact (binNumeral l') (binNumeral (2 * x + 1)) := by
  unfold lRO
  rw [subst_quote_fact2S lengthS _ _ (hwL3 l' l x), termSubst_renN_numVec _ 2 _ (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  show subst LAct (binNumeral l' ∷ termSubst LAct (binNumeral x ∷ (0 : V)) _ ∷ 0) _ = _
  rw [termSubst_oddA hx]
  rfl

end steps

section step

/-- **One bit of the length, for a row `R`**: from the length fact of `x ≥ 1`, the `(‖x‖ + 1, ‖x‖, x)`-instance
of `R`, at a cost linear in `‖x‖`. Three instantiations, three antecedents cut away: the length fact of `x`,
`1 ≤ ‖x‖` and the successor fact of the numeral of `‖x‖` — two facts about a number of bit length `O(log ‖x‖)`. -/
theorem exists_len_step (R : Semisentence LAct 3) (hrow : TAct ⊢ lenRow R) :
    ∃ C : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x c : V), 1 ≤ x →
      LenBoxUnbounded TAct c (lengthFact (binNumeral ‖x‖) (binNumeral x)) →
      LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + 1)) (subst LAct (numVec [‖x‖ + 1, ‖x‖, x]) (⌜R⌝ : V)) := by
  obtain ⟨C₀, h₀⟩ := exists_inst3 (lBody R) hrow
  obtain ⟨S₀, hsmall⟩ := exists_small_proofs
  obtain ⟨S₁, hsucc⟩ := exists_succFact_proofs
  obtain ⟨M₁, hM₁⟩ := exists_mp_step_lin lA (lR2 R)
  obtain ⟨M₂, hM₂⟩ := exists_mp_step_lin lP (lR3 R)
  obtain ⟨M₃, hM₃⟩ := exists_mp_step_lin lS R
  refine ⟨C₀ + M₁ + 3 * S₀ + M₂ + 3 * S₁ + M₃, fun V _ _ x c hx hIH ↦ ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le _root_.zero_lt_one hx
  have hl1 : 1 ≤ ‖x‖ := pos_iff_one_le.mp (length_pos_iff.mpr hxpos)
  have hs : (1 : V) ≤ ‖x‖ + 1 := le_add_self
  have hlx : ‖x‖ ≤ x := length_le x
  have hl'x : ‖x‖ + 1 ≤ 2 * x := by
    calc ‖x‖ + 1 ≤ x + x := add_le_add hlx hx
      _ = 2 * x := by ring
  have hnum : ∀ w : V, ‖w‖ ≤ ‖x‖ + 1 → termLen LAct (binNumeral w) ≤ 7 * (‖x‖ + 1) := fun w hw ↦
    calc termLen LAct (binNumeral w) ≤ 6 * ‖w‖ + 1 := termLen_binNumeral_le_V w
      _ ≤ 6 * (‖x‖ + 1) + (‖x‖ + 1) := add_le_add (mul_le_mul' le_rfl hw) hs
      _ = 7 * (‖x‖ + 1) := by ring
  have hB : ∀ w ∈ [‖x‖ + 1, ‖x‖, x], termLen LAct (binNumeral w) ≤ 7 * (‖x‖ + 1) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · refine hnum _ ?_
      calc ‖‖x‖ + 1‖ ≤ ‖2 * x‖ := length_monotone hl'x
        _ = ‖x‖ + 1 := length_two_mul_of_pos hxpos
    · exact hnum _ (le_trans (length_monotone hlx) le_self_add)
    · exact hnum _ le_self_add
  -- the row at the three numerals
  have r0 := h₀ V x ‖x‖ (‖x‖ + 1) (‖x‖ + 1) hs hB
  -- the three antecedents
  have g1 := hM₁ V _ (‖x‖ + 1) _ c rfl hs hB r0 (by rw [inst_lA]; exact hIH)
  have hsl : (1 : V) ≤ ‖‖x‖‖ := pos_iff_one_le.mp (length_pos_iff.mpr (lt_of_lt_of_le _root_.zero_lt_one hl1))
  have pP := (hsmall V 1 ‖x‖ ‖‖x‖‖ hsl le_rfl le_rfl).1 hl1
  have g2 := hM₂ V _ (‖x‖ + 1) _ _ rfl hs hB g1 (by rw [inst_lP]; exact pP)
  have hsl' : (1 : V) ≤ ‖‖x‖ + 1‖ := pos_iff_one_le.mp (length_pos_iff.mpr (by simp))
  have pS := hsucc V ‖x‖ ‖‖x‖ + 1‖ hsl' le_rfl
  have g3 := hM₃ V _ (‖x‖ + 1) _ _ rfl hs hB g2 (by rw [inst_lS]; exact pS)
  refine lenBoxUnbounded_mono_V ?_ g3
  -- the two small facts cost `O(‖x‖)`: `‖a‖² ≤ 3a`
  have q0 : (S₀ : V) * ‖‖x‖‖ ^ 2 ≤ (S₀ : V) * (3 * (‖x‖ + 1)) :=
    mul_le_mul' le_rfl (le_trans (sq_len_le_three_mul ‖x‖) (mul_le_mul' le_rfl le_self_add))
  have q1 : (S₁ : V) * ‖‖x‖ + 1‖ ^ 2 ≤ (S₁ : V) * (3 * (‖x‖ + 1)) :=
    mul_le_mul' le_rfl (sq_len_le_three_mul (‖x‖ + 1))
  calc _ ≤ (C₀ : V) * (‖x‖ + 1) + c + (M₁ : V) * (‖x‖ + 1) + (S₀ : V) * (3 * (‖x‖ + 1)) + (M₂ : V) * (‖x‖ + 1)
        + (S₁ : V) * (3 * (‖x‖ + 1)) + (M₃ : V) * (‖x‖ + 1) := by gcongr
    _ = c + ((C₀ + M₁ + 3 * S₀ + M₂ + 3 * S₁ + M₃ : ℕ) : V) * (‖x‖ + 1) := by push_cast; ring

/-- **One more bit, both parities**: from the length fact of `x ≥ 1` to those of `2x` and `2x + 1`, at a cost
linear in `‖x‖`. -/
theorem exists_len_steps :
    ∃ C : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x c : V), 1 ≤ x →
      LenBoxUnbounded TAct c (lengthFact (binNumeral ‖x‖) (binNumeral x)) →
      LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + 1)) (lengthFact (binNumeral (‖x‖ + 1)) (binNumeral (2 * x))) ∧
      LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + 1)) (lengthFact (binNumeral (‖x‖ + 1)) (binNumeral (2 * x + 1))) := by
  obtain ⟨CE, hE⟩ := exists_len_step lRE row_lenE
  obtain ⟨CO, hO⟩ := exists_len_step lRO row_lenO
  refine ⟨CE + CO, fun V _ _ x c hx h ↦ ?_⟩
  have rE := hE V x c hx h
  have rO := hO V x c hx h
  rw [inst_lRE _ _ hx] at rE
  rw [inst_lRO _ _ hx] at rO
  exact ⟨lenBoxUnbounded_mono_V (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.mpr (Nat.le_add_right CE CO)) le_rfl)) rE,
    lenBoxUnbounded_mono_V (add_le_add le_rfl (mul_le_mul' (Nat.cast_le.mpr (Nat.le_add_left CO CE)) le_rfl)) rO⟩

end step

/-! ### 6. The induction: the length fact has a QUADRATIC proof -/

section induction

/-- The induction, on the definable vocabulary (`lengthEqFact`, `quadBd`). -/
theorem len_quad_aux {S₀ C : ℕ} (hbase : LenBoxUnbounded TAct (S₀ : V) (lengthEqFact (1 : V)))
    (hstep : ∀ (x c : V), 1 ≤ x →
      LenBoxUnbounded TAct c (lengthFact (binNumeral ‖x‖) (binNumeral x)) →
      LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + 1)) (lengthFact (binNumeral (‖x‖ + 1)) (binNumeral (2 * x))) ∧
      LenBoxUnbounded TAct (c + (C : V) * (‖x‖ + 1)) (lengthFact (binNumeral (‖x‖ + 1)) (binNumeral (2 * x + 1))))
    (m : V) : 1 ≤ m → LenBoxUnbounded TAct (quadBd ((S₀ + C : ℕ) : V) m) (lengthEqFact m) := by
  induction m using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind m ih =>
    intro hm1
    by_cases hm : m ≤ 1
    · have e : m = 1 := le_antisymm hm hm1
      rw [e]
      refine lenBoxUnbounded_mono_V ?_ hbase
      unfold quadBd
      have h1 : (1 : V) ≤ (‖(1 : V)‖ + 1) * (‖(1 : V)‖ + 1) := by
        calc (1 : V) = 1 * 1 := by ring
          _ ≤ (‖(1 : V)‖ + 1) * (‖(1 : V)‖ + 1) := mul_le_mul' le_add_self le_add_self
      calc (S₀ : V) ≤ ((S₀ + C : ℕ) : V) * 1 := by
            rw [mul_one]; exact Nat.cast_le.mpr (Nat.le_add_right S₀ C)
        _ ≤ _ := mul_le_mul' le_rfl h1
    · have hm2 : 2 ≤ m := one_lt_iff_two_le.mp (lt_of_not_ge hm)
      obtain ⟨hx1, hlt, he⟩ := two_le_cases hm2
      have ihx := ih (m / 2) hlt hx1
      unfold quadBd lengthEqFact at ihx ⊢
      obtain ⟨sE, sO⟩ := hstep (m / 2) _ hx1 ihx
      have hxpos : 0 < m / 2 := lt_of_lt_of_le _root_.zero_lt_one hx1
      have hq := quad_step (V := V) (Nat.le_add_left C S₀) (Arithmetic.zero_le ‖m / 2‖)
      rw [zero_add] at hq
      have hlm : ‖m‖ = ‖m / 2‖ + 1 := by
        rcases he with e | e
        · conv_lhs => rw [e]
          exact length_two_mul_of_pos hxpos
        · conv_lhs => rw [e]
          exact length_two_mul_add_one _
      rw [hlm]
      rcases he with e | e
      · rw [show binNumeral m = binNumeral (2 * (m / 2)) from congrArg binNumeral e]
        exact lenBoxUnbounded_mono_V hq sE
      · rw [show binNumeral m = binNumeral (2 * (m / 2) + 1) from congrArg binNumeral e]
        exact lenBoxUnbounded_mono_V hq sO

/-- **The length fact `binNumeral ‖m‖ = ‖binNumeral m‖` has a proof QUADRATIC in the bit length**, in every
model, with ONE standard constant (`m ≥ 1`). Bit by bit: the fact for `m` from the fact for `m / 2` by one row
(`exists_len_steps`); what the cubic prover of `Necessitation/NumLength` pays at each bit — a proof of `0 < m / 2`,
quadratic — is replaced by `1 ≤ ‖m / 2‖`, a fact about a number of bit length `O(log ‖m‖)`. -/
theorem exists_lengthFact_proofs_quad :
    ∃ K : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (m : V), 1 ≤ m →
      LenBoxUnbounded TAct ((K : V) * ((‖m‖ + 1) * (‖m‖ + 1))) (lengthFact (binNumeral ‖m‖) (binNumeral m)) := by
  obtain ⟨S₀, hbase⟩ := exists_lengthFact_proofs
  obtain ⟨C, hstep⟩ := exists_len_steps
  refine ⟨S₀ + C, fun V _ _ m hm ↦ len_quad_aux ?_ (hstep V) m hm⟩
  have h := hbase V 1 1 le_rfl (by simp)
  rw [one_pow, mul_one] at h
  exact h

end induction

end ArithS
