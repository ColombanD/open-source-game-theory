import ArithS.Cells.TwoBudget

/-!
# ArithS.Cells.WideBudget — the WIDE two-budget window `‖m‖⁵ ≤ k` (2026-11-30)

`Cells/TwoBudget` puts the second budget `m` under a quantifier and restricts it to `k ≤ m ≤ 2k`, because both edges
of that window are comparisons between binary NUMERALS. The Löb argument does not need the factor two: what must
fit below the small budget `k` is the cost of handling the numerals of `m`, polynomial in the BIT LENGTH of `m`. So
`m` may be exponentially larger than `k`. This module takes the window

    k ≤ m   and   ‖m‖⁵ ≤ k            (every `m` from `k` up to about `2^(k^(1/5))`).

**The device.** A window on the bit length is not a comparison of numerals, and the proof calculus has no room for
computing `‖m‖⁵` inside a short proof. So the family quantifies the intermediate VALUES too, and states the window
as six facts between variables:

    pWide Q (k) := ∀ m l a c d,  k ≤ m → l = ‖m‖ → l·l = a → a·a = c → c·l = d → d ≤ k → Q(m, k).

Instantiated at the numerals of `m`, `‖m‖`, `‖m‖²`, `‖m‖⁴`, `‖m‖⁵`, each antecedent is EXACTLY a closed fact the
numeral provers deliver (`≤`, the length fact, a product fact — `Assembly/NumeralCompare`), and is cut away by one
modus ponens. No reasoning is done inside the object proof; the arithmetic is done by the provers.

**The slack.** The cost `S·(‖m‖ + 2)⁴` is not polynomial in `‖k‖`, so the Löb premise is taken at HALF the budget
(`FamilyPoly.HalfFits`: `a + a ≤ k`, above a threshold on `‖k‖`); the fifth power in the window absorbs the constant
`S`, which the window cannot mention (`wide_cost_le`).

1. `numVec xs`, the vector of the numerals of a list of values; one quantifier instantiated at a time
   (`subst_numVec_all`, `substs1_numVec`, `inst_step`).
2. `fact2S S t u`, a binary sentence applied to two terms of the `n`-variable context: code, instance, truth,
   τ-invariance; variables and products of variables (`termSubst_bvar_numVec`, `termSubst_mulVarT_numVec`).
3. The two proof steps with existential costs: `exists_inst_step`, `exists_mp_step`.
4. The family: `wA1 … wA6`, `wR`, `wideBody`, `pWide`; the seven instance equations; **`exists_wide_box`**;
   truth and τ (`eval_pWide_iff`, `lMap_swap_pWide`).
5. The four-guard family `pWW' q₁ q₂ := pWide (Q4 q₁ q₂)`: `exists_fourBoxesWide`, `wide_cost_le`.
6. `loebSoundOn_pWide_of` and **`found_pWide`**: for all large `k` and every `m ≥ k` with `(size m)⁵ ≤ k`, the four
   guards are found within the SMALL budget `k`.

Every threshold and constant is EXISTENTIAL; `simp` never sees a closed quote; `omega` is never asked about `V`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. A vector of binary numerals, and one quantifier instantiated at a time -/

section numVec

/-- **The vector of the binary numerals of a list of values** — the instance vector of a code with one variable
per entry (`#0` the head). -/
noncomputable def numVec (xs : List V) : V := listToVec (xs.map binNumeral)

lemma numVec_nil : numVec ([] : List V) = 0 := rfl
lemma numVec_cons (x : V) (xs : List V) : numVec (x :: xs) = binNumeral x ∷ numVec xs := rfl

lemma inst2_eq_numVec (φ m k : V) : inst2 φ m k = subst LAct (numVec [m, k]) φ := rfl
lemma instB_eq_numVec (φ k : V) : instB φ k = subst LAct (numVec [k]) φ := rfl

lemma numVec_semitermVec (n : V) : ∀ xs : List V, IsSemitermVec LAct (xs.length : V) n (numVec xs)
  | [] => by simp [numVec_nil]
  | x :: xs => by
    rw [numVec_cons, List.length_cons, Nat.cast_succ]
    exact (numVec_semitermVec n xs).adjoin (binNumeral_semiterm_LAct n x)

lemma termBShiftVec_numVec : ∀ xs : List V, termBShiftVec LAct (xs.length : V) (numVec xs) = numVec xs
  | [] => by simp [numVec_nil]
  | x :: xs => by
    rw [numVec_cons, List.length_cons, Nat.cast_succ,
      termBShiftVec_cons (binNumeral_term_LAct x).isUTerm (numVec_semitermVec 0 xs).isUTerm,
      termBShift_eq_self_of_closed (binNumeral_term_LAct x), termBShiftVec_numVec xs]

lemma termSubstVec_numVec (w : V) : ∀ xs : List V, termSubstVec LAct (xs.length : V) w (numVec xs) = numVec xs
  | [] => by simp [numVec_nil]
  | x :: xs => by
    rw [numVec_cons, List.length_cons, Nat.cast_succ,
      termSubstVec_cons (binNumeral_term_LAct x).isUTerm (numVec_semitermVec 0 xs).isUTerm,
      termSubst_closed _ (binNumeral_term_LAct x), termSubstVec_numVec w xs]

lemma nth_numVec : ∀ (xs : List V) (i : ℕ) (h : i < xs.length), (numVec xs).[(i : V)] = binNumeral (xs[i])
  | x :: xs, 0, _ => by simp [numVec_cons]
  | x :: xs, i + 1, h => by
    rw [numVec_cons, Nat.cast_succ, nth_adjoin_succ]
    exact nth_numVec xs i (Nat.lt_of_succ_lt_succ h)

/-- Every entry of a numeral vector is a closed term of length `≤ B`, when the numerals are. -/
lemma closed_numVec {B : V} : ∀ xs : List V, (∀ x ∈ xs, termLen LAct (binNumeral x) ≤ B) →
    ∀ i < len (numVec xs), IsSemiterm LAct 0 (numVec xs).[i] ∧ termLen LAct (numVec xs).[i] ≤ B
  | [], _ => fun i hi ↦ by simp [numVec_nil] at hi
  | x :: xs, h => fun i hi ↦ by
    rw [numVec_cons] at hi ⊢
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · rw [nth_adjoin_zero]; exact ⟨binNumeral_term_LAct x, h x (by simp)⟩
    · rw [nth_adjoin_succ]
      refine closed_numVec xs (fun y hy ↦ h y (by simp [hy])) j ?_
      rw [len_adjoin] at hi
      exact lt_of_add_lt_add_right hi

/-- **The quantifier stays, the numerals go in under it.** -/
theorem subst_numVec_all {xs : List V} {p : V} (hp : IsUFormula LAct p) :
    subst LAct (numVec xs) (^∀ p) = ^∀ (subst LAct (^#0 ∷ numVec xs) p) := by
  rw [substs_all hp]
  congr 2
  unfold qVec
  rw [(numVec_semitermVec 0 xs).lh, termBShiftVec_numVec]

lemma midVec_numVec (xs : List V) : IsSemitermVec LAct ((xs.length : V) + 1) 1 (^#0 ∷ numVec xs) :=
  (numVec_semitermVec 1 xs).adjoin (by simp)

/-- **Instantiating the quantifier at `binNumeral x`** puts one more numeral at the head of the vector. -/
theorem substs1_numVec {xs : List V} {p : V} (hp : IsSemiformula LAct ((xs.length : V) + 1) p) (x : V) :
    substs1 LAct (binNumeral x) (subst LAct (^#0 ∷ numVec xs) p) = subst LAct (numVec (x :: xs)) p := by
  show subst LAct (binNumeral x ∷ (0 : V)) (subst LAct (^#0 ∷ numVec xs) p) = _
  rw [substs_substs hp (binNumeral_cons_semitermVec x) (midVec_numVec xs),
    termSubstVec_cons (by simp) (numVec_semitermVec 1 xs).isUTerm, termSubst_bvar, nth_adjoin_zero,
    termSubstVec_numVec]
  rfl

theorem formulaLen_subst_numVec_le {xs : List V} {p : V} (hp : IsSemiformula LAct (xs.length : V) p) {B : V}
    (hB : 1 ≤ B) (h : ∀ x ∈ xs, termLen LAct (binNumeral x) ≤ B) :
    formulaLen LAct (subst LAct (numVec xs) p) ≤ formulaLen LAct p * B :=
  formulaLen_subst_le hB hp 0 _ (numVec_semitermVec 0 xs) fun i hi ↦ Or.inr (closed_numVec xs h i hi)

theorem formulaLen_subst_mid_le {xs : List V} {p : V} (hp : IsSemiformula LAct ((xs.length : V) + 1) p) {B : V}
    (hB : 1 ≤ B) (h : ∀ x ∈ xs, termLen LAct (binNumeral x) ≤ B) :
    formulaLen LAct (subst LAct (^#0 ∷ numVec xs) p) ≤ formulaLen LAct p * B := by
  refine formulaLen_subst_le hB hp 1 _ (midVec_numVec xs) fun i hi ↦ ?_
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · left; simp
  · right
    rw [nth_adjoin_succ]
    refine closed_numVec xs h j ?_
    rw [len_adjoin] at hi
    exact lt_of_add_lt_add_right hi

/-- **One quantifier instantiated at a numeral**, with its cost: from a proof of `(∀ p)[xs]`, a proof of
`p[x, xs]`. -/
theorem inst_step {xs : List V} {p : V} (hp : IsSemiformula LAct ((xs.length : V) + 1) p) (x : V) {N B : V}
    (hB : ∀ y ∈ x :: xs, termLen LAct (binNumeral y) ≤ B)
    (h : LenBoxUnbounded TAct N (subst LAct (numVec xs) (^∀ p))) :
    LenBoxUnbounded TAct (N + 8 * (formulaLen LAct p * B) + B + 7) (subst LAct (numVec (x :: xs)) p) := by
  rw [subst_numVec_all hp.isUFormula] at h
  have h1 := lenBoxUnbounded_inst_V (hp.subst (midVec_numVec xs)) (binNumeral_term_LAct x) h
  rw [substs1_numVec hp] at h1
  refine lenBoxUnbounded_mono_V ?_ h1
  have hB1 : 1 ≤ B := le_trans (one_le_termLen (binNumeral_term_LAct x)) (hB x (by simp))
  have hp' : IsSemiformula LAct (((x :: xs).length : ℕ) : V) p := by
    rw [List.length_cons, Nat.cast_succ]; exact hp
  have e1 := formulaLen_subst_numVec_le hp' hB1 hB
  have e2 := formulaLen_subst_mid_le hp hB1 (fun y hy ↦ hB y (by simp [hy]))
  have e3 := hB x (by simp)
  calc _ ≤ N + 5 * (formulaLen LAct p * B) + 3 * (formulaLen LAct p * B) + B + 7 := by gcongr
    _ = N + 8 * (formulaLen LAct p * B) + B + 7 := by ring

end numVec

/-! ### 2. Binary facts between terms of an `n`-variable context -/

section facts

/-- **A binary sentence `S` applied to two terms** of the `n`-variable context (`≤`, bit length, `=`; also the
re-indexing of a two-variable family: `fact2S Q #4 #5`). -/
noncomputable def fact2S {n : ℕ} (S : Semisentence LAct 2) (t u : Semiterm LAct Empty n) : Semisentence LAct n :=
  S ⇜ ![t, u]

lemma semiterm_quote_embₙ {n : ℕ} (t : Semiterm LAct Empty n) :
    IsSemiterm LAct (n : V) (⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : V) := by
  rw [Semiterm.quote_def]
  exact (⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : Bootstrapping.Semiterm V LAct n).isSemiterm

lemma isSemiformula_quoteₙ {n : ℕ} (φ : Semisentence LAct n) : IsSemiformula LAct (n : V) (⌜φ⌝ : V) :=
  Sentence.quote_isSemiformula (V := V) φ

theorem quote_fact2S {n : ℕ} (S : Semisentence LAct 2) (t u : Semiterm LAct Empty n) :
    (⌜fact2S S t u⌝ : V) =
      subst LAct ((⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : V) ∷ ⌜(Rew.emb u : SyntacticSemiterm LAct n)⌝ ∷ 0)
        (⌜S⌝ : V) := by
  unfold fact2S
  rw [Sentence.quote_def, Semiformula.coe_subst_eq_subst_coe, Semiformula.quote_def,
    Semiformula.typed_quote_substs, Bootstrapping.Semiformula.val_substs, ← Semiformula.quote_def,
    ← Sentence.quote_def]
  congr 1

/-- **The instance of a binary fact**: substitute into the two terms. -/
theorem subst_quote_fact2S {n : ℕ} (S : Semisentence LAct 2) (t u : Semiterm LAct Empty n) {m w : V}
    (hw : IsSemitermVec LAct (n : V) m w) :
    subst LAct w (⌜fact2S S t u⌝ : V) =
      subst LAct (termSubst LAct w (⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : V) ∷
        termSubst LAct w (⌜(Rew.emb u : SyntacticSemiterm LAct n)⌝ : V) ∷ 0) (⌜S⌝ : V) := by
  have ha := semiterm_quote_embₙ (V := V) t
  have hb := semiterm_quote_embₙ (V := V) u
  have hv : IsSemitermVec LAct 2 (n : V)
      ((⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : V) ∷ ⌜(Rew.emb u : SyntacticSemiterm LAct n)⌝ ∷ 0) := by
    rw [two_eq]; exact ((IsSemitermVec.nil _).adjoin hb).adjoin ha
  rw [quote_fact2S, substs_substs (l := 2) (isSemiformula_quote₂ S) hw hv,
    termSubstVec_cons₂ ha.isUTerm hb.isUTerm]

/-! #### Variables and products of variables -/

lemma quote_emb_bvarₙ {n : ℕ} (i : Fin n) :
    (⌜(Rew.emb (#i : Semiterm LAct Empty n) : SyntacticSemiterm LAct n)⌝ : V) = ^#((i : ℕ) : V) := by
  simp [Rew.emb]

/-- **A variable is instantiated by the numeral at its position.** -/
theorem termSubst_bvar_numVec {n : ℕ} (xs : List V) (i : Fin n) (h : (i : ℕ) < xs.length) :
    termSubst LAct (numVec xs) (⌜(Rew.emb (#i : Semiterm LAct Empty n) : SyntacticSemiterm LAct n)⌝ : V) =
      binNumeral (xs[(i : ℕ)]) := by
  rw [quote_emb_bvarₙ, termSubst_bvar, nth_numVec xs i h]

/-- The product of two variables, over `LAct`. -/
noncomputable def mulVarT {n : ℕ} (i j : Fin n) : Semiterm LAct Empty n :=
  Semiterm.lMap emb (Semiterm.func Language.ORing.Func.mul ![(#i : Semiterm ℒₒᵣ Empty n), #j])

lemma quote_emb_mulₙ {n : ℕ} (s t : Semiterm ℒₒᵣ Empty n) :
    (⌜(Rew.emb (Semiterm.func Language.ORing.Func.mul ![s, t]) : SyntacticSemiterm ℒₒᵣ n)⌝ : V) =
    (⌜(Rew.emb s : SyntacticSemiterm ℒₒᵣ n)⌝ : V) ^* ⌜(Rew.emb t : SyntacticSemiterm ℒₒᵣ n)⌝ := by
  rw [Rew.func]
  have e : (Semiterm.func Language.ORing.Func.mul (⇑Rew.emb ∘ ![s, t]) : SyntacticSemiterm ℒₒᵣ n) =
      ‘!!(Rew.emb s : SyntacticSemiterm ℒₒᵣ n) * !!(Rew.emb t : SyntacticSemiterm ℒₒᵣ n)’ := by
    congr 1; funext i; fin_cases i <;> rfl
  rw [e, Semiterm.quote_def, Semiterm.typed_quote_mul]; rfl

lemma quote_emb_mulVarT {n : ℕ} (i j : Fin n) :
    (⌜(Rew.emb (mulVarT i j) : SyntacticSemiterm LAct n)⌝ : V) = ^#((i : ℕ) : V) ^* ^#((j : ℕ) : V) := by
  unfold mulVarT
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, quote_emb_mulₙ]
  simp [Rew.emb]

/-- **A product of two variables is instantiated by the product of the two numerals.** -/
theorem termSubst_mulVarT_numVec {n : ℕ} (xs : List V) (i j : Fin n) (hi : (i : ℕ) < xs.length)
    (hj : (j : ℕ) < xs.length) :
    termSubst LAct (numVec xs) (⌜(Rew.emb (mulVarT i j) : SyntacticSemiterm LAct n)⌝ : V) =
      binNumeral (xs[(i : ℕ)]) ^* binNumeral (xs[(j : ℕ)]) := by
  have hbi : IsUTerm LAct (^#((i : ℕ) : V) : V) := by simp
  have hbj : IsUTerm LAct (^#((j : ℕ) : V) : V) := by simp
  rw [quote_emb_mulVarT, termSubst_qqMul _ hbi hbj, termSubst_bvar, termSubst_bvar, nth_numVec xs i hi,
    nth_numVec xs j hj]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma val_mulVarT {n : ℕ} (i j : Fin n) (b : Fin n → V) :
    (mulVarT i j).val (s := stdReadingV V) b Empty.elim = b i * b j := by
  unfold mulVarT
  rw [Semiterm.val_lMap, stdReadingV_lMap_emb]
  simp only [Semiterm.val_func]
  exact Structure.mul_eq_of_lang (L := ℒₒᵣ) (M := V) (v := ![b i, b j])

lemma lMap_swap_mulVarT {n : ℕ} (i j : Fin n) : Semiterm.lMap swap (mulVarT i j) = mulVarT i j := term_lMap_swap_emb _

/-! #### Truth -/

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem eval_fact2S {n : ℕ} (S : Semisentence LAct 2) (t u : Semiterm LAct Empty n) (b : Fin n → V) :
    Semiformula.Eval (s := stdReadingV V) b Empty.elim (fact2S S t u) ↔
      Semiformula.Eval (s := stdReadingV V)
        ![t.val (s := stdReadingV V) b Empty.elim, u.val (s := stdReadingV V) b Empty.elim] Empty.elim S := by
  unfold fact2S
  rw [Semiformula.eval_substs]
  have h0 : (Semiterm.val (s := stdReadingV V) b Empty.elim ∘ ![t, u]) =
      ![t.val (s := stdReadingV V) b Empty.elim, u.val (s := stdReadingV V) b Empty.elim] := by
    funext i; fin_cases i <;> rfl
  rw [h0]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma eval_leS (x y : V) : Semiformula.Eval (s := stdReadingV V) ![x, y] Empty.elim leS ↔ x ≤ y := by
  unfold leS
  rw [Semiformula.eval_lMap, stdReadingV_lMap_emb]
  simp only [Semiformula.eval_emb]
  exact (Structure.le_iff_of_eq_of_lt (L := ℒₒᵣ) (M := V)).trans le_def.symm

lemma eval_lengthS (x y : V) : Semiformula.Eval (s := stdReadingV V) ![x, y] Empty.elim lengthS ↔ x = ‖y‖ := by
  unfold lengthS
  rw [Semiformula.eval_lMap, stdReadingV_lMap_emb]
  simp [length_defined.iff]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma eval_eqS (x y : V) : Semiformula.Eval (s := stdReadingV V) ![x, y] Empty.elim eqS ↔ x = y := by
  unfold eqS
  rw [Semiformula.eval_lMap, stdReadingV_lMap_emb]
  simp only [Semiformula.eval_emb]
  exact Structure.eq_iff_eq (L := ℒₒᵣ) (M := V) (v := ![x, y])

/-! #### τ-invariance -/

lemma lMap_swap_fact2S {n : ℕ} (S : Semisentence LAct 2) (t u : Semiterm LAct Empty n) :
    Semiformula.lMap swap (fact2S S t u) =
      fact2S (Semiformula.lMap swap S) (Semiterm.lMap swap t) (Semiterm.lMap swap u) := by
  unfold fact2S
  rw [Semiformula.lMap_subst]
  congr 1
  funext i; fin_cases i <;> rfl

lemma lMap_swap_leS : Semiformula.lMap swap leS = leS := lMap_swap_emb _
lemma lMap_swap_lengthS : Semiformula.lMap swap lengthS = lengthS := lMap_swap_emb _
lemma lMap_swap_eqS : Semiformula.lMap swap eqS = eqS := lMap_swap_emb _

end facts

/-! ### 3. The two proof steps, with their costs -/

section steps

lemma formulaLen_quoteₙ {n : ℕ} (χ : Semisentence LAct n) :
    formulaLen LAct (⌜χ⌝ : V) = ((formulaLenMeta (χ : Semiproposition LAct n) : ℕ) : V) := by
  rw [Sentence.quote_def, formulaLen_quote]

lemma quote_allₙ {n : ℕ} (φ : Semisentence LAct (n + 1)) :
    (⌜(∀¹ φ : Semisentence LAct n)⌝ : V) = ^∀ (⌜φ⌝ : V) := by
  simp [Sentence.quote_def]

lemma subst_imp {n m w x y : V} (hx : IsSemiformula LAct n x) (hy : IsSemiformula LAct n y)
    (hw : IsSemitermVec LAct n m w) :
    subst LAct w (Bootstrapping.imp LAct x y) = Bootstrapping.imp LAct (subst LAct w x) (subst LAct w y) := by
  unfold Bootstrapping.imp
  rw [substs_or hx.isUFormula.neg hy.isUFormula, substs_neg hx hw]

lemma PLE_subst_numVec {n : ℕ} (φ : Semisentence LAct n) {xs : List V} (hn : xs.length = n) {s : V}
    (hs : 1 ≤ s) (h : ∀ x ∈ xs, termLen LAct (binNumeral x) ≤ 7 * s) :
    PLE s (formulaLen LAct (subst LAct (numVec xs) (⌜φ⌝ : V)))
      (formulaLenMeta (φ : Semiproposition LAct n) * (7 * 1)) 1 := by
  subst hn
  have h7 : (1 : V) ≤ 7 * s := le_trans hs (le_mul_of_one_le_left (by simp) (by norm_num))
  refine PLE.of_le (formulaLen_subst_numVec_le (isSemiformula_quoteₙ φ) h7 h) ?_
  rw [formulaLen_quoteₙ]
  exact PLE.mono hs (PLE.mul (PLE.const _) (PLE.mul (PLE.literal 7) PLE.var)) le_rfl (by omega)

/-- **One quantifier instantiated at a numeral, at a cost `S·s⁴`** (linear, in fact) in a scale `s` above the
numerals' lengths. -/
theorem exists_inst_step {n : ℕ} (φ : Semisentence LAct (n + 1)) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (xs : List V) (x s N : V), xs.length = n →
      1 ≤ s → (∀ y ∈ x :: xs, termLen LAct (binNumeral y) ≤ 7 * s) →
      LenBoxUnbounded TAct N (subst LAct (numVec xs) (⌜(∀¹ φ : Semisentence LAct n)⌝ : V)) →
      LenBoxUnbounded TAct (N + (S : V) * s ^ 4) (subst LAct (numVec (x :: xs)) (⌜φ⌝ : V)) := by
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
      (8 * (formulaLenMeta (φ : Semiproposition LAct (xs.length + 1)) * (7 * 1)) + 7 * 1 + 7) 4 :=
    ((PLE.mono hs (PLE.mul (PLE.literal 8) (PLE.mul (PLE.const _) (PLE.mul (PLE.literal 7) PLE.var))) le_rfl
      (by omega)).add (PLE.mono hs (PLE.mul (PLE.literal 7) PLE.var) le_rfl (by omega))).add
      (PLE.mono hs (PLE.literal 7) le_rfl (by omega))
  calc _ = N + (8 * (((formulaLenMeta (φ : Semiproposition LAct (xs.length + 1)) : ℕ) : V) * (7 * s)) + 7 * s + 7) := by
        ring
    _ ≤ _ := add_le_add le_rfl hc

/-- **One antecedent cut away, at a cost `S·s⁴`**, given a proof of the antecedent's instance within `Sc·s⁴`. -/
theorem exists_mp_step {n : ℕ} (A R : Semisentence LAct n) (Sc : ℕ) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (xs : List V) (s N : V), xs.length = n →
      1 ≤ s → (∀ y ∈ xs, termLen LAct (binNumeral y) ≤ 7 * s) →
      LenBoxUnbounded TAct N (subst LAct (numVec xs) (⌜A 🡒 R⌝ : V)) →
      LenBoxUnbounded TAct ((Sc : V) * s ^ 4) (subst LAct (numVec xs) (⌜A⌝ : V)) →
      LenBoxUnbounded TAct (N + (S : V) * s ^ 4) (subst LAct (numVec xs) (⌜R⌝ : V)) := by
  refine ⟨Sc + 5 * (formulaLenMeta (A : Semiproposition LAct n) * (7 * 1)) +
    10 * (formulaLenMeta (R : Semiproposition LAct n) * (7 * 1)) + 9, fun V _ _ xs s N hn hs hB h hA ↦ ?_⟩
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
  have up : ∀ {x : V} {C : ℕ}, PLE s x C 1 → PLE s x C 4 := fun h ↦ PLE.mono hs h le_rfl (by omega)
  have hc : PLE s ((Sc : V) * s ^ 4 + 5 * formulaLen LAct (subst LAct (numVec xs) (⌜A⌝ : V))
      + 10 * formulaLen LAct (subst LAct (numVec xs) (⌜R⌝ : V)) + 9)
      (Sc + 5 * (formulaLenMeta (A : Semiproposition LAct n) * (7 * 1)) +
        10 * (formulaLenMeta (R : Semiproposition LAct n) * (7 * 1)) + 9) 4 :=
    ((((show PLE s ((Sc : V) * s ^ 4) Sc 4 from le_rfl).add
      (PLE.mono hs (PLE.mul (PLE.literal 5) (up hx)) le_rfl (by omega))).add
      (PLE.mono hs (PLE.mul (PLE.literal 10) (up hy)) le_rfl (by omega))).add
      (PLE.mono hs (PLE.literal 9) le_rfl (by omega)))
  calc _ = N + ((Sc : V) * s ^ 4 + 5 * formulaLen LAct (subst LAct (numVec xs) (⌜A⌝ : V))
        + 10 * formulaLen LAct (subst LAct (numVec xs) (⌜R⌝ : V)) + 9) := by ring
    _ ≤ _ := add_le_add le_rfl hc

end steps

/-! ### 4. The wide window family -/

section wide

/-! The six-variable context: `#0 = d`, `#1 = c`, `#2 = a`, `#3 = l`, `#4 = m` (the second budget),
`#5 = k` (the family's budget). -/

/-- `k ≤ m`. -/
noncomputable def wA1 : Semisentence LAct 6 := fact2S leS #5 #4
/-- `l = ‖m‖`. -/
noncomputable def wA2 : Semisentence LAct 6 := fact2S lengthS #3 #4
/-- `l·l = a`. -/
noncomputable def wA3 : Semisentence LAct 6 := fact2S eqS (mulVarT 3 3) #2
/-- `a·a = c`. -/
noncomputable def wA4 : Semisentence LAct 6 := fact2S eqS (mulVarT 2 2) #1
/-- `c·l = d`. -/
noncomputable def wA5 : Semisentence LAct 6 := fact2S eqS (mulVarT 1 3) #0
/-- `d ≤ k`. -/
noncomputable def wA6 : Semisentence LAct 6 := fact2S leS #0 #5
/-- `Q(m, k)`, re-indexed into the six-variable context. -/
noncomputable def wR (Q : Semisentence LAct 2) : Semisentence LAct 6 := fact2S Q #4 #5

noncomputable def wR6 (Q : Semisentence LAct 2) : Semisentence LAct 6 := wA6 🡒 wR Q
noncomputable def wR5 (Q : Semisentence LAct 2) : Semisentence LAct 6 := wA5 🡒 wR6 Q
noncomputable def wR4 (Q : Semisentence LAct 2) : Semisentence LAct 6 := wA4 🡒 wR5 Q
noncomputable def wR3 (Q : Semisentence LAct 2) : Semisentence LAct 6 := wA3 🡒 wR4 Q
noncomputable def wR2 (Q : Semisentence LAct 2) : Semisentence LAct 6 := wA2 🡒 wR3 Q
/-- The body: `k ≤ m → l = ‖m‖ → l·l = a → a·a = c → c·l = d → d ≤ k → Q(m, k)`. -/
noncomputable def wideBody (Q : Semisentence LAct 2) : Semisentence LAct 6 := wA1 🡒 wR2 Q

noncomputable def wide4 (Q : Semisentence LAct 2) : Semisentence LAct 5 := ∀¹ wideBody Q
noncomputable def wide3 (Q : Semisentence LAct 2) : Semisentence LAct 4 := ∀¹ wide4 Q
noncomputable def wide2 (Q : Semisentence LAct 2) : Semisentence LAct 3 := ∀¹ wide3 Q
noncomputable def wide1 (Q : Semisentence LAct 2) : Semisentence LAct 2 := ∀¹ wide2 Q

/-- **The wide window family of a two-variable `Q`**: ONE budget variable `k`; the second budget `m` and four
auxiliary values are universally quantified, and the window `k ≤ m`, `‖m‖⁵ ≤ k` is spelled out as SIX closed facts
between them — each of the shape the numeral provers deliver, so that no reasoning is left to do inside the
proof: `pWide Q (k) := ∀ m l a c d, k ≤ m → l = ‖m‖ → l·l = a → a·a = c → c·l = d → d ≤ k → Q(m, k)`. -/
noncomputable def pWide (Q : Semisentence LAct 2) : Semisentence LAct 1 := ∀¹ wide1 Q

variable (d c a l m k : V)

lemma hw6 : IsSemitermVec LAct ((6 : ℕ) : V) 0 (numVec [d, c, a, l, m, k]) :=
  numVec_semitermVec 0 [d, c, a, l, m, k]

theorem inst_wA1 : subst LAct (numVec [d, c, a, l, m, k]) (⌜wA1⌝ : V) = leFact (binNumeral k) (binNumeral m) := by
  unfold wA1
  rw [subst_quote_fact2S leS _ _ (hw6 d c a l m k), termSubst_bvar_numVec _ 5 (by simp),
    termSubst_bvar_numVec _ 4 (by simp)]
  rfl

theorem inst_wA2 :
    subst LAct (numVec [d, c, a, l, m, k]) (⌜wA2⌝ : V) = lengthFact (binNumeral l) (binNumeral m) := by
  unfold wA2
  rw [subst_quote_fact2S lengthS _ _ (hw6 d c a l m k), termSubst_bvar_numVec _ 3 (by simp),
    termSubst_bvar_numVec _ 4 (by simp)]
  rfl

theorem inst_wA3 :
    subst LAct (numVec [d, c, a, l, m, k]) (⌜wA3⌝ : V) = eqFact (binNumeral l ^* binNumeral l) (binNumeral a) := by
  unfold wA3
  rw [subst_quote_fact2S eqS _ _ (hw6 d c a l m k), termSubst_mulVarT_numVec _ 3 3 (by simp) (by simp),
    termSubst_bvar_numVec _ 2 (by simp)]
  rfl

theorem inst_wA4 :
    subst LAct (numVec [d, c, a, l, m, k]) (⌜wA4⌝ : V) = eqFact (binNumeral a ^* binNumeral a) (binNumeral c) := by
  unfold wA4
  rw [subst_quote_fact2S eqS _ _ (hw6 d c a l m k), termSubst_mulVarT_numVec _ 2 2 (by simp) (by simp),
    termSubst_bvar_numVec _ 1 (by simp)]
  rfl

theorem inst_wA5 :
    subst LAct (numVec [d, c, a, l, m, k]) (⌜wA5⌝ : V) = eqFact (binNumeral c ^* binNumeral l) (binNumeral d) := by
  unfold wA5
  rw [subst_quote_fact2S eqS _ _ (hw6 d c a l m k), termSubst_mulVarT_numVec _ 1 3 (by simp) (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  rfl

theorem inst_wA6 : subst LAct (numVec [d, c, a, l, m, k]) (⌜wA6⌝ : V) = leFact (binNumeral d) (binNumeral k) := by
  unfold wA6
  rw [subst_quote_fact2S leS _ _ (hw6 d c a l m k), termSubst_bvar_numVec _ 0 (by simp),
    termSubst_bvar_numVec _ 5 (by simp)]
  rfl

theorem inst_wR (Q : Semisentence LAct 2) :
    subst LAct (numVec [d, c, a, l, m, k]) (⌜wR Q⌝ : V) = inst2 (⌜Q⌝ : V) m k := by
  unfold wR
  rw [subst_quote_fact2S Q _ _ (hw6 d c a l m k), termSubst_bvar_numVec _ 4 (by simp),
    termSubst_bvar_numVec _ 5 (by simp)]
  rfl

end wide

section wideBox

/-- **The wide window, on values**: `1 ≤ k ≤ m` and `‖m‖⁵ ≤ k`, the fifth power written as the family computes
it (`(l·l)·(l·l)·l` with `l = ‖m‖`). -/
def WideWin (k m : V) : Prop := 1 ≤ k ∧ k ≤ m ∧ ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) * ‖m‖ ≤ k

/-- **The wide family's box yields every instance of the wide window, at a quartic cost in the bit length of the
SECOND budget**: there is a standard `S` such that, in every model, for `(k, m)` in the window, a proof of the
`k`-instance of `pWide Q` of length `N` gives a proof of the `(m, k)`-instance of `Q` of length
`N + S·(‖m‖ + 2)⁴`. Five quantifiers instantiated (`m`, `‖m‖`, `‖m‖²`, `‖m‖⁴`, `‖m‖⁵`), six closed numeral facts
cut away (`Assembly/NumeralCompare`). -/
theorem exists_wide_box (Q : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m N : V), WideWin k m →
      LenBoxUnbounded TAct N (instB (⌜pWide Q⌝ : V) k) →
      LenBoxUnbounded TAct (N + (S : V) * (‖m‖ + 2) ^ 4) (inst2 (⌜Q⌝ : V) m k) := by
  obtain ⟨Sle, hle⟩ := exists_leFact_proofs
  obtain ⟨Slen, hlen⟩ := exists_lengthFact_proofs
  obtain ⟨Smul, hmul⟩ := exists_mulFact_proofs
  obtain ⟨I₁, hI₁⟩ := exists_inst_step (n := 1) (wide1 Q)
  obtain ⟨I₂, hI₂⟩ := exists_inst_step (n := 2) (wide2 Q)
  obtain ⟨I₃, hI₃⟩ := exists_inst_step (n := 3) (wide3 Q)
  obtain ⟨I₄, hI₄⟩ := exists_inst_step (n := 4) (wide4 Q)
  obtain ⟨I₅, hI₅⟩ := exists_inst_step (n := 5) (wideBody Q)
  obtain ⟨M₁, hM₁⟩ := exists_mp_step wA1 (wR2 Q) Sle
  obtain ⟨M₂, hM₂⟩ := exists_mp_step wA2 (wR3 Q) Slen
  obtain ⟨M₃, hM₃⟩ := exists_mp_step wA3 (wR4 Q) Smul
  obtain ⟨M₄, hM₄⟩ := exists_mp_step wA4 (wR5 Q) Smul
  obtain ⟨M₅, hM₅⟩ := exists_mp_step wA5 (wR6 Q) Smul
  obtain ⟨M₆, hM₆⟩ := exists_mp_step wA6 (wR Q) Sle
  refine ⟨I₁ + I₂ + I₃ + I₄ + I₅ + M₁ + M₂ + M₃ + M₄ + M₅ + M₆, fun V _ _ k m N hwin h ↦ ?_⟩
  obtain ⟨hk, hkm, hdk⟩ := hwin
  -- the values and their order: `l ≤ a ≤ c ≤ d ≤ k ≤ m`
  have hm1 : 1 ≤ m := le_trans hk hkm
  have hmpos : 0 < m := lt_of_lt_of_le _root_.zero_lt_one hm1
  have hl1 : 1 ≤ ‖m‖ := pos_iff_one_le.mp (length_pos_iff.mpr hmpos)
  have hla : ‖m‖ ≤ ‖m‖ * ‖m‖ := le_mul_of_one_le_right (by simp) hl1
  have hac : ‖m‖ * ‖m‖ ≤ ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) := le_mul_of_one_le_right (by simp) (le_trans hl1 hla)
  have hcd : ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) ≤ ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) * ‖m‖ := le_mul_of_one_le_right (by simp) hl1
  have hdm : ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) * ‖m‖ ≤ m := le_trans hdk hkm
  have hcm : ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) ≤ m := le_trans hcd hdm
  have ham : ‖m‖ * ‖m‖ ≤ m := le_trans hac hcm
  have hlm : ‖m‖ ≤ m := length_le m
  -- the scale `s := ‖m‖ + 2 = ‖4m‖`
  have hs : (1 : V) ≤ ‖m‖ + 2 := le_trans (by norm_num) le_add_self
  have h4m : ‖2 * (2 * m)‖ = ‖m‖ + 2 := by
    rw [length_two_mul_of_pos (by simpa using hmpos), length_two_mul_of_pos hmpos, add_assoc, one_add_one_eq_two]
  have h3 : ∀ x y z : V, x ≤ m → y ≤ m → z ≤ m → ‖x + y + z‖ ≤ ‖m‖ + 2 := fun x y z hx hy hz ↦ by
    rw [← h4m]
    refine length_monotone ?_
    calc x + y + z ≤ m + m + m := add_le_add (add_le_add hx hy) hz
      _ ≤ m + m + m + m := le_self_add
      _ = 2 * (2 * m) := by ring
  have hlen1 : ∀ y : V, y ≤ m → ‖y‖ + 1 ≤ ‖m‖ + 2 := fun y hy ↦
    le_trans (add_le_add (length_monotone hy) le_rfl) (by rw [← one_add_one_eq_two, ← add_assoc]; exact le_self_add)
  have hnum : ∀ y : V, y ≤ m → termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := fun y hy ↦
    calc termLen LAct (binNumeral y) ≤ 6 * ‖y‖ + 1 := termLen_binNumeral_le_V y
      _ ≤ 6 * (‖m‖ + 2) + (‖m‖ + 2) := add_le_add (mul_le_mul' le_rfl (le_trans (length_monotone hy) le_self_add)) hs
      _ = 7 * (‖m‖ + 2) := by ring
  have hall : ∀ y ∈ [‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) * ‖m‖, ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖), ‖m‖ * ‖m‖, ‖m‖, m, k],
      termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnum _ hdm
    · exact hnum _ hcm
    · exact hnum _ ham
    · exact hnum _ hlm
    · exact hnum _ le_rfl
    · exact hnum _ hkm
  have s34 : (‖m‖ + 2) ^ 3 ≤ (‖m‖ + 2) ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  -- the five instantiations
  have h1 := hI₁ V [k] m (‖m‖ + 2) N rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h
  have h2 := hI₂ V [m, k] ‖m‖ (‖m‖ + 2) _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h1
  have h3' := hI₃ V [‖m‖, m, k] (‖m‖ * ‖m‖) (‖m‖ + 2) _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h2
  have h4 := hI₄ V [‖m‖ * ‖m‖, ‖m‖, m, k] (‖m‖ * ‖m‖ * (‖m‖ * ‖m‖)) (‖m‖ + 2) _ rfl hs
    (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h3'
  have h5 := hI₅ V [‖m‖ * ‖m‖ * (‖m‖ * ‖m‖), ‖m‖ * ‖m‖, ‖m‖, m, k] (‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) * ‖m‖) (‖m‖ + 2) _ rfl hs
    hall h4
  -- the six numeral facts
  have p1 : LenBoxUnbounded TAct ((Sle : V) * (‖m‖ + 2) ^ 4) (leFact (binNumeral k) (binNumeral m)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl s34) (hle V k m (‖m‖ + 2) hs hkm le_self_add)
  have p2 : LenBoxUnbounded TAct ((Slen : V) * (‖m‖ + 2) ^ 4) (lengthFact (binNumeral ‖m‖) (binNumeral m)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl s34) (hlen V m (‖m‖ + 2) hs le_self_add)
  have p3 := hmul V ‖m‖ ‖m‖ (‖m‖ + 2) hs (hlen1 _ hlm) (h3 _ _ _ ham hlm hlm)
  have p4 := hmul V (‖m‖ * ‖m‖) (‖m‖ * ‖m‖) (‖m‖ + 2) hs (hlen1 _ ham) (h3 _ _ _ hcm ham ham)
  have p5 := hmul V (‖m‖ * ‖m‖ * (‖m‖ * ‖m‖)) ‖m‖ (‖m‖ + 2) hs (hlen1 _ hlm) (h3 _ _ _ hdm hcm hlm)
  have p6 : LenBoxUnbounded TAct ((Sle : V) * (‖m‖ + 2) ^ 4)
      (leFact (binNumeral (‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) * ‖m‖)) (binNumeral k)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl s34)
      (hle V _ k (‖m‖ + 2) hs hdk (le_trans (length_monotone hkm) le_self_add))
  -- the six cuts
  have g1 := hM₁ V _ (‖m‖ + 2) _ rfl hs hall h5 (by rw [inst_wA1]; exact p1)
  have g2 := hM₂ V _ (‖m‖ + 2) _ rfl hs hall g1 (by rw [inst_wA2]; exact p2)
  have g3 := hM₃ V _ (‖m‖ + 2) _ rfl hs hall g2 (by rw [inst_wA3]; exact p3)
  have g4 := hM₄ V _ (‖m‖ + 2) _ rfl hs hall g3 (by rw [inst_wA4]; exact p4)
  have g5 := hM₅ V _ (‖m‖ + 2) _ rfl hs hall g4 (by rw [inst_wA5]; exact p5)
  have g6 := hM₆ V _ (‖m‖ + 2) _ rfl hs hall g5 (by rw [inst_wA6]; exact p6)
  rw [inst_wR] at g6
  refine lenBoxUnbounded_mono_V (le_of_eq ?_) g6
  push_cast
  ring

end wideBox

section wideTruth

theorem eval_pWide_iff (Q : Semisentence LAct 2) (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (pWide Q) ↔
      ∀ m l a c d : V, k ≤ m → l = ‖m‖ → l * l = a → a * a = c → c * l = d → d ≤ k →
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim Q := by
  unfold pWide wide1 wide2 wide3 wide4 wideBody wR2 wR3 wR4 wR5 wR6 wR wA1 wA2 wA3 wA4 wA5 wA6
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
    eval_fact2S, eval_leS, eval_lengthS, eval_eqS, val_mulVarT, Semiterm.val_bvar]
  exact Iff.rfl

lemma lMap_swap_pWide (Q : Semisentence LAct 2) :
    Semiformula.lMap swap (pWide Q) = pWide (Semiformula.lMap swap Q) := by
  unfold pWide wide1 wide2 wide3 wide4 wideBody wR2 wR3 wR4 wR5 wR6 wR wA1 wA2 wA3 wA4 wA5 wA6
  simp [lMap_swap_fact2S, lMap_swap_leS, lMap_swap_lengthS, lMap_swap_eqS, lMap_swap_mulVarT]

end wideTruth

/-! ### 5. The four-guard wide family of two searchers -/

section pWideWide

/-- **∧-elimination on a two-numeral instance, at a cost `S·s⁴`** in a scale above the two numerals' lengths. -/
theorem exists_inst2_and_scale (φ ψ : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m s N : V), 1 ≤ s →
      termLen LAct (binNumeral m) ≤ 7 * s → termLen LAct (binNumeral k) ≤ 7 * s →
      LenBoxUnbounded TAct N (inst2 (⌜φ ⋏ ψ⌝ : V) m k) →
      LenBoxUnbounded TAct (N + (S : V) * s ^ 4) (inst2 (⌜φ⌝ : V) m k) ∧
      LenBoxUnbounded TAct (N + (S : V) * s ^ 4) (inst2 (⌜ψ⌝ : V) m k) := by
  refine ⟨8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
    formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7, fun V _ _ k m s N hs htm htk h ↦ ?_⟩
  have hx := PLE_inst2 φ hs htm htk
  have hy := PLE_inst2 ψ hs htm htk
  have hc : PLE s
      (8 * (formulaLen LAct (inst2 (⌜φ⌝ : V) m k) + formulaLen LAct (inst2 (⌜ψ⌝ : V) m k)) + 7)
      (8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
        formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7) 4 :=
    (PLE.mono hs (PLE.mul (PLE.literal 8) (hx.add hy)) le_rfl (by omega)).add
      (PLE.mono hs (PLE.literal 7) le_rfl (by omega))
  rw [inst2_quote_and] at h
  have hfx := isFormula_inst2_quote φ m k
  have hfy := isFormula_inst2_quote ψ m k
  have hle : N + 8 * (formulaLen LAct (inst2 (⌜φ⌝ : V) m k) + formulaLen LAct (inst2 (⌜ψ⌝ : V) m k)) + 7 ≤
      N + ((8 * (formulaLenMeta (φ : Semiproposition LAct 2) * (7 * 1) +
        formulaLenMeta (ψ : Semiproposition LAct 2) * (7 * 1)) + 7 : ℕ) : V) * s ^ 4 := by
    rw [add_assoc]; exact add_le_add le_rfl hc
  exact ⟨lenBoxUnbounded_mono_V hle (lenBoxUnbounded_andL_V hfx hfy h),
    lenBoxUnbounded_mono_V hle (lenBoxUnbounded_andR_V hfx hfy h)⟩

/-- **The wide window family of a two-searcher cell**: the four guards at every `(m, k)` of the wide window. -/
noncomputable def pWW' (q₁ q₂ : Semisentence LAct 2) : Semisentence LAct 1 := pWide (Q4 q₁ q₂)

/-- **The box of the wide family yields the four guards at every pair of the wide window**, each at the cost
`S·(‖m‖ + 2)⁴` beyond the proof of the family. -/
def FourBoxesWide (q₁ q₂ : Semisentence LAct 2) (S : ℕ) : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m N : V), WideWin k m →
    LenBoxUnbounded TAct N (instB (⌜pWW' q₁ q₂⌝ : V) k) →
    (LenBoxUnbounded TAct (N + (S : V) * (‖m‖ + 2) ^ 4) (inst2 (⌜q₁⌝ : V) m k) ∧
      LenBoxUnbounded TAct (N + (S : V) * (‖m‖ + 2) ^ 4) (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k)) ∧
    (LenBoxUnbounded TAct (N + (S : V) * (‖m‖ + 2) ^ 4) (inst2 (⌜q₂⌝ : V) m k) ∧
      LenBoxUnbounded TAct (N + (S : V) * (‖m‖ + 2) ^ 4) (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k))

theorem exists_fourBoxesWide (q₁ q₂ : Semisentence LAct 2) : ∃ S : ℕ, FourBoxesWide q₁ q₂ S := by
  obtain ⟨S₁, h₁⟩ := exists_wide_box (Q4 q₁ q₂)
  obtain ⟨S₂, h₂⟩ := exists_inst2_and_scale (q₁ ⋏ Semiformula.lMap swap q₁) (q₂ ⋏ Semiformula.lMap swap q₂)
  obtain ⟨S₃, h₃⟩ := exists_inst2_and_scale q₁ (Semiformula.lMap swap q₁)
  obtain ⟨S₄, h₄⟩ := exists_inst2_and_scale q₂ (Semiformula.lMap swap q₂)
  refine ⟨S₁ + S₂ + S₃ + S₄, fun V _ _ k m N hwin h ↦ ?_⟩
  obtain ⟨hk, hkm, -⟩ := id hwin
  have hs : (1 : V) ≤ ‖m‖ + 2 := le_trans (by norm_num) le_add_self
  have hnum : ∀ y : V, y ≤ m → termLen LAct (binNumeral y) ≤ 7 * (‖m‖ + 2) := fun y hy ↦
    calc termLen LAct (binNumeral y) ≤ 6 * ‖y‖ + 1 := termLen_binNumeral_le_V y
      _ ≤ 6 * (‖m‖ + 2) + (‖m‖ + 2) :=
        add_le_add (mul_le_mul' le_rfl (le_trans (length_monotone hy) le_self_add)) hs
      _ = 7 * (‖m‖ + 2) := by ring
  have hQ : LenBoxUnbounded TAct (N + (S₁ : V) * (‖m‖ + 2) ^ 4)
      (inst2 (⌜(q₁ ⋏ Semiformula.lMap swap q₁) ⋏ (q₂ ⋏ Semiformula.lMap swap q₂)⌝ : V) m k) :=
    h₁ V k m N hwin h
  obtain ⟨hL, hR⟩ := h₂ V k m _ _ hs (hnum m le_rfl) (hnum k hkm) hQ
  obtain ⟨b1, b2⟩ := h₃ V k m _ _ hs (hnum m le_rfl) (hnum k hkm) hL
  obtain ⟨b3, b4⟩ := h₄ V k m _ _ hs (hnum m le_rfl) (hnum k hkm) hR
  have e₃ := slack3 N ((‖m‖ + 2) ^ 4) (show S₁ + S₂ + S₃ ≤ S₁ + S₂ + S₃ + S₄ by omega)
  have e₄ := slack3 N ((‖m‖ + 2) ^ 4) (show S₁ + S₂ + S₄ ≤ S₁ + S₂ + S₃ + S₄ by omega)
  exact ⟨⟨lenBoxUnbounded_mono_V e₃ b1, lenBoxUnbounded_mono_V e₃ b2⟩,
    ⟨lenBoxUnbounded_mono_V e₄ b3, lenBoxUnbounded_mono_V e₄ b4⟩⟩

/-- Two halves: `N + N ≤ k` and `x + x ≤ k` give `N + x ≤ k`. -/
lemma half_add {N x k : V} (h1 : N + N ≤ k) (h2 : x + x ≤ k) : N + x ≤ k := by
  by_contra h
  have hlt : k < N + x := lt_of_not_ge h
  have : k + k < (N + x) + (N + x) := add_lt_add hlt hlt
  have e : (N + x) + (N + x) = (N + N) + (x + x) := by ring
  rw [e] at this
  exact absurd (add_le_add h1 h2) (not_le.mpr this)

/-- **The cost fits below half the budget in the wide window**: with `‖m‖⁵ ≤ k` and `162·S ≤ ‖k‖`,
`S·(‖m‖ + 2)⁴ + S·(‖m‖ + 2)⁴ ≤ k` — one power of `‖m‖` absorbs the constant. -/
lemma wide_cost_le {S : ℕ} {k m : V} (hwin : WideWin k m) (hT : ((162 * S : ℕ) : V) ≤ ‖k‖) :
    (S : V) * (‖m‖ + 2) ^ 4 + (S : V) * (‖m‖ + 2) ^ 4 ≤ k := by
  obtain ⟨hk, hkm, hdk⟩ := hwin
  have hmpos : 0 < m := lt_of_lt_of_le _root_.zero_lt_one (le_trans hk hkm)
  have hl1 : 1 ≤ ‖m‖ := pos_iff_one_le.mp (length_pos_iff.mpr hmpos)
  have hTl : ((162 * S : ℕ) : V) ≤ ‖m‖ := le_trans hT (length_monotone hkm)
  have h3 : ‖m‖ + 2 ≤ 3 * ‖m‖ := by
    calc ‖m‖ + 2 ≤ ‖m‖ + 2 * ‖m‖ := add_le_add le_rfl (le_mul_of_one_le_right (by simp) hl1)
      _ = 3 * ‖m‖ := by ring
  calc (S : V) * (‖m‖ + 2) ^ 4 + (S : V) * (‖m‖ + 2) ^ 4
      ≤ (S : V) * (3 * ‖m‖) ^ 4 + (S : V) * (3 * ‖m‖) ^ 4 := by gcongr
    _ = ((162 * S : ℕ) : V) * (‖m‖ * ‖m‖ * (‖m‖ * ‖m‖)) := by push_cast; ring
    _ ≤ ‖m‖ * (‖m‖ * ‖m‖ * (‖m‖ * ‖m‖)) := by gcongr
    _ = ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) * ‖m‖ := by ring
    _ ≤ k := hdk

end pWideWide

/-! ### 6. The Löb premise at half the budget, and the wide `family_found` -/

section wideLoeb

lemma one_le_of_halfFits {T : ℕ} {k N : V} (h : HalfFits (T + 1) k N) : 1 ≤ k := by
  have h1 : (1 : V) ≤ ‖k‖ := le_trans (by push_cast; exact le_add_self) h.2
  exact pos_iff_one_le.mp (length_pos_iff.mp (lt_of_lt_of_le _root_.zero_lt_one h1))

/-- **The four guards within the SMALL budget `k`**, from a proof of the wide family that leaves half the budget
(above the threshold `162·S + 1` on the bit length). -/
theorem fourBoxesWide_lenBox {q₁ q₂ : Semisentence LAct 2} {S : ℕ} (hS : FourBoxesWide q₁ q₂ S) {k m N : V}
    (hwin : WideWin k m) (hfit : HalfFits (162 * S + 1) k N)
    (h : LenBoxUnbounded TAct N (instB (⌜pWW' q₁ q₂⌝ : V) k)) :
    (LenBox TAct k (inst2 (⌜q₁⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k)) ∧
    (LenBox TAct k (inst2 (⌜q₂⌝ : V) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k)) := by
  have hT : ((162 * S : ℕ) : V) ≤ ‖k‖ := le_trans (Nat.cast_le.mpr (Nat.le_succ _)) hfit.2
  have hle : N + (S : V) * (‖m‖ + 2) ^ 4 ≤ k := half_add hfit.1 (wide_cost_le hwin hT)
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := hS V k m N hwin h
  exact ⟨⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b1),
      (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b2)⟩,
    ⟨(lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b3),
      (lenBoxUnbounded_iff_lenBox _ _).mp (lenBoxUnbounded_mono_V hle b4)⟩⟩

/-- **The Löb premise of the wide family, from one semantic fact**: whenever the four guards at a pair `(m, k)` of
the wide window are provable within the SMALL budget `k`, the four are TRUE in the standard reading. -/
theorem loebSoundOn_pWide_of (q₁ q₂ : Semisentence LAct 2) {S : ℕ} (hS : FourBoxesWide q₁ q₂ S)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k m : V), WideWin k m →
      LenBox TAct k (inst2 (⌜q₁⌝ : V) m k) → LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : V) m k) →
      LenBox TAct k (inst2 (⌜q₂⌝ : V) m k) → LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : V) m k) →
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₂))) :
    LoebSoundOn (pWW' q₁ q₂) (fun _ _ _ k N ↦ HalfFits (162 * S + 1) k N) := by
  intro V _ _ k N hfit hp
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have hk := one_le_of_halfFits hfit
  have key : ∀ m : V, k ≤ m → ‖m‖ * ‖m‖ * (‖m‖ * ‖m‖) * ‖m‖ ≤ k →
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim (Semiformula.lMap swap q₂)) := fun m hkm hd ↦ by
    have hwin : WideWin k m := ⟨hk, hkm, hd⟩
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := fourBoxesWide_lenBox hS hwin hfit hp
    exact h V k m hwin b1 b2 b3 b4
  constructor
  · rw [← stdReadingV_eq_stdReading]
    unfold pWW'
    rw [eval_pWide_iff]
    intro m l a c d hkm hl ha hc hd hdk
    subst hl; subst ha; subst hc; subst hd
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := key m hkm hdk
    unfold Q4
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
    exact ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩
  · rw [eval_swappedReading, ← stdReadingV_eq_stdReading]
    unfold pWW'
    rw [lMap_swap_pWide, eval_pWide_iff]
    intro m l a c d hkm hl ha hc hd hdk
    subst hl; subst ha; subst hc; subst hd
    obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := key m hkm hdk
    unfold Q4
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, lMap_swap_swap]
    exact ⟨⟨t2, t1⟩, ⟨t4, t3⟩⟩

/-- **The four guards of every pair of the WIDE window are found within the SMALL budget**, for all large
`k : ℕ`: every `m ≥ k` whose bit length satisfies `(size m)⁵ ≤ k`. Löb in the one variable `k`
(`family_found_on` at half the budget), then five quantifiers instantiated and six numeral facts cut away
(`fourBoxesWide_lenBox` at `V = ℕ`). -/
theorem found_pWide (q₁ q₂ : Semisentence LAct 2) {S : ℕ} (hS : FourBoxesWide q₁ q₂ S)
    (hs : LoebSoundOn (pWW' q₁ q₂) (fun _ _ _ k N ↦ HalfFits (162 * S + 1) k N)) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, k ≤ m → Nat.size m ^ 5 ≤ k →
      (LenBox TAct k (inst2 (⌜q₁⌝ : ℕ) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₁⌝ : ℕ) m k)) ∧
      (LenBox TAct k (inst2 (⌜q₂⌝ : ℕ) m k) ∧ LenBox TAct k (inst2 (⌜Semiformula.lMap swap q₂⌝ : ℕ) m k)) := by
  obtain ⟨k₀, hf⟩ := family_found_on (pWW' q₁ q₂) boundedInnerNec_sixteen (eventuallyFits_half (162 * S + 1)) hs
  refine ⟨k₀, fun k hk m hkm hpow ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hk1 : 1 = k ∨ 1 < k := by omega
  have hkm' : k = m ∨ k < m := by omega
  have e : Nat.size m * Nat.size m * (Nat.size m * Nat.size m) * Nat.size m = Nat.size m ^ 5 := by ring
  have hp5 : Nat.size m * Nat.size m * (Nat.size m * Nat.size m) * Nat.size m = k ∨
      Nat.size m * Nat.size m * (Nat.size m * Nat.size m) * Nat.size m < k := by
    rw [e]; exact Nat.eq_or_lt_of_le hpow
  obtain ⟨N, hfit, hp⟩ := hf k hk
  have hwin : WideWin (V := ℕ) k m := by
    refine ⟨le_def.mpr hk1, le_def.mpr hkm', ?_⟩
    rw [← size_eq_length]
    exact le_def.mpr hp5
  exact fourBoxesWide_lenBox (V := ℕ) hS hwin hfit hp

end wideLoeb

end ArithS
