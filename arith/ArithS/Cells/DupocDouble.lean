import ArithS.Cells.DupocEngine

/-!
# ArithS.Cells.DupocDouble — `DupocBot k` against `DupocBot (2k)`: two DIFFERENT budgets (2026-11-27)

The matrix states every cell at ONE shared budget. This module proves the first two-budget cell of
PA-`S'`: for all large `k`, `DupocBot k × DupocBot (2k) = (C, C)` (and its transposition,
`CupodBot k × CupodBot (2k) = (D, D)`), on the engine's own codes, unconditionally.

**The mathematics.** Write `A = DupocBot k` (the small player) and `B = DupocBot (2k)`. `A` cooperates iff
`□_k G_A`, `B` cooperates iff `□_{2k} G_B`, where `G_A` = "`B` plays C against `A`" and `G_B` = "`A` plays C
against `B`". The Löb premise is taken at the SMALLER budget: a proof of `G_A ∧ G_B` within `k` (minus the
∧-elimination slack) gives `□_k G_A`, so `A` cooperates, and `□_k G_B`, hence `□_{2k} G_B` by monotonicity of
the box in its budget, so `B` cooperates — both conjuncts are true. The parametric bounded Löb theorem
(`family_found`) then FINDS that proof for all large `k`. The equal-budget cell is the special case where the
monotonicity step is the identity; nothing else changes.

**Why `2k` and not `k + 1`.** `family_found` is stated for a sentence with ONE budget variable, instantiated
at the binary numeral of `k`. The guard of `A` names `B`, so it contains the numeral of `2k`. Binary numerals
are built by doubling: `binNumeral (2k) = 𝟐 ^* binNumeral k` SYNTACTICALLY (`binNumeral_two_mul`, `k ≥ 1`), so
the guard is still the `binNumeral k`-instance of a one-variable sentence — the description term of `B` carries
the term `2 · #0` in its budget slot (`TSd`) where that of `A` carries `#0` (`TS`). The numeral of `k + 1` is
not a substitution instance of the numeral of `k`: that case needs a two-variable `family_found`.

1. **The doubled description term** `searchT1d`/`TSd g a`: `searchT1`/`TS` with `2 · #0` in the budget slot;
   its code (`quote_emb_TSd`), its instance (`termSubst_tower_dbl`, `hX_SVd`: the `binNumeral k`-instance is
   the structural term of the searcher at budget `2k`, for `k ≥ 1`), its value (`val_TSd_V`, `desc_SVd`,
   `descT_SVd`).
2. **The two-searcher family** `pQQ q₁ q₂ := pQ q₁ ⋏ pQ q₂` (four guards: each searcher's and its
   transposition's) with its Löb premise at slack `(14, 16)` from one semantic fact (`loebSound_pQQ_of`) — the
   mutual analogue of `Common/Families.loebSound_pQ_of`, generic in the two guards.
3. **The cell**: the guards `qDuDb` (of `A`) and `qDbDu` (of `B`), the four instance equations and truth
   equations, `loebSound_pDuDb`, and `loeb_DupocBot_vs_DupocBot_double`/`loeb_CupodBot_vs_CupodBot_double`.

Every threshold is EXISTENTIAL; `simp` never sees a closed quote; `omega` is never asked about `V`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The doubled description term -/

section doubledTerm

/-- The one-variable term `2 · #0`. -/
noncomputable def dblT1 : Semiterm ℒₒᵣ Empty 1 :=
  Semiterm.func Language.ORing.Func.mul ![Rew.bShift twoT, #0]

lemma dblT1_eq : dblT1 = ‘!!(Rew.bShift twoT) * #0’ := rfl

lemma val_dblT1_V (b : Fin 1 → V) :
    dblT1.val (s := standardModel V) b Empty.elim = 2 * b 0 := by
  simp [dblT1_eq, val_bShift₁_V, val_twoT_V]

/-- The code of `2 · #0`. -/
lemma quote_emb_dblT1 : (⌜(Rew.emb dblT1 : SyntacticSemiterm ℒₒᵣ 1)⌝ : V) = 𝟐 ^* ^#0 := by
  rw [dblT1, quote_emb_mul, quote_emb_bShift, quote_emb_bvar_zero, ← Semiterm.empty_quote_def, quote_twoT]

/-- The one-variable structural term of the searcher `pSearch (2 · ) g p q`: `searchT1` with `2 · #0` in the
budget slot. -/
noncomputable def searchT1d (g p q : ℕ) : Semiterm ℒₒᵣ Empty 1 :=
  succT1 (ppairT1 (Rew.bShift (binNumeralMeta 6)) (ppairT1 dblT1
    (Rew.bShift (ppairTermMeta (binNumeralMeta g) (ppairTermMeta (codeTermMeta p) (codeTermMeta q))))))

/-- **The doubled term denotes the searcher at the doubled budget**, in every model. -/
theorem val_searchT1d_V (g p q : ℕ) (k : V) :
    (searchT1d g p q).val (s := standardModel V) ![k] Empty.elim = pSearch (2 * k) (g : V) (p : V) (q : V) := by
  rw [searchT1d, val_succT1_V, val_ppairT1_V, val_ppairT1_V, val_dblT1_V, val_bShift₁_V, val_bShift₁_V,
    val_binNumeralMeta_V, val_ppairTermMeta_V, val_ppairTermMeta_V, val_binNumeralMeta_V, val_codeTermMeta_V,
    val_codeTermMeta_V]
  unfold pSearch
  push_cast
  rfl

/-- The code of the doubled searcher term: the `ppairTerm`-tower with `𝟐 ^* ^#0` in the budget slot. -/
theorem quote_emb_searchT1d (g p q : ℕ) :
    (⌜(Rew.emb (searchT1d g p q) : SyntacticSemiterm ℒₒᵣ 1)⌝ : V) =
    ppairTerm (binNumeral 6) (ppairTerm (𝟐 ^* ^#0) (ppairTerm (binNumeral (g : V)) (ppairTerm (codeTerm (p : V)) (codeTerm (q : V))))) ^+ 𝟏 := by
  rw [searchT1d, quote_emb_succT1, quote_emb_ppairT1, quote_emb_ppairT1, quote_emb_dblT1, quote_emb_bShift,
    quote_emb_bShift, ← Semiterm.empty_quote_def, ← Semiterm.empty_quote_def, quote_binNumeralMeta,
    quote_ppairTermMeta, quote_ppairTermMeta, quote_binNumeralMeta, quote_codeTermMeta, quote_codeTermMeta]
  push_cast
  rfl

/-- **Filling the doubled budget slot**: for `k ≥ 1` the `binNumeral k`-instance of the doubled tower is the
structural term of the searcher at budget `2k` — because `binNumeral (2k) = 𝟐 ^* binNumeral k`, syntactically. -/
theorem termSubst_tower_dbl {k : V} (hk : 1 ≤ k) (g p q : V) :
    termSubst LAct (binNumeral k ∷ (0 : V))
      (ppairTerm (binNumeral 6) (ppairTerm (𝟐 ^* ^#0) (ppairTerm (binNumeral g) (ppairTerm (codeTerm p) (codeTerm q)))) ^+ 𝟏) =
    codeTerm (pSearch (2 * k) g p q) := by
  have hb6 : IsUTerm LAct (binNumeral (6 : V)) := (binNumeral_semiterm_LAct 0 _).isUTerm
  have hbg : IsUTerm LAct (binNumeral g) := (binNumeral_semiterm_LAct 0 _).isUTerm
  have hp : IsUTerm LAct (codeTerm p) := (codeTerm_semiterm_LAct 0 _).isUTerm
  have hq : IsUTerm LAct (codeTerm q) := (codeTerm_semiterm_LAct 0 _).isUTerm
  have htwo : IsSemiterm LAct 0 (𝟐 : V) := IsSemiterm.LAct_of_LOR qqTwo_semiterm
  have hd : IsUTerm LAct (𝟐 ^* ^#0 : V) := qqMul_uterm_LAct htwo.isUTerm bvar_zero_uterm
  have h1 : IsUTerm LAct (ppairTerm (codeTerm p) (codeTerm q)) := ppairTerm_uterm_LAct hp hq
  have h2 : IsUTerm LAct (ppairTerm (binNumeral g) (ppairTerm (codeTerm p) (codeTerm q))) := ppairTerm_uterm_LAct hbg h1
  have h3 : IsUTerm LAct (ppairTerm (𝟐 ^* ^#0) (ppairTerm (binNumeral g) (ppairTerm (codeTerm p) (codeTerm q)))) :=
    ppairTerm_uterm_LAct hd h2
  have h4 : IsUTerm LAct (ppairTerm (binNumeral 6) (ppairTerm (𝟐 ^* ^#0) (ppairTerm (binNumeral g) (ppairTerm (codeTerm p) (codeTerm q))))) :=
    ppairTerm_uterm_LAct hb6 h3
  have hone : IsUTerm LAct (𝟏 : V) := (IsSemiterm.LAct_of_LOR (one_semiterm (n := 0))).isUTerm
  rw [termSubst_qqAdd _ h4 hone, termSubst_ppairTerm _ hb6 h3, termSubst_ppairTerm _ hd h2,
    termSubst_ppairTerm _ hbg h1, termSubst_ppairTerm _ hp hq, termSubst_qqMul _ htwo.isUTerm bvar_zero_uterm,
    termSubst_bvar, nth_adjoin_zero, termSubst_closed _ htwo, ← binNumeral_two_mul hk,
    termSubst_closed _ (binNumeral_semiterm_LAct 0 _), termSubst_closed _ (binNumeral_semiterm_LAct 0 _),
    termSubst_closed _ (codeTerm_semiterm_LAct 0 _), termSubst_closed _ (codeTerm_semiterm_LAct 0 _),
    termSubst_closed _ (IsSemiterm.LAct_of_LOR one_semiterm), codeTerm_search]

end doubledTerm

section searcherDouble

variable (g : Semisentence LAct 6) (a : ℕ)

/-- The description term of the searcher at the DOUBLED budget, over `LAct`: at the family's budget `k` it
describes `SV g a (2k)`. -/
noncomputable def TSd : Semiterm LAct Empty 1 := Semiterm.lMap emb (searchT1d (gS g a) (pS g a) (qS g a))

lemma lMap_swap_TSd : Semiterm.lMap swap (TSd g a) = TSd g a := term_lMap_swap_emb _

theorem quote_emb_TSd :
    (⌜(Rew.emb (TSd g a) : SyntacticSemiterm LAct 1)⌝ : V) =
    ppairTerm (binNumeral 6) (ppairTerm (𝟐 ^* ^#0) (ppairTerm (binNumeral (gS g a : V)) (ppairTerm (codeTerm (pS g a : V)) (codeTerm (qS g a : V))))) ^+ 𝟏 := by
  unfold TSd
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, quote_emb_searchT1d]

variable (ha : a = 0 ∨ a = 1)
include ha

/-- `TSd` at the budget `k` denotes the canonical code of the searcher at budget `2k`. -/
theorem val_TSd_V (k : V) : (TSd g a).val (s := stdReadingV V) ![k] Empty.elim = canonical (SV g a (2 * k)) := by
  unfold TSd
  rw [Semiterm.val_lMap, stdReadingV_lMap_emb, val_searchT1d_V, canonical_SV g a ha]

/-- The `X`-hypothesis of the instance equations, at the doubled budget (`k ≥ 1`). -/
theorem hX_SVd {k : V} (hk : 1 ≤ k) :
    termSubst LAct (binNumeral k ∷ (0 : V)) (⌜(Rew.emb (TSd g a) : SyntacticSemiterm LAct 1)⌝ : V) =
      codeTerm (canonical (SV g a (2 * k))) := by
  rw [quote_emb_TSd, termSubst_tower_dbl hk, canonical_SV g a ha]

/-- The doubled triple describes the searcher at budget `2k` (values). -/
theorem desc_SVd (k : V) :
    revalue ((uS g a).val (s := stdReadingV V) ![] Empty.elim) ((wS g a).val (s := stdReadingV V) ![] Empty.elim)
      ((TSd g a).val (s := stdReadingV V) ![k] Empty.elim) = SV g a (2 * k) := by
  rw [val_TSd_V g a ha, revalue_val_uS_wS_V g a ha]

/-- The transposed doubled triple describes the transposed searcher at budget `2k` (values). -/
theorem descT_SVd (k : V) :
    revalue ((Semiterm.lMap swap (uS g a)).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap (wS g a)).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap (TSd g a)).val (s := stdReadingV V) ![k] Empty.elim) =
        SV (Semiformula.lMap swap g) (1 - a) (2 * k) := by
  rw [lMap_swap_TSd, val_TSd_V g a ha, revalue_val_uST_wST_V g a ha]

end searcherDouble

/-! ### 2. The two-searcher family `pQQ q₁ q₂ := pQ q₁ ⋏ pQ q₂` -/

section pQQ

/-- **The four-guard family of a cell with two searchers**: each searcher's guard and its transposition. -/
noncomputable def pQQ (q₁ q₂ : Semisentence LAct 1) : Semisentence LAct 1 := pQ q₁ ⋏ pQ q₂

lemma pQQ_def (q₁ q₂ : Semisentence LAct 1) : pQQ q₁ q₂ = pQ q₁ ⋏ pQ q₂ := rfl

theorem instB_quote_pQQ (q₁ q₂ : Semisentence LAct 1) (k : V) :
    instB (⌜pQQ q₁ q₂⌝ : V) k = instB (⌜pQ q₁⌝ : V) k ^⋏ instB (⌜pQ q₂⌝ : V) k :=
  instB_quote_and _ _ k

lemma formulaLen_instB_pQQ (q₁ q₂ : Semisentence LAct 1) (k : V) :
    formulaLen LAct (instB (⌜pQQ q₁ q₂⌝ : V) k) =
      formulaLen LAct (instB (⌜pQ q₁⌝ : V) k) + formulaLen LAct (instB (⌜pQ q₂⌝ : V) k) + 1 := by
  rw [instB_quote_pQQ,
    formulaLen_and (isFormula_instB_quote _ k).isUFormula (isFormula_instB_quote _ k).isUFormula]

/-- **All four instances are provable within `k` from a box of the family with the slack** (two
∧-eliminations on codes). -/
theorem pQQ_boxes_V (q₁ q₂ : Semisentence LAct 1) (k a : V)
    (ha₁ : a + 8 * (formulaLen LAct (instB (⌜pQ q₁⌝ : V) k) + formulaLen LAct (instB (⌜pQ q₂⌝ : V) k)) + 7 +
      8 * (formulaLen LAct (instB (⌜q₁⌝ : V) k) + formulaLen LAct (instB (⌜Semiformula.lMap swap q₁⌝ : V) k)) + 7 ≤ k)
    (ha₂ : a + 8 * (formulaLen LAct (instB (⌜pQ q₁⌝ : V) k) + formulaLen LAct (instB (⌜pQ q₂⌝ : V) k)) + 7 +
      8 * (formulaLen LAct (instB (⌜q₂⌝ : V) k) + formulaLen LAct (instB (⌜Semiformula.lMap swap q₂⌝ : V) k)) + 7 ≤ k)
    (h : LenBoxUnbounded TAct a (instB (⌜pQQ q₁ q₂⌝ : V) k)) :
    (LenBox TAct k (instB (⌜q₁⌝ : V) k) ∧ LenBox TAct k (instB (⌜Semiformula.lMap swap q₁⌝ : V) k)) ∧
    (LenBox TAct k (instB (⌜q₂⌝ : V) k) ∧ LenBox TAct k (instB (⌜Semiformula.lMap swap q₂⌝ : V) k)) := by
  rw [instB_quote_pQQ] at h
  have hx := isFormula_instB_quote (pQ q₁) k
  have hy := isFormula_instB_quote (pQ q₂) k
  exact ⟨pQ_both_V q₁ k _ ha₁ (lenBoxUnbounded_andL_V hx hy h),
    pQ_both_V q₂ k _ ha₂ (lenBoxUnbounded_andR_V hx hy h)⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
/-- `pQQ q₁ q₂ (k)` in the standard reading: the four conjuncts. -/
theorem eval_pQQ_std (q₁ q₂ : Semisentence LAct 1) (k : V) :
    Semiformula.Eval (s := stdReading V) ![k] Empty.elim (pQQ q₁ q₂) ↔
      (Semiformula.Eval (s := stdReading V) ![k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReading V) ![k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReading V) ![k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReading V) ![k] Empty.elim (Semiformula.lMap swap q₂)) := by
  rw [pQQ_def]
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
  rw [eval_pQ_std, eval_pQ_std]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
/-- `pQQ q₁ q₂ (k)` in the swapped reading: the same content, each pair exchanged. -/
theorem eval_pQQ_swap (q₁ q₂ : Semisentence LAct 1) (k : V) :
    Semiformula.Eval (s := swappedReading V) ![k] Empty.elim (pQQ q₁ q₂) ↔
      (Semiformula.Eval (s := stdReading V) ![k] Empty.elim (Semiformula.lMap swap q₁) ∧
        Semiformula.Eval (s := stdReading V) ![k] Empty.elim q₁) ∧
      (Semiformula.Eval (s := stdReading V) ![k] Empty.elim (Semiformula.lMap swap q₂) ∧
        Semiformula.Eval (s := stdReading V) ![k] Empty.elim q₂) := by
  rw [pQQ_def]
  simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq]
  rw [eval_pQ_swap, eval_pQ_swap]

/-- **The Löb premise of `pQQ q₁ q₂` at slack `(14, 16)`, from one semantic fact**: for `k ≥ 1`, whenever the
four instances are provable within `k`, the four are TRUE in the standard reading. (`k ≥ 1` is free: the slack
is positive.) -/
theorem loebSound_pQQ_of (q₁ q₂ : Semisentence LAct 1)
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : V), 1 ≤ k →
      LenBox TAct k (instB (⌜q₁⌝ : V) k) → LenBox TAct k (instB (⌜Semiformula.lMap swap q₁⌝ : V) k) →
      LenBox TAct k (instB (⌜q₂⌝ : V) k) → LenBox TAct k (instB (⌜Semiformula.lMap swap q₂⌝ : V) k) →
      (Semiformula.Eval (s := stdReading V) ![k] Empty.elim q₁ ∧
        Semiformula.Eval (s := stdReading V) ![k] Empty.elim (Semiformula.lMap swap q₁)) ∧
      (Semiformula.Eval (s := stdReading V) ![k] Empty.elim q₂ ∧
        Semiformula.Eval (s := stdReading V) ![k] Empty.elim (Semiformula.lMap swap q₂))) :
    LoebSound (pQQ q₁ q₂) 14 16 := by
  intro V _ _ k a ha hp
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have ha₁ := le_trans (slack4_le a _ _ _ _ _ (formulaLen_instB_pQ q₁ k) (formulaLen_instB_pQQ q₁ q₂ k)) ha
  have ha₂ := le_trans (slack4_le' a _ _ _ _ _ (formulaLen_instB_pQ q₂ k) (formulaLen_instB_pQQ q₁ q₂ k)) ha
  have hk : 1 ≤ k := by
    have h14 : (1 : V) ≤ ((14 : ℕ) : V) := by
      rw [show (14 : ℕ) = 1 + 13 from rfl, Nat.cast_add, Nat.cast_one]; exact le_self_add
    exact le_trans h14 (le_trans (le_trans le_add_self le_self_add) ha)
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := pQQ_boxes_V q₁ q₂ k a ha₁ ha₂ hp
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ := h V k hk b1 b2 b3 b4
  exact ⟨(eval_pQQ_std q₁ q₂ k).mpr ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩, (eval_pQQ_swap q₁ q₂ k).mpr ⟨⟨t2, t1⟩, ⟨t4, t3⟩⟩⟩

end pQQ

/-! ### 3. The cell: DupocBot `k` × DupocBot `2k` -/

section cell

/-- The SMALL player's guard: "`DupocBot (2k)` plays C against `DupocBot k`" (me-triple at `k`, opp-triple
doubled). -/
noncomputable def qDuDb : Semisentence LAct 1 :=
  qT gDu (TS gDu 0) (uS gDu 0) (wS gDu 0) (TSd gDu 0) (uS gDu 0) (wS gDu 0)

/-- The BIG player's guard: "`DupocBot k` plays C against `DupocBot (2k)`" (me-triple doubled, opp-triple at
`k`). -/
noncomputable def qDbDu : Semisentence LAct 1 :=
  qT gDu (TSd gDu 0) (uS gDu 0) (wS gDu 0) (TS gDu 0) (uS gDu 0) (wS gDu 0)

lemma qDuDb_swap :
    Semiformula.lMap swap qDuDb =
      qT gCu (Semiterm.lMap swap (TS gDu 0)) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0))
        (Semiterm.lMap swap (TSd gDu 0)) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0)) := by
  unfold qDuDb
  rw [lMap_swap_qT, lMap_swap_gDu]

lemma qDbDu_swap :
    Semiformula.lMap swap qDbDu =
      qT gCu (Semiterm.lMap swap (TSd gDu 0)) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0))
        (Semiterm.lMap swap (TS gDu 0)) (Semiterm.lMap swap (uS gDu 0)) (Semiterm.lMap swap (wS gDu 0)) := by
  unfold qDbDu
  rw [lMap_swap_qT, lMap_swap_gDu]

/-- The transposed doubled Dupoc triple describes the engine's `CupodBot (2k)` (values). -/
lemma desc_DuTd (k : V) :
    revalue ((Semiterm.lMap swap (uS gDu 0)).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap (wS gDu 0)).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap (TSd gDu 0)).val (s := stdReadingV V) ![k] Empty.elim) = SV gCu 1 (2 * k) := by
  have := descT_SVd gDu 0 (Or.inl rfl) k
  rwa [lMap_swap_gDu] at this

/-! #### The four instance equations (`k ≥ 1`) -/

/-- The small Dupoc's guard code against the big one is the `binNumeral k`-instance of `⌜qDuDb⌝`. -/
theorem guardCode_DuDb {k : V} (hk : 1 ≤ k) :
    guardCode (⌜gDu⌝ : V) (SV gDu 0 k) (SV gDu 0 (2 * k)) = instB (⌜qDuDb⌝ : V) k :=
  guardCode_qT_eq_instB gDu k _ _ _ _ _ _ (hX_SV gDu 0 (Or.inl rfl) k) (hU_SV gDu 0 (Or.inl rfl) k)
    (hW_SV gDu 0 (Or.inl rfl) k) (hX_SVd gDu 0 (Or.inl rfl) hk) (hU_SV gDu 0 (Or.inl rfl) (2 * k))
    (hW_SV gDu 0 (Or.inl rfl) (2 * k))

/-- The big Dupoc's guard code against the small one is the `binNumeral k`-instance of `⌜qDbDu⌝`. -/
theorem guardCode_DbDu {k : V} (hk : 1 ≤ k) :
    guardCode (⌜gDu⌝ : V) (SV gDu 0 (2 * k)) (SV gDu 0 k) = instB (⌜qDbDu⌝ : V) k :=
  guardCode_qT_eq_instB gDu k _ _ _ _ _ _ (hX_SVd gDu 0 (Or.inl rfl) hk) (hU_SV gDu 0 (Or.inl rfl) (2 * k))
    (hW_SV gDu 0 (Or.inl rfl) (2 * k)) (hX_SV gDu 0 (Or.inl rfl) k) (hU_SV gDu 0 (Or.inl rfl) k)
    (hW_SV gDu 0 (Or.inl rfl) k)

/-- The transposed equation: the small Cupod's guard code against the big one. -/
theorem guardCode_DuDbT {k : V} (hk : 1 ≤ k) :
    guardCode (⌜gCu⌝ : V) (SV gCu 1 k) (SV gCu 1 (2 * k)) = instB (⌜Semiformula.lMap swap qDuDb⌝ : V) k := by
  have := guardCode_qT_swap_eq_instB gDu k _ _ _ _ _ _ (hX_SV gDu 0 (Or.inl rfl) k) (hU_SV gDu 0 (Or.inl rfl) k)
    (hW_SV gDu 0 (Or.inl rfl) k) (hX_SVd gDu 0 (Or.inl rfl) hk) (hU_SV gDu 0 (Or.inl rfl) (2 * k))
    (hW_SV gDu 0 (Or.inl rfl) (2 * k))
  rwa [transposeCode_SV gDu 0 (Or.inl rfl), transposeCode_SV gDu 0 (Or.inl rfl), lMap_swap_gDu] at this

/-- The transposed equation: the big Cupod's guard code against the small one. -/
theorem guardCode_DbDuT {k : V} (hk : 1 ≤ k) :
    guardCode (⌜gCu⌝ : V) (SV gCu 1 (2 * k)) (SV gCu 1 k) = instB (⌜Semiformula.lMap swap qDbDu⌝ : V) k := by
  have := guardCode_qT_swap_eq_instB gDu k _ _ _ _ _ _ (hX_SVd gDu 0 (Or.inl rfl) hk)
    (hU_SV gDu 0 (Or.inl rfl) (2 * k)) (hW_SV gDu 0 (Or.inl rfl) (2 * k)) (hX_SV gDu 0 (Or.inl rfl) k)
    (hU_SV gDu 0 (Or.inl rfl) k) (hW_SV gDu 0 (Or.inl rfl) k)
  rwa [transposeCode_SV gDu 0 (Or.inl rfl), transposeCode_SV gDu 0 (Or.inl rfl), lMap_swap_gDu] at this

/-! #### The four truth equations -/

/-- `qDuDb(k)` in the standard reading: `DupocBot (2k)` plays C against `DupocBot k`. -/
theorem eval_qDuDb_iff (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim qDuDb ↔
      ∃ n, EvalGraph n (SV gDu 0 (2 * k)) (SV gDu 0 k) (SV gDu 0 (2 * k)) 0 := by
  rw [qDuDb, eval_qT_plays_opp_self .C _ _ _ _ _ _ k (desc_SV gDu 0 (Or.inl rfl) k) (desc_SVd gDu 0 (Or.inl rfl) k),
    actCode_C_cast]

/-- `qDbDu(k)` in the standard reading: `DupocBot k` plays C against `DupocBot (2k)`. -/
theorem eval_qDbDu_iff (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim qDbDu ↔
      ∃ n, EvalGraph n (SV gDu 0 k) (SV gDu 0 (2 * k)) (SV gDu 0 k) 0 := by
  rw [qDbDu, eval_qT_plays_opp_self .C _ _ _ _ _ _ k (desc_SVd gDu 0 (Or.inl rfl) k) (desc_SV gDu 0 (Or.inl rfl) k),
    actCode_C_cast]

/-- `τ qDuDb (k)` in the standard reading: `CupodBot (2k)` plays D against `CupodBot k`. -/
theorem eval_qDuDbT_iff (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (Semiformula.lMap swap qDuDb) ↔
      ∃ n, EvalGraph n (SV gCu 1 (2 * k)) (SV gCu 1 k) (SV gCu 1 (2 * k)) 1 := by
  rw [qDuDb_swap, eval_qT_plays_opp_self .D _ _ _ _ _ _ k (desc_DuT k) (desc_DuTd k), actCode_D_cast]

/-- `τ qDbDu (k)` in the standard reading: `CupodBot k` plays D against `CupodBot (2k)`. -/
theorem eval_qDbDuT_iff (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (Semiformula.lMap swap qDbDu) ↔
      ∃ n, EvalGraph n (SV gCu 1 k) (SV gCu 1 (2 * k)) (SV gCu 1 k) 1 := by
  rw [qDbDu_swap, eval_qT_plays_opp_self .D _ _ _ _ _ _ k (desc_DuTd k) (desc_DuT k), actCode_D_cast]

/-! #### From the four boxes to the four plays -/

/-- **The four searchers commit** (fuel 2), in every model: given the four guards within `k`, the small and
the big Dupoc cooperate with each other, the small and the big Cupod defect against each other. The big
players search at `2k ≥ k`: the box is monotone in its budget (`lenBox_mono_V`) — the ONLY step the equal-budget
cell does not have. -/
theorem DuDb_plays_V {k : V} (hk : 1 ≤ k)
    (h1 : LenBox TAct k (instB (⌜qDuDb⌝ : V) k)) (h2 : LenBox TAct k (instB (⌜Semiformula.lMap swap qDuDb⌝ : V) k))
    (h3 : LenBox TAct k (instB (⌜qDbDu⌝ : V) k)) (h4 : LenBox TAct k (instB (⌜Semiformula.lMap swap qDbDu⌝ : V) k)) :
    (EvalGraph 2 (SV gDu 0 k) (SV gDu 0 (2 * k)) (SV gDu 0 k) 0 ∧
      EvalGraph 2 (SV gDu 0 (2 * k)) (SV gDu 0 k) (SV gDu 0 (2 * k)) 0) ∧
    (EvalGraph 2 (SV gCu 1 k) (SV gCu 1 (2 * k)) (SV gCu 1 k) 1 ∧
      EvalGraph 2 (SV gCu 1 (2 * k)) (SV gCu 1 k) (SV gCu 1 (2 * k)) 1) := by
  rw [← guardCode_DuDb hk] at h1
  rw [← guardCode_DuDbT hk] at h2
  rw [← guardCode_DbDu hk] at h3
  rw [← guardCode_DbDuT hk] at h4
  have hle : k ≤ 2 * k := by rw [two_mul]; exact le_self_add
  have e1 := SV_search_V gDu 0 k (SV gDu 0 (2 * k)) h1
  have e2 := SV_search_V gCu 1 k (SV gCu 1 (2 * k)) h2
  have e3 := SV_search_V gDu 0 (2 * k) (SV gDu 0 k) (lenBox_mono_V hle h3)
  have e4 := SV_search_V gCu 1 (2 * k) (SV gCu 1 k) (lenBox_mono_V hle h4)
  rw [Nat.cast_zero] at e1 e3
  rw [Nat.cast_one] at e2 e4
  exact ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩

/-- **The Löb premise of the two-budget family, slack `(14, 16)`**: a box of the family at the SMALL budget
makes all four searchers find their guards, so the four guards are true. Both readings. -/
theorem loebSound_pDuDb : LoebSound (pQQ qDuDb qDbDu) 14 16 := by
  refine loebSound_pQQ_of qDuDb qDbDu fun V _ _ k hk h1 h2 h3 h4 ↦ ?_
  obtain ⟨⟨e1, e3⟩, ⟨e2, e4⟩⟩ := DuDb_plays_V hk h1 h2 h3 h4
  rw [← stdReadingV_eq_stdReading, eval_qDuDb_iff, eval_qDuDbT_iff, eval_qDbDu_iff, eval_qDbDuT_iff]
  exact ⟨⟨⟨2, e3⟩, ⟨2, e4⟩⟩, ⟨⟨2, e1⟩, ⟨2, e2⟩⟩⟩

/-- **The two-budget cells, packaged**: for all large `k`, the engine's `DupocBot k` and `DupocBot (2k)`
cooperate with each other, and `CupodBot k` and `CupodBot (2k)` defect against each other (fuel 2) —
`family_found` on `pQQ qDuDb qDbDu`, two ∧-eliminations on codes, then `DuDb_plays_V` at `ℕ`. -/
theorem loeb_DupocBot_double_core :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      (EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot (2 * k))) (progCode (DupocBot k)) 0 ∧
        EvalGraph 2 (progCode (DupocBot (2 * k))) (progCode (DupocBot k)) (progCode (DupocBot (2 * k))) 0) ∧
      (EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot (2 * k))) (progCode (CupodBot k)) 1 ∧
        EvalGraph 2 (progCode (CupodBot (2 * k))) (progCode (CupodBot k)) (progCode (CupodBot (2 * k))) 1) := by
  obtain ⟨k₀, hf⟩ := family_found (pQQ qDuDb qDbDu) boundedInnerNec_sixteen loebSound_pDuDb
  refine ⟨k₀, fun k hk ↦ ?_⟩
  -- before any Foundation `≤` enters the context: `omega` must only see `Nat`'s order
  have hk1 : 1 = k ∨ 1 < k := by omega
  obtain ⟨a, ha, hpc⟩ := hf k hk
  have ha₁ := le_def.mpr (slack4_nat a _ _ _ _ _ k (formulaLen_instB_pQ (V := ℕ) qDuDb k)
    (formulaLen_instB_pQQ (V := ℕ) qDuDb qDbDu k) ha)
  have ha₂ := le_def.mpr (slack4_nat' a _ _ _ _ _ k (formulaLen_instB_pQ (V := ℕ) qDbDu k)
    (formulaLen_instB_pQQ (V := ℕ) qDuDb qDbDu k) ha)
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := pQQ_boxes_V (V := ℕ) qDuDb qDbDu k a ha₁ ha₂ hpc
  have h := DuDb_plays_V (V := ℕ) (le_def.mpr hk1) h1 h2 h3 h4
  rw [progCode_DupocBot_SV, progCode_DupocBot_SV, progCode_CupodBot_SV, progCode_CupodBot_SV]
  exact h

/-- **DupocBot `k` × DupocBot `2k` is `(C, C)` in PA-`S'`**, for all large `k`, unconditional, on the engine's
own codes: the first cell of the matrix at two DIFFERENT budgets. -/
theorem loeb_DupocBot_vs_DupocBot_double :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot (2 * k))) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (DupocBot (2 * k))) (progCode (DupocBot k)) (progCode (DupocBot (2 * k))) (actCode .C) := by
  obtain ⟨k₀, h⟩ := loeb_DupocBot_double_core
  exact ⟨k₀, fun k hk ↦ (h k hk).1⟩

/-- **CupodBot `k` × CupodBot `2k` is `(D, D)` in PA-`S'`**, for all large `k`, unconditional (the τ half of
`loeb_DupocBot_vs_DupocBot_double`). -/
theorem loeb_CupodBot_vs_CupodBot_double :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot (2 * k))) (progCode (CupodBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot (2 * k))) (progCode (CupodBot k)) (progCode (CupodBot (2 * k))) (actCode .D) := by
  obtain ⟨k₀, h⟩ := loeb_DupocBot_double_core
  exact ⟨k₀, fun k hk ↦ (h k hk).2⟩

end cell

end ArithS
