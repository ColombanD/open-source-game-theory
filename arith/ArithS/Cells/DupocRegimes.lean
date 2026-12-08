import ArithS.Cells.SoundnessCells
import ArithS.Tau.NeverFits

/-!
# ArithS.Cells.DupocRegimes — DupocBot at two budgets: the dichotomy, the hinge, the far regime (2026-11-30)

`Cells/DupocWideBudget` proves `DupocBot k × DupocBot m = (C, C)` when the budgets are close on the scale of the
bit length (`(size m)⁵ ≤ k ≤ m`). This module is the rest of the picture that needs no Löb argument — pure
soundness and symbol counting, at `ℕ`, with NO threshold on `k`:

* **The dichotomy** `dich_DupocBot_twoBudgets k m`, at EVERY pair of budgets: the pair is `(C, C)` if `DupocBot k`
  finds its guard within `k` (`DupocHinge k m`), and `(D, D)` if it does not. Never mixed
  (`DupocBot_twoBudgets_never_mixed`), and there is ONE hinge, not two (`dupocHinge_comm`).
* **The far-apart regime** `far_DupocBot_twoBudgets`: `(D, D)` whenever `k ≤ size m`. The guard of `DupocBot k`
  writes the description of `DupocBot m`, hence the numeral of `m`; a proof is at least as long as its conclusion
  (`oppSelf_guard_not_found_of_long`); the hinge fails.
* The transposed statements for `CupodBot` (`dich_CupodBot_twoBudgets`, `far_CupodBot_twoBudgets`): found ⇒
  `(D, D)`, far apart ⇒ `(C, C)`.

**What is left open.** Between `(size m)⁵ ≤ k` and `k ≤ size m` the hinge is undecided. `(C, C)` there means
EXHIBITING a proof of the guard of length `≤ k`: the construction of `Cells/WideBudget` costs `S·(size m)⁴` — the
numeral facts are cubic, their bit recursion cannot go below quadratic, and one more power absorbs a constant the
family cannot name. `(D, D)` there means a LOWER bound on the length of every proof of the guard, beyond the length
of the sentence itself; no method is known for that. So the gap can be narrowed from below by shorter numeral
proofs, down to about `(size m)² ≲ k`, and not from above.

**This hinge is NOT of the nature of the floors' hinges** (`Cells/FloorDichotomy`, `Outcome/NoShortCon`), though it
has their form (`LenBox TAct k` of a guard, a hypothesis-free dichotomy with two different cell values). A floor
guard is TRUE whatever the hinge, and its only witness runs through the ELSE branch of a failed search: finding it
means proving that a search fails — bounded CONSISTENCY, a Gödelian question, and one proposition decides all 28.
Here the guard is true IF AND ONLY IF it is found (`opp_plays_of_found` and the dichotomy): there is no "true but
not found" state, no failed search to certify, no consistency statement. It is a Henkin sentence — "I am provable
within the budgets" — and the question is the length of the shortest proof of a LÖBIAN fixed point. `NoShortCon`
says nothing about it.

1. Symbol counting: `size_canonical_le_formulaLenMeta_sentenceAtC_opp` (the opp-side twin of
   `Tau/NeverFits.size_canonical_le_formulaLenMeta_sentenceAtC_self`), `oppSelf_guard_not_found_of_long`,
   `size_le_size_canonical_pSearch`.
2. Soundness of a found guard (`opp_plays_of_found`) and the four branch lemmas.
3. DupocBot: `DupocHinge`, `dich_DupocBot_twoBudgets`, `DupocBot_twoBudgets_never_mixed`, `dupocHinge_comm`,
   `far_DupocBot_twoBudgets`.
4. CupodBot: `CupodHinge`, `dich_CupodBot_twoBudgets`, `far_CupodBot_twoBudgets`.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open LAct
open PD.Bots
open ArithS.Tau (sentenceAtC quote_sentenceAtC termLenMeta_emb_bShift4_canonicalMeta)

/-! ### 1. A guard that names the opponent is at least as long as the opponent's description -/

section oppLength

/-- **An `.opp` atom writes the description of `opp`**: `sentenceAtC me opp (.plays .opp q a)` is longer than the
bit length of the canonical numeral of the code `opp`. -/
theorem size_canonical_le_formulaLenMeta_sentenceAtC_opp (me opp : ℕ) (q : PD.Prog) (a : PD.Action) :
    Nat.size (canonical opp) + 1 ≤
      formulaLenMeta (Rewriting.emb (sentenceAtC me opp (.plays .opp q a)) : Proposition LAct) := by
  unfold sentenceAtC
  rw [template_plays]
  unfold progGraph
  rw [progAux_opp]
  simp only [Rewriting.subst, Rewriting.emb, Rewriting.app_exs, Rew.q_emb, LogicalConnective.HomClass.map_and,
    rew_descF, formulaLenMeta_exs, formulaLenMeta_and]
  refine le_trans ?_ (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ 1)
    (le_trans (Nat.le_add_right _ 1) (le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ 1)))))
  refine le_trans ?_ (formulaLenMeta_emb_descF_ge _ _ _ _)
  show Nat.size (canonical opp) + 1 ≤
    termLenMeta (Rew.emb (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift (canonicalMeta opp))))) :
      SyntacticSemiterm LAct 4) + 1
  rw [termLenMeta_emb_bShift4_canonicalMeta]
  unfold canonicalMeta
  rw [termLenMeta_emb_lMap_emb]
  exact Nat.succ_le_succ (size_le_termLenMeta_codeTermMeta _)

/-- **A guard `.plays .opp .self a` is not found within `k` when the opponent's canonical code has bit length
`≥ k`**: the guard sentence writes the opponent's description, and a `TAct`-proof is at least as long as its
conclusion. No soundness, no semantics: the sentence does not FIT. -/
theorem oppSelf_guard_not_found_of_long (a : PD.Action) {k me opp : ℕ} (h : k ≤ Nat.size (canonical opp)) :
    ¬ LenBox TAct k (guardCode (templateCode (.plays .opp .self a)) me opp) := by
  intro hl
  rw [← quote_sentenceAtC me opp (.plays .opp .self a) rfl, lenBox_nat] at hl
  have hle := formulaLenMeta_le_of_lenBoxNat hl
  have hlt := size_canonical_le_formulaLenMeta_sentenceAtC_opp me opp .self a
  omega

lemma le_pSearch_budget (k g p q : ℕ) : k ≤ pSearch k g p q := by
  unfold pSearch
  exact le_trans (nppair_le_left _ _) (le_trans (nppair_le_right _ _) (Nat.le_succ _))

/-- The canonical code of a searcher is at least as long as its budget. -/
theorem size_le_size_canonical_pSearch (m g p q : ℕ) : Nat.size m ≤ Nat.size (canonical (pSearch m g p q)) := by
  refine Nat.size_le_size ?_
  unfold canonical
  split_ifs
  · exact le_pSearch_budget _ _ _ _
  · rw [transposeCode, revalue_search]; exact le_pSearch_budget _ _ _ _

end oppLength

/-! ### 2. Soundness of a found guard -/

section found

/-- **A found guard `.plays .opp .self a` is TRUE**: the opponent really plays `a` against `me` (`TAct` is sound in
`ℕ`). -/
theorem opp_plays_of_found (a : PD.Action) {k : ℕ} {me opp : PD.Prog} (hme : ProperPlayer me)
    (hopp : ProperPlayer opp)
    (h : LenBox TAct k (guardCode (templateCode (.plays .opp .self a)) (progCode me) (progCode opp))) :
    ∃ N, EvalGraph N (progCode opp) (progCode me) (progCode opp) (actCode a) := by
  have hm : ℕ↓[LAct] ⊧ sentenceAt me opp (.plays .opp .self a) :=
    models_sentenceAt_of_lenBox (φ := .plays .opp .self a) (me := me) (opp := opp) h
  have e := sentenceAt_subst me opp hme hopp (.plays .opp .self a) rfl
  rw [← e] at hm
  exact (models_sentenceAt_plays me opp opp me a hopp hme).mp hm

theorem dupoc_C_of_found {k : ℕ} {y : ℕ}
    (h : LenBox TAct k (guardCode (templateCode phiDu) (progCode (DupocBot k)) y)) :
    EvalGraph 2 (progCode (DupocBot k)) y (progCode (DupocBot k)) 0 := by
  rw [progCode_DupocBot_search] at h ⊢
  exact search_then phiDu h (const_play _ _ _ _)

theorem dupoc_D_of_not_found {k : ℕ} {y : ℕ}
    (h : ¬ LenBox TAct k (guardCode (templateCode phiDu) (progCode (DupocBot k)) y)) :
    EvalGraph 2 (progCode (DupocBot k)) y (progCode (DupocBot k)) 1 := by
  rw [progCode_DupocBot_search] at h ⊢
  exact search_else phiDu h (const_play _ _ _ _)

theorem cupod_D_of_found {k : ℕ} {y : ℕ}
    (h : LenBox TAct k (guardCode (templateCode phiCu) (progCode (CupodBot k)) y)) :
    EvalGraph 2 (progCode (CupodBot k)) y (progCode (CupodBot k)) 1 := by
  rw [progCode_CupodBot] at h ⊢
  exact search_then phiCu h (const_play _ _ _ _)

theorem cupod_C_of_not_found {k : ℕ} {y : ℕ}
    (h : ¬ LenBox TAct k (guardCode (templateCode phiCu) (progCode (CupodBot k)) y)) :
    EvalGraph 2 (progCode (CupodBot k)) y (progCode (CupodBot k)) 0 := by
  rw [progCode_CupodBot] at h ⊢
  exact search_else phiCu h (const_play _ _ _ _)

end found

/-! ### 3. DupocBot at two budgets: the dichotomy, the hinge, the far regime -/

section dupoc

/-- **The hinge of the pair `(DupocBot k, DupocBot m)`**: `DupocBot k` finds its guard — "`DupocBot m` plays C
against me" — within its budget `k`. -/
def DupocHinge (k m : ℕ) : Prop :=
  LenBox TAct k (guardCode (templateCode phiDu) (progCode (DupocBot k)) (progCode (DupocBot m)))

/-- **The dichotomy, at EVERY pair of budgets**: if `DupocBot k` finds its guard, the pair is `(C, C)`; if it does
not, the pair is `(D, D)`. No threshold, no order between `k` and `m`, no hypothesis. Found ⇒ the guard is true
(soundness), so the other cooperates, and it can only cooperate by finding its own guard. Not found ⇒ `DupocBot k`
defects, the other's guard is false, hence never found, and it defects too. -/
theorem dich_DupocBot_twoBudgets (k m : ℕ) :
    (DupocHinge k m →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .C)) ∧
    (¬ DupocHinge k m →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .D)) := by
  constructor
  · intro hH
    refine ⟨dupoc_C_of_found hH, ?_⟩
    obtain ⟨N, hN⟩ := opp_plays_of_found .C (properPlayer_DupocBot k) (properPlayer_DupocBot m) hH
    by_cases hB : LenBox TAct m (guardCode (templateCode phiDu) (progCode (DupocBot m)) (progCode (DupocBot k)))
    · exact dupoc_C_of_found hB
    · have e : (actCode PD.Action.C : ℕ) = 1 := EvalGraph.unique' hN (dupoc_D_of_not_found hB)
      simp [actCode] at e
  · intro hH
    have hA := dupoc_D_of_not_found hH
    exact ⟨hA, dupoc_D_of_probe m (properPlayer_DupocBot k) hA⟩

/-- **The outcome is never mixed**: at every pair of budgets, `(C, C)` or `(D, D)`. -/
theorem DupocBot_twoBudgets_never_mixed (k m : ℕ) :
    (EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .C)) ∨
    (EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .D)) := by
  by_cases h : DupocHinge k m
  · exact Or.inl ((dich_DupocBot_twoBudgets k m).1 h)
  · exact Or.inr ((dich_DupocBot_twoBudgets k m).2 h)

/-- **One hinge, not two**: `DupocBot k` finds its guard iff `DupocBot m` finds its own. -/
theorem dupocHinge_comm (k m : ℕ) : DupocHinge k m ↔ DupocHinge m k := by
  have key : ∀ k m : ℕ, DupocHinge k m → DupocHinge m k := fun k m h ↦ by
    by_contra hn
    have hC := ((dich_DupocBot_twoBudgets k m).1 h).2
    have hD := dupoc_D_of_not_found (k := m) (y := progCode (DupocBot k)) hn
    have e : (actCode PD.Action.C : ℕ) = 1 := EvalGraph.unique' hC hD
    simp [actCode] at e
  exact ⟨key k m, key m k⟩

/-- **The far-apart regime: `(D, D)` whenever `k ≤ size m`** — at EVERY `k`, no threshold. The guard of
`DupocBot k` writes the description of `DupocBot m`, which carries the numeral of `m`: the sentence is longer than
`k`, so no proof of length `≤ k` proves it. -/
theorem far_DupocBot_twoBudgets (k m : ℕ) (h : k ≤ Nat.size m) :
    EvalGraph 2 (progCode (DupocBot k)) (progCode (DupocBot m)) (progCode (DupocBot k)) (actCode .D) ∧
    EvalGraph 2 (progCode (DupocBot m)) (progCode (DupocBot k)) (progCode (DupocBot m)) (actCode .D) := by
  refine (dich_DupocBot_twoBudgets k m).2 ?_
  unfold DupocHinge
  refine oppSelf_guard_not_found_of_long .C (le_trans h ?_)
  rw [progCode_DupocBot_search m]
  exact size_le_size_canonical_pSearch _ _ _ _

end dupoc

/-! ### 4. CupodBot at two budgets: the transposed picture -/

section cupod

/-- The hinge of the pair `(CupodBot k, CupodBot m)`: `CupodBot k` finds "`CupodBot m` plays D against me". -/
def CupodHinge (k m : ℕ) : Prop :=
  LenBox TAct k (guardCode (templateCode phiCu) (progCode (CupodBot k)) (progCode (CupodBot m)))

/-- **The dichotomy for CupodBot, at every pair of budgets**: found ⇒ `(D, D)`, not found ⇒ `(C, C)`. -/
theorem dich_CupodBot_twoBudgets (k m : ℕ) :
    (CupodHinge k m →
      EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) (actCode .D)) ∧
    (¬ CupodHinge k m →
      EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) (actCode .C)) := by
  constructor
  · intro hH
    refine ⟨cupod_D_of_found hH, ?_⟩
    obtain ⟨N, hN⟩ := opp_plays_of_found .D (properPlayer_CupodBot k) (properPlayer_CupodBot m) hH
    by_cases hB : LenBox TAct m (guardCode (templateCode phiCu) (progCode (CupodBot m)) (progCode (CupodBot k)))
    · exact cupod_D_of_found hB
    · have e : (actCode PD.Action.D : ℕ) = 0 := EvalGraph.unique' hN (cupod_C_of_not_found hB)
      simp [actCode] at e
  · intro hH
    have hA := cupod_C_of_not_found hH
    exact ⟨hA, cupod_C_of_probe m (properPlayer_CupodBot k) hA⟩

/-- **The far-apart regime for CupodBot: `(C, C)` whenever `k ≤ size m`**, at every `k`. -/
theorem far_CupodBot_twoBudgets (k m : ℕ) (h : k ≤ Nat.size m) :
    EvalGraph 2 (progCode (CupodBot k)) (progCode (CupodBot m)) (progCode (CupodBot k)) (actCode .C) ∧
    EvalGraph 2 (progCode (CupodBot m)) (progCode (CupodBot k)) (progCode (CupodBot m)) (actCode .C) := by
  refine (dich_CupodBot_twoBudgets k m).2 ?_
  unfold CupodHinge
  refine oppSelf_guard_not_found_of_long .D (le_trans h ?_)
  rw [progCode_CupodBot m]
  exact size_le_size_canonical_pSearch _ _ _ _

end cupod

end ArithS
