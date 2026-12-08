import ArithS.Cells.NestedReduction
import ArithS.Cells.PrudentLoose
import ArithS.Cells.FlipCells

/-!
# ArithS.Cells.OffLadderReductions — the hinges of the floors OFF the 12-bot ladder reduce to bounded consistency

`Cells/ConReduction` and `Cells/NestedReduction` reduce every hinge of the nine floors of the 12-bot ladder to
literal bounded consistency (`hinge_con_reduction`). This module does the same for the nineteen floors outside the
ladder — all those with GuardianBot, WaryBot, JustBot and PrudentBot: 25 hinges (programme and status:
`docs/notes/BOUNDED_CONSISTENCY_ROADMAP.md`; the paper argument floor by floor:
`docs/notes/bounded_consistency_exploration/`). One direction only, as in `ConReduction`: a hinge found within `k`
yields a `TAct`-proof of `Con_TAct(k − C₀ − C₁·size k)` within `k + D₀ + D₁·size k + D₂·(size k)²`.

§1 is generic: the instance equation of a searcher's hinge against a described opponent, and the two shapes that
recur — an ATOM hinge "the opponent plays `c` against me" against a searcher whose `c` is its ELSE-play, and a
NEGATED-atom hinge "the opponent does not play `c` against me" against a searcher whose `c` is its THEN-play. In
both, the hinge sentence true in a model means the opponent's own guard was not found there.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

/-! ### 1. The generic kit -/

section generic

/-- **The instance equation of an engine searcher's hinge against a described opponent**: the guard the evaluator
consults is the `binNumeral k`-instance of the fixed formula `qF (template φ) ⟨the searcher⟩ opp`. -/
theorem hinge_SV_described_eq (φ : PD.Formula) (hφ : noSelfIdxF φ = true) (a : ℕ) (ha : a = 0 ∨ a = 1) (opp : DP)
    (L P : ℕ → PD.Prog) (hL : ∀ k : ℕ, progCode (L k) = SV (V := ℕ) (template φ) a k)
    (hP : ∀ k : ℕ, opp.val (V := ℕ) k = progCode (P k)) (k : ℕ) :
    guardCodeB (templateCode φ) (progCode (L k)) (progCode (P k)) k =
      (⌜(qF (template φ) (DP.ofSV (template φ) a ha) opp ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] :
        Sentence LAct)⌝ : ℕ) := by
  rw [hingeB φ _ _ _ hφ, hL, templateCode_eq_quote_template φ hφ, ← hP k]
  have e := guardCode_qF (V := ℕ) (template φ) (DP.ofSV (template φ) a ha) opp k
  rw [DP.ofSV_val] at e
  have hq : instB (⌜qF (template φ) (DP.ofSV (template φ) a ha) opp⌝ : ℕ) k =
      ⌜(qF (template φ) (DP.ofSV (template φ) a ha) opp ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] :
        Sentence LAct)⌝ := by
    have := quote_instB (V := ℕ) (qF (template φ) (DP.ofSV (template φ) a ha) opp) k
    rwa [natCast_nat] at this
  rw [← hq]
  exact e

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The negated-atom guard "the opponent does NOT play `c` against me" in a described frame. -/
theorem eval_qF_neg_plays (c : PD.Action) (me opp : DP) (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (qF (template (.neg (.plays .opp .self c))) me opp) ↔
      ¬ ∃ n, EvalGraph n (opp.val k) (me.val k) (opp.val k) (actCode c : V) :=
  eval_qT_neg_plays_opp_self c _ _ _ _ _ _ k rfl rfl

lemma lMap_swap_negPlays_C :
    Semiformula.lMap swap (template (.neg (.plays .opp .self .C)) : Semisentence LAct 6) =
      template (.neg (.plays .opp .self .D)) := lMap_swap_template _ rfl
lemma lMap_swap_negPlays_D :
    Semiformula.lMap swap (template (.neg (.plays .opp .self .D)) : Semisentence LAct 6) =
      template (.neg (.plays .opp .self .C)) := lMap_swap_template _ rfl

end generic

/-- **An ATOM hinge against a searcher whose `c` is its ELSE-play.** The hinge "the opponent plays `c` against me",
the opponent the engine searcher `SV g a` with then-action `a ≠ c`: true in a model, it means the opponent's guard
`g` was not found there — which a short proof of `⊥` forbids. -/
theorem hinge_con_reduction_atom_vs_SV (c : PD.Action) (me : DP) (g : Semisentence LAct 6) (a : ℕ)
    (ha : a = 0 ∨ a = 1) (hca : actCode c ≠ a) (H : ℕ → ℕ)
    (hH : ∀ k, H k = (⌜(qF (gP c) me (DP.ofSV g a ha) ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] :
      Sentence LAct)⌝ : ℕ)) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  refine hinge_con_reduction (qF (gP c) me (DP.ofSV g a ha))
    [qF g (DP.ofSV g a ha) me, Semiformula.lMap swap (qF g (DP.ofSV g a ha) me)] 0
    (fun M _ _ x _ hr ↦ ?_) (fun M _ _ x _ hr ↦ ?_) H hH
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨qF g (DP.ofSV g a ha) me, by simp, ?_⟩
    obtain ⟨n, hn⟩ := (eval_qF_plays c me (DP.ofSV g a ha) x).mp hr
    rw [DP.ofSV_val] at hn
    rw [← guardCode_qF, DP.ofSV_val]
    refine not_found_of_SV_play hn ?_
    rcases ha with rfl | rfl <;> cases c <;> simp [actCode] at hca ⊢
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨Semiformula.lMap swap (qF g (DP.ofSV g a ha) me), by simp, ?_⟩
    rw [eval_swappedReading, lMap_swap_qF, ← stdReadingV_eq_stdReading] at hr
    rw [lMap_swap_qF, ← guardCode_qF, DP.ofSV_tr_val]
    cases c
    · rw [lMap_swap_gP_C] at hr
      obtain ⟨n, hn⟩ := (eval_qF_plays .D me.tr (DP.ofSV g a ha).tr x).mp hr
      rw [DP.ofSV_tr_val] at hn
      refine not_found_of_SV_play hn ?_
      rcases ha with rfl | rfl <;> simp [actCode] at hca ⊢
    · rw [lMap_swap_gP_D] at hr
      obtain ⟨n, hn⟩ := (eval_qF_plays .C me.tr (DP.ofSV g a ha).tr x).mp hr
      rw [DP.ofSV_tr_val] at hn
      refine not_found_of_SV_play hn ?_
      rcases ha with rfl | rfl <;> simp [actCode] at hca ⊢

/-- **A NEGATED-atom hinge against a searcher whose `c` is its THEN-play.** The hinge "the opponent does not play
`c` against me", the opponent the engine searcher `SV g a` with then-action `a = c`: true in a model, it means the
opponent's guard `g` was not found there (found, it would play `c`). -/
theorem hinge_con_reduction_negAtom_vs_SV (c : PD.Action) (me : DP) (g : Semisentence LAct 6) (a : ℕ)
    (ha : a = 0 ∨ a = 1) (hca : actCode c = a) (H : ℕ → ℕ)
    (hH : ∀ k, H k = (⌜(qF (template (.neg (.plays .opp .self c))) me (DP.ofSV g a ha) ⇜
      ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ)) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  refine hinge_con_reduction (qF (template (.neg (.plays .opp .self c))) me (DP.ofSV g a ha))
    [qF g (DP.ofSV g a ha) me, Semiformula.lMap swap (qF g (DP.ofSV g a ha) me)] 0
    (fun M _ _ x _ hr ↦ ?_) (fun M _ _ x _ hr ↦ ?_) H hH
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨qF g (DP.ofSV g a ha) me, by simp, fun hf ↦ ?_⟩
    have hp := SV_then_qF g a (DP.ofSV g a ha) me x hf
    have hr' := (eval_qF_neg_plays c me (DP.ofSV g a ha) x).mp hr
    rw [DP.ofSV_val] at hp hr'
    refine hr' ⟨2, ?_⟩
    rw [hca]
    exact hp
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨Semiformula.lMap swap (qF g (DP.ofSV g a ha) me), by simp, fun hf ↦ ?_⟩
    rw [eval_swappedReading, lMap_swap_qF, ← stdReadingV_eq_stdReading] at hr
    rw [lMap_swap_qF] at hf
    have hp := SV_then_qF (Semiformula.lMap swap g) (1 - a) (DP.ofSV g a ha).tr me.tr x hf
    rw [DP.ofSV_tr_val] at hp
    cases c
    · rw [lMap_swap_negPlays_C] at hr
      have hr' := (eval_qF_neg_plays .D me.tr (DP.ofSV g a ha).tr x).mp hr
      rw [DP.ofSV_tr_val] at hr'
      refine hr' ⟨2, ?_⟩
      have h1 : (actCode .D : ℕ) = 1 - a := by rw [← hca]; rfl
      rw [h1]
      exact hp
    · rw [lMap_swap_negPlays_D] at hr
      have hr' := (eval_qF_neg_plays .C me.tr (DP.ofSV g a ha).tr x).mp hr
      rw [DP.ofSV_tr_val] at hr'
      refine hr' ⟨2, ?_⟩
      have h1 : (actCode .C : ℕ) = 1 - a := by rw [← hca]; rfl
      rw [h1]
      exact hp

/-! ### 2. GuardianBot -/

/-- GuardianBot as a described player: the engine searcher `SV gG 1` (`progCode_GuardianBot_SV`). -/
noncomputable abbrev dpG : DP := DP.ofSV gG 1 (Or.inr rfl)

/-- WaryBot as a described player: the engine searcher `SV gW 1` (`progCode_WaryBot_SV`). -/
noncomputable abbrev dpW : DP := DP.ofSV gW 1 (Or.inr rfl)

/-- **THE REDUCTION, GuardianBot × DupocBot** (the hinge is Dupoc's guard "Guardian cooperates with me"): Guardian
cooperates only through its else-branch, its guard "Dupoc defects against `.bot CooperateBot`" not found. -/
theorem hinge_reduces_to_bounded_consistency_DupocBot_vs_GuardianBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiDu) (progCode (DupocBot k)) (progCode (GuardianBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_atom_vs_SV .C (DP.ofSV (template phiDu) 0 (Or.inl rfl)) gG 1 (Or.inr rfl) (by decide) _
    (hinge_SV_described_eq phiDu rfl 0 (Or.inl rfl) dpG DupocBot GuardianBot progCode_DupocBot_SV
      (fun k ↦ by rw [DP.ofSV_val, progCode_GuardianBot_SV]))

/-- **THE REDUCTION, GuardianBot × CIMCIC** (the hinge is CIMCIC's guard against Guardian): Guardian cooperates
only through its else-branch. -/
theorem hinge_reduces_to_bounded_consistency_CIMCIC_vs_GuardianBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiC) (progCode (CIMCIC k)) (progCode (GuardianBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  refine hinge_con_reduction (rCi dpG) _ 0
    (fun M _ _ x _ hr ↦ rCi_refutes_std dpG (qF gG dpG dpCi) M x ?_ hr)
    (fun M _ _ x _ hr ↦ rCi_refutes_swap dpG (qF gG dpG dpCi) M x ?_ hr)
    _ (hinge_CIMCIC_described_eq dpG GuardianBot (fun k ↦ by rw [DP.ofSV_val, progCode_GuardianBot_SV]))
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    rintro ⟨n, hn⟩
    rw [← guardCode_qF, DP.ofSV_val, dpCi_val]
    rw [DP.ofSV_val] at hn
    exact not_found_of_SV_play hn (by simp)
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    rintro ⟨n, hn⟩
    rw [lMap_swap_qF, ← guardCode_qF, DP.ofSV_tr_val, dpCi_tr_val]
    rw [DP.ofSV_tr_val] at hn
    exact not_found_of_SV_play hn (by simp)

/-! ### 3. WaryBot × DupocBot: both hinges -/

/-- **THE REDUCTION, the OUTER hinge of WaryBot × DupocBot** (Wary's guard "Dupoc does not cooperate with me"):
true, it means Dupoc's guard against Wary was not found. -/
theorem hinge_reduces_to_bounded_consistency_WaryBot_vs_DupocBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiW) (progCode (WaryBot k)) (progCode (DupocBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_negAtom_vs_SV .C (DP.ofSV (template phiW) 1 (Or.inr rfl)) gDu 0 (Or.inl rfl) rfl _
    (hinge_SV_described_eq phiW rfl 1 (Or.inr rfl) (DP.ofSV gDu 0 (Or.inl rfl)) WaryBot DupocBot
      progCode_WaryBot_SV (fun k ↦ by rw [DP.ofSV_val, progCode_DupocBot_SV]))

/-- **THE REDUCTION, the INNER hinge of WaryBot × DupocBot** (Dupoc's guard "Wary cooperates with me"): Wary
cooperates only through its else-branch. -/
theorem hinge_reduces_to_bounded_consistency_DupocBot_vs_WaryBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiDu) (progCode (DupocBot k)) (progCode (WaryBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_atom_vs_SV .C (DP.ofSV (template phiDu) 0 (Or.inl rfl)) gW 1 (Or.inr rfl) (by decide) _
    (hinge_SV_described_eq phiDu rfl 0 (Or.inl rfl) dpW DupocBot WaryBot progCode_DupocBot_SV
      (fun k ↦ by rw [DP.ofSV_val, progCode_WaryBot_SV]))

/-! ### 4. JustBot: the stored snapshot guard

`JustBot k` is the simple member `sJc .C` (`progCode_JustBot_sJ`); its guard "the opponent cooperates with the
frozen `.bot (DupocBot k)`" is the stored template `gSnap (gP .C) 0`, in a described frame the formula
`worldC.qJ` of `Cells/JustEngine`. -/

/-- **The instance equation of Just's hinge against a described opponent.** -/
theorem hinge_JustBot_described_eq (opp : DP) (P : ℕ → PD.Prog) (hP : ∀ k : ℕ, opp.val (V := ℕ) k = progCode (P k))
    (k : ℕ) :
    guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (P k)) k =
      (⌜(worldC.qJ worldC.J opp ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  rw [hingeB (phiJ k), ← guardCodeB_templateCodeAt (phiJ k) _ _ k]
  have hT : templateCodeAt (phiJ k) k = ⌜gSnap (gP .C) (actCode .C)⌝ := by
    unfold templateCodeAt; rw [templateAt_phiJ]
  rw [hT, ← worldC_J_nat k, ← hP k]
  have e := guardCodeB_qF13 (V := ℕ) (gSnap (gP .C) (actCode .C)) (isSemiformula7_gSnap_C ℕ) worldC.J opp k
  have hq : instB (⌜worldC.qJ worldC.J opp⌝ : ℕ) k =
      ⌜(worldC.qJ worldC.J opp ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ := by
    have := quote_instB (V := ℕ) (worldC.qJ worldC.J opp) k
    rwa [natCast_nat] at this
  rw [← hq]
  simp only [natCast_nat] at e
  exact e

/-- **Just's hinge against a searcher that cooperates only through its ELSE-branch** (then-action `D`): true in a
model, it means the opponent's guard against the frozen snapshot was not found there. -/
theorem hinge_con_reduction_Just_vs_SV (g : Semisentence LAct 6) (a : ℕ) (ha : a = 0 ∨ a = 1) (ha1 : a = 1)
    (H : ℕ → ℕ)
    (hH : ∀ k, H k = (⌜(worldC.qJ worldC.J (DP.ofSV g a ha) ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] :
      Sentence LAct)⌝ : ℕ)) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  subst ha1
  refine hinge_con_reduction (worldC.qJ worldC.J (DP.ofSV g 1 ha))
    [qF g (DP.ofSV g 1 ha) worldC.B, Semiformula.lMap swap (qF g (DP.ofSV g 1 ha) worldC.B)] 0
    (fun M _ _ x _ hr ↦ ?_) (fun M _ _ x _ hr ↦ ?_) H hH
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨qF g (DP.ofSV g 1 ha) worldC.B, by simp, ?_⟩
    obtain ⟨n, hn⟩ := (worldC.eval_qJ worldC.J (DP.ofSV g 1 ha) x).mp hr
    rw [DP.ofSV_val] at hn
    rw [← guardCode_qF, DP.ofSV_val]
    refine not_found_of_SV_play hn ?_
    show ((actCode .C : ℕ) : M) ≠ ((1 : ℕ) : M)
    simp [actCode]
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨Semiformula.lMap swap (qF g (DP.ofSV g 1 ha) worldC.B), by simp, ?_⟩
    rw [eval_swappedReading, swap_qJ, ← stdReadingV_eq_stdReading] at hr
    obtain ⟨n, hn⟩ := (worldD.eval_qJ worldC.J.tr (DP.ofSV g 1 ha).tr x).mp hr
    rw [DP.ofSV_tr_val] at hn
    rw [lMap_swap_qF, ← guardCode_qF, DP.ofSV_tr_val]
    refine not_found_of_SV_play hn ?_
    show ((actCode .D : ℕ) : M) ≠ ((1 - 1 : ℕ) : M)
    simp [actCode]

/-- **Just's hinge against a simple member that cooperates only through its ELSE-branch** (the troll). -/
theorem hinge_con_reduction_Just_vs_SM (s : Tau.SM) (hs : s.a = 1)
    (hg : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], IsSemiformula LAct 7 ((⌜s.g⌝ : ℕ) : V))
    (hgT : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      IsSemiformula LAct 7 ((⌜Semiformula.lMap swap s.g⌝ : ℕ) : V))
    (H : ℕ → ℕ)
    (hH : ∀ k, H k = (⌜(worldC.qJ worldC.J (DP.ofSM s) ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] :
      Sentence LAct)⌝ : ℕ)) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  refine hinge_con_reduction (worldC.qJ worldC.J (DP.ofSM s))
    [qF13 s.g (DP.ofSM s) worldC.B, Semiformula.lMap swap (qF13 s.g (DP.ofSM s) worldC.B)] 0
    (fun M _ _ x _ hr ↦ ?_) (fun M _ _ x _ hr ↦ ?_) H hH
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨qF13 s.g (DP.ofSM s) worldC.B, by simp, ?_⟩
    obtain ⟨n, hn⟩ := (worldC.eval_qJ worldC.J (DP.ofSM s) x).mp hr
    rw [DP.ofSM_val] at hn
    rw [← guardCodeB_qF13 s.g (hg M) (DP.ofSM s) worldC.B x, DP.ofSM_val]
    refine Tau.SM.not_found_of_play s hn ?_
    rw [hs]
    show ((actCode .C : ℕ) : M) ≠ ((1 : ℕ) : M)
    simp [actCode]
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨Semiformula.lMap swap (qF13 s.g (DP.ofSM s) worldC.B), by simp, ?_⟩
    rw [eval_swappedReading, swap_qJ, ← stdReadingV_eq_stdReading] at hr
    obtain ⟨n, hn⟩ := (worldD.eval_qJ worldC.J.tr (DP.ofSM s).tr x).mp hr
    rw [DP.ofSM_tr_val] at hn
    rw [lMap_swap_qF13, ← guardCodeB_qF13 (Semiformula.lMap swap s.g) (hgT M) (DP.ofSM s).tr worldC.B.tr x,
      DP.ofSM_tr_val]
    refine Tau.SM.not_found_of_play s.tr hn ?_
    rw [Tau.SM.tr_a, hs]
    show ((actCode .D : ℕ) : M) ≠ ((1 - 1 : ℕ) : M)
    simp [actCode]

/-- **An ATOM hinge against a simple member whose `c` is its ELSE-play.** -/
theorem hinge_con_reduction_atom_vs_SM (c : PD.Action) (me : DP) (s : Tau.SM) (hcs : actCode c ≠ s.a)
    (hg : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], IsSemiformula LAct 7 ((⌜s.g⌝ : ℕ) : V))
    (hgT : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      IsSemiformula LAct 7 ((⌜Semiformula.lMap swap s.g⌝ : ℕ) : V))
    (H : ℕ → ℕ)
    (hH : ∀ k, H k = (⌜(qF (gP c) me (DP.ofSM s) ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ)) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  have hsa := s.ha
  refine hinge_con_reduction (qF (gP c) me (DP.ofSM s))
    [qF13 s.g (DP.ofSM s) me, Semiformula.lMap swap (qF13 s.g (DP.ofSM s) me)] 0
    (fun M _ _ x _ hr ↦ ?_) (fun M _ _ x _ hr ↦ ?_) H hH
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨qF13 s.g (DP.ofSM s) me, by simp, ?_⟩
    obtain ⟨n, hn⟩ := (eval_qF_plays c me (DP.ofSM s) x).mp hr
    rw [DP.ofSM_val] at hn
    rw [← guardCodeB_qF13 s.g (hg M) (DP.ofSM s) me x, DP.ofSM_val]
    refine Tau.SM.not_found_of_play s hn ?_
    rcases hsa with h0 | h1
    · rw [h0] at hcs ⊢; cases c <;> simp [actCode] at hcs ⊢
    · rw [h1] at hcs ⊢; cases c <;> simp [actCode] at hcs ⊢
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨Semiformula.lMap swap (qF13 s.g (DP.ofSM s) me), by simp, ?_⟩
    rw [eval_swappedReading, lMap_swap_qF, ← stdReadingV_eq_stdReading] at hr
    rw [lMap_swap_qF13, ← guardCodeB_qF13 (Semiformula.lMap swap s.g) (hgT M) (DP.ofSM s).tr me.tr x, DP.ofSM_tr_val]
    cases c
    · rw [lMap_swap_gP_C] at hr
      obtain ⟨n, hn⟩ := (eval_qF_plays .D me.tr (DP.ofSM s).tr x).mp hr
      rw [DP.ofSM_tr_val] at hn
      refine Tau.SM.not_found_of_play s.tr hn ?_
      rw [Tau.SM.tr_a]
      rcases hsa with h0 | h1
      · rw [h0] at hcs; simp [actCode] at hcs
      · rw [h1]; simp [actCode]
    · rw [lMap_swap_gP_D] at hr
      obtain ⟨n, hn⟩ := (eval_qF_plays .C me.tr (DP.ofSM s).tr x).mp hr
      rw [DP.ofSM_tr_val] at hn
      refine Tau.SM.not_found_of_play s.tr hn ?_
      rw [Tau.SM.tr_a]
      rcases hsa with h0 | h1
      · rw [h0]; simp [actCode]
      · rw [h1] at hcs; simp [actCode] at hcs

/-- **A NEGATED-atom hinge against a simple member whose `c` is its THEN-play.** -/
theorem hinge_con_reduction_negAtom_vs_SM (c : PD.Action) (me : DP) (s : Tau.SM) (hcs : actCode c = s.a)
    (hg : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], IsSemiformula LAct 7 ((⌜s.g⌝ : ℕ) : V))
    (hgT : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      IsSemiformula LAct 7 ((⌜Semiformula.lMap swap s.g⌝ : ℕ) : V))
    (H : ℕ → ℕ)
    (hH : ∀ k, H k = (⌜(qF (template (.neg (.plays .opp .self c))) me (DP.ofSM s) ⇜
      ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ)) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  refine hinge_con_reduction (qF (template (.neg (.plays .opp .self c))) me (DP.ofSM s))
    [qF13 s.g (DP.ofSM s) me, Semiformula.lMap swap (qF13 s.g (DP.ofSM s) me)] 0
    (fun M _ _ x _ hr ↦ ?_) (fun M _ _ x _ hr ↦ ?_) H hH
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨qF13 s.g (DP.ofSM s) me, by simp, fun hf ↦ ?_⟩
    rw [← guardCodeB_qF13 s.g (hg M) (DP.ofSM s) me x] at hf
    have hp := Tau.SM.then_V s x _ _ hf
    have hr' := (eval_qF_neg_plays c me (DP.ofSM s) x).mp hr
    rw [DP.ofSM_val] at hp hr'
    refine hr' ⟨2, ?_⟩
    rw [hcs]
    exact hp
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨Semiformula.lMap swap (qF13 s.g (DP.ofSM s) me), by simp, fun hf ↦ ?_⟩
    rw [eval_swappedReading, lMap_swap_qF, ← stdReadingV_eq_stdReading] at hr
    rw [lMap_swap_qF13, ← guardCodeB_qF13 (Semiformula.lMap swap s.g) (hgT M) (DP.ofSM s).tr me.tr x] at hf
    rw [DP.ofSM_tr_val] at hf
    have hp := Tau.SM.then_V s.tr x _ _ hf
    rw [Tau.SM.tr_a] at hp
    cases c
    · rw [lMap_swap_negPlays_C] at hr
      have hr' := (eval_qF_neg_plays .D me.tr (DP.ofSM s).tr x).mp hr
      rw [DP.ofSM_tr_val] at hr'
      refine hr' ⟨2, ?_⟩
      have h1 : (actCode .D : ℕ) = 1 - s.a := by rw [← hcs]; rfl
      rw [h1]
      exact hp
    · rw [lMap_swap_negPlays_D] at hr
      have hr' := (eval_qF_neg_plays .C me.tr (DP.ofSM s).tr x).mp hr
      rw [DP.ofSM_tr_val] at hr'
      refine hr' ⟨2, ?_⟩
      have h1 : (actCode .C : ℕ) = 1 - s.a := by rw [← hcs]; rfl
      rw [h1]
      exact hp

/-- The transposed snapshot template is a seven-variable formula. -/
theorem isSemiformula7_gSnap_C_swap (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    IsSemiformula LAct 7 ((⌜Semiformula.lMap swap (sJc .C).g⌝ : ℕ) : V) := by
  rw [show (sJc .C).g = gSnap (gP .C) (actCode .C) from rfl, lMap_swap_gSnap _ _ (Tau.actCode_zero_or_one .C),
    lMap_swap_gP_C]
  exact isSemiformula7_gSnap_D V

/-- **THE REDUCTION, GuardianBot × JustBot** (the hinge is Just's guard "Guardian cooperates with my snapshot"). -/
theorem hinge_reduces_to_bounded_consistency_JustBot_vs_GuardianBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (GuardianBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Just_vs_SV gG 1 (Or.inr rfl) rfl _
    (hinge_JustBot_described_eq dpG GuardianBot (fun k ↦ by rw [DP.ofSV_val, progCode_GuardianBot_SV]))

/-- **THE REDUCTION, the hinge of WaryBot × JustBot that is Just's guard** ("Wary cooperates with my snapshot"). -/
theorem hinge_reduces_to_bounded_consistency_JustBot_vs_WaryBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (WaryBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Just_vs_SV gW 1 (Or.inr rfl) rfl _
    (hinge_JustBot_described_eq dpW WaryBot (fun k ↦ by rw [DP.ofSV_val, progCode_WaryBot_SV]))

/-- **THE REDUCTION, the hinge of JustBot × CupodBot that is Just's guard** ("Cupod cooperates with my snapshot"). -/
theorem hinge_reduces_to_bounded_consistency_JustBot_vs_CupodBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (CupodBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Just_vs_SV gCu 1 (Or.inr rfl) rfl _
    (hinge_JustBot_described_eq (DP.ofSV gCu 1 (Or.inr rfl)) CupodBot
      (fun k ↦ by rw [DP.ofSV_val, progCode_CupodBot_SV]))

/-- **THE REDUCTION, JustBot × CupodTrollBot** (the troll cooperates only through its else-branch). -/
theorem hinge_reduces_to_bounded_consistency_JustBot_vs_CupodTrollBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (CupodTrollBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Just_vs_SM (sTc .D) rfl isSemiformula7_gEq_D
    (fun V _ _ ↦ by
      rw [show (sTc .D).g = gEq (gP .D) (actCode .D) from rfl, lMap_swap_gEq _ _ (Tau.actCode_zero_or_one .D),
        lMap_swap_gP_D]
      exact isSemiformula7_gEq_C V)
    _ (hinge_JustBot_described_eq (DP.ofSM (sTc .D)) CupodTrollBot
      (fun k ↦ by rw [DP.ofSM_val]; exact (progCode_CupodTrollBot_sT k).symm))

/-- **THE REDUCTION, the hinge of JustBot × CupodBot that is Cupod's guard** ("Just defects against me"): Just
defects only through its else-branch. -/
theorem hinge_reduces_to_bounded_consistency_CupodBot_vs_JustBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiCu) (progCode (CupodBot k)) (progCode (JustBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_atom_vs_SM .D (DP.ofSV (template phiCu) 1 (Or.inr rfl)) (sJc .C) (by decide)
    isSemiformula7_gSnap_C isSemiformula7_gSnap_C_swap _
    (hinge_SV_described_eq phiCu rfl 1 (Or.inr rfl) (DP.ofSM (sJc .C)) CupodBot JustBot progCode_CupodBot_SV
      (fun k ↦ worldC_J_nat k))

/-- **THE REDUCTION, the hinge of WaryBot × JustBot that is Wary's guard** ("Just does not cooperate with me"):
found, Just's guard would make it cooperate. -/
theorem hinge_reduces_to_bounded_consistency_WaryBot_vs_JustBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiW) (progCode (WaryBot k)) (progCode (JustBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_negAtom_vs_SM .C (DP.ofSV (template phiW) 1 (Or.inr rfl)) (sJc .C) rfl
    isSemiformula7_gSnap_C isSemiformula7_gSnap_C_swap _
    (hinge_SV_described_eq phiW rfl 1 (Or.inr rfl) (DP.ofSM (sJc .C)) WaryBot JustBot progCode_WaryBot_SV
      (fun k ↦ worldC_J_nat k))

/-! ### 5. JustBot against a closed prober (DBot, EBot)

The opponent cooperates with the frozen snapshot only if the snapshot does NOT cooperate with `.bot DefectBot`,
i.e. only if the snapshot's guard there — Dupoc's guard in the frame `(snapshot, .bot DefectBot)` — was not found. -/

section justClosed

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `not_found_of_SV_play` in an arbitrary frame: the engine searcher, RUN as a program in the frame `(me, opp)`,
played something other than its then-constant, so its guard in that frame was not found. -/
theorem not_found_of_SV_play_in {g : Semisentence LAct 6} {a : ℕ} {x me opp r n : V}
    (h : EvalGraph n me opp (SV g a x) r) (hr : r ≠ (a : V)) :
    ¬ LenBox TAct x (guardCode (⌜g⌝ : V) me opp) := by
  obtain ⟨n', rfl, _⟩ := EvalGraph.case_iff.mp h
  change EvalGraph (n' + 1) me opp (pSearch x (⌜g⌝ : V) (pConst (a : V)) (pConst ((1 - a : ℕ) : V))) r at h
  rcases (EvalGraph.search_iff₆ (isSemiformula_quote₆ g)).mp h with ⟨_, hp⟩ | ⟨hn, _⟩
  · obtain ⟨m, rfl, _⟩ := EvalGraph.case_iff.mp hp
    exact absurd (EvalGraph.const_iff.mp hp) hr
  · exact hn

/-- The same for the bot-wrapped searcher (the frozen snapshot). -/
theorem not_found_of_botSV_play_in {g : Semisentence LAct 6} {a : ℕ} {x me opp r n : V}
    (h : EvalGraph n me opp (pBot (SV g a x)) r) (hr : r ≠ (a : V)) :
    ¬ LenBox TAct x (guardCode (⌜g⌝ : V) me opp) := by
  obtain ⟨n', rfl, _⟩ := EvalGraph.case_iff.mp h
  rw [EvalGraph.bot_iff] at h
  exact not_found_of_SV_play_in h hr

end justClosed

/-- **Just's hinge against a closed program `P` that cooperates only with an opponent NOT cooperating with
`.bot DefectBot`** (`hstd`; `hswap` is the same fact for the transposed program). -/
theorem hinge_con_reduction_Just_vs_closed (P : ℕ)
    (hstd : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y n : M), EvalGraph n (P : M) y (P : M) 0 →
      ∃ m r : M, EvalGraph m y (pBot (pConst 1)) y r ∧ r ≠ 0)
    (hswap : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (y n : M),
      EvalGraph n (transposeCode (P : M)) y (transposeCode (P : M)) 1 →
      ∃ m r : M, EvalGraph m y (pBot (pConst 0)) y r ∧ r ≠ 1)
    (H : ℕ → ℕ)
    (hH : ∀ k, H k = (⌜(worldC.qJ worldC.J (DP.ofClosed P) ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] :
      Sentence LAct)⌝ : ℕ)) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  refine hinge_con_reduction (worldC.qJ worldC.J (DP.ofClosed P))
    [qF (gP .C) worldC.B dpBD, Semiformula.lMap swap (qF (gP .C) worldC.B dpBD)] 0
    (fun M _ _ x _ hr ↦ ?_) (fun M _ _ x _ hr ↦ ?_) H hH
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨qF (gP .C) worldC.B dpBD, by simp, ?_⟩
    obtain ⟨n, hn⟩ := (worldC.eval_qJ worldC.J (DP.ofClosed P) x).mp hr
    rw [DP.ofClosed_val, worldC.hB M x] at hn
    have hn' : EvalGraph n (P : M) (pBot (SV (gP .C) (actCode .C) x)) (P : M) ((actCode .C : ℕ) : M) := hn
    rw [actCode_C_cast] at hn'
    obtain ⟨m, r, hm, hr0⟩ := hstd M _ n hn'
    rw [← guardCode_qF, worldC.hB M x, dpBD_val]
    refine not_found_of_botSV_play_in hm ?_
    show r ≠ ((actCode .C : ℕ) : M)
    simpa [actCode] using hr0
  · have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
    refine ⟨Semiformula.lMap swap (qF (gP .C) worldC.B dpBD), by simp, ?_⟩
    rw [eval_swappedReading, swap_qJ, ← stdReadingV_eq_stdReading] at hr
    obtain ⟨n, hn⟩ := (worldD.eval_qJ worldC.J.tr (DP.ofClosed P).tr x).mp hr
    rw [DP.ofClosed_tr_val, worldD.hB M x] at hn
    have hn' : EvalGraph n (transposeCode (P : M)) (pBot (SV (gP .D) (actCode .D) x)) (transposeCode (P : M))
        ((actCode .D : ℕ) : M) := hn
    rw [actCode_D_cast] at hn'
    obtain ⟨m, r, hm, hr1⟩ := hswap M _ n hn'
    rw [lMap_swap_qF, lMap_swap_gP_C, ← guardCode_qF, dpBD_tr_val]
    have hB : worldC.B.tr.val x = pBot (SV (gP .D) (actCode .D) x) := worldD.hB M x
    rw [hB]
    refine not_found_of_botSV_play_in hm ?_
    show r ≠ ((actCode .D : ℕ) : M)
    simpa [actCode] using hr1

/-- **THE REDUCTION, JustBot × DBot.** -/
theorem hinge_reduces_to_bounded_consistency_JustBot_vs_DBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode DBot) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Just_vs_closed (progCode DBot)
    (fun M _ _ y n h ↦ by rw [cast_DBot] at h; exact probe_of_dbot_C_V h)
    (fun M _ _ y n h ↦ by rw [cast_DBot, transposeCode_DBotV] at h; exact probe_of_dbotT_D_V h)
    _ (hinge_JustBot_described_eq (DP.ofClosed (progCode DBot)) (fun _ ↦ DBot)
      (fun k ↦ by rw [DP.ofClosed_val, natCast_nat]))

/-- **THE REDUCTION, JustBot × EBot** (EBot's cooperation passes its first rung, DBot's probe). -/
theorem hinge_reduces_to_bounded_consistency_JustBot_vs_EBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode EBot) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Just_vs_closed (progCode EBot)
    (fun M _ _ y n h ↦ by rw [cast_EBot] at h; exact probe_of_ebot_C_V h)
    (fun M _ _ y n h ↦ by rw [cast_EBot, transposeCode_EBotV] at h; exact probe_of_ebotT_D_V h)
    _ (hinge_JustBot_described_eq (DP.ofClosed (progCode EBot)) (fun _ ↦ EBot)
      (fun k ↦ by rw [DP.ofClosed_val, natCast_nat]))

/-! ### 6. PrudentBot: the prudence guard

`PrudentBot k` cooperates only if BOTH its guards are found: the outer one "the opponent cooperates with me" and
the prudence one "the opponent defects against `.bot DefectBot`". When the opponent's defection there is an
ELSE-play, the prudence sentence true in a model means the opponent's guard against `.bot DefectBot` was not found:
it reduces to bounded consistency. A hinge that makes Prudent cooperate (by soundness) therefore reduces too.

Prudent's description holds above the standard threshold `KP` only (`Cells/PrudentMirror` §2), so these reductions
go through `tact_imp_conBelow` + `con_reduction_of` with the instance equation taken above `KP`, not through
`hinge_con_reduction`. -/

/-- Prudent cooperating means its prudence guard was found (determinism: two nested search nodes). -/
theorem prudence_found_of_prudent_C {k N y : ℕ}
    (h : EvalGraph N (progCode (PrudentBot k)) y (progCode (PrudentBot k)) 0) :
    LenBox TAct k (guardCode (templateCode phiPi) (progCode (PrudentBot k)) y) := by
  rw [progCode_PrudentBot_search] at h ⊢
  obtain ⟨_, N', hin⟩ := found_of_search_play phiPo h (by decide)
  exact (found_of_search_play phiPi hin (by decide)).1

/-- **The prudence sentence against a searcher that defects only through its ELSE-branch** (then-action `C`)
reduces to bounded consistency: "`SV g 0 k` plays D against `.bot DefectBot`", true in a model, means its guard
there was not found. -/
theorem prudence_con_reduction_vs_SV (g : Semisentence LAct 6) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k m : ℕ, k₀ < k →
      LenBox TAct m (⌜(qPiS g 0 ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) →
      LenBox TAct (m + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨k₀, C₀, C₁, hq⟩ := tact_imp_conBelow (qPiS g 0)
    [qF g (DP.ofSV g 0 (Or.inl rfl)) dpBD, Semiformula.lMap swap (qF g (DP.ofSV g 0 (Or.inl rfl)) dpBD)] 0
    (fun M _ _ x _ hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      refine ⟨qF g (DP.ofSV g 0 (Or.inl rfl)) dpBD, by simp, ?_⟩
      obtain ⟨n, hn⟩ := (eval_qPiS_iff_V g 0 (Or.inl rfl) x).mp hr
      rw [← guardCode_qF, DP.ofSV_val, dpBD_val]
      exact not_found_of_SV_play hn (by simp))
    (fun M _ _ x _ hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      refine ⟨Semiformula.lMap swap (qF g (DP.ofSV g 0 (Or.inl rfl)) dpBD), by simp, ?_⟩
      obtain ⟨n, hn⟩ := (eval_qPiS_swap_iff_V g 0 (Or.inl rfl) x).mp hr
      rw [lMap_swap_qF, ← guardCode_qF, DP.ofSV_tr_val, dpBD_tr_val]
      exact not_found_of_SV_play hn (by simp))
  obtain ⟨D₀, D₁, D₂, h⟩ := con_reduction_of (qPiS g 0) hq
  exact ⟨k₀, C₀, C₁, D₀, D₁, D₂, h⟩

/-- **A hinge that makes Prudent's prudence guard against `SV g 0` found reduces to bounded consistency.** `hchain`
is the soundness chain of the floor (hinge found ⇒ … ⇒ Prudent cooperates ⇒ its prudence guard was found). -/
theorem hinge_con_reduction_of_prudence_vs_SV (g : Semisentence LAct 6) (L : ℕ → PD.Prog)
    (hL : ∀ k : ℕ, progCode (L k) = SV (V := ℕ) g 0 k) (H : ℕ → ℕ)
    (hchain : ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct k (guardCode (templateCode phiPi) (progCode (PrudentBot k)) (progCode (L k)))) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k → LenBox TAct k (H k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨k₁, C₀, C₁, D₀, D₁, D₂, red⟩ := prudence_con_reduction_vs_SV g
  obtain ⟨k₀, hc⟩ := hchain
  refine ⟨k₀ + k₁ + KP, C₀, C₁, D₀, D₁, D₂, fun k hk hA ↦ red k k (by omega) ?_⟩
  have hPi := hc k (by omega) hA
  rw [progCode_PrudentBot, hL, templateCode_phiPi, ← PrudentV_nat,
    guardCode_PiS g 0 (Or.inl rfl) (k := k)
      (by rw [natCast_nat]; exact le_def.mpr (Nat.eq_or_lt_of_le (by omega)))] at hPi
  have hq := quote_instB (V := ℕ) (qPiS g 0) k
  rw [natCast_nat] at hq
  rw [hq] at hPi
  exact hPi

/-- **THE REDUCTION, PrudentBot × DupocBot** (the hinge is Prudent's outer guard "Dupoc cooperates with me"): found,
Dupoc cooperates, so Dupoc's guard was found, so Prudent cooperates, so its prudence guard "Dupoc defects against
`.bot DefectBot`" was found — and Dupoc defects there only through its else-branch. -/
theorem hinge_reduces_to_bounded_consistency_PrudentBot_vs_DupocBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (DupocBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  refine hinge_con_reduction_of_prudence_vs_SV gDu DupocBot progCode_DupocBot_SV _ ?_
  obtain ⟨k₀, hd⟩ := dich_PrudentBot_vs_DupocBot
  exact ⟨k₀, fun k hk hA ↦ prudence_found_of_prudent_C ((hd k hk).2 hA).1⟩

/-- **THE REDUCTION, CIMCIC × PrudentBot** (the hinge is Prudent's outer guard "CIMCIC cooperates with me"): found,
CIMCIC cooperates, so its guard was found, so Prudent cooperates with it, so the prudence guard "CIMCIC defects
against `.bot DefectBot`" was found — an else-play of CIMCIC. -/
theorem hinge_reduces_to_bounded_consistency_PrudentBot_vs_CIMCIC :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (CIMCIC k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  refine hinge_con_reduction_of_prudence_vs_SV templateC CIMCIC progCode_CIMCIC_SV _ ⟨0, fun k _ hA ↦ ?_⟩
  rw [hingeB phiPo] at hA
  obtain ⟨N, hCC⟩ := play_of_found_opp_self (properPlayer_PrudentBot k) (properPlayer_CIMCIC k) .C hA
  have hv : LenBox TAct k (guardCode (templateCode phiC) (progCode (CIMCIC k)) (progCode (PrudentBot k))) := by
    rw [progCode_CIMCIC_search] at hCC ⊢
    exact (found_of_search_play phiC hCC (by decide)).1
  obtain ⟨N', hPC⟩ := (play_of_found_cimcic k (properPlayer_PrudentBot k) hv).2
  exact prudence_found_of_prudent_C hPC

/-! ### 7. PrudentBot's OUTER guard against a searcher that cooperates only through its ELSE-branch

"`SV g 1 k` cooperates with Prudent", true in a model, means the searcher's guard against Prudent was not found
there. Prudent is described by `(TP, uP, wP)` above `KP`. -/

section prudentOuter

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Prudent's outer guard against the engine searcher `SV g a k`, as a fixed formula: "`SV g a k` plays C against
Prudent". -/
noncomputable def qPoS (g : Semisentence LAct 6) (a : ℕ) : Semisentence LAct 1 :=
  qT templateP1 TP uP wP (TS g a) (uS g a) (wS g a)

/-- The searcher's own guard in the frame `(SV g a k, Prudent k)`, as a fixed formula. -/
noncomputable def qSP (g : Semisentence LAct 6) (a : ℕ) : Semisentence LAct 1 :=
  qT g (TS g a) (uS g a) (wS g a) TP uP wP

theorem guardCode_PoS (g : Semisentence LAct 6) (a : ℕ) (ha : a = 0 ∨ a = 1) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜templateP1⌝ : V) (PrudentV k) (SV g a k) = instB (⌜qPoS g a⌝ : V) k :=
  guardCode_qT_eq_instB templateP1 k TP uP wP _ _ _ (hX_prudent hk) (hU_prudent hk) (hW_prudent hk)
    (hX_SV g a ha k) (hU_SV g a ha k) (hW_SV g a ha k)

theorem guardCode_SP (g : Semisentence LAct 6) (a : ℕ) (ha : a = 0 ∨ a = 1) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜g⌝ : V) (SV g a k) (PrudentV k) = instB (⌜qSP g a⌝ : V) k :=
  guardCode_qT_eq_instB g k _ _ _ TP uP wP (hX_SV g a ha k) (hU_SV g a ha k) (hW_SV g a ha k)
    (hX_prudent hk) (hU_prudent hk) (hW_prudent hk)

theorem guardCode_SP_swap (g : Semisentence LAct 6) (a : ℕ) (ha : a = 0 ∨ a = 1) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜Semiformula.lMap swap g⌝ : V) (SV (Semiformula.lMap swap g) (1 - a) k) (PrudentTV k) =
      instB (⌜Semiformula.lMap swap (qSP g a)⌝ : V) k := by
  have h := guardCode_qT_swap_eq_instB g k (TS g a) (uS g a) (wS g a) TP uP wP (hX_SV g a ha k) (hU_SV g a ha k)
    (hW_SV g a ha k) (hX_prudent hk) (hU_prudent hk) (hW_prudent hk)
  rw [transposeCode_SV g a ha, transposeCode_PrudentV] at h
  exact h

theorem eval_qPoS_iff_V (g : Semisentence LAct 6) (a : ℕ) (ha : a = 0 ∨ a = 1) {k : V} (hk : (KP : V) ≤ k) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (qPoS g a) ↔
      ∃ n, EvalGraph n (SV g a k) (PrudentV k) (SV g a k) 0 := by
  unfold qPoS templateP1 phiP1
  rw [eval_qT_iff, eval_template_plays_opp_self_V]
  simp only [Matrix.cons_val, actCode, Nat.cast_zero]
  rw [val_TP_V hk, revalue_val_uP_wP_V hk, desc_SV g a ha k]

theorem eval_qPoS_swap_iff_V (g : Semisentence LAct 6) (a : ℕ) (ha : a = 0 ∨ a = 1) {k : V} (hk : (KP : V) ≤ k) :
    Semiformula.Eval (s := swappedReading V) ![k] Empty.elim (qPoS g a) ↔
      ∃ n, EvalGraph n (SV (Semiformula.lMap swap g) (1 - a) k) (PrudentTV k)
        (SV (Semiformula.lMap swap g) (1 - a) k) 1 := by
  unfold qPoS
  rw [eval_qT_swap, lMap_swap_templateP1, lMap_swap_TP]
  unfold templateP1T
  rw [eval_qT_iff, eval_template_plays_opp_self_V]
  simp only [Matrix.cons_val, actCode, Nat.cast_one]
  have hP := revalue_val_uPT_wPT_V (V := V) hk
  unfold uPT wPT at hP
  rw [val_TP_V hk, hP, descT_SV g a ha k]

end prudentOuter

/-- **Prudent's outer hinge against a searcher with then-action `D`** reduces to bounded consistency. -/
theorem hinge_con_reduction_Po_vs_SV (g : Semisentence LAct 6) (L : ℕ → PD.Prog)
    (hL : ∀ k : ℕ, progCode (L k) = SV (V := ℕ) g 1 k) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (L k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨k₀, C₀, C₁, hq⟩ := tact_imp_conBelow (qPoS g 1) [qSP g 1, Semiformula.lMap swap (qSP g 1)] KP
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      refine ⟨qSP g 1, by simp, ?_⟩
      obtain ⟨n, hn⟩ := (eval_qPoS_iff_V g 1 (Or.inr rfl) hx).mp hr
      rw [← guardCode_SP g 1 (Or.inr rfl) hx]
      exact not_found_of_SV_play hn (by simp))
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      refine ⟨Semiformula.lMap swap (qSP g 1), by simp, ?_⟩
      obtain ⟨n, hn⟩ := (eval_qPoS_swap_iff_V g 1 (Or.inr rfl) hx).mp hr
      rw [← guardCode_SP_swap g 1 (Or.inr rfl) hx]
      exact not_found_of_SV_play hn (by simp))
  obtain ⟨D₀, D₁, D₂, red⟩ := con_reduction_of (qPoS g 1) hq
  refine ⟨k₀ + KP, C₀, C₁, D₀, D₁, D₂, fun k hk hA ↦ red k k (by omega) ?_⟩
  rw [hingeB phiPo, progCode_PrudentBot, hL, templateCode_eq_quote_template phiPo rfl] at hA
  have hA' : LenBox TAct k (guardCode (⌜templateP1⌝ : ℕ) (PrudentV (V := ℕ) k) (SV (V := ℕ) g 1 k)) := hA
  rw [guardCode_PoS g 1 (Or.inr rfl) (k := k)
    (by rw [natCast_nat]; exact le_def.mpr (Nat.eq_or_lt_of_le (by omega)))] at hA'
  have hq' := quote_instB (V := ℕ) (qPoS g 1) k
  rw [natCast_nat] at hq'
  rw [hq'] at hA'
  exact hA'

/-- **THE REDUCTION, Prudent's outer hinge against GuardianBot** ("Guardian cooperates with me"). -/
theorem hinge_reduces_to_bounded_consistency_PrudentBot_vs_GuardianBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (GuardianBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Po_vs_SV gG GuardianBot progCode_GuardianBot_SV

/-- **THE REDUCTION, Prudent's outer hinge against WaryBot.** -/
theorem hinge_reduces_to_bounded_consistency_PrudentBot_vs_WaryBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (WaryBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Po_vs_SV gW WaryBot progCode_WaryBot_SV

/-- **THE REDUCTION, Prudent's outer hinge against CupodBot.** -/
theorem hinge_reduces_to_bounded_consistency_PrudentBot_vs_CupodBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (CupodBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Po_vs_SV gCu CupodBot progCode_CupodBot_SV

/-- **THE REDUCTION, Prudent's outer hinge against DIMDID.** -/
theorem hinge_reduces_to_bounded_consistency_PrudentBot_vs_DIMDID :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (DIMDID k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_Po_vs_SV (gI .D) DIMDID progCode_DIMDID_SV

/-! ### 8. A searcher's hinge about PRUDENT's play

When a searcher's hinge sentence forces "Prudent does not cooperate with me", one of Prudent's two guards against
that searcher was not found (both found, Prudent cooperates). -/

section prudentPlay

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Prudent's search clause in any frame (fuel 3): both guards found ⇒ `C` (`prudent_search_V` at any opponent). -/
theorem prudent_C_of_found_V (k y : V)
    (h1 : LenBox TAct k (guardCode (⌜templateP1⌝ : V) (PrudentV k) y))
    (h2 : LenBox TAct k (guardCode (⌜templateP2⌝ : V) (PrudentV k) y)) :
    EvalGraph 3 (PrudentV k) y (PrudentV k) 0 := by
  have e0 : EvalGraph (0 + 1) (PrudentV k) y (pConst 0) (0 : V) := EvalGraph.const_iff.mpr rfl
  have e1 : EvalGraph (0 + 1 + 1) (PrudentV k) y (pSearch k (⌜templateP2⌝ : V) (pConst 0) (pConst 1)) 0 :=
    (EvalGraph.search_iff₆ (isSemiformula_quote₆ templateP2)).mpr (Or.inl ⟨h2, e0⟩)
  have e2 : EvalGraph (0 + 1 + 1 + 1) (PrudentV k) y
      (pSearch k (⌜templateP1⌝ : V) (pSearch k (⌜templateP2⌝ : V) (pConst 0) (pConst 1)) (pConst 1)) 0 :=
    (EvalGraph.search_iff₆ (isSemiformula_quote₆ templateP1)).mpr (Or.inl ⟨h1, e1⟩)
  rwa [show (0 : V) + 1 + 1 + 1 = 3 by norm_num] at e2

/-- The transposed searcher's clause in any frame (fuel 3): both guards found ⇒ `D`. -/
theorem prudentT_D_of_found_V (k y : V)
    (h1 : LenBox TAct k (guardCode (⌜templateP1T⌝ : V) (PrudentTV k) y))
    (h2 : LenBox TAct k (guardCode (⌜templateP2T⌝ : V) (PrudentTV k) y)) :
    EvalGraph 3 (PrudentTV k) y (PrudentTV k) 1 := by
  have e0 : EvalGraph (0 + 1) (PrudentTV k) y (pConst 1) (1 : V) := EvalGraph.const_iff.mpr rfl
  have e1 : EvalGraph (0 + 1 + 1) (PrudentTV k) y (pSearch k (⌜templateP2T⌝ : V) (pConst 1) (pConst 0)) 1 :=
    (EvalGraph.search_iff₆ (isSemiformula_quote₆ templateP2T)).mpr (Or.inl ⟨h2, e0⟩)
  have e2 : EvalGraph (0 + 1 + 1 + 1) (PrudentTV k) y
      (pSearch k (⌜templateP1T⌝ : V) (pSearch k (⌜templateP2T⌝ : V) (pConst 1) (pConst 0)) (pConst 0)) 1 :=
    (EvalGraph.search_iff₆ (isSemiformula_quote₆ templateP1T)).mpr (Or.inl ⟨h1, e1⟩)
  rwa [show (0 : V) + 1 + 1 + 1 = 3 by norm_num] at e2

theorem guardCode_PoS_swap (g : Semisentence LAct 6) (a : ℕ) (ha : a = 0 ∨ a = 1) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜templateP1T⌝ : V) (PrudentTV k) (SV (Semiformula.lMap swap g) (1 - a) k) =
      instB (⌜Semiformula.lMap swap (qPoS g a)⌝ : V) k := by
  have h := guardCode_qT_swap_eq_instB templateP1 k TP uP wP (TS g a) (uS g a) (wS g a) (hX_prudent hk)
    (hU_prudent hk) (hW_prudent hk) (hX_SV g a ha k) (hU_SV g a ha k) (hW_SV g a ha k)
  rw [lMap_swap_templateP1, transposeCode_PrudentV, transposeCode_SV g a ha] at h
  exact h

theorem guardCode_PiS_swap (g : Semisentence LAct 6) (a : ℕ) (ha : a = 0 ∨ a = 1) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜templateP2T⌝ : V) (PrudentTV k) (SV (Semiformula.lMap swap g) (1 - a) k) =
      instB (⌜Semiformula.lMap swap (qPiS g a)⌝ : V) k := by
  have h := guardCode_qT_swap_eq_instB templateP2 k TP uP wP (TS g a) (uS g a) (wS g a) (hX_prudent hk)
    (hU_prudent hk) (hW_prudent hk) (hX_SV g a ha k) (hU_SV g a ha k) (hW_SV g a ha k)
  rw [lMap_swap_templateP2, transposeCode_PrudentV, transposeCode_SV g a ha] at h
  exact h

/-- The description of Prudent as an opponent, standard reading (above `KP`). -/
lemma desc_prudent {k : V} (hk : (KP : V) ≤ k) :
    revalue (uP.val (s := stdReadingV V) ![] Empty.elim) (wP.val (s := stdReadingV V) ![] Empty.elim)
      (TP.val (s := stdReadingV V) ![k] Empty.elim) = PrudentV k := by
  rw [val_TP_V hk, revalue_val_uP_wP_V hk]

/-- The description of Prudent as an opponent, transposed (above `KP`). -/
lemma descT_prudent {k : V} (hk : (KP : V) ≤ k) :
    revalue ((Semiterm.lMap swap uP).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap wP).val (s := stdReadingV V) ![] Empty.elim)
      ((Semiterm.lMap swap TP).val (s := stdReadingV V) ![k] Empty.elim) = PrudentTV k := by
  have hP := revalue_val_uPT_wPT_V (V := V) hk
  unfold uPT wPT at hP
  rw [lMap_swap_TP, val_TP_V hk, hP]

end prudentPlay

/-- **A searcher's hinge that forbids Prudent's cooperation reduces to bounded consistency.** `hstd`/`hswap`: in a
model above `KP`, the hinge sentence true — and, where it helps, the hinge itself found — Prudent (resp. its
transposition) does not play C (resp. D) against the searcher. -/
theorem hinge_con_reduction_SV_vs_Prudent (φ : PD.Formula) (hφ : noSelfIdxF φ = true) (a : ℕ) (ha : a = 0 ∨ a = 1)
    (L : ℕ → PD.Prog) (hL : ∀ k : ℕ, progCode (L k) = SV (V := ℕ) (template φ) a k)
    (hstd : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : M), (KP : M) ≤ x →
      Semiformula.Eval (s := stdReadingV M) ![x] Empty.elim (qSP (template φ) a) →
      LenBox TAct x (guardCode (⌜template φ⌝ : M) (SV (template φ) a x) (PrudentV x)) →
      ¬ ∃ n, EvalGraph n (PrudentV x) (SV (template φ) a x) (PrudentV x) 0)
    (hswap : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : M), (KP : M) ≤ x →
      Semiformula.Eval (s := swappedReading M) ![x] Empty.elim (qSP (template φ) a) →
      LenBox TAct x (guardCode (⌜Semiformula.lMap swap (template φ)⌝ : M)
        (SV (Semiformula.lMap swap (template φ)) (1 - a) x) (PrudentTV x)) →
      ¬ ∃ n, EvalGraph n (PrudentTV x) (SV (Semiformula.lMap swap (template φ)) (1 - a) x) (PrudentTV x) 1) :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode φ) (progCode (L k)) (progCode (PrudentBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  set g := template φ with hg
  obtain ⟨k₀, C₀, C₁, hq⟩ := tact_imp_conBelow (qSP g a)
    [qSP g a, qPoS g a, qPiS g a, Semiformula.lMap swap (qSP g a), Semiformula.lMap swap (qPoS g a),
      Semiformula.lMap swap (qPiS g a)] KP
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      by_cases h0 : LenBox TAct x (instB (⌜qSP g a⌝ : M) x)
      · by_cases h1 : LenBox TAct x (instB (⌜qPoS g a⌝ : M) x)
        · refine ⟨qPiS g a, by simp, fun h2 ↦ ?_⟩
          rw [← guardCode_SP g a ha hx] at h0
          rw [← guardCode_PoS g a ha hx] at h1
          rw [← guardCode_PiS g a ha hx] at h2
          exact hstd M x hx hr h0 ⟨3, prudent_C_of_found_V x _ h1 h2⟩
        · exact ⟨qPoS g a, by simp, h1⟩
      · exact ⟨qSP g a, by simp, h0⟩)
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      by_cases h0 : LenBox TAct x (instB (⌜Semiformula.lMap swap (qSP g a)⌝ : M) x)
      · by_cases h1 : LenBox TAct x (instB (⌜Semiformula.lMap swap (qPoS g a)⌝ : M) x)
        · refine ⟨Semiformula.lMap swap (qPiS g a), by simp, fun h2 ↦ ?_⟩
          rw [← guardCode_SP_swap g a ha hx] at h0
          rw [← guardCode_PoS_swap g a ha hx] at h1
          rw [← guardCode_PiS_swap g a ha hx] at h2
          exact hswap M x hx hr h0 ⟨3, prudentT_D_of_found_V x _ h1 h2⟩
        · exact ⟨Semiformula.lMap swap (qPoS g a), by simp, h1⟩
      · exact ⟨Semiformula.lMap swap (qSP g a), by simp, h0⟩)
  obtain ⟨D₀, D₁, D₂, red⟩ := con_reduction_of (qSP g a) hq
  refine ⟨k₀ + KP, C₀, C₁, D₀, D₁, D₂, fun k hk hA ↦ red k k (by omega) ?_⟩
  rw [hingeB φ _ _ _ hφ, progCode_PrudentBot, hL, templateCode_eq_quote_template φ hφ, ← PrudentV_nat,
    guardCode_SP g a ha (k := k) (by rw [natCast_nat]; exact le_def.mpr (Nat.eq_or_lt_of_le (by omega)))] at hA
  have hq' := quote_instB (V := ℕ) (qSP g a) k
  rw [natCast_nat] at hq'
  rw [hq'] at hA
  exact hA

/-- **THE REDUCTION, Wary's hinge against PrudentBot** ("Prudent does not cooperate with me"). -/
theorem hinge_reduces_to_bounded_consistency_WaryBot_vs_PrudentBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiW) (progCode (WaryBot k)) (progCode (PrudentBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_SV_vs_Prudent phiW rfl 1 (Or.inr rfl) WaryBot progCode_WaryBot_SV
    (fun M _ _ x hx hr _ ↦ by
      unfold qSP at hr
      exact (eval_qT_neg_plays_opp_self .C _ _ _ _ _ _ x (desc_SV gW 1 (Or.inr rfl) x) (desc_prudent hx)).mp hr)
    (fun M _ _ x hx hr _ ↦ by
      unfold qSP at hr
      rw [eval_qT_swap] at hr
      have e : Semiformula.lMap swap (template phiW) = template (.neg (.plays .opp .self .D)) :=
        lMap_swap_template _ rfl
      rw [e] at hr
      have h := (eval_qT_neg_plays_opp_self .D _ _ _ _ _ _ x (descT_SV (template phiW) 1 (Or.inr rfl) x)
        (descT_prudent hx)).mp hr
      rw [actCode_D_cast] at h
      exact h)

/-- **THE REDUCTION, Cupod's hinge against PrudentBot** ("Prudent defects against me"). -/
theorem hinge_reduces_to_bounded_consistency_CupodBot_vs_PrudentBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiCu) (progCode (CupodBot k)) (progCode (PrudentBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_SV_vs_Prudent phiCu rfl 1 (Or.inr rfl) CupodBot progCode_CupodBot_SV
    (fun M _ _ x hx hr _ ↦ by
      unfold qSP at hr
      obtain ⟨n, hn⟩ := (eval_qT_plays_opp_self .D _ _ _ _ _ _ x (desc_SV gCu 1 (Or.inr rfl) x)
        (desc_prudent hx)).mp hr
      rintro ⟨m, hm⟩
      have := EvalGraph.unique_V' n m _ _ _ _ _ hn hm
      simp [actCode] at this)
    (fun M _ _ x hx hr _ ↦ by
      unfold qSP at hr
      rw [eval_qT_swap] at hr
      have e : Semiformula.lMap swap (template phiCu) = template (.plays .opp .self .C) := lMap_swap_template _ rfl
      rw [e] at hr
      obtain ⟨n, hn⟩ := (eval_qT_plays_opp_self .C _ _ _ _ _ _ x (descT_SV (template phiCu) 1 (Or.inr rfl) x)
        (descT_prudent hx)).mp hr
      rintro ⟨m, hm⟩
      have := EvalGraph.unique_V' n m _ _ _ _ _ hn hm
      simp [actCode] at this)

/-- **THE REDUCTION, DIMDID's hinge against PrudentBot** ("if I defect against Prudent, Prudent defects against
me"): found, DIMDID defects, so Prudent defects. -/
theorem hinge_reduces_to_bounded_consistency_DIMDID_vs_PrudentBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiDd) (progCode (DIMDID k)) (progCode (PrudentBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) :=
  hinge_con_reduction_SV_vs_Prudent phiDd rfl 1 (Or.inr rfl) DIMDID progCode_DIMDID_SV
    (fun M _ _ x hx hr hf ↦ by
      unfold qSP at hr
      have hD := SV_then_V (template phiDd) 1 x _ _ hf
      obtain ⟨n, hn⟩ := (eval_qT_impl .D .D _ _ _ _ _ _ x (desc_SV (template phiDd) 1 (Or.inr rfl) x)
        (desc_prudent hx)).mp hr ⟨2, by rw [actCode_D_cast]; simpa using hD⟩
      rintro ⟨m, hm⟩
      have := EvalGraph.unique_V' n m _ _ _ _ _ hn hm
      simp [actCode] at this)
    (fun M _ _ x hx hr hf ↦ by
      unfold qSP at hr
      rw [eval_qT_swap] at hr
      have e : Semiformula.lMap swap (template phiDd) =
          template (.impl (.plays .self .opp .C) (.plays .opp .self .C)) := lMap_swap_template _ rfl
      have hC := SV_then_V (Semiformula.lMap swap (template phiDd)) (1 - 1) x _ _ hf
      rw [e] at hr
      obtain ⟨n, hn⟩ := (eval_qT_impl .C .C _ _ _ _ _ _ x (descT_SV (template phiDd) 1 (Or.inr rfl) x)
        (descT_prudent hx)).mp hr ⟨2, by rw [actCode_C_cast]; simpa using hC⟩
      rintro ⟨m, hm⟩
      have := EvalGraph.unique_V' n m _ _ _ _ _ hn hm
      simp [actCode] at this)

/-! ### 9. Prudent's two guards against a described opponent, and the last four floors

`qPoD opp`, `qPiD opp`: Prudent's outer and prudence guards in the frame `(Prudent, opp)`, `opp` any described
player (a closed probe, the frozen snapshot). Prudent NOT cooperating with `opp` in a model means one of the two
was not found there. -/

section prudentDescribed

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `.bot CooperateBot` as a described player. -/
noncomputable abbrev dpBC : DP := DP.ofClosed (pBot (pConst 0))

lemma dpBC_val (k : V) : dpBC.val k = pBot (pConst 0) := by
  rw [DP.ofClosed_val, cast_pBot, cast_pConst, Nat.cast_zero]
lemma dpBC_tr_val (k : V) : dpBC.tr.val k = pBot (pConst 1) := by
  rw [DP.ofClosed_tr_val, cast_pBot, cast_pConst, Nat.cast_zero, transposeCode_pBot, transposeCode_pConst_zero]

/-- Prudent's outer guard against a described opponent: "`opp` plays C against Prudent". -/
noncomputable def qPoD (opp : DP) : Semisentence LAct 1 := qT templateP1 TP uP wP opp.X opp.U opp.W
/-- Prudent's prudence guard against a described opponent: "`opp` plays D against `.bot DefectBot`". -/
noncomputable def qPiD (opp : DP) : Semisentence LAct 1 := qT templateP2 TP uP wP opp.X opp.U opp.W

theorem guardCode_PoD (opp : DP) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜templateP1⌝ : V) (PrudentV k) (opp.val k) = instB (⌜qPoD opp⌝ : V) k :=
  guardCode_qT_eq_instB templateP1 k TP uP wP _ _ _ (hX_prudent hk) (hU_prudent hk) (hW_prudent hk)
    (opp.d.hX V k) (opp.d.hU V k) (opp.d.hW V k)

theorem guardCode_PiD (opp : DP) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜templateP2⌝ : V) (PrudentV k) (opp.val k) = instB (⌜qPiD opp⌝ : V) k :=
  guardCode_qT_eq_instB templateP2 k TP uP wP _ _ _ (hX_prudent hk) (hU_prudent hk) (hW_prudent hk)
    (opp.d.hX V k) (opp.d.hU V k) (opp.d.hW V k)

theorem guardCode_PoD_swap (opp : DP) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜templateP1T⌝ : V) (PrudentTV k) (opp.tr.val k) =
      instB (⌜Semiformula.lMap swap (qPoD opp)⌝ : V) k := by
  have h := guardCode_qT_swap_eq_instB templateP1 k TP uP wP opp.X opp.U opp.W (hX_prudent hk)
    (hU_prudent hk) (hW_prudent hk) (opp.d.hX V k) (opp.d.hU V k) (opp.d.hW V k)
  rw [lMap_swap_templateP1, transposeCode_PrudentV, ← opp.d.hT V k] at h
  exact h

theorem guardCode_PiD_swap (opp : DP) {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜templateP2T⌝ : V) (PrudentTV k) (opp.tr.val k) =
      instB (⌜Semiformula.lMap swap (qPiD opp)⌝ : V) k := by
  have h := guardCode_qT_swap_eq_instB templateP2 k TP uP wP opp.X opp.U opp.W (hX_prudent hk)
    (hU_prudent hk) (hW_prudent hk) (opp.d.hX V k) (opp.d.hU V k) (opp.d.hW V k)
  rw [lMap_swap_templateP2, transposeCode_PrudentV, ← opp.d.hT V k] at h
  exact h

/-- The four guards of Prudent and of its transposition against a described opponent. -/
noncomputable def prudentGuards (opp : DP) : List (Semisentence LAct 1) :=
  [qPoD opp, qPiD opp, Semiformula.lMap swap (qPoD opp), Semiformula.lMap swap (qPiD opp)]

/-- **Prudent not cooperating with `opp` means one of its two guards there was not found.** -/
theorem exists_not_found_of_prudent_ne_C (opp : DP) {x r n : V} (hx : (KP : V) ≤ x)
    (h : EvalGraph n (PrudentV x) (opp.val x) (PrudentV x) r) (hr : r ≠ 0) :
    ∃ θ ∈ prudentGuards opp, ¬ LenBox TAct x (instB (⌜θ⌝ : V) x) := by
  by_cases h1 : LenBox TAct x (instB (⌜qPoD opp⌝ : V) x)
  · refine ⟨qPiD opp, by simp [prudentGuards], fun h2 ↦ hr ?_⟩
    rw [← guardCode_PoD opp hx] at h1
    rw [← guardCode_PiD opp hx] at h2
    exact EvalGraph.unique_V' n 3 _ _ _ _ _ h (prudent_C_of_found_V x _ h1 h2)
  · exact ⟨qPoD opp, by simp [prudentGuards], h1⟩

/-- The transposed form: the transposed Prudent not defecting against `opp.tr`. -/
theorem exists_not_found_of_prudentT_ne_D (opp : DP) {x r n : V} (hx : (KP : V) ≤ x)
    (h : EvalGraph n (PrudentTV x) (opp.tr.val x) (PrudentTV x) r) (hr : r ≠ 1) :
    ∃ θ ∈ prudentGuards opp, ¬ LenBox TAct x (instB (⌜θ⌝ : V) x) := by
  by_cases h1 : LenBox TAct x (instB (⌜Semiformula.lMap swap (qPoD opp)⌝ : V) x)
  · refine ⟨Semiformula.lMap swap (qPiD opp), by simp [prudentGuards], fun h2 ↦ hr ?_⟩
    rw [← guardCode_PoD_swap opp hx] at h1
    rw [← guardCode_PiD_swap opp hx] at h2
    exact EvalGraph.unique_V' n 3 _ _ _ _ _ h (prudentT_D_of_found_V x _ h1 h2)
  · exact ⟨Semiformula.lMap swap (qPoD opp), by simp [prudentGuards], h1⟩

theorem eval_qPoD_iff_V (opp : DP) {k : V} (hk : (KP : V) ≤ k) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (qPoD opp) ↔
      ∃ n, EvalGraph n (opp.val k) (PrudentV k) (opp.val k) 0 := by
  unfold qPoD templateP1 phiP1
  rw [eval_qT_plays_opp_self .C _ _ _ _ _ _ k (desc_prudent hk) rfl, actCode_C_cast]
  rfl

theorem eval_qPoD_swap_iff_V (opp : DP) {k : V} (hk : (KP : V) ≤ k) :
    Semiformula.Eval (s := swappedReading V) ![k] Empty.elim (qPoD opp) ↔
      ∃ n, EvalGraph n (opp.tr.val k) (PrudentTV k) (opp.tr.val k) 1 := by
  unfold qPoD
  rw [eval_qT_swap, lMap_swap_templateP1]
  unfold templateP1T
  rw [eval_qT_plays_opp_self .D _ _ _ _ _ _ k (descT_prudent hk) rfl, actCode_D_cast]
  rfl

theorem eval_qPiD_iff_V (opp : DP) (k : V) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (qPiD opp) ↔
      ∃ n, EvalGraph n (opp.val k) (pBot (pConst 1)) (opp.val k) 1 := by
  unfold qPiD templateP2 phiP2
  rw [eval_qT_iff, eval_template_plays_opp_closed_V _ (by intro h; cases h) (by intro h; cases h)]
  simp only [Matrix.cons_val, actCode, Nat.cast_one, progCode_bot, progCode_const, PD.Bots.DefectBot, cast_pBot,
    cast_pConst]
  rfl

theorem eval_qPiD_swap_iff_V (opp : DP) (k : V) :
    Semiformula.Eval (s := swappedReading V) ![k] Empty.elim (qPiD opp) ↔
      ∃ n, EvalGraph n (opp.tr.val k) (pBot (pConst 0)) (opp.tr.val k) 0 := by
  unfold qPiD
  rw [eval_qT_swap, lMap_swap_templateP2]
  unfold templateP2T
  rw [eval_qT_iff, eval_template_plays_opp_closed_V _ (by intro h; cases h) (by intro h; cases h)]
  simp only [Matrix.cons_val, actCode, Nat.cast_zero, progCode_bot, progCode_const, cast_pBot, cast_pConst]
  rfl

/-- Prudent's prudence guard in SELF-play, as a fixed formula: "Prudent plays D against `.bot DefectBot`". -/
noncomputable def qPiPP : Semisentence LAct 1 := qT templateP2 TP uP wP TP uP wP

theorem guardCode_PiPP {k : V} (hk : (KP : V) ≤ k) :
    guardCode (⌜templateP2⌝ : V) (PrudentV k) (PrudentV k) = instB (⌜qPiPP⌝ : V) k :=
  guardCode_qT_eq_instB templateP2 k TP uP wP TP uP wP (hX_prudent hk) (hU_prudent hk) (hW_prudent hk)
    (hX_prudent hk) (hU_prudent hk) (hW_prudent hk)

theorem eval_qPiPP_iff_V {k : V} (hk : (KP : V) ≤ k) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim qPiPP ↔
      ∃ n, EvalGraph n (PrudentV k) (pBot (pConst 1)) (PrudentV k) 1 := by
  unfold qPiPP templateP2 phiP2
  rw [eval_qT_iff, eval_template_plays_opp_closed_V _ (by intro h; cases h) (by intro h; cases h)]
  simp only [Matrix.cons_val, actCode, Nat.cast_one, progCode_bot, progCode_const, PD.Bots.DefectBot, cast_pBot,
    cast_pConst]
  rw [desc_prudent hk]

theorem eval_qPiPP_swap_iff_V {k : V} (hk : (KP : V) ≤ k) :
    Semiformula.Eval (s := swappedReading V) ![k] Empty.elim qPiPP ↔
      ∃ n, EvalGraph n (PrudentTV k) (pBot (pConst 0)) (PrudentTV k) 0 := by
  unfold qPiPP
  rw [eval_qT_swap, lMap_swap_templateP2]
  unfold templateP2T
  rw [eval_qT_iff, eval_template_plays_opp_closed_V _ (by intro h; cases h) (by intro h; cases h)]
  simp only [Matrix.cons_val, actCode, Nat.cast_zero, progCode_bot, progCode_const, cast_pBot, cast_pConst]
  rw [descT_prudent hk]

/-- Guardian's guard against Prudent, standard reading: "Prudent plays D against `.bot CooperateBot`". -/
theorem eval_qSP_gG_iff_V {k : V} (hk : (KP : V) ≤ k) :
    Semiformula.Eval (s := stdReadingV V) ![k] Empty.elim (qSP gG 1) ↔
      ∃ n, EvalGraph n (PrudentV k) (pBot (pConst 0)) (PrudentV k) 1 := by
  unfold qSP
  rw [eval_qT_iff, eval_template_plays_opp_closed_V _ (by intro h; cases h) (by intro h; cases h)]
  simp only [Matrix.cons_val, actCode, Nat.cast_one, progCode_bot, progCode_const, PD.Bots.CooperateBot, cast_pBot,
    cast_pConst, Nat.cast_zero]
  rw [desc_prudent hk]

/-- Swapped reading: "the transposed Prudent plays C against `.bot DefectBot`". -/
theorem eval_qSP_gG_swap_iff_V {k : V} (hk : (KP : V) ≤ k) :
    Semiformula.Eval (s := swappedReading V) ![k] Empty.elim (qSP gG 1) ↔
      ∃ n, EvalGraph n (PrudentTV k) (pBot (pConst 1)) (PrudentTV k) 0 := by
  unfold qSP
  rw [eval_qT_swap, lMap_swap_gG]
  rw [eval_qT_iff, eval_template_plays_opp_closed_V _ (by intro h; cases h) (by intro h; cases h)]
  simp only [Matrix.cons_val, actCode, Nat.cast_one, progCode_bot, progCode_const, PD.Bots.DefectBot, cast_pBot,
    cast_pConst, Nat.cast_zero]
  rw [descT_prudent hk]

end prudentDescribed

/-- **THE REDUCTION, Guardian's hinge against PrudentBot** ("Prudent defects against `.bot CooperateBot`"): true, one
of Prudent's two guards against that probe was not found. -/
theorem hinge_reduces_to_bounded_consistency_GuardianBot_vs_PrudentBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiG) (progCode (GuardianBot k)) (progCode (PrudentBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨k₀, C₀, C₁, hq⟩ := tact_imp_conBelow (qSP gG 1) (prudentGuards dpBC) KP
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      obtain ⟨n, hn⟩ := (eval_qSP_gG_iff_V hx).mp hr
      rw [← dpBC_val x] at hn
      exact exists_not_found_of_prudent_ne_C dpBC hx hn (by simp))
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      obtain ⟨n, hn⟩ := (eval_qSP_gG_swap_iff_V hx).mp hr
      rw [← dpBC_tr_val x] at hn
      exact exists_not_found_of_prudentT_ne_D dpBC hx hn (by simp))
  obtain ⟨D₀, D₁, D₂, red⟩ := con_reduction_of (qSP gG 1) hq
  refine ⟨k₀ + KP, C₀, C₁, D₀, D₁, D₂, fun k hk hA ↦ red k k (by omega) ?_⟩
  rw [hingeB phiG, progCode_PrudentBot, progCode_GuardianBot_SV, templateCode_eq_quote_template phiG rfl] at hA
  have hA' : LenBox TAct k (guardCode (⌜gG⌝ : ℕ) (SV (V := ℕ) gG 1 k) (PrudentV (V := ℕ) k)) := hA
  rw [guardCode_SP gG 1 (Or.inr rfl) (k := k)
    (by rw [natCast_nat]; exact le_def.mpr (Nat.eq_or_lt_of_le (by omega)))] at hA'
  have hq' := quote_instB (V := ℕ) (qSP gG 1) k
  rw [natCast_nat] at hq'
  rw [hq'] at hA'
  exact hA'

/-- **THE REDUCTION, PrudentBot × EBot** (the hinge is Prudent's outer guard "EBot cooperates with me"): EBot's
cooperation passes its first rung, so Prudent does not cooperate with `.bot DefectBot`. -/
theorem hinge_reduces_to_bounded_consistency_PrudentBot_vs_EBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode EBot) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨k₀, C₀, C₁, hq⟩ := tact_imp_conBelow (qPoD (DP.ofClosed (progCode EBot))) (prudentGuards dpBD) KP
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      obtain ⟨n, hn⟩ := (eval_qPoD_iff_V (DP.ofClosed (progCode EBot)) hx).mp hr
      rw [DP.ofClosed_val, cast_EBot] at hn
      obtain ⟨m, r, hm, hr0⟩ := probe_of_ebot_C_V hn
      rw [← dpBD_val x] at hm
      exact exists_not_found_of_prudent_ne_C dpBD hx hm hr0)
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      obtain ⟨n, hn⟩ := (eval_qPoD_swap_iff_V (DP.ofClosed (progCode EBot)) hx).mp hr
      rw [DP.ofClosed_tr_val, cast_EBot, transposeCode_EBotV] at hn
      obtain ⟨m, r, hm, hr1⟩ := probe_of_ebotT_D_V hn
      rw [← dpBD_tr_val x] at hm
      exact exists_not_found_of_prudentT_ne_D dpBD hx hm hr1)
  obtain ⟨D₀, D₁, D₂, red⟩ := con_reduction_of (qPoD (DP.ofClosed (progCode EBot))) hq
  refine ⟨k₀ + KP, C₀, C₁, D₀, D₁, D₂, fun k hk hA ↦ red k k (by omega) ?_⟩
  rw [hingeB phiPo, progCode_PrudentBot, templateCode_eq_quote_template phiPo rfl] at hA
  have hA' : LenBox TAct k (guardCode (⌜templateP1⌝ : ℕ) (PrudentV (V := ℕ) k)
      ((DP.ofClosed (progCode EBot)).val (V := ℕ) k)) := by
    rw [DP.ofClosed_val, natCast_nat]; exact hA
  rw [guardCode_PoD (DP.ofClosed (progCode EBot)) (k := k)
    (by rw [natCast_nat]; exact le_def.mpr (Nat.eq_or_lt_of_le (by omega)))] at hA'
  have hq' := quote_instB (V := ℕ) (qPoD (DP.ofClosed (progCode EBot))) k
  rw [natCast_nat] at hq'
  rw [hq'] at hA'
  exact hA'

/-- **THE REDUCTION, PrudentBot × PrudentBot** (the hinge is the outer guard in self-play): found, Prudent
cooperates with itself, so its prudence guard "Prudent defects against `.bot DefectBot`" was found — and Prudent
defects there only if one of its guards against that probe is not found. -/
theorem hinge_reduces_to_bounded_consistency_PrudentBot_vs_PrudentBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode phiPo) (progCode (PrudentBot k)) (progCode (PrudentBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨k₀, C₀, C₁, hq⟩ := tact_imp_conBelow qPiPP (prudentGuards dpBD) KP
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      obtain ⟨n, hn⟩ := (eval_qPiPP_iff_V hx).mp hr
      rw [← dpBD_val x] at hn
      exact exists_not_found_of_prudent_ne_C dpBD hx hn (by simp))
    (fun M _ _ x hx hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      obtain ⟨n, hn⟩ := (eval_qPiPP_swap_iff_V hx).mp hr
      rw [← dpBD_tr_val x] at hn
      exact exists_not_found_of_prudentT_ne_D dpBD hx hn (by simp))
  obtain ⟨D₀, D₁, D₂, red⟩ := con_reduction_of qPiPP hq
  obtain ⟨k₁, hd⟩ := dich_PrudentBot_vs_PrudentBot
  refine ⟨k₀ + k₁ + KP, C₀, C₁, D₀, D₁, D₂, fun k hk hA ↦ red k k (by omega) ?_⟩
  have hPi := prudence_found_of_prudent_C ((hd k (by omega)).2 hA).1
  rw [progCode_PrudentBot, templateCode_phiPi, ← PrudentV_nat,
    guardCode_PiPP (k := k) (by rw [natCast_nat]; exact le_def.mpr (Nat.eq_or_lt_of_le (by omega)))] at hPi
  have hq' := quote_instB (V := ℕ) qPiPP k
  rw [natCast_nat] at hq'
  rw [hq'] at hPi
  exact hPi

/-- **THE REDUCTION, JustBot × PrudentBot** (the hinge is Just's guard "Prudent cooperates with my snapshot"): found,
Prudent cooperates with the snapshot, so its prudence guard "the snapshot defects against `.bot DefectBot`" was
found — an else-play of the snapshot. -/
theorem hinge_reduces_to_bounded_consistency_JustBot_vs_PrudentBot :
    ∃ k₀ C₀ C₁ D₀ D₁ D₂ : ℕ, ∀ k : ℕ, k₀ < k →
      LenBox TAct k (guardCodeB (templateCode (phiJ k)) (progCode (JustBot k)) (progCode (PrudentBot k)) k) →
      LenBox TAct (k + D₀ + D₁ * Nat.size k + D₂ * Nat.size k * Nat.size k)
        (⌜(conBelow C₀ C₁ ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨k₀, C₀, C₁, hq⟩ := tact_imp_conBelow (qPiD worldC.B)
    [qF (gP .C) worldC.B dpBD, Semiformula.lMap swap (qF (gP .C) worldC.B dpBD)] 0
    (fun M _ _ x _ hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      refine ⟨qF (gP .C) worldC.B dpBD, by simp, ?_⟩
      obtain ⟨n, hn⟩ := (eval_qPiD_iff_V worldC.B x).mp hr
      rw [worldC.hB M x] at hn
      rw [← guardCode_qF, worldC.hB M x, dpBD_val]
      refine not_found_of_botSV_play_in hn ?_
      show (1 : M) ≠ ((actCode .C : ℕ) : M)
      simp [actCode])
    (fun M _ _ x _ hr ↦ by
      have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
      refine ⟨Semiformula.lMap swap (qF (gP .C) worldC.B dpBD), by simp, ?_⟩
      obtain ⟨n, hn⟩ := (eval_qPiD_swap_iff_V worldC.B x).mp hr
      have hB : worldC.B.tr.val x = pBot (SV (gP .D) (actCode .D) x) := worldD.hB M x
      rw [hB] at hn
      rw [lMap_swap_qF, lMap_swap_gP_C, ← guardCode_qF, dpBD_tr_val, hB]
      refine not_found_of_botSV_play_in hn ?_
      show (0 : M) ≠ ((actCode .D : ℕ) : M)
      simp [actCode])
  obtain ⟨D₀, D₁, D₂, red⟩ := con_reduction_of (qPiD worldC.B) hq
  refine ⟨k₀ + KP, C₀, C₁, D₀, D₁, D₂, fun k hk hA ↦ red k k (by omega) ?_⟩
  rw [hingeB (phiJ k)] at hA
  obtain ⟨N, hPC⟩ := play_of_found_opp_bot (properPlayer_JustBot k) (properPlayer_PrudentBot k)
    (P := DupocBot k) rfl .C hA
  have hPi := prudence_found_of_prudent_C hPC
  rw [progCode_PrudentBot, templateCode_phiPi, progCode_DupocBot_SV, ← PrudentV_nat] at hPi
  have hPi' : LenBox TAct k (guardCode (⌜templateP2⌝ : ℕ) (PrudentV (V := ℕ) k) (worldC.B.val (V := ℕ) k)) := by
    rw [worldC.hB ℕ k]; exact hPi
  rw [guardCode_PiD worldC.B (k := k)
    (by rw [natCast_nat]; exact le_def.mpr (Nat.eq_or_lt_of_le (by omega)))] at hPi'
  have hq' := quote_instB (V := ℕ) (qPiD worldC.B) k
  rw [natCast_nat] at hq'
  rw [hq'] at hPi'
  exact hPi'

end ArithS
