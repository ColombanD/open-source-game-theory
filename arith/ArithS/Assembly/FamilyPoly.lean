import ArithS.Assembly.Family

/-!
# ArithS.Assembly.FamilyPoly — the family-parametric bounded Löb theorem with a POLYNOMIAL slack (2026-11-29)

`Assembly/Family.lean` finds the box of a family `p` with a slack LINEAR in the instance:
`a + S₀ + S₁·|p(k)| ≤ k` (`LoebSound`, `family_found`). That is what a consumer needs when all it does after
obtaining the box is a fixed number of ∧-eliminations. A consumer that must first CUT a numeral fact into the
proof — the two-budget cells instantiate a universally quantified second budget `m` and discharge
`k ≤ m ≤ 2k` by the bit recursion of `Necessitation/NumSteps`, cubic in the bit length — needs more room:
`a + S·(‖k‖ + 1)^e ≤ k`. Nothing in the Löb argument objects: the chain's proof of `p(k)` has length
`≤ C·‖k‖^{3d+3}` whatever the slack (`chainBoundF_poly` at slack `(0, 0)`), and any polynomial in the bit length
is eventually below `k` (`poly_size_le_eventually`).

1. `SlackFits S e k a := a + S·(‖k‖ + 1)^e ≤ k` (a DEFINITION, so that its `≤` and its power are the model's at
   `V = ℕ` too — never restate it there) and `slack_fits_eventually`.
2. `chain_free_VF`: the chain of `Family.chain_core_VF` with no budget hypothesis — the proof it builds, and the
   bound `chainBoundF p 0 0 …` on its length.
3. `LoebSoundPoly p S e`, the Löb premise with the polynomial slack, and `exists_chain_slack` (the chain lands
   with the slack to spare, for all large `k`, in every model).
4. `psiF_true_poly`, then the meta closure and the uniform theorem re-drawn from the TRUTH of `psiF p` alone
   (`pblt_uniform_of_true`, `exists_psiF_instance_length_of_true` — `Family.pblt_uniformF` and
   `Family.exists_psiF_instance_length` with their one use of `LoebSound` abstracted), and
   **`family_found_poly`**.
-/

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. The polynomial slack -/

section slack

/-- **The proof length `a` leaves a slack polynomial in the bit length below the budget `k`**:
`a + S·(‖k‖ + 1)^e ≤ k`. -/
def SlackFits (S e : ℕ) (k a : V) : Prop := a + (S : V) * (‖k‖ + 1) ^ e ≤ k

lemma SlackFits.le {S e : ℕ} {k a : V} (h : SlackFits S e k a) : a ≤ k := le_trans le_self_add h

/-- A smaller proof and a smaller slack constant still fit. -/
lemma SlackFits.mono {S S' e : ℕ} {k a a' : V} (h : SlackFits S e k a) (ha : a' ≤ a) (hS : S' ≤ S) :
    SlackFits S' e k a' := by
  unfold SlackFits at *
  refine le_trans ?_ h
  have : (S' : V) ≤ (S : V) := Nat.cast_le.mpr hS
  gcongr

/-- What a consumer reads off: a proof that grows by at most `S'·(‖k‖ + 1)^e` with `S' ≤ S` stays within `k`. -/
lemma SlackFits.add_le {S S' e : ℕ} {k a : V} (h : SlackFits S e k a) (hS : S' ≤ S) :
    a + (S' : V) * (‖k‖ + 1) ^ e ≤ k := (h.mono le_rfl hS)

/-- **Any polynomial slack is eventually available below a polynomial proof length**: if `a ≤ C·‖k‖^M` then
`a + S·(‖k‖ + 1)^e ≤ k` for every `k` above a standard threshold, in every model. -/
theorem slack_fits_eventually (C M S e : ℕ) :
    ∃ kHat : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k a : V),
      (kHat : V) ≤ k → a ≤ (C : V) * ‖k‖ ^ M → SlackFits S e k a := by
  obtain ⟨kHat₀, h₀⟩ := poly_size_le_eventually (C + S * (1 + 1) ^ e) (M + e)
  refine ⟨kHat₀ + 1, fun V _ _ k a hk ha ↦ ?_⟩
  have hk₀ : (kHat₀ : V) ≤ k := le_trans (by push_cast; exact le_self_add) hk
  have hs1 : 1 ≤ ‖k‖ := by
    have h1 : (1 : V) ≤ k := le_trans (by push_cast; exact le_add_self) hk
    have := length_monotone h1
    rwa [length_one] at this
  have hA : PLE ‖k‖ a C (M + e) := PLE.mono hs1 (show PLE ‖k‖ a C M from ha) le_rfl (Nat.le_add_right M e)
  have hv : PLE ‖k‖ (‖k‖ + 1) (1 + 1) 1 := PLE.add PLE.var (PLE.mono hs1 PLE.one le_rfl (Nat.zero_le 1))
  have hm : PLE ‖k‖ ((S : V) * (‖k‖ + 1) ^ e) (S * (1 + 1) ^ e) (M + e) :=
    PLE.mono hs1 (PLE.mul (PLE.const S) (PLE.pow hv e)) le_rfl (by omega)
  exact le_trans (hA.add hm) (h₀ V k hk₀)

end slack

/-! ### 2. The chain, with no budget hypothesis -/

section chain

/-- **The chain, free form**: the proof of `p(k)` that `Family.chain_core_VF` builds, with the bound on its
length and nothing asked of the budget. -/
theorem chain_free_VF (p : Semisentence LAct 1) {d Cψ : ℕ} (hnec : NecAtF p d Cψ V)
    {N₁ : ℕ} (hN₁ : LenBoxUnbounded TAct (N₁ : V) (⌜(∀¹ chiF p : Sentence LAct)⌝ : V)) (k : V)
    (hbox : LenBoxUnbounded TAct (gBudget k) (instB (⌜psiF p⌝ : V) k)) :
    ∃ a : V, a ≤ chainBoundF p 0 0 N₁ d Cψ k ∧ LenBoxUnbounded TAct a (instB (⌜p⌝ : V) k) := by
  have hψ := isFormula_instB_quote (psiF p) k
  have hB := isFormula_instB_quote (Box_g (psiF p)) k
  have hP := isFormula_instB_quote p k
  have h2 := forward_inst_VF p hN₁ k
  have h3 := lenBoxUnbounded_mp hψ (isFormula_imp_instB (Box_g (psiF p)) p k) h2 hbox
  obtain ⟨e, he, hBx⟩ := hnec k hbox
  have h5 := lenBoxUnbounded_mp hB hP h3 hBx
  refine ⟨_, ?_, h5⟩
  unfold chainBoundF
  rw [formulaLen_imp hB.isUFormula hP.isUFormula]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  gcongr

end chain

/-! ### 3. The Löb premise with a polynomial slack -/

section premise

/-- **The bounded Löb premise of a family with a POLYNOMIAL slack**: in every model of `𝗣𝗔`, a `TAct`-proof code
of the `k`-instance of `p` of length `a` with `a + S·(‖k‖ + 1)^e ≤ k` makes `p(k)` TRUE in both standard readings.
`Family.LoebSound` is the same statement with the slack `S₀ + S₁·|p(k)|`. -/
def LoebSoundPoly (p : Semisentence LAct 1) (S e : ℕ) : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k a : V),
    SlackFits S e k a →
    LenBoxUnbounded TAct a (instB (⌜p⌝ : V) k) →
    Semiformula.Eval (s := stdReading V) ![k] Empty.elim p ∧
    Semiformula.Eval (s := swappedReading V) ![k] Empty.elim p

/-- **The chain lands with the polynomial slack to spare**, for every `k` above a standard threshold, in every
model: from the box `□_{g k} psiF p (k)`, a proof of `p(k)` of length `a` with `a + S·(‖k‖ + 1)^e ≤ k`. -/
theorem exists_chain_slack (p : Semisentence LAct 1) {d : ℕ} (hE : BoundedInnerNec d) (S e : ℕ) :
    ∃ kHat : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : V), (kHat : V) ≤ k →
      LenBoxUnbounded TAct (gBudget k) (instB (⌜psiF p⌝ : V) k) →
      ∃ a : V, SlackFits S e k a ∧ LenBoxUnbounded TAct a (instB (⌜p⌝ : V) k) := by
  obtain ⟨N₁, hN₁⟩ := exists_forward_lengthF p
  obtain ⟨Cψ, hCψ⟩ := hE.nec (psiF p)
  obtain ⟨C, hC⟩ := chainBoundF_poly p 0 0 N₁ d Cψ
  obtain ⟨kHat, hfit⟩ := slack_fits_eventually C (3 * d + 3) S e
  refine ⟨kHat + 1, fun V _ _ k hk hbox ↦ ?_⟩
  have hk₀ : (kHat : V) ≤ k := le_trans (by push_cast; exact le_self_add) hk
  have hs1 : 1 ≤ ‖k‖ := by
    have h1 : (1 : V) ≤ k := le_trans (by push_cast; exact le_add_self) hk
    have := length_monotone h1
    rwa [length_one] at this
  have hnec : NecAtF p d Cψ V := fun k ↦ hCψ V k
  obtain ⟨a, ha, hp⟩ := chain_free_VF p hnec (hN₁ V) k hbox
  exact ⟨a, hfit V k a hk₀ (le_trans ha (hC V k hs1)), hp⟩

/-- **`psiF p (k)` is true in both readings for every large `k`, in every model of `𝗣𝗔`**, from the Löb premise
with a polynomial slack. -/
theorem psiF_true_poly (p : Semisentence LAct 1) {S e d : ℕ} (hE : BoundedInnerNec d)
    (hs : LoebSoundPoly p S e) :
    ∃ kHat : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : V), (kHat : V) ≤ k →
      Semiformula.Eval (s := stdReading V) ![k] Empty.elim (psiF p) ∧
      Semiformula.Eval (s := swappedReading V) ![k] Empty.elim (psiF p) := by
  obtain ⟨kHat, hchain⟩ := exists_chain_slack p hE S e
  refine ⟨kHat, fun V _ _ k hk ↦ ?_⟩
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  constructor
  · refine (eval_psiF_fixed_point_std V p k).mpr fun hbox ↦ ?_
    rw [eval_Box_g_iff_std] at hbox
    obtain ⟨a, ha, hp⟩ := hchain V k hk hbox
    exact (hs V k a ha hp).1
  · refine (eval_psiF_fixed_point_swap V p k).mpr fun hbox ↦ ?_
    rw [eval_Box_g_iff_swap] at hbox
    obtain ⟨a, ha, hp⟩ := hchain V k hk hbox
    exact (hs V k a ha hp).2

end premise

/-! ### 4. The uniform theorem and the meta closure, from the truth of `psiF p` alone -/

section fromTruth

/-- **The uniform theorem from truth**: if `psiF p (k)` is true in both readings for every `k` above a standard
threshold, in every model, then `TAct ⊢ ∀ k, (kHat ≤ k → psiF p (k))` (`Family.pblt_uniformF`, its one use of the
Löb premise abstracted). -/
theorem pblt_uniform_of_true (p : Semisentence LAct 1)
    (htrue : ∃ kHat : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : V), (kHat : V) ≤ k →
      Semiformula.Eval (s := stdReading V) ![k] Empty.elim (psiF p) ∧
      Semiformula.Eval (s := swappedReading V) ![k] Empty.elim (psiF p)) :
    ∃ kHat : ℕ, TAct ⊢ ∀¹ ((leF (↑kHat) #0 : Semisentence LAct 1) 🡒 psiF p) := by
  obtain ⟨kHat, hkHat⟩ := htrue
  refine ⟨kHat, TAct_complete_of_readings _ fun M _ _ ↦ ?_⟩
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  constructor
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro x hx
    exact (hkHat M x ((eval_leF_numeral_bvar _ stdReading_lMap_emb kHat x).mp hx)).1
  · simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
    intro x hx
    exact (hkHat M x ((eval_leF_numeral_bvar _ swappedReading_lMap_emb kHat x).mp hx)).2

/-- **The meta closure from truth** (`Family.exists_psiF_instance_length`, likewise): standard `k̂ K₀ K₁ K₂` with
`psiF p (k)` provable within `K₀ + K₁·size k + K₂·size k²` for every `k > k̂`. -/
theorem exists_psiF_instance_length_of_true (p : Semisentence LAct 1)
    (htrue : ∃ kHat : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : V), (kHat : V) ≤ k →
      Semiformula.Eval (s := stdReading V) ![k] Empty.elim (psiF p) ∧
      Semiformula.Eval (s := swappedReading V) ![k] Empty.elim (psiF p)) :
    ∃ kHat K₀ K₁ K₂ : ℕ, ∀ k : ℕ, kHat < k →
      LenBoxNat (codeBound : ℕ → ℕ) (K₀ + K₁ * Nat.size k + K₂ * Nat.size k * Nat.size k) TAct
        (⌜(psiF p ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ : ℕ) := by
  obtain ⟨kHat, hprov⟩ := pblt_uniform_of_true p htrue
  obtain ⟨N₃, hN₃⟩ := lenBoxNat_of_provable hprov
  obtain ⟨C₀, C₁, hle⟩ := lenBoxNat_le_binNumeralMeta kHat
  refine ⟨kHat,
    N₃ + 13 * formulaLenMeta (((leF (↑kHat) #0 : Semisentence LAct 1) 🡒 psiF p : Semisentence LAct 1) : Semiproposition LAct 1)
      + 8 + C₀ + 20 * termLenMeta (Rew.emb (↑kHat : ClosedSemiterm LAct 0) : SyntacticSemiterm LAct 0) + 50
      + 20 * formulaLenMeta (psiF p : Semiproposition LAct 1) + 9,
    30 * formulaLenMeta (((leF (↑kHat) #0 : Semisentence LAct 1) 🡒 psiF p : Semisentence LAct 1) : Semiproposition LAct 1)
      + 126 + 60 * formulaLenMeta (psiF p : Semiproposition LAct 1),
    C₁, fun k hk ↦ ?_⟩
  have h1 := lenBoxNat_inst_size ((leF (↑kHat) #0 : Semisentence LAct 1) 🡒 psiF p) k hN₃
  have h2 := hle k (Nat.le_of_lt hk)
  set fχ := formulaLenMeta (((leF (↑kHat) #0 : Semisentence LAct 1) 🡒 psiF p : Semisentence LAct 1) : Semiproposition LAct 1)
    with hfχ
  set fψ := formulaLenMeta (psiF p : Semiproposition LAct 1) with hfψ
  set a := termLenMeta (Rew.emb (↑kHat : ClosedSemiterm LAct 0) : SyntacticSemiterm LAct 0) with ha
  set t : ClosedSemiterm LAct 0 := Semiterm.lMap emb (binNumeralMeta k) with ht
  set s := Nat.size k with hs
  have hχt : formulaLenMeta ((((leF (↑kHat) #0 : Semisentence LAct 1) 🡒 psiF p) ⇜ ![t] : Sentence LAct) : Proposition LAct)
      ≤ fχ * (6 * s + 2) := formulaLenMeta_subst_binNumeralMeta_le _ k
  have h1' : LenBoxNat (codeBound : ℕ → ℕ) (N₃ + 5 * (fχ * (6 * s + 2)) + 3 * fχ + 6 * s + 8) TAct
      (⌜(((leF (↑kHat) #0 : Semisentence LAct 1) 🡒 psiF p) ⇜ ![t] : Sentence LAct)⌝ : ℕ) :=
    lenBoxNat_codeBound_mono (by omega) h1
  rw [substs_leF_imp] at h1'
  have h3 := lenBoxNat_mp h1' h2
  refine lenBoxNat_codeBound_mono ?_ h3
  have hψt : formulaLenMeta ((psiF p ⇜ ![t] : Sentence LAct) : Proposition LAct) ≤ fψ * (6 * s + 2) :=
    formulaLenMeta_subst_binNumeralMeta_le (psiF p) k
  have hleF : formulaLenMeta ((leF (↑kHat) t : Sentence LAct) : Proposition LAct) ≤ 2 * a + 2 * (6 * s + 1) + 3 := by
    rw [formulaLenMeta_leF_sentence, ht, termLenMeta_emb_lMap_binNumeralMeta]
    have : termLenMeta (Rew.emb (binNumeralMeta k) : SyntacticSemiterm ℒₒᵣ 0) ≤ 6 * s + 1 := termLenMeta_binNumeralMeta k
    omega
  calc _ ≤ N₃ + 5 * (fχ * (6 * s + 2)) + 3 * fχ + 6 * s + 8 + (C₀ + C₁ * s * s)
        + 10 * ((2 * a + 2 * (6 * s + 1) + 3) + fψ * (6 * s + 2)) + 9 := by gcongr
    _ = N₃ + 13 * fχ + 8 + C₀ + 20 * a + 50 + 20 * fψ + 9 + (30 * fχ + 126 + 60 * fψ) * s
        + C₁ * s * s := by ring

end fromTruth

/-! ### 5. The family's box, found with a polynomial slack to spare -/

section found

/-- **The family's box is found within its budget, with a POLYNOMIAL slack to spare**: given bounded inner
necessitation and the family's Löb premise at the slack `S·(‖k‖ + 1)^e`, for all large `k : ℕ` the `k`-instance of
`p` has a `TAct`-proof code of some length `a` with `a + S·(‖k‖ + 1)^e ≤ k` (`SlackFits`, in the model's own
order — hand it to the consumer's `V`-generic lemma at `V := ℕ`). -/
theorem family_found_poly (p : Semisentence LAct 1) {S e d : ℕ} (hE : BoundedInnerNec d)
    (hs : LoebSoundPoly p S e) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∃ a : ℕ,
      SlackFits S e k a ∧ LenBoxUnbounded TAct a (instB (⌜p⌝ : ℕ) k) := by
  obtain ⟨kHat₁, hchain⟩ := exists_chain_slack p hE S e
  obtain ⟨kHat, K₀, K₁, K₂, hmeta⟩ := exists_psiF_instance_length_of_true p (psiF_true_poly p hE hs)
  refine ⟨kHat₁ + kHat + 2 ^ (K₀ + K₁ + K₂ + 1), fun k hk ↦ ?_⟩
  have h2pow : 2 ≤ 2 ^ (K₀ + K₁ + K₂ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) 2
  have hbox : LenBoxUnbounded TAct (gBudget k) (instB (⌜psiF p⌝ : ℕ) k) := by
    have h := hmeta k (by omega)
    rw [← lenBox_nat, ← lenBoxUnbounded_iff_lenBox] at h
    have hq : instB (⌜psiF p⌝ : ℕ) k = ⌜(psiF p ⇜ ![Semiterm.lMap emb (binNumeralMeta k)] : Sentence LAct)⌝ := by
      have := quote_instB (V := ℕ) (psiF p) k
      rwa [natCast_nat] at this
    rw [← hq] at h
    refine lenBoxUnbounded_mono_V ?_ h
    have hsize : K₀ + K₁ + K₂ + 1 ≤ Nat.size k := Nat.lt_size.mpr (by omega)
    have hcube := quadratic_le_cube K₀ K₁ K₂ (Nat.size k) hsize
    unfold gBudget
    rw [← size_eq_length]
    exact le_def.mpr (Nat.eq_or_lt_of_le hcube)
  exact hchain ℕ k (le_def.mpr (Or.inr (by rw [natCast_nat]; omega))) hbox

end found

end ArithS
