import ArithS.Cells.ReflKit

/-!
# ArithS.Cells.ReflFamily — a statement "up to a level", carried by a padded sentence (2026-12-02)

The Löb assembly has ONE inner necessitation: for a one-variable `χ`, a proof of `χ(n)` within `‖n‖³` yields a
proof of "`χ(n)` has a proof within `‖n‖³`" (`BoundedInnerNec`, degree 16). Its budget is tied to the bit length of
its own variable. To use it for a statement about a SECOND number `m` whose proof is polynomial in `m` — far longer
than `‖m‖³` — the variable is turned into PADDING: a number `n` of which only the bit length matters.

For a two-variable `H` (generic here; `Cells/ReflBudget` takes reflection for Cupod's guard):

* `upTo H (L) := ∀ k m, m ≤ L → H(m, k)` — `H` up to the level `L`.
* `chi r H (n) := ∀ L l a b d, l = ‖n‖ → a = ‖L‖ → b = ‖l‖ → r·a = d → d ≤ b → upTo H (L)` — `H` up to every
  level `L` with `r·‖L‖ ≤ ‖‖n‖‖`, i.e. about `L^r ≤ ‖n‖`. The relation is written with bit lengths and one product
  of small numbers: exactly what the numeral provers deliver, and no power is ever computed.

Two transfers, in every model, each at a cost quadratic in the bit lengths:

* **out of `χ`** (`exists_use_chi`): for `r·‖m‖ ≤ ‖‖n‖‖`, a proof of `χ(n)` gives a proof of `H(m, k)`;
* **into `χ`** (`exists_wrap_chi`): for `‖‖n‖‖ < r·‖Λ‖`, a proof of `upTo H (Λ)` gives a proof of `χ(n)` — one
  uniform theorem of `TAct` (`tact_zThm`: every `L` with `r·‖L‖ ≤ ‖‖n‖‖` is below `Λ`; by completeness, for every
  `H`), instantiated at six numerals.

No pairing of `m` and `n` is needed: the level is read off the bit length of `n`, and `k` is quantified inside.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. A two-variable sentence for every first argument up to a level -/

section upTo

variable (H : Semisentence LAct 2)

/-! The three-variable context: `#0 = m`, `#1 = k`, `#2 = L`. -/

/-- `m ≤ L`. -/
noncomputable def uA : Semisentence LAct 3 := fact2S leS #0 #2
/-- `H(m, k)`, re-indexed. -/
noncomputable def uR : Semisentence LAct 3 := fact2S H #0 #1
noncomputable def uBody : Semisentence LAct 3 := uA 🡒 uR H
noncomputable def upTo1 : Semisentence LAct 2 := ∀¹ uBody H

/-- **`H` up to the level `L`**: `upTo H (L) := ∀ k m, m ≤ L → H(m, k)`. -/
noncomputable def upTo : Semisentence LAct 1 := ∀¹ upTo1 H

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem eval_upTo_iff (L : V) :
    Semiformula.Eval (s := stdReadingV V) ![L] Empty.elim (upTo H) ↔
      ∀ k m : V, m ≤ L → Semiformula.Eval (s := stdReadingV V) ![m, k] Empty.elim H := by
  unfold upTo upTo1 uBody uA uR
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
    eval_fact2S, eval_leS, Semiterm.val_bvar]
  exact Iff.rfl

lemma lMap_swap_upTo : Semiformula.lMap swap (upTo H) = upTo (Semiformula.lMap swap H) := by
  unfold upTo upTo1 uBody uA uR
  simp [lMap_swap_fact2S, lMap_swap_leS]

variable (m k L : V)

lemma hwU : IsSemitermVec LAct ((3 : ℕ) : V) 0 (numVec [m, k, L]) := numVec_semitermVec 0 [m, k, L]

theorem inst_uA : subst LAct (numVec [m, k, L]) (⌜uA⌝ : V) = leFact (binNumeral m) (binNumeral L) := by
  unfold uA
  rw [subst_quote_fact2S leS _ _ (hwU m k L), termSubst_bvar_numVec _ 0 (by simp),
    termSubst_bvar_numVec _ 2 (by simp)]
  rfl

theorem inst_uR : subst LAct (numVec [m, k, L]) (⌜uR H⌝ : V) = inst2 (⌜H⌝ : V) m k := by
  unfold uR
  rw [subst_quote_fact2S H _ _ (hwU m k L), termSubst_bvar_numVec _ 0 (by simp),
    termSubst_bvar_numVec _ 1 (by simp)]
  rfl

end upTo

/-! ### 2. The padded sentence `χ(n)` -/

section chi

variable (r : ℕ) (H : Semisentence LAct 2)

/-! The six-variable context: `#0 = d`, `#1 = b`, `#2 = a`, `#3 = l`, `#4 = L`, `#5 = n`. -/

/-- `l = ‖n‖`. -/
noncomputable def xF1 : Semisentence LAct 6 := fact2S lengthS #3 #5
/-- `a = ‖L‖`. -/
noncomputable def xF2 : Semisentence LAct 6 := fact2S lengthS #2 #4
/-- `b = ‖l‖`. -/
noncomputable def xF3 : Semisentence LAct 6 := fact2S lengthS #1 #3
/-- `r̄·a = d`. -/
noncomputable def xF4 : Semisentence LAct 6 := fact2S eqS (renN 2 (cMulA r)) #0
/-- `d ≤ b`. -/
noncomputable def xF5 : Semisentence LAct 6 := fact2S leS #0 #1
/-- `upTo H (L)`, re-indexed. -/
noncomputable def xR : Semisentence LAct 6 := fact1S (upTo H) #4

noncomputable def xR5 : Semisentence LAct 6 := xF5 🡒 xR H
noncomputable def xR4 : Semisentence LAct 6 := xF4 r 🡒 xR5 H
noncomputable def xR3 : Semisentence LAct 6 := xF3 🡒 xR4 r H
noncomputable def xR2 : Semisentence LAct 6 := xF2 🡒 xR3 r H
noncomputable def xBody : Semisentence LAct 6 := xF1 🡒 xR2 r H
noncomputable def chi4 : Semisentence LAct 5 := ∀¹ xBody r H
noncomputable def chi3 : Semisentence LAct 4 := ∀¹ chi4 r H
noncomputable def chi2 : Semisentence LAct 3 := ∀¹ chi3 r H
noncomputable def chi1 : Semisentence LAct 2 := ∀¹ chi2 r H

/-- **`H` up to every level whose `r`-th power fits in the bit length of `n`**:
`chi r H (n) := ∀ L l a b d, l = ‖n‖ → a = ‖L‖ → b = ‖l‖ → r·a = d → d ≤ b → upTo H (L)` — that is,
`r·‖L‖ ≤ ‖‖n‖‖`, written with the values the numeral provers deliver. `n` is PADDING: only its bit length
matters, and `‖n‖³` is the budget the inner necessitation of the Löb assembly works at. -/
noncomputable def chi : Semisentence LAct 1 := ∀¹ chi1 r H

theorem eval_chi_iff (n : V) :
    Semiformula.Eval (s := stdReadingV V) ![n] Empty.elim (chi r H) ↔
      ∀ L l a b d : V, l = ‖n‖ → a = ‖L‖ → b = ‖l‖ → (r : V) * a = d → d ≤ b →
        Semiformula.Eval (s := stdReadingV V) ![L] Empty.elim (upTo H) := by
  unfold chi chi1 chi2 chi3 chi4 xBody xR2 xR3 xR4 xR5 xR xF1 xF2 xF3 xF4 xF5
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
    eval_fact2S, eval_fact1S, eval_leS, eval_lengthS, eval_eqS, val_renN, val_cMulA, Semiterm.val_bvar]
  exact Iff.rfl

lemma lMap_swap_chi : Semiformula.lMap swap (chi r H) = chi r (Semiformula.lMap swap H) := by
  unfold chi chi1 chi2 chi3 chi4 xBody xR2 xR3 xR4 xR5 xR xF1 xF2 xF3 xF4 xF5
  simp [lMap_swap_fact2S, lMap_swap_fact1S, lMap_swap_leS, lMap_swap_lengthS, lMap_swap_eqS, lMap_swap_renN,
    lMap_swap_cMulA, lMap_swap_upTo]

variable (d b a l L n : V)

lemma hwX : IsSemitermVec LAct ((6 : ℕ) : V) 0 (numVec [d, b, a, l, L, n]) :=
  numVec_semitermVec 0 [d, b, a, l, L, n]

theorem inst_xF1 :
    subst LAct (numVec [d, b, a, l, L, n]) (⌜xF1⌝ : V) = lengthFact (binNumeral l) (binNumeral n) := by
  unfold xF1
  rw [subst_quote_fact2S lengthS _ _ (hwX d b a l L n), termSubst_bvar_numVec _ 3 (by simp),
    termSubst_bvar_numVec _ 5 (by simp)]
  rfl

theorem inst_xF2 :
    subst LAct (numVec [d, b, a, l, L, n]) (⌜xF2⌝ : V) = lengthFact (binNumeral a) (binNumeral L) := by
  unfold xF2
  rw [subst_quote_fact2S lengthS _ _ (hwX d b a l L n), termSubst_bvar_numVec _ 2 (by simp),
    termSubst_bvar_numVec _ 4 (by simp)]
  rfl

theorem inst_xF3 :
    subst LAct (numVec [d, b, a, l, L, n]) (⌜xF3⌝ : V) = lengthFact (binNumeral b) (binNumeral l) := by
  unfold xF3
  rw [subst_quote_fact2S lengthS _ _ (hwX d b a l L n), termSubst_bvar_numVec _ 1 (by simp),
    termSubst_bvar_numVec _ 3 (by simp)]
  rfl

theorem inst_xF4 :
    subst LAct (numVec [d, b, a, l, L, n]) (⌜xF4 r⌝ : V) =
      eqFact (binNumeral (r : V) ^* binNumeral a) (binNumeral d) := by
  unfold xF4
  rw [subst_quote_fact2S eqS _ _ (hwX d b a l L n), termSubst_renN_numVec _ 2 _ (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  show subst LAct (termSubst LAct (binNumeral a ∷ (0 : V)) _ ∷ binNumeral d ∷ 0) _ = _
  rw [termSubst_cMulA]
  rfl

theorem inst_xF5 :
    subst LAct (numVec [d, b, a, l, L, n]) (⌜xF5⌝ : V) = leFact (binNumeral d) (binNumeral b) := by
  unfold xF5
  rw [subst_quote_fact2S leS _ _ (hwX d b a l L n), termSubst_bvar_numVec _ 0 (by simp),
    termSubst_bvar_numVec _ 1 (by simp)]
  rfl

theorem inst_xR : subst LAct (numVec [d, b, a, l, L, n]) (⌜xR H⌝ : V) = instB (⌜upTo H⌝ : V) L := by
  unfold xR
  exact subst_fact1S_bvar_numVec (upTo H) [d, b, a, l, L, n] rfl 4 (by simp)

end chi

/-! ### 3. Out of `χ`: from a proof of `χ(n)` to a proof of `H(m, k)` -/

section useChi

/-- Numerals of bit length at most the scale have at most `7·s` symbols. -/
lemma termLen_binNumeral_le_scale {y s : V} (hs : 1 ≤ s) (hy : ‖y‖ ≤ s) : termLen LAct (binNumeral y) ≤ 7 * s :=
  calc termLen LAct (binNumeral y) ≤ 6 * ‖y‖ + 1 := termLen_binNumeral_le_V y
    _ ≤ 6 * s + s := add_le_add (mul_le_mul' le_rfl hy) hs
    _ = 7 * s := by ring

/-- The scale `(r + 2)·X` dominates `X` and `r·u + r + 1` for `u + 2 ≤ X`. -/
lemma scale_ge (r : ℕ) {X : V} : X ≤ ((r + 2 : ℕ) : V) * X :=
  le_mul_of_one_le_left (by simp) (by push_cast; exact le_trans (by norm_num) le_add_self)

lemma scale_ge' (r : ℕ) {X u : V} (hu : u + 2 ≤ X) : (r : V) * u + (r : V) + 1 ≤ ((r + 2 : ℕ) : V) * X := by
  calc (r : V) * u + (r : V) + 1 ≤ (r : V) * u + (r : V) * 2 + 2 * 2 := by
        refine add_le_add (add_le_add le_rfl (le_mul_of_one_le_right (by simp) one_le_two)) (by norm_num)
    _ ≤ (r : V) * (u + 2) + 2 * (u + 2) := by
        rw [mul_add]; exact add_le_add le_rfl (mul_le_mul' le_rfl le_add_self)
    _ = ((r + 2 : ℕ) : V) * (u + 2) := by push_cast; ring
    _ ≤ ((r + 2 : ℕ) : V) * X := mul_le_mul' le_rfl hu

/-- **Out of `χ`.** For `r·‖m‖ ≤ ‖‖n‖‖`, a proof of `χ(n)` of length `c` gives a proof of `H(m, k)` of length
`c + S·(‖n‖ + ‖k‖ + 2)²`, in every model: seven instantiations and six cuts — three bit lengths, one product of
small numbers, two comparisons. -/
theorem exists_use_chi (r : ℕ) (hr : 1 ≤ r) (H : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (m n k c : V), (r : V) * ‖m‖ ≤ ‖‖n‖‖ →
      LenBoxUnbounded TAct c (instB (⌜chi r H⌝ : V) n) →
      LenBoxUnbounded TAct (c + (S : V) * ((‖n‖ + ‖k‖ + 2) * (‖n‖ + ‖k‖ + 2))) (inst2 (⌜H⌝ : V) m k) := by
  obtain ⟨K, hK⟩ := exists_lengthFact_proofs_quad'
  obtain ⟨Sm, hSm⟩ := exists_mulFact_small
  obtain ⟨Sle, hle⟩ := exists_leFact_proofs_quad
  obtain ⟨I₁, hI₁⟩ := exists_inst_step_lin (n := 1) (chi1 r H)
  obtain ⟨I₂, hI₂⟩ := exists_inst_step_lin (n := 2) (chi2 r H)
  obtain ⟨I₃, hI₃⟩ := exists_inst_step_lin (n := 3) (chi3 r H)
  obtain ⟨I₄, hI₄⟩ := exists_inst_step_lin (n := 4) (chi4 r H)
  obtain ⟨I₅, hI₅⟩ := exists_inst_step_lin (n := 5) (xBody r H)
  obtain ⟨M₁, hM₁⟩ := exists_mp_step_lin xF1 (xR2 r H)
  obtain ⟨M₂, hM₂⟩ := exists_mp_step_lin xF2 (xR3 r H)
  obtain ⟨M₃, hM₃⟩ := exists_mp_step_lin xF3 (xR4 r H)
  obtain ⟨M₄, hM₄⟩ := exists_mp_step_lin (xF4 r) (xR5 H)
  obtain ⟨M₅, hM₅⟩ := exists_mp_step_lin xF5 (xR H)
  obtain ⟨J₁, hJ₁⟩ := exists_inst_step_lin (n := 1) (upTo1 H)
  obtain ⟨J₂, hJ₂⟩ := exists_inst_step_lin (n := 2) (uBody H)
  obtain ⟨M₆, hM₆⟩ := exists_mp_step_lin uA (uR H)
  refine ⟨(I₁ + I₂ + I₃ + I₄ + I₅ + K + M₁ + K + M₂ + K + M₃ + Sm + M₄ + Sle + M₅ + J₁ + J₂ + Sle + M₆)
    * (r + 2) * (r + 2), fun V _ _ m n k c hrel h0 ↦ ?_⟩
  obtain ⟨s, hsdef⟩ : ∃ s : V, s = ((r + 2 : ℕ) : V) * (‖n‖ + ‖k‖ + 2) := ⟨_, rfl⟩
  have hr' : (1 : V) ≤ (r : V) := by
    have : ((1 : ℕ) : V) ≤ (r : V) := Nat.cast_le.mpr hr
    simpa using this
  have hX : ‖n‖ + ‖k‖ + 2 ≤ s := hsdef ▸ scale_ge r
  have hs : (1 : V) ≤ s := le_trans (le_trans (by norm_num) le_add_self) hX
  have hss : s ≤ s * s := le_mul_of_one_le_right (by simp) hs
  -- the values: `d ≤ b ≤ l ≤ n`, `a ≤ b`
  have ha_d : ‖m‖ ≤ (r : V) * ‖m‖ := le_mul_of_one_le_left (by simp) hr'
  have hb_l : ‖‖n‖‖ ≤ ‖n‖ := length_le _
  have hl_n : ‖n‖ ≤ n := length_le _
  have hd_n : (r : V) * ‖m‖ ≤ n := le_trans hrel (le_trans hb_l hl_n)
  have hn_s : ‖n‖ ≤ s := le_trans (le_trans le_self_add le_self_add) hX
  have hk_s : ‖k‖ ≤ s := le_trans (le_trans le_add_self le_self_add) hX
  have hm_s : ‖m‖ ≤ s := le_trans (le_trans ha_d (le_trans hrel hb_l)) hn_s
  have hle_n : ∀ y : V, y ≤ n → termLen LAct (binNumeral y) ≤ 7 * s := fun y hy ↦
    termLen_binNumeral_le_scale hs (le_trans (length_monotone hy) hn_s)
  have tn := termLen_binNumeral_le_scale hs hn_s
  have tk := termLen_binNumeral_le_scale hs hk_s
  have tm := termLen_binNumeral_le_scale hs hm_s
  have tl := hle_n _ hl_n
  have tb := hle_n _ (le_trans hb_l hl_n)
  have ta := hle_n _ (le_trans (le_trans ha_d hrel) (le_trans hb_l hl_n))
  have td := hle_n _ hd_n
  have hall : ∀ y ∈ [(r : V) * ‖m‖, ‖‖n‖‖, ‖m‖, ‖n‖, m, n], termLen LAct (binNumeral y) ≤ 7 * s := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [td, tb, ta, tl, tm, tn]
  -- the five instantiations
  have h1 := hI₁ V [n] m s c rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h0
  have h2 := hI₂ V [m, n] ‖n‖ s _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h1
  have h3 := hI₃ V [‖n‖, m, n] ‖m‖ s _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h2
  have h4 := hI₄ V [‖m‖, ‖n‖, m, n] ‖‖n‖‖ s _ rfl hs (fun y hy ↦ hall y (by simp at hy ⊢; tauto)) h3
  have h5 := hI₅ V [‖‖n‖‖, ‖m‖, ‖n‖, m, n] ((r : V) * ‖m‖) s _ rfl hs hall h4
  -- the five facts
  have sq : ∀ u : V, u ≤ s → (u + 1) * (u + 1) ≤ (s + 1) * (s + 1) := fun u hu ↦
    mul_le_mul' (add_le_add hu le_rfl) (add_le_add hu le_rfl)
  have hs1 : ∀ u : V, u + 1 ≤ s → (u + 1) * (u + 1) ≤ s * s := fun u hu ↦ mul_le_mul' hu hu
  have hn1 : ‖n‖ + 1 ≤ s := le_trans (by
    calc ‖n‖ + 1 ≤ ‖n‖ + (‖k‖ + 2) := add_le_add le_rfl (le_trans one_le_two le_add_self)
      _ = ‖n‖ + ‖k‖ + 2 := by ring) hX
  have p1 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖n‖) (binNumeral n)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ hn1)) (hK V n)
  have hm1 : ‖m‖ + 1 ≤ s := le_trans (add_le_add (le_trans ha_d (le_trans hrel hb_l)) le_rfl) hn1
  have p2 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖m‖) (binNumeral m)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ hm1)) (hK V m)
  have hb1 : ‖‖n‖‖ + 1 ≤ s := le_trans (add_le_add hb_l le_rfl) hn1
  have p3 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖‖n‖‖) (binNumeral ‖n‖)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ hb1)) (hK V ‖n‖)
  have hz1 : ‖‖n‖‖ + (r : V) + 1 ≤ s := by
    have := scale_ge' (V := V) r (X := ‖n‖ + ‖k‖ + 2) (u := ‖n‖) (by
      rw [add_assoc]; exact add_le_add le_rfl le_add_self)
    rw [← hsdef] at this
    refine le_trans ?_ this
    calc ‖‖n‖‖ + (r : V) + 1 ≤ ‖n‖ + (r : V) + 1 := add_le_add (add_le_add hb_l le_rfl) le_rfl
      _ ≤ (r : V) * ‖n‖ + (r : V) + 1 :=
        add_le_add (add_le_add (le_mul_of_one_le_left (by simp) hr') le_rfl) le_rfl
  have p4 : LenBoxUnbounded TAct ((Sm : V) * (s * s)) (mulFact (r : V) ‖m‖) := by
    refine lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (mul_le_mul' hz1 hz1))
      (hSm V (r : V) ‖m‖ (‖‖n‖‖ + (r : V)) (le_trans (le_trans ha_d hrel) le_self_add) ?_)
    calc (r : V) * ‖m‖ + (r : V) + ‖m‖ ≤ ‖‖n‖‖ + (r : V) + ‖‖n‖‖ :=
          add_le_add (add_le_add hrel le_rfl) (le_trans ha_d hrel)
      _ ≤ ‖‖n‖‖ + (r : V) + ‖‖n‖‖ + ((r : V) + ‖‖n‖‖ + (r : V) + ‖‖n‖‖ + (r : V)) := le_self_add
      _ = 2 * (2 * (‖‖n‖‖ + (r : V))) := by ring
  have p5 : LenBoxUnbounded TAct ((Sle : V) * (s * s))
      (leFact (binNumeral ((r : V) * ‖m‖)) (binNumeral ‖‖n‖‖)) :=
    hle V _ _ s hrel (le_trans (add_le_add (length_le _) le_rfl) hb1)
  -- the five cuts
  have g1 := hM₁ V _ s _ _ rfl hs hall h5 (by rw [inst_xF1]; exact p1)
  have g2 := hM₂ V _ s _ _ rfl hs hall g1 (by rw [inst_xF2]; exact p2)
  have g3 := hM₃ V _ s _ _ rfl hs hall g2 (by rw [inst_xF3]; exact p3)
  have g4 := hM₄ V _ s _ _ rfl hs hall g3 (by rw [inst_xF4]; exact p4)
  have g5 := hM₅ V _ s _ _ rfl hs hall g4 (by rw [inst_xF5]; exact p5)
  rw [inst_xR] at g5
  -- `upTo H (m)` at `k`, `m`
  have j1 := hJ₁ V [m] k s _ rfl hs (fun y hy ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    exacts [tk, tm]) g5
  have hall3 : ∀ y ∈ [m, k, m], termLen LAct (binNumeral y) ≤ 7 * s := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    exacts [tm, tk, tm]
  have j2 := hJ₂ V [k, m] m s _ rfl hs hall3 j1
  have p6 : LenBoxUnbounded TAct ((Sle : V) * (s * s)) (leFact (binNumeral m) (binNumeral m)) :=
    hle V m m s le_rfl hm1
  have g6 := hM₆ V _ s _ _ rfl hs hall3 j2 (by rw [inst_uA]; exact p6)
  rw [inst_uR] at g6
  refine lenBoxUnbounded_mono_V ?_ g6
  calc _ ≤ c + (I₁ : V) * (s * s) + (I₂ : V) * (s * s) + (I₃ : V) * (s * s) + (I₄ : V) * (s * s)
        + (I₅ : V) * (s * s) + (K : V) * (s * s) + (M₁ : V) * (s * s) + (K : V) * (s * s) + (M₂ : V) * (s * s)
        + (K : V) * (s * s) + (M₃ : V) * (s * s) + (Sm : V) * (s * s) + (M₄ : V) * (s * s)
        + (Sle : V) * (s * s) + (M₅ : V) * (s * s) + (J₁ : V) * (s * s) + (J₂ : V) * (s * s)
        + (Sle : V) * (s * s) + (M₆ : V) * (s * s) := by gcongr
    _ = _ := by rw [hsdef]; push_cast; ring

end useChi

/-! ### 4. Into `χ`: from a proof of `upTo H (Λ)` to a proof of `χ(n)` -/

section wrap

variable (r : ℕ) (H : Semisentence LAct 2)

/-! The six-variable context: `#0 = d₁`, `#1 = b₁`, `#2 = l₁`, `#3 = q₁`, `#4 = Λ`, `#5 = n`. -/

/-- `l₁ = ‖n‖`. -/
noncomputable def zS1 : Semisentence LAct 6 := fact2S lengthS #2 #5
/-- `b₁ = ‖l₁‖`. -/
noncomputable def zS2 : Semisentence LAct 6 := fact2S lengthS #1 #2
/-- `q₁ = ‖Λ‖`. -/
noncomputable def zS3 : Semisentence LAct 6 := fact2S lengthS #3 #4
/-- `r̄·q₁ = d₁`. -/
noncomputable def zS4 : Semisentence LAct 6 := fact2S eqS (renN 3 (cMulA r)) #0
/-- `b₁ < d₁`. -/
noncomputable def zS5 : Semisentence LAct 6 := fact2S ltS #1 #0
/-- `upTo H (Λ)`. -/
noncomputable def zP : Semisentence LAct 6 := fact1S (upTo H) #4
/-- `χ(n)`. -/
noncomputable def zC : Semisentence LAct 6 := fact1S (chi r H) #5

noncomputable def zR6 : Semisentence LAct 6 := zP H 🡒 zC r H
noncomputable def zR5 : Semisentence LAct 6 := zS5 🡒 zR6 r H
noncomputable def zR4 : Semisentence LAct 6 := zS4 r 🡒 zR5 r H
noncomputable def zR3 : Semisentence LAct 6 := zS3 🡒 zR4 r H
noncomputable def zR2 : Semisentence LAct 6 := zS2 🡒 zR3 r H
noncomputable def zBody : Semisentence LAct 6 := zS1 🡒 zR2 r H

/-- **Monotonicity of `upTo`, in the vocabulary of `χ`**: if `‖‖n‖‖ < r·‖Λ‖` then every `L` with
`r·‖L‖ ≤ ‖‖n‖‖` is below `Λ`, so `upTo H (Λ)` gives `χ(n)`. -/
noncomputable def zThm : Sentence LAct := ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ zBody r H

lemma lMap_swap_zThm : Semiformula.lMap swap (zThm r H) = zThm r (Semiformula.lMap swap H) := by
  unfold zThm zBody zR2 zR3 zR4 zR5 zR6 zC zP zS1 zS2 zS3 zS4 zS5
  simp [lMap_swap_fact2S, lMap_swap_fact1S, lMap_swap_lengthS, lMap_swap_eqS, lMap_swap_ltS, lMap_swap_renN,
    lMap_swap_cMulA, lMap_swap_upTo, lMap_swap_chi]

theorem zThm_true : Semiformula.Eval (s := stdReadingV V) ![] Empty.elim (zThm r H) := by
  unfold zThm zBody zR2 zR3 zR4 zR5 zR6 zC zP zS1 zS2 zS3 zS4 zS5
  simp only [Semiformula.eval_all, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
    eval_fact2S, eval_fact1S, eval_lengthS, eval_eqS, eval_ltS, val_renN, val_cMulA, Semiterm.val_bvar]
  intro n Λ q₁ l₁ b₁ d₁ h1 h2 h3 h4 h5 hP
  have h1' : l₁ = ‖n‖ := h1
  have h2' : b₁ = ‖l₁‖ := h2
  have h3' : q₁ = ‖Λ‖ := h3
  have h4' : (r : V) * q₁ = d₁ := h4
  have h5' : b₁ < d₁ := h5
  have hP' : Semiformula.Eval (s := stdReadingV V) ![Λ] Empty.elim (upTo H) := hP
  show Semiformula.Eval (s := stdReadingV V) ![n] Empty.elim (chi r H)
  rw [eval_chi_iff]
  intro L l a b d e1 e2 e3 e4 e5
  have hlt : L < Λ := by
    by_contra hge
    have hΛL : ‖Λ‖ ≤ ‖L‖ := length_monotone (not_lt.mp hge)
    have : d₁ ≤ b₁ := by
      calc d₁ = (r : V) * ‖Λ‖ := by rw [← h4', h3']
        _ ≤ (r : V) * ‖L‖ := mul_le_mul' le_rfl hΛL
        _ = d := by rw [← e4, e2]
        _ ≤ b := e5
        _ = b₁ := by rw [e3, e1, h2', h1']
    exact absurd h5' (not_lt.mpr this)
  rw [eval_upTo_iff] at hP' ⊢
  exact fun k m hm ↦ hP' k m (le_trans hm (le_of_lt hlt))

theorem tact_zThm : TAct ⊢ zThm r H := by
  refine TAct_complete_of_readings _ fun M _ _ ↦ ?_
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  have key : ∀ H' : Semisentence LAct 2,
      Semiformula.Eval (s := stdReading M) ![] Empty.elim (zThm r H') := fun H' ↦ by
    have := zThm_true (V := M) r H'
    rwa [stdReadingV_eq_stdReading] at this
  refine ⟨key H, ?_⟩
  rw [← Semiformula.eval_lMap (s₂ := stdReading M) (Φ := swap), lMap_swap_zThm]
  exact key _

variable (d₁ b₁ l₁ q₁ Λ n : V)

lemma hwZ : IsSemitermVec LAct ((6 : ℕ) : V) 0 (numVec [d₁, b₁, l₁, q₁, Λ, n]) :=
  numVec_semitermVec 0 [d₁, b₁, l₁, q₁, Λ, n]

theorem inst_zS1 :
    subst LAct (numVec [d₁, b₁, l₁, q₁, Λ, n]) (⌜zS1⌝ : V) = lengthFact (binNumeral l₁) (binNumeral n) := by
  unfold zS1
  rw [subst_quote_fact2S lengthS _ _ (hwZ d₁ b₁ l₁ q₁ Λ n), termSubst_bvar_numVec _ 2 (by simp),
    termSubst_bvar_numVec _ 5 (by simp)]
  rfl

theorem inst_zS2 :
    subst LAct (numVec [d₁, b₁, l₁, q₁, Λ, n]) (⌜zS2⌝ : V) = lengthFact (binNumeral b₁) (binNumeral l₁) := by
  unfold zS2
  rw [subst_quote_fact2S lengthS _ _ (hwZ d₁ b₁ l₁ q₁ Λ n), termSubst_bvar_numVec _ 1 (by simp),
    termSubst_bvar_numVec _ 2 (by simp)]
  rfl

theorem inst_zS3 :
    subst LAct (numVec [d₁, b₁, l₁, q₁, Λ, n]) (⌜zS3⌝ : V) = lengthFact (binNumeral q₁) (binNumeral Λ) := by
  unfold zS3
  rw [subst_quote_fact2S lengthS _ _ (hwZ d₁ b₁ l₁ q₁ Λ n), termSubst_bvar_numVec _ 3 (by simp),
    termSubst_bvar_numVec _ 4 (by simp)]
  rfl

theorem inst_zS4 :
    subst LAct (numVec [d₁, b₁, l₁, q₁, Λ, n]) (⌜zS4 r⌝ : V) =
      eqFact (binNumeral (r : V) ^* binNumeral q₁) (binNumeral d₁) := by
  unfold zS4
  rw [subst_quote_fact2S eqS _ _ (hwZ d₁ b₁ l₁ q₁ Λ n), termSubst_renN_numVec _ 3 _ (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  show subst LAct (termSubst LAct (binNumeral q₁ ∷ (0 : V)) _ ∷ binNumeral d₁ ∷ 0) _ = _
  rw [termSubst_cMulA]
  rfl

theorem inst_zS5 :
    subst LAct (numVec [d₁, b₁, l₁, q₁, Λ, n]) (⌜zS5⌝ : V) = ltFact (binNumeral b₁) (binNumeral d₁) := by
  unfold zS5
  rw [subst_quote_fact2S ltS _ _ (hwZ d₁ b₁ l₁ q₁ Λ n), termSubst_bvar_numVec _ 1 (by simp),
    termSubst_bvar_numVec _ 0 (by simp)]
  rfl

theorem inst_zP : subst LAct (numVec [d₁, b₁, l₁, q₁, Λ, n]) (⌜zP H⌝ : V) = instB (⌜upTo H⌝ : V) Λ := by
  unfold zP
  exact subst_fact1S_bvar_numVec (upTo H) [d₁, b₁, l₁, q₁, Λ, n] rfl 4 (by simp)

theorem inst_zC : subst LAct (numVec [d₁, b₁, l₁, q₁, Λ, n]) (⌜zC r H⌝ : V) = instB (⌜chi r H⌝ : V) n := by
  unfold zC
  exact subst_fact1S_bvar_numVec (chi r H) [d₁, b₁, l₁, q₁, Λ, n] rfl 5 (by simp)

end wrap

section wrapBox

/-- **A `TAct`-theorem `∀ x₅ … x₀, φ` at six numerals, at a linear cost**, in every model. -/
theorem exists_inst6 (φ : Semisentence LAct 6) (h : TAct ⊢ (∀¹ ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ φ : Sentence LAct)) :
    ∃ C : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x₅ x₄ x₃ x₂ x₁ x₀ s : V), 1 ≤ s →
      (∀ w ∈ [x₀, x₁, x₂, x₃, x₄, x₅], termLen LAct (binNumeral w) ≤ 7 * s) →
      LenBoxUnbounded TAct ((C : V) * s) (subst LAct (numVec [x₀, x₁, x₂, x₃, x₄, x₅]) (⌜φ⌝ : V)) := by
  obtain ⟨N₀, hN₀⟩ := exists_lenBoxUnbounded_V_of_proof _ h
  obtain ⟨I₁, hI₁⟩ := exists_inst_step_lin (n := 1) (∀¹ ∀¹ ∀¹ ∀¹ φ)
  obtain ⟨I₂, hI₂⟩ := exists_inst_step_lin (n := 2) (∀¹ ∀¹ ∀¹ φ)
  obtain ⟨I₃, hI₃⟩ := exists_inst_step_lin (n := 3) (∀¹ ∀¹ φ)
  obtain ⟨I₄, hI₄⟩ := exists_inst_step_lin (n := 4) (∀¹ φ)
  obtain ⟨I₅, hI₅⟩ := exists_inst_step_lin (n := 5) φ
  set f := formulaLenMeta ((∀¹ ∀¹ ∀¹ ∀¹ ∀¹ φ : Semisentence LAct 1) : Semiproposition LAct 1) with hf
  refine ⟨N₀ + 5 * (f * (7 * 1)) + 3 * f + 7 * 1 + 7 + I₁ + I₂ + I₃ + I₄ + I₅,
    fun V _ _ x₅ x₄ x₃ x₂ x₁ x₀ s hs hB ↦ ?_⟩
  have hx : termLen LAct (binNumeral x₅) ≤ 7 * s := hB x₅ (by simp)
  have h0 := hN₀ V
  rw [quote_all_sentence] at h0
  have h1 := lenBoxUnbounded_instB_V' (k := x₅)
    (Sentence.quote_isSemiformul₁ (∀¹ ∀¹ ∀¹ ∀¹ ∀¹ φ : Semisentence LAct 1)) h0
  rw [instB_eq_numVec] at h1
  have h2 := hI₁ V [x₅] x₄ s _ rfl hs (fun w hw ↦ hB w (by simp at hw ⊢; tauto)) h1
  have h3 := hI₂ V [x₄, x₅] x₃ s _ rfl hs (fun w hw ↦ hB w (by simp at hw ⊢; tauto)) h2
  have h4 := hI₃ V [x₃, x₄, x₅] x₂ s _ rfl hs (fun w hw ↦ hB w (by simp at hw ⊢; tauto)) h3
  have h5 := hI₄ V [x₂, x₃, x₄, x₅] x₁ s _ rfl hs (fun w hw ↦ hB w (by simp at hw ⊢; tauto)) h4
  have h6 := hI₅ V [x₁, x₂, x₃, x₄, x₅] x₀ s _ rfl hs hB h5
  refine lenBoxUnbounded_mono_V ?_ h6
  rw [formulaLen_quoteₙ, ← hf]
  have h7 : PLE s (7 * s) (7 * 1) 1 := PLE.mono hs (PLE.mul (PLE.literal 7) PLE.var) le_rfl (by omega)
  have cst : ∀ a : ℕ, PLE s (a : V) a 1 := fun a ↦ PLE.mono hs (PLE.const a) le_rfl (Nat.zero_le 1)
  have litc : ∀ (n : ℕ) [n.AtLeastTwo], PLE s (OfNat.ofNat n : V) n 1 := fun n _ ↦
    PLE.mono hs (PLE.literal n) le_rfl (Nat.zero_le 1)
  have smul : ∀ (n : ℕ) [n.AtLeastTwo] {u : V} {a : ℕ}, PLE s u a 1 → PLE s ((OfNat.ofNat n : V) * u) (n * a) 1 :=
    fun n _ u a hu ↦ PLE.mono hs (PLE.mul (PLE.literal n) hu) le_rfl (by omega)
  have cmul : ∀ (c : ℕ) {u : V} {a : ℕ}, PLE s u a 1 → PLE s ((c : V) * u) (c * a) 1 := fun c u a hu ↦
    PLE.mono hs (PLE.mul (PLE.const c) hu) le_rfl (by omega)
  have lin : ∀ I : ℕ, PLE s ((I : V) * s) I 1 := fun I ↦ le_of_eq (by rw [pow_one])
  have hc : PLE s ((N₀ : V) + 5 * ((f : V) * (7 * s)) + 3 * (f : V) + 7 * s + 7 + (I₁ : V) * s + (I₂ : V) * s
        + (I₃ : V) * s + (I₄ : V) * s + (I₅ : V) * s)
      (N₀ + 5 * (f * (7 * 1)) + 3 * f + 7 * 1 + 7 + I₁ + I₂ + I₃ + I₄ + I₅) 1 :=
    (((((((((cst N₀).add (smul 5 (cmul f h7))).add (smul 3 (cst f))).add h7).add (litc 7)).add (lin I₁)).add
      (lin I₂)).add (lin I₃)).add (lin I₄)).add (lin I₅)
  calc _ ≤ (N₀ : V) + 5 * ((f : V) * (7 * s)) + 3 * (f : V) + 7 * s + 7 + (I₁ : V) * s + (I₂ : V) * s
        + (I₃ : V) * s + (I₄ : V) * s + (I₅ : V) * s := by gcongr
    _ ≤ _ := le_trans hc (le_of_eq (by rw [pow_one]))

/-- **Into `χ`.** For `‖‖n‖‖ < r·‖Λ‖`, a proof of `upTo H (Λ)` of length `c` gives a proof of `χ(n)` of length
`c + S·(‖n‖ + ‖Λ‖ + 2)²`, in every model: the uniform theorem `zThm` at six numerals, five closed facts and the
given proof cut away. -/
theorem exists_wrap_chi (r : ℕ) (hr : 1 ≤ r) (H : Semisentence LAct 2) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n Λ c : V), ‖‖n‖‖ < (r : V) * ‖Λ‖ →
      LenBoxUnbounded TAct c (instB (⌜upTo H⌝ : V) Λ) →
      LenBoxUnbounded TAct (c + (S : V) * ((‖n‖ + ‖Λ‖ + 2) * (‖n‖ + ‖Λ‖ + 2))) (instB (⌜chi r H⌝ : V) n) := by
  obtain ⟨C₀, hW⟩ := exists_inst6 (zBody r H) (tact_zThm r H)
  obtain ⟨K, hK⟩ := exists_lengthFact_proofs_quad'
  obtain ⟨Sm, hSm⟩ := exists_mulFact_small
  obtain ⟨Kc, hcmp⟩ := exists_cmp_quad
  obtain ⟨M₁, hM₁⟩ := exists_mp_step_lin zS1 (zR2 r H)
  obtain ⟨M₂, hM₂⟩ := exists_mp_step_lin zS2 (zR3 r H)
  obtain ⟨M₃, hM₃⟩ := exists_mp_step_lin zS3 (zR4 r H)
  obtain ⟨M₄, hM₄⟩ := exists_mp_step_lin (zS4 r) (zR5 r H)
  obtain ⟨M₅, hM₅⟩ := exists_mp_step_lin zS5 (zR6 r H)
  obtain ⟨M₆, hM₆⟩ := exists_mp_step_lin (zP H) (zC r H)
  refine ⟨(C₀ + K + M₁ + K + M₂ + K + M₃ + Sm + M₄ + Kc + M₅ + M₆) * (r + 2) * (r + 2),
    fun V _ _ n Λ c hlt hP ↦ ?_⟩
  obtain ⟨s, hsdef⟩ : ∃ s : V, s = ((r + 2 : ℕ) : V) * (‖n‖ + ‖Λ‖ + 2) := ⟨_, rfl⟩
  have hr' : (1 : V) ≤ (r : V) := by
    have : ((1 : ℕ) : V) ≤ (r : V) := Nat.cast_le.mpr hr
    simpa using this
  have hX : ‖n‖ + ‖Λ‖ + 2 ≤ s := hsdef ▸ scale_ge r
  have hs : (1 : V) ≤ s := le_trans (le_trans (by norm_num) le_add_self) hX
  have hss : s ≤ s * s := le_mul_of_one_le_right (by simp) hs
  have hn_s : ‖n‖ ≤ s := le_trans (le_trans le_self_add le_self_add) hX
  have hΛ_s : ‖Λ‖ ≤ s := le_trans (le_trans le_add_self le_self_add) hX
  have hn1 : ‖n‖ + 1 ≤ s := le_trans (by
    calc ‖n‖ + 1 ≤ ‖n‖ + (‖Λ‖ + 2) := add_le_add le_rfl (le_trans one_le_two le_add_self)
      _ = ‖n‖ + ‖Λ‖ + 2 := by ring) hX
  have hΛ1 : ‖Λ‖ + 1 ≤ s := le_trans (by
    calc ‖Λ‖ + 1 ≤ ‖n‖ + (‖Λ‖ + 2) := le_trans (add_le_add le_rfl one_le_two) le_add_self
      _ = ‖n‖ + ‖Λ‖ + 2 := by ring) hX
  have hz1 : (r : V) * ‖Λ‖ + (r : V) + 1 ≤ s := by
    have := scale_ge' (V := V) r (X := ‖n‖ + ‖Λ‖ + 2) (u := ‖Λ‖) (by
      rw [add_assoc]; exact le_add_self)
    rwa [← hsdef] at this
  have hd_s : (r : V) * ‖Λ‖ ≤ s := le_trans (le_trans le_self_add le_self_add) hz1
  have hd1 : (r : V) * ‖Λ‖ + 1 ≤ s := le_trans (add_le_add le_self_add le_rfl) hz1
  have tn := termLen_binNumeral_le_scale hs hn_s
  have tΛ := termLen_binNumeral_le_scale hs hΛ_s
  have tl := termLen_binNumeral_le_scale hs (le_trans (length_le ‖n‖) hn_s)
  have tb := termLen_binNumeral_le_scale hs (le_trans (length_le ‖‖n‖‖) (le_trans (length_le ‖n‖) hn_s))
  have tq := termLen_binNumeral_le_scale hs (le_trans (length_le ‖Λ‖) hΛ_s)
  have td := termLen_binNumeral_le_scale hs (le_trans (length_le ((r : V) * ‖Λ‖)) hd_s)
  have hall : ∀ y ∈ [(r : V) * ‖Λ‖, ‖‖n‖‖, ‖n‖, ‖Λ‖, Λ, n], termLen LAct (binNumeral y) ≤ 7 * s := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [td, tb, tl, tq, tΛ, tn]
  have hs1 : ∀ u : V, u + 1 ≤ s → (u + 1) * (u + 1) ≤ s * s := fun u hu ↦ mul_le_mul' hu hu
  -- the uniform theorem at the six numerals
  have r0 := hW V n Λ ‖Λ‖ ‖n‖ ‖‖n‖‖ ((r : V) * ‖Λ‖) s hs hall
  -- the five facts
  have p1 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖n‖) (binNumeral n)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ hn1)) (hK V n)
  have p2 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖‖n‖‖) (binNumeral ‖n‖)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ (le_trans (add_le_add (length_le _) le_rfl) hn1))) (hK V ‖n‖)
  have p3 : LenBoxUnbounded TAct ((K : V) * (s * s)) (lengthFact (binNumeral ‖Λ‖) (binNumeral Λ)) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ hΛ1)) (hK V Λ)
  have p4 : LenBoxUnbounded TAct ((Sm : V) * (s * s)) (mulFact (r : V) ‖Λ‖) := by
    refine lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (mul_le_mul' hz1 hz1))
      (hSm V (r : V) ‖Λ‖ ((r : V) * ‖Λ‖ + (r : V))
        (le_trans (le_mul_of_one_le_left (by simp) hr') le_self_add) ?_)
    calc (r : V) * ‖Λ‖ + (r : V) + ‖Λ‖ ≤ (r : V) * ‖Λ‖ + (r : V) + (r : V) * ‖Λ‖ :=
          add_le_add le_rfl (le_mul_of_one_le_left (by simp) hr')
      _ ≤ (r : V) * ‖Λ‖ + (r : V) + (r : V) * ‖Λ‖ + ((r : V) + ((r : V) * ‖Λ‖ + (r : V)) * 2) := le_self_add
      _ = 2 * (2 * ((r : V) * ‖Λ‖ + (r : V))) := by ring
  have p5 : LenBoxUnbounded TAct ((Kc : V) * (s * s))
      (ltFact (binNumeral ‖‖n‖‖) (binNumeral ((r : V) * ‖Λ‖))) :=
    lenBoxUnbounded_mono_V (mul_le_mul' le_rfl (hs1 _ (le_trans (add_le_add (length_le _) le_rfl) hd1)))
      ((hcmp V _ _ (le_of_lt hlt)).2 hlt)
  -- the six cuts
  have g1 := hM₁ V _ s _ _ rfl hs hall r0 (by rw [inst_zS1]; exact p1)
  have g2 := hM₂ V _ s _ _ rfl hs hall g1 (by rw [inst_zS2]; exact p2)
  have g3 := hM₃ V _ s _ _ rfl hs hall g2 (by rw [inst_zS3]; exact p3)
  have g4 := hM₄ V _ s _ _ rfl hs hall g3 (by rw [inst_zS4]; exact p4)
  have g5 := hM₅ V _ s _ _ rfl hs hall g4 (by rw [inst_zS5]; exact p5)
  have g6 := hM₆ V _ s _ _ rfl hs hall g5 (by rw [inst_zP]; exact hP)
  rw [inst_zC] at g6
  refine lenBoxUnbounded_mono_V ?_ g6
  calc _ ≤ (C₀ : V) * (s * s) + (K : V) * (s * s) + (M₁ : V) * (s * s) + (K : V) * (s * s) + (M₂ : V) * (s * s)
        + (K : V) * (s * s) + (M₃ : V) * (s * s) + (Sm : V) * (s * s) + (M₄ : V) * (s * s)
        + (Kc : V) * (s * s) + (M₅ : V) * (s * s) + c + (M₆ : V) * (s * s) := by gcongr
    _ = _ := by rw [hsdef]; push_cast; ring

end wrapBox

end ArithS
