import ArithS.Cells.SquareBudget

/-!
# ArithS.Cells.ReflKit — the kit of the reflection family (2026-12-02)

Generic pieces for `Cells/ReflFamily` and `Cells/ReflBudget`; nothing here mentions a bot.

1. `fact1S S t`: a UNARY sentence applied to a term of an `n`-variable context (`Cells/WideBudget.fact2S`, one
   argument) — the re-indexing of a one-variable family, in particular of a box formula `Box_g χ`
   (`lMap_swap_Box_g`: it does not see the action constants).
2. `cMulA c`: the term `c̄ · #0` for a standard `c`.
3. Numeral facts with no side condition and at their true cost: the length fact for every `m`
   (`exists_lengthFact_proofs_quad'`); a product of numbers below `4z` within `O((z + 1)²)`
   (`exists_mulFact_small`, from `‖l‖² ≤ 3l`).
4. `nec_cost_le`: `4·A·((l³)¹⁶ + 1) ≤ k` from a window on BIT LENGTHS, `T·‖l‖ ≤ ‖k‖` — the cost of one inner
   necessitation at the budget `l³` (degree 16), with the power never computed: `l < 2^‖l‖`, and `2^x ≤ k` iff
   `x < ‖k‖`. `quarter_add`.
5. `QuadFits T B`: the slack "half the budget, `T + 1 ≤ ‖k‖`, and a quarter of the budget for `B·(‖k‖ + 2)²`",
   eventually available (`eventuallyFits_quad`).
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### 1. A unary sentence applied to a term of an `n`-variable context -/

section fact1

/-- **A unary sentence `S` applied to a term** of the `n`-variable context (`Cells/WideBudget.fact2S`, one
argument): the re-indexing of a one-variable family. -/
noncomputable def fact1S {n : ℕ} (S : Semisentence LAct 1) (t : Semiterm LAct Empty n) : Semisentence LAct n :=
  S ⇜ ![t]

theorem quote_fact1S {n : ℕ} (S : Semisentence LAct 1) (t : Semiterm LAct Empty n) :
    (⌜fact1S S t⌝ : V) = subst LAct ((⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : V) ∷ 0) (⌜S⌝ : V) := by
  unfold fact1S
  rw [Sentence.quote_def, Semiformula.coe_subst_eq_subst_coe, Semiformula.quote_def,
    Semiformula.typed_quote_substs, Bootstrapping.Semiformula.val_substs, ← Semiformula.quote_def,
    ← Sentence.quote_def]
  congr 1

/-- **The instance of a unary fact**: substitute into the term. -/
theorem subst_quote_fact1S {n : ℕ} (S : Semisentence LAct 1) (t : Semiterm LAct Empty n) {m w : V}
    (hw : IsSemitermVec LAct (n : V) m w) :
    subst LAct w (⌜fact1S S t⌝ : V) =
      subst LAct (termSubst LAct w (⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : V) ∷ 0) (⌜S⌝ : V) := by
  have ha := semiterm_quote_embₙ (V := V) t
  have hv : IsSemitermVec LAct 1 (n : V) ((⌜(Rew.emb t : SyntacticSemiterm LAct n)⌝ : V) ∷ 0) := by
    rw [show (1 : V) = 0 + 1 by simp]; exact (IsSemitermVec.nil _).adjoin ha
  rw [quote_fact1S, substs_substs (l := 1) (Sentence.quote_isSemiformul₁ S) hw hv, termSubstVec_cons₁ ha.isUTerm]

/-- A unary fact at a variable is the instance at the numeral of that position. -/
theorem subst_fact1S_bvar_numVec {n : ℕ} (S : Semisentence LAct 1) (xs : List V) (hn : xs.length = n) (i : Fin n)
    (h : (i : ℕ) < xs.length) :
    subst LAct (numVec xs) (⌜fact1S S (#i : Semiterm LAct Empty n)⌝ : V) = instB (⌜S⌝ : V) (xs[(i : ℕ)]) := by
  have hw : IsSemitermVec LAct (n : V) 0 (numVec xs) := by
    have := numVec_semitermVec (V := V) 0 xs
    rwa [hn] at this
  rw [subst_quote_fact1S S _ hw, termSubst_bvar_numVec xs i h]
  rfl

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
theorem eval_fact1S {n : ℕ} (S : Semisentence LAct 1) (t : Semiterm LAct Empty n) (b : Fin n → V) :
    Semiformula.Eval (s := stdReadingV V) b Empty.elim (fact1S S t) ↔
      Semiformula.Eval (s := stdReadingV V) ![t.val (s := stdReadingV V) b Empty.elim] Empty.elim S := by
  unfold fact1S
  rw [Semiformula.eval_substs]
  have h0 : (Semiterm.val (s := stdReadingV V) b Empty.elim ∘ ![t]) =
      ![t.val (s := stdReadingV V) b Empty.elim] := by
    funext i; fin_cases i; rfl
  rw [h0]

lemma lMap_swap_fact1S {n : ℕ} (S : Semisentence LAct 1) (t : Semiterm LAct Empty n) :
    Semiformula.lMap swap (fact1S S t) = fact1S (Semiformula.lMap swap S) (Semiterm.lMap swap t) := by
  unfold fact1S
  rw [Semiformula.lMap_subst]
  congr 1
  funext i; fin_cases i; rfl

/-- The box formula of the Löb argument does not see the action constants. -/
lemma lMap_swap_Box_g (χ : Semisentence LAct 1) : Semiformula.lMap swap (Box_g χ) = Box_g χ := by
  rw [Box_g_def, Semiformula.lMap_subst]
  unfold boxCoreA
  rw [lMap_swap_emb]
  congr 1
  funext i; fin_cases i
  · exact term_lMap_swap_emb _
  · rfl

end fact1

/-! ### 2. A standard constant times a variable -/

section cmul

/-- The one-variable `ℒₒᵣ`-term `c̄ · #0`, with `c̄` the binary numeral of the standard number `c`. -/
noncomputable def cmulT1 (c : ℕ) : Semiterm ℒₒᵣ Empty 1 :=
  Semiterm.func Language.ORing.Func.mul ![Rew.bShift (binNumeralMeta c), #0]

lemma cmulT1_eq (c : ℕ) : cmulT1 c = ‘!!(Rew.bShift (binNumeralMeta c)) * #0’ := rfl

/-- The one-variable term `c̄ · #0`, over `LAct`. -/
noncomputable def cMulA (c : ℕ) : Semiterm LAct Empty 1 := Semiterm.lMap emb (cmulT1 c)

lemma termSubst_cMulA (c : ℕ) (x : V) :
    termSubst LAct (binNumeral x ∷ (0 : V)) (⌜(Rew.emb (cMulA c) : SyntacticSemiterm LAct 1)⌝ : V) =
      binNumeral (c : V) ^* binNumeral x := by
  have hc : IsSemiterm LAct 0 (binNumeral (c : V)) := binNumeral_term_LAct _
  unfold cMulA
  rw [term_emb_lMap_emb_n, quote_term_lMap_emb, cmulT1, quote_emb_mul, quote_emb_bShift, quote_emb_bvar_zero,
    ← Semiterm.empty_quote_def, quote_binNumeralMeta, termSubst_qqMul _ hc.isUTerm bvar_zero_uterm, termSubst_bvar,
    nth_adjoin_zero, termSubst_closed _ hc]

lemma val_cMulA (c : ℕ) (x : V) : (cMulA c).val (s := stdReadingV V) ![x] Empty.elim = (c : V) * x := by
  unfold cMulA
  rw [Semiterm.val_lMap, stdReadingV_lMap_emb]
  simp [cmulT1_eq, val_binNumeralMeta_V]

lemma lMap_swap_cMulA (c : ℕ) : Semiterm.lMap swap (cMulA c) = cMulA c := term_lMap_swap_emb _

end cmul

/-! ### 3. Numeral facts about small numbers, and the length fact with no side condition -/

section small

/-- **The length fact within `K·(‖m‖ + 1)²`, for EVERY `m`** (`Cells/QuadLength.exists_lengthFact_proofs_quad` asks
`1 ≤ m`; `m = 0` is one closed fact). -/
theorem exists_lengthFact_proofs_quad' :
    ∃ K : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (m : V),
      LenBoxUnbounded TAct ((K : V) * ((‖m‖ + 1) * (‖m‖ + 1))) (lengthFact (binNumeral ‖m‖) (binNumeral m)) := by
  obtain ⟨K, hK⟩ := exists_lengthFact_proofs_quad
  obtain ⟨S, hS⟩ := exists_lengthFact_proofs
  refine ⟨K + S, fun V _ _ m ↦ ?_⟩
  rcases (Arithmetic.zero_le m).eq_or_lt with h0 | hpos
  · have h := hS V m 1 le_rfl (by rw [← h0]; simp)
    refine lenBoxUnbounded_mono_V ?_ h
    rw [one_pow, mul_one]
    calc (S : V) ≤ ((K + S : ℕ) : V) * 1 := by rw [mul_one]; exact Nat.cast_le.mpr (Nat.le_add_left S K)
      _ ≤ ((K + S : ℕ) : V) * ((‖m‖ + 1) * (‖m‖ + 1)) :=
        mul_le_mul' le_rfl (by
          calc (1 : V) = 1 * 1 := by ring
            _ ≤ (‖m‖ + 1) * (‖m‖ + 1) := mul_le_mul' le_add_self le_add_self)
  · exact lenBoxUnbounded_mono_V (mul_le_mul' (Nat.cast_le.mpr (Nat.le_add_right K S)) le_rfl)
      (hK V m (pos_iff_one_le.mp hpos))

lemma length_two_mul_le' (m : V) : ‖2 * m‖ ≤ ‖m‖ + 1 := by
  rcases (Arithmetic.zero_le m).eq_or_lt with h | h
  · rw [← h]; simp
  · exact le_of_eq (length_two_mul_of_pos h)

/-- `(‖l‖ + 1)⁴ ≤ 25·(l + 1)²` (`‖l‖² ≤ 3l`). -/
lemma small_scale_pow (l : V) : (‖l‖ + 1) ^ 4 ≤ 25 * ((l + 1) * (l + 1)) := by
  have hsq := sq_len_le_three_mul l
  have hl := length_le l
  have h1 : (‖l‖ + 1) ^ 2 ≤ 5 * (l + 1) := by
    calc (‖l‖ + 1) ^ 2 = ‖l‖ ^ 2 + 2 * ‖l‖ + 1 := by ring
      _ ≤ 3 * l + 2 * l + 1 := by gcongr
      _ ≤ 3 * l + 2 * l + 1 + 4 := le_self_add
      _ = 5 * (l + 1) := by ring
  calc (‖l‖ + 1) ^ 4 = (‖l‖ + 1) ^ 2 * (‖l‖ + 1) ^ 2 := by ring
    _ ≤ (5 * (l + 1)) * (5 * (l + 1)) := mul_le_mul' h1 h1
    _ = 25 * ((l + 1) * (l + 1)) := by ring

/-- **A product fact about numbers below `4z` costs `O((z + 1)²)`**: far below the scale of the numerals it sits
among when `z` is a bit length. -/
theorem exists_mulFact_small :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y z : V), y ≤ z →
      x * y + x + y ≤ 2 * (2 * z) →
      LenBoxUnbounded TAct ((S : V) * ((z + 1) * (z + 1))) (mulFact x y) := by
  obtain ⟨Sm, hm⟩ := exists_mulFact_proofs
  refine ⟨Sm * 2025, fun V _ _ x y z hy hxy ↦ ?_⟩
  have h1 : (1 : V) ≤ ‖z‖ + 3 := le_trans (by norm_num) le_add_self
  have h2 : ‖y‖ + 1 ≤ ‖z‖ + 3 := add_le_add (length_monotone hy) (by norm_num)
  have h3 : ‖x * y + x + y‖ ≤ ‖z‖ + 3 := by
    calc ‖x * y + x + y‖ ≤ ‖2 * (2 * z)‖ := length_monotone hxy
      _ ≤ ‖2 * z‖ + 1 := length_two_mul_le' _
      _ ≤ (‖z‖ + 1) + 1 := add_le_add (length_two_mul_le' _) le_rfl
      _ ≤ ‖z‖ + 3 := by rw [add_assoc]; exact add_le_add le_rfl (by norm_num)
  refine lenBoxUnbounded_mono_V ?_ (hm V x y (‖z‖ + 3) h1 h2 h3)
  have h4 : ‖z‖ + 3 ≤ 3 * (‖z‖ + 1) := by
    calc ‖z‖ + 3 ≤ 3 * ‖z‖ + 3 := add_le_add (le_mul_of_one_le_left (by simp) (by norm_num)) le_rfl
      _ = 3 * (‖z‖ + 1) := by ring
  calc (Sm : V) * (‖z‖ + 3) ^ 4 ≤ (Sm : V) * (3 * (‖z‖ + 1)) ^ 4 := by gcongr
    _ = (Sm : V) * 81 * (‖z‖ + 1) ^ 4 := by ring
    _ ≤ (Sm : V) * 81 * (25 * ((z + 1) * (z + 1))) := mul_le_mul' le_rfl (small_scale_pow z)
    _ = ((Sm * 2025 : ℕ) : V) * ((z + 1) * (z + 1)) := by push_cast; ring

end small

/-! ### 4. The cost of one inner necessitation, against a window on bit lengths -/

section cost

lemma exp_pow (x : V) (n : ℕ) : Exp.exp x ^ n = Exp.exp ((n : V) * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← exp_add]
    congr 1
    push_cast
    ring

/-- **`4·A·((l³)¹⁶ + 1) ≤ k` from a window on BIT LENGTHS**: `T·‖l‖ ≤ ‖k‖` and `T + 1 ≤ ‖k‖`, with `T ≥ 52 + A`.
The power is never computed: `l < 2^‖l‖` and `2^x ≤ k` iff `x < ‖k‖`; the constant `A` goes into the exponent. -/
lemma nec_cost_le {A T : ℕ} (hTA : 52 + A ≤ T) {l k : V} (h1 : (T : V) * ‖l‖ ≤ ‖k‖)
    (h2 : ((T + 1 : ℕ) : V) ≤ ‖k‖) :
    4 * ((A : V) * ((l * l * l) ^ 16 + 1)) ≤ k := by
  have hl : l ≤ Exp.exp ‖l‖ := le_of_lt (lt_exp_len_self (exponential_exp ‖l‖))
  have hA : (A : V) ≤ Exp.exp (A : V) := le_of_lt (lt_exp _)
  have h48 : (l * l * l) ^ 16 ≤ Exp.exp (48 * ‖l‖) := by
    calc (l * l * l) ^ 16 ≤ (Exp.exp ‖l‖ * Exp.exp ‖l‖ * Exp.exp ‖l‖) ^ 16 := by gcongr
      _ = Exp.exp ‖l‖ ^ 48 := by ring
      _ = Exp.exp (48 * ‖l‖) := by rw [exp_pow]; norm_num
  have hX : (l * l * l) ^ 16 + 1 ≤ 2 * Exp.exp (48 * ‖l‖) := by
    calc (l * l * l) ^ 16 + 1 ≤ Exp.exp (48 * ‖l‖) + Exp.exp (48 * ‖l‖) := add_le_add h48 (one_le_exp _)
      _ = 2 * Exp.exp (48 * ‖l‖) := by ring
  have hE : 4 * ((A : V) * ((l * l * l) ^ 16 + 1)) ≤ Exp.exp ((A : V) + 3 + 48 * ‖l‖) := by
    calc 4 * ((A : V) * ((l * l * l) ^ 16 + 1)) ≤ 4 * (Exp.exp (A : V) * (2 * Exp.exp (48 * ‖l‖))) := by gcongr
      _ = Exp.exp ((A : V) + 3 + 48 * ‖l‖) := by
        rw [exp_add, exp_add, show (3 : V) = 1 + 1 + 1 by norm_num, exp_succ, exp_succ, exp_one]
        ring
  refine le_trans hE ((le_iff_lt_length_of_exp (exponential_exp _)).mpr ?_)
  rcases (Arithmetic.zero_le ‖l‖).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, add_zero]
    refine lt_of_lt_of_le ?_ h2
    have : ((A + 3 : ℕ) : V) < ((T + 1 : ℕ) : V) := Nat.cast_lt.mpr (by omega)
    push_cast at this ⊢
    exact this
  · have hl1 : 1 ≤ ‖l‖ := pos_iff_one_le.mp hpos
    refine lt_of_lt_of_le ?_ h1
    have hT : ((48 + (A + 4) : ℕ) : V) ≤ (T : V) := Nat.cast_le.mpr (by omega)
    calc (A : V) + 3 + 48 * ‖l‖ < (A : V) + 3 + 48 * ‖l‖ + 1 := lt_add_one _
      _ = ((A + 4 : ℕ) : V) * 1 + 48 * ‖l‖ := by push_cast; ring
      _ ≤ ((A + 4 : ℕ) : V) * ‖l‖ + 48 * ‖l‖ := add_le_add (mul_le_mul' le_rfl hl1) le_rfl
      _ = ((48 + (A + 4) : ℕ) : V) * ‖l‖ := by push_cast; ring
      _ ≤ (T : V) * ‖l‖ := mul_le_mul' hT le_rfl

/-- A half and two quarters: `N + N ≤ k`, `4X ≤ k`, `4Y ≤ k` give `N + X + Y ≤ k`. -/
lemma quarter_add {N X Y k : V} (h1 : N + N ≤ k) (h2 : 4 * X ≤ k) (h3 : 4 * Y ≤ k) : N + X + Y ≤ k := by
  by_contra h
  have hlt : k < N + X + Y := lt_of_not_ge h
  have h4 : k + k + k + k < (N + X + Y) + (N + X + Y) + (N + X + Y) + (N + X + Y) :=
    add_lt_add (add_lt_add (add_lt_add hlt hlt) hlt) hlt
  have e : (N + X + Y) + (N + X + Y) + (N + X + Y) + (N + X + Y) = (N + N) + (N + N) + 4 * X + 4 * Y := by ring
  rw [e] at h4
  exact absurd (add_le_add (add_le_add (add_le_add h1 h1) h2) h3) (not_le.mpr h4)

end cost

/-! ### 5. The slack: half the budget, and a quadratic function of the bit length -/

section slack

/-- **Half the budget, a threshold on the bit length, and a quarter of the budget for a quadratic function of the
bit length**: the slack of a consumer that pays for the numeral of `k` itself (`B·(‖k‖ + 2)²`) besides a cost that
is not polynomial in `‖k‖`. -/
def QuadFits (T B : ℕ) (k a : V) : Prop :=
  a + a ≤ k ∧ ((T + 1 : ℕ) : V) ≤ ‖k‖ ∧ 4 * ((B : V) * ((‖k‖ + 2) * (‖k‖ + 2))) ≤ k

theorem eventuallyFits_quad (T B : ℕ) : EventuallyFits (fun _ _ _ k a ↦ QuadFits T B k a) := by
  intro C M
  obtain ⟨kHat₀, h₀⟩ := poly_size_le_eventually (C + C) M
  obtain ⟨kHat₁, h₁⟩ := poly_size_le_eventually (4 * B * 9) 2
  refine ⟨kHat₀ + kHat₁ + 2 ^ (T + 1), fun V _ _ k a hk ha ↦ ?_⟩
  have hk₀ : (kHat₀ : V) ≤ k := le_trans (by push_cast; rw [add_assoc]; exact le_self_add) hk
  have hk₁ : (kHat₁ : V) ≤ k := le_trans (by push_cast; exact le_trans le_add_self le_self_add) hk
  have h2 : ((2 ^ (T + 1) : ℕ) : V) ≤ k := le_trans (by push_cast; exact le_add_self) hk
  have hT : ((T + 1 : ℕ) : V) ≤ ‖k‖ := le_trans le_self_add (length_ge_of_two_pow_le h2)
  have hl1 : (1 : V) ≤ ‖k‖ := le_trans (by push_cast; exact le_add_self) hT
  refine ⟨?_, hT, ?_⟩
  · calc a + a ≤ (C : V) * ‖k‖ ^ M + (C : V) * ‖k‖ ^ M := add_le_add ha ha
      _ = ((C + C : ℕ) : V) * ‖k‖ ^ M := by push_cast; ring
      _ ≤ k := h₀ V k hk₀
  · have h3 : ‖k‖ + 2 ≤ 3 * ‖k‖ := by
      calc ‖k‖ + 2 ≤ ‖k‖ + 2 * ‖k‖ := add_le_add le_rfl (le_mul_of_one_le_right (by simp) hl1)
        _ = 3 * ‖k‖ := by ring
    calc 4 * ((B : V) * ((‖k‖ + 2) * (‖k‖ + 2))) ≤ 4 * ((B : V) * ((3 * ‖k‖) * (3 * ‖k‖))) := by gcongr
      _ = ((4 * B * 9 : ℕ) : V) * ‖k‖ ^ 2 := by push_cast; ring
      _ ≤ k := h₁ V k hk₁

end slack

end ArithS
