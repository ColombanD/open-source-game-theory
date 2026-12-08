import ArithS.Cells.ReflBudget
import ArithS.Outcome.Staggered

/-!
# ArithS.Outcome.ShortReflection — DupocBot `k` × CupodBot `m` far below the diagonal, under ONE hypothesis (2026-12-02)

`Cells/DupocCupodFar` proves `DupocBot k × CupodBot m = (C, C)` for `m ≤ size k`: Cupod cannot even write its
guard. Beyond that, Dupoc must prove that Cupod's search FAILS although the guard fits. This file gives a
POLYNOMIAL region, conditionally:

    ShortReflection e  →  ∃ c k₀, ∀ k > k₀, ∀ m,  c·size m ≤ size k  →  (C, C)        (about `m^c ≤ k`)

and the mirror `(D, D)` for `c·size k ≤ size m` (the duality of `Cells/DupocCupodRegimes`).

**The hypothesis.** `ShortReflection e`: for every level `L`, `TAct` proves within `C·(L + 1)^e` that "for every
`m ≤ L` and every `k`, if Cupod `m`'s guard against Dupoc `k` has a proof within `m` then it is true" (and the
τ-twin). The sentence is true, and a theorem of `TAct` for each `L`; the hypothesis is the LENGTH of its proof. It
is the kind of statement the literature proves by partial truth predicates (Pudlák 1986, PA included,
`docs/readings/PUDLAK_FINITE_CONSISTENCY.md`), NOT checked for our calculus and symbol count, and not mechanized
(`docs/notes/RED_CELL_UPPER_BOUND_SCOPE.md`, stage B). Unlike `NoShortCon` it is not an open problem; like it, it
is a HYPOTHESIS of each theorem below and never an axiom.

**What is proved here without it**: nothing new at ℕ. The work is in `Cells/ReflBudget` (the Löb argument, in every
model, unconditional: `found_refl`). This file chooses the padding at ℕ and supplies the proof of the padded
sentence from the hypothesis (`exists_wrap_chi`).

The exponent `c` is existential and large (it carries the degree 16 of the necessitation and the constants of the
numeral provers): never quote it. Not cells: two budgets, and conditional.
-/

set_option linter.constructorNameAsVariable false

namespace ArithS

open FFL FFL.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct
open PD.Bots

/-- **The hypothesis: bounded reflection for Cupod's guard has polynomial proofs.** For every level `L`, `TAct`
proves — within `C·(L + 1)^e` — the sentence "for every `m ≤ L` and every `k`: if `DupocBot k defects against
CupodBot m` has a `TAct`-proof within `m`, it is true" (and the same for the τ-twin). The sentence is TRUE (`TAct`
is sound); the hypothesis is about the LENGTH of its proof. A HYPOTHESIS of the theorems below, never an axiom. -/
def ShortReflection (e : ℕ) : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, LenBox TAct (C * (L + 1) ^ e)
    (⌜(upTo rfl2 ⇜ ![Semiterm.lMap emb (binNumeralMeta L)] : Sentence LAct)⌝ : ℕ)

/-! ### 1. The arithmetic at ℕ -/

section arith

lemma two_pow_size_le_two_mul {l : ℕ} (hl : 1 ≤ l) : 2 ^ Nat.size l ≤ 2 * l := by
  have hpos : 0 < Nat.size l := Nat.size_pos.mpr hl
  have h : 2 ^ (Nat.size l - 1) ≤ l := Nat.lt_size.mp (by omega)
  calc 2 ^ Nat.size l = 2 ^ (Nat.size l - 1 + 1) := by congr 1; omega
    _ = 2 * 2 ^ (Nat.size l - 1) := by rw [pow_succ]; ring
    _ ≤ 2 * l := by omega

lemma size_le_self' (l : ℕ) : Nat.size l ≤ l := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The reflection proof at the level `2^q`, `q = size l / r + 1`, and the wrap fit below `l³`. -/
lemma refl_cost_fits {r e C Sw l : ℕ} (her : e ≤ r) (hl : 2 * C * 4 ^ e + 36 * Sw + 1 ≤ l) :
    C * (2 ^ (Nat.size l / r + 1) + 1) ^ e
      + Sw * ((l + (Nat.size l / r + 1 + 1) + 2) * (l + (Nat.size l / r + 1 + 1) + 2)) ≤ l * l * l := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Nat.size l / r + 1 := ⟨_, rfl⟩
  rw [← hq]
  have hl1 : 1 ≤ l := by omega
  have hsl : Nat.size l ≤ l := size_le_self' l
  have hq1 : q ≤ l + 1 := by
    have : Nat.size l / r ≤ Nat.size l := Nat.div_le_self _ _
    omega
  have h1 : l + (q + 1) + 2 ≤ 6 * l := by omega
  have h2 : (l + (q + 1) + 2) * (l + (q + 1) + 2) ≤ 36 * (l * l) := by
    calc (l + (q + 1) + 2) * (l + (q + 1) + 2) ≤ (6 * l) * (6 * l) := Nat.mul_le_mul h1 h1
      _ = 36 * (l * l) := by ring
  have h3 : (2 ^ q + 1) ^ e ≤ 2 * l * 4 ^ e := by
    have ha : 2 ^ q + 1 ≤ 2 ^ (q + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := q)
      omega
    have hb : e * (q + 1) ≤ Nat.size l + 2 * e := by
      have h' : e * (Nat.size l / r) ≤ Nat.size l :=
        le_trans (Nat.mul_le_mul_right _ her) (Nat.mul_div_le _ _)
      calc e * (q + 1) = e * (Nat.size l / r) + 2 * e := by rw [hq]; ring
        _ ≤ Nat.size l + 2 * e := by omega
    calc (2 ^ q + 1) ^ e ≤ (2 ^ (q + 1)) ^ e := Nat.pow_le_pow_left ha e
      _ = 2 ^ (e * (q + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (Nat.size l + 2 * e) := Nat.pow_le_pow_right (by norm_num) hb
      _ = 2 ^ Nat.size l * 4 ^ e := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 * l * 4 ^ e := Nat.mul_le_mul_right _ (two_pow_size_le_two_mul hl1)
  have hll : l ≤ l * l := Nat.le_mul_self l
  calc C * (2 ^ q + 1) ^ e + Sw * ((l + (q + 1) + 2) * (l + (q + 1) + 2))
      ≤ C * (2 * l * 4 ^ e) + Sw * (36 * (l * l)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h3) (Nat.mul_le_mul_left _ h2)
    _ = (2 * C * 4 ^ e) * l + (36 * Sw) * (l * l) := by ring
    _ ≤ (2 * C * 4 ^ e) * (l * l) + (36 * Sw) * (l * l) := Nat.add_le_add (Nat.mul_le_mul_left _ hll) le_rfl
    _ = (2 * C * 4 ^ e + 36 * Sw) * (l * l) := by ring
    _ ≤ l * (l * l) := Nat.mul_le_mul_right _ (by omega)
    _ = l * l * l := by ring

lemma size_two_pow_add_le (a l₀ : ℕ) : Nat.size (2 ^ a + l₀) ≤ a + Nat.size l₀ + 1 := by
  rw [Nat.size_le]
  have h1 : l₀ < 2 ^ Nat.size l₀ := Nat.lt_size_self l₀
  have h2 : 2 ^ a ≤ 2 ^ (a + Nat.size l₀) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have h3 : 2 ^ Nat.size l₀ ≤ 2 ^ (a + Nat.size l₀) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
  rw [pow_succ]
  omega

end arith

/-! ### 2. Under `ShortReflection`: the big Dupoc sees through the small Cupod -/

section main

/-- **Under `ShortReflection`, `DupocBot k` sees through `CupodBot m` whenever `m` has at most a `1/c` of the bits
of `k`** (that is, about `m^c ≤ k`), for all large `k`. The padding `n` is chosen at ℕ: `‖n‖ = 2^(r·size m) + l₀`,
so that `‖n‖³` covers the reflection proof at the level `2^(size ‖n‖ / r + 1) > m`. -/
theorem shortReflection_dupocSees {e : ℕ} (h : ShortReflection e) :
    ∃ c k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, c * Nat.size m ≤ Nat.size k → DupocSees k m := by
  obtain ⟨C, hC⟩ := h
  have hr : 1 ≤ e + 1 := Nat.le_add_left 1 e
  obtain ⟨Sw, hwrap⟩ := exists_wrap_chi (e + 1) hr rfl2
  obtain ⟨A, B, hAB⟩ := exists_reflBoxes (e + 1) hr rfl2 qDC
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 52 + A := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by omega
  have hTA : 52 + A ≤ T := by omega
  obtain ⟨k₁, hf⟩ := found_refl (e + 1) hAB hT1 hTA
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℕ, l₀ = 2 * C * 4 ^ e + 36 * Sw + 1 := ⟨_, rfl⟩
  refine ⟨2 * T * (e + 1), k₁ + 2 ^ (2 * T * (Nat.size l₀ + 1)), fun k hk m hcm ↦ ?_⟩
  -- the padding: its bit length `l`, the level `2^q`
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l = 2 ^ ((e + 1) * Nat.size m) + l₀ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Nat.size l / (e + 1) + 1 := ⟨_, rfl⟩
  have hl0 : l₀ ≤ l := by rw [hl]; exact Nat.le_add_left _ _
  have hl1 : 1 ≤ l := by omega
  have hsn : Nat.size (2 ^ (l - 1)) = l := by rw [Nat.size_pow]; omega
  have hsΛ : Nat.size (2 ^ q) = q + 1 := Nat.size_pow
  have F1 : (e + 1) * Nat.size m ≤ Nat.size l :=
    le_of_lt (Nat.lt_size.mpr (by rw [hl]; exact Nat.le_add_right _ _))
  have hsk : 2 * T * (Nat.size l₀ + 1) < Nat.size k := Nat.lt_size.mpr (by omega)
  have F2 : T * Nat.size l ≤ Nat.size k := by
    have h1 : Nat.size l ≤ (e + 1) * Nat.size m + Nat.size l₀ + 1 := by
      rw [hl]; exact size_two_pow_add_le _ _
    have h2 : T * Nat.size l ≤ T * ((e + 1) * Nat.size m + Nat.size l₀ + 1) := Nat.mul_le_mul_left _ h1
    have h3 : 2 * (T * ((e + 1) * Nat.size m + Nat.size l₀ + 1))
        = 2 * T * (e + 1) * Nat.size m + 2 * T * (Nat.size l₀ + 1) := by ring
    omega
  have F3 := refl_cost_fits (r := e + 1) (C := C) (Sw := Sw) (l := l) (Nat.le_succ e) (by rw [← hl₀]; exact hl0)
  rw [← hq] at F3
  have F4 : Nat.size l < (e + 1) * (q + 1) := by
    rw [hq]
    calc Nat.size l < (e + 1) * (Nat.size l / (e + 1) + 1) := Nat.lt_mul_div_succ _ (Nat.succ_pos e)
      _ ≤ (e + 1) * (Nat.size l / (e + 1) + 1 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  obtain ⟨N, hfit, hp⟩ := hf k (lt_of_le_of_lt (Nat.le_add_right _ _) hk)
  -- the reflection proof at the level `2^q`, from the hypothesis
  have hP : LenBoxUnbounded TAct (C * (2 ^ q + 1) ^ e) (instB (⌜upTo rfl2⌝ : ℕ) (2 ^ q)) := by
    have e1 := quote_instB (V := ℕ) (upTo rfl2) (2 ^ q)
    rw [natCast_nat] at e1
    rw [e1]
    exact (lenBoxUnbounded_iff_lenBox _ _).mpr (hC (2 ^ q))
  -- `χ(n)` within `‖n‖³`
  have hχ : LenBoxUnbounded TAct (gBudget (2 ^ (l - 1))) (instB (⌜chi (e + 1) rfl2⌝ : ℕ) (2 ^ (l - 1))) := by
    have h1 := hwrap ℕ (2 ^ (l - 1)) (2 ^ q) _ (by
      simp only [← size_eq_length, natCast_nat]
      rw [hsn, hsΛ]
      exact F4) hP
    refine lenBoxUnbounded_mono_V ?_ h1
    unfold gBudget
    simp only [← size_eq_length, natCast_nat]
    rw [hsn, hsΛ]
    exact le_def.mpr (Nat.eq_or_lt_of_le F3)
  obtain ⟨b1, -⟩ := reflBoxes_lenBox (V := ℕ) hAB hT1 hTA hfit (m := m) (n := 2 ^ (l - 1))
    (by
      simp only [← size_eq_length, natCast_nat]
      rw [hsn]
      exact le_def.mpr (Nat.eq_or_lt_of_le F1))
    (by
      simp only [← size_eq_length, natCast_nat]
      rw [hsn]
      exact le_def.mpr (Nat.eq_or_lt_of_le F2)) hχ hp
  exact (dupocSees_iff_lenBox k m).mpr b1

/-- **`DupocBot k × CupodBot m = (C, C)` under `ShortReflection`**, for all large `k` and every `m` with
`c·size m ≤ size k` — a POLYNOMIAL region (`m^c ≲ k`), against `m ≤ size k` without the hypothesis
(`Cells/DupocCupodFar.far_DupocBot_vs_CupodBot_CC`). `c` is existential: never quote it. -/
theorem shortReflection_DupocBot_vs_CupodBot_CC {e : ℕ} (h : ShortReflection e) :
    ∃ c k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∀ m : ℕ, c * Nat.size m ≤ Nat.size k →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .C) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .C) := by
  obtain ⟨c, k₀, hs⟩ := shortReflection_dupocSees h
  exact ⟨c, k₀, fun k hk m hm ↦ (tri_DupocBot_vs_CupodBot k m).1 (hs k hk m hm)⟩

/-- **The mirror: `DupocBot k × CupodBot m = (D, D)` under `ShortReflection`**, for all large `m` and every `k`
with `c·size k ≤ size m` — by the duality `(k, m) ↔ (m, k)`. -/
theorem shortReflection_DupocBot_vs_CupodBot_DD {e : ℕ} (h : ShortReflection e) :
    ∃ c m₀ : ℕ, ∀ m : ℕ, m₀ < m → ∀ k : ℕ, c * Nat.size k ≤ Nat.size m →
      EvalGraph 2 (progCode (DupocBot k)) (progCode (CupodBot m)) (progCode (DupocBot k)) (actCode .D) ∧
      EvalGraph 2 (progCode (CupodBot m)) (progCode (DupocBot k)) (progCode (CupodBot m)) (actCode .D) := by
  obtain ⟨c, m₀, hs⟩ := shortReflection_dupocSees h
  exact ⟨c, m₀, fun m hm k hk ↦
    (tri_DupocBot_vs_CupodBot k m).2.1 ((cupodSees_iff_dupocSees_swap k m).mpr (hs m hm k hk))⟩

/-- On the outcome template: `DupocBot k × CupodBot (f k) = (C, C)` for all large `k`, for every stagger `f` with
`c·size (f k) ≤ size k`, under `ShortReflection`. Not a cell: two budgets, and a hypothesis. -/
theorem shortReflection_staggered_DupocBot_vs_CupodBot {e : ℕ} (h : ShortReflection e) :
    ∃ c : ℕ, ∀ f : ℕ → ℕ, (∀ k, c * Nat.size (f k) ≤ Nat.size k) →
      OutcomeSpecA .eventual (bot DupocBot) (bot fun k ↦ CupodBot (f k)) (some (.C, .C)) := by
  obtain ⟨c, k₀, hs⟩ := shortReflection_DupocBot_vs_CupodBot_CC h
  exact ⟨c, fun f hf ↦ OutcomeSpecA.eventual_of
    ⟨k₀, fun k hk ↦ OutcomeAtA.of_evalGraph₂ (hs k hk (f k) (hf k)).1 (hs k hk (f k) (hf k)).2⟩⟩

/-- The mirror on the template: `DupocBot (f m) × CupodBot m = (D, D)` for all large `m`, for every stagger `f`
with `c·size (f m) ≤ size m`, under `ShortReflection`. -/
theorem shortReflection_staggered_DupocBot_small_vs_CupodBot {e : ℕ} (h : ShortReflection e) :
    ∃ c : ℕ, ∀ f : ℕ → ℕ, (∀ m, c * Nat.size (f m) ≤ Nat.size m) →
      OutcomeSpecA .eventual (bot fun m ↦ DupocBot (f m)) (bot CupodBot) (some (.D, .D)) := by
  obtain ⟨c, m₀, hs⟩ := shortReflection_DupocBot_vs_CupodBot_DD h
  exact ⟨c, fun f hf ↦ OutcomeSpecA.eventual_of
    ⟨m₀, fun m hm ↦ OutcomeAtA.of_evalGraph₂ (hs m hm (f m) (hf m)).1 (hs m hm (f m) (hf m)).2⟩⟩

end main

end ArithS
