# Scope — the (C, C) region of DupocBot `k` × CupodBot `m` for `m` well below `k` (2026-12-01)

A scoping pass, not a result. Nothing here is compiled; the Lean signatures are intended statements. It answers
one question: what would it take to prove the two "expected" rows of `TWO_BUDGETS.md` §0 — `(C, C)` for
`size k < m ≪ k`, and its mirror `(D, D)` — and how large is it.

**Status (2026-12-02): stage A is DONE** — `arith/ArithS/Cells/{ReflKit,ReflFamily,ReflBudget}.lean` and
`Outcome/ShortReflection.lean`, three standard axioms, the hypothesis never an axiom. What was built differs from
the sketch of §3 in three places, all recorded in §3.4. Stage B is not started.

**Verdict.** Two stages. Stage A (a Löb argument on the existing kit, no new necessitation) is a few sessions and
gives the region CONDITIONALLY on one named hypothesis, `ShortReflection`. Stage B (proving that hypothesis: Pudlák's
upper bound for our calculus) is a from-scratch development of roughly 12–16 thousand lines; Foundation offers
nothing for it.

## 1. A correction first: the upper bound alone does not give (C, C)

`TWO_BUDGETS.md` said that this region "IS the polynomial upper bound on proofs of bounded consistency, for Cupod's
guard". That was incomplete. Write, for the pair `(k, m)`:

* `A` — Dupoc's guard, "Cupod `m` cooperates with me". Provably (the evaluator's search clause):
  `A ↔ ¬□_m G` (and the τ-twin).
* `G` — Cupod's guard, "Dupoc `k` defects against me". Provably: `G ↔ ¬□_k A`.

So `A ↔ ¬□_m ¬□_k A`. Dupoc sees through Cupod iff `TAct` proves `¬□_m G` within `≈ k`
(`Cells/DupocCupodReduction`, both directions). But `¬□_m G` does NOT follow from "proofs of length `≤ m` are
sound": soundness gives `□_m G → G`, and `G` is not refutable from that — the scenario "Cupod finds its proof and
Dupoc really defects" is `(D, D)`, which is what happens when Cupod is the big one. To conclude `¬□_m G` one needs
`¬G`, that is `□_k A`: Dupoc's OWN success. The argument is self-referential:

    □_k A   ⟹   ¬G            (evaluator)
            ⟹   ¬□_m G        (reflection at level m:  □_m G → G)
            ⟹   A.

`TAct ⊢ □_k A → A`, GIVEN reflection at level `m`. That is a Löb premise. So the region needs BOTH:

1. **bounded reflection at level `m`, with a short proof** — Pudlák's method (truth predicates), cost polynomial
   in `m`; and
2. **a bounded Löb argument in `k`** that uses it — the project's PBLT.

Routes that do not work, checked: literal consistency `Con(m')` instead of reflection (turning `¬G` into a proof of
`¬G` is inner necessitation at level `k`, so `m'` would be about `k¹⁶` and its proof far longer than `k`); brute
force (exponential in `m`: nothing beyond `m ≤ size k`, which is already a theorem); sharpening the symbol count
(a constant factor on `size k`).

## 2. The target

    theorem … : ∃ c T k₀ : ℕ, ∀ k > k₀, ∀ m, T * m ^ c ≤ k →
        DupocBot k × CupodBot m = (C, C)          -- EvalGraph form, as in Cells/DupocCupodFar
    -- and, by `dupocSees_iff_cupodSees_swap`, the mirror (D, D) for T * k ^ c ≤ m.

Today the theorem is `m ≤ size k`. The new region would be `size k < m ≤ (k/T)^(1/c)`.

## 3. Stage A — the Löb argument, conditional on `ShortReflection`

### 3.1 The hypothesis

    /-- "if Cupod m's guard (or its τ-twin) has a proof within m, it is true" — Cells/DupocCupodReduction's vocabulary -/
    def rfl2 : Semisentence LAct 2 := (box2 qCD 🡒 qCD) ⋏ (box2 (lMap swap qCD) 🡒 lMap swap qCD)
    /-- reflection for every Cupod budget up to L, against every Dupoc budget -/
    def rflUpTo : Semisentence LAct 1 := “L. ∀ m k, m ≤ L → rfl2(m, k)”

    def ShortReflection (e : ℕ) : Prop :=
      ∃ C : ℕ, ∀ L : ℕ, LenBox TAct (C * (L + 1) ^ e) ⌜rflUpTo(L̄)⌝        -- at ℕ only

A statement about ℕ, a hypothesis and never an axiom, in the style of `NoShortCon` — but of a different status: it
is the kind of statement the literature PROVES (Pudlák 1986, PA included, `docs/readings/PUDLAK_FINITE_CONSISTENCY.md`),
never checked for our calculus and our symbol count, and for reflection of one Δ₁ sentence family instead of `Con`.
The quantifier over `k` is free: the truth-predicate proof is uniform in the sentence.

### 3.2 The family

Löb stays in the ONE variable `k`, as everywhere in `TWO_BUDGETS.md`. The difficulty is new: the Löb premise must
hold in EVERY model, and in a model with nonstandard `m` there is no reason for a proof of `rfl2(m, k)` to exist.
So "the reflection instance has a short proof" becomes a HYPOTHESIS inside the family — a box — and a box
hypothesis must itself be cut by the searcher, which needs `H → □H`: inner necessitation. The two-variable,
free-budget form of it does not exist (a new pin). **It is not needed**: the existing one-variable
`BoundedInnerNec` suffices, through a padding variable.

    χ(n) := ∀ l λ m k,  l = ‖n‖ → 2C·λ^e ≤ l·l·l → m ≤ λ → rfl2(m, k)       -- one variable; C, e from ShortReflection

    p(k) := ∀ m n (aux values),  W(m, n, k) → rfl2(m, k) → Box_g χ (n) → A(k, m) ∧ Aᵀ(k, m)

`n` carries nothing but its bit length: `gBudget n = ‖n‖³` is the budget `BoundedInnerNec` works at, and `‖n‖³`
must cover the length of the reflection proof at level `m`. No pairing is needed (the level is read off `‖n‖`, and
`k` is quantified inside `χ`).

* **Löb premise, in a model `V`.** From a proof of `p(k)`: instantiate; cut the window facts (the numeral provers,
  quadratic); cut `rfl2(m, k)` using the proof that `Box_g χ (n)` asserts; cut `Box_g χ (n)` using
  `BoundedInnerNec.nec χ` (cost `C'·(‖n‖³)¹⁶`). Then Dupoc finds `A` within `k`, so it cooperates, so `G` is false
  in `V`, so by `rfl2` (true in `V` — a hypothesis of the family) Cupod's guard is not found, so Cupod cooperates:
  `A` is true in `V`. Both readings, with the τ-twins (`eval_qDCT_iff`, `guardCode_CDT` exist).
* **At ℕ.** `family_found_on` gives a proof of `p(k)`. For a standard pair in the window choose `n` with
  `‖n‖³ ≈ 2C·mᵉ`. The hypotheses are TRUE: `rfl2(m, k)` by the soundness of `TAct` in ℕ (`Theory/Sound`);
  `Box_g χ (n)` by `ShortReflection` plus a wrap (the closed length fact of `n`, quadratic, and uniform
  arithmetic).
* **The exponent.** The cost is about `(2C·mᵉ)¹⁶`, so `c = 16·e`. With the constant-as-data trick of
  `Cells/SquareBudget` no further power is spent. With `e = 2` (§4): `m³² ≲ k`.

### 3.3 Size, against existing files

| Piece | Comparable | Estimate |
|---|---|---|
| the family, its window in auxiliary values (`‖n‖`, its cube, sixteenth power by squarings), instance equations, the box theorem | `Cells/SquareBudget` (480 lines) | 700 |
| `χ`, and its proof at ℕ from `ShortReflection` | `Cells/DupocCupodFar` (342) | 400 |
| `Box_g χ` as a family hypothesis, `BoundedInnerNec` applied | `Assembly/Prep` §5–6 | 150 |
| Löb premise, `found`, the cell, the mirror, `Outcome/Staggered` | `Cells/DupocCupodFar` + `DupocSquareBudget` | 500 |

About 1,800 lines; three to five sessions of the kind that produced the cube and square windows.
Not verified on paper line by line: the instance equation of `Box_g χ` inside a six-or-more-variable context, and
the exact window facts.

### 3.4 What was built (2026-12-02)

About 1,700 lines, one session. The statements:

    def ShortReflection (e : ℕ) : Prop :=
      ∃ C, ∀ L, LenBox TAct (C * (L + 1) ^ e) ⌜upTo rfl2 (L̄)⌝          -- Outcome/ShortReflection

    theorem shortReflection_DupocBot_vs_CupodBot_CC (h : ShortReflection e) :
      ∃ c k₀, ∀ k > k₀, ∀ m, c * Nat.size m ≤ Nat.size k → (C, C)
    theorem shortReflection_DupocBot_vs_CupodBot_DD (h : ShortReflection e) :
      ∃ c m₀, ∀ m > m₀, ∀ k, c * Nat.size k ≤ Nat.size m → (D, D)

and, WITHOUT any hypothesis and in every model, the Löb argument itself: `Cells/ReflBudget.found_refl`.

Differences from the sketch:

1. **The padding relation is on bit lengths, not on a cube root.** `χ(n)` gives `H` up to every level `L` with
   `r·‖L‖ ≤ ‖‖n‖‖` (`r = e + 1`), written as three length facts, one product of small numbers and one comparison.
   No power of the level is computed, so the formula does not depend on `e` beyond the numeral of `r`.
2. **The window is on bit lengths too**: `T·‖‖n‖‖ ≤ ‖k‖`, with `T` as data. The cost of the inner necessitation,
   `C'·((‖n‖³)¹⁶ + 1)`, is bounded through `‖n‖ < 2^‖‖n‖‖` and "`2^x ≤ k` iff `x < ‖k‖`" (`ReflKit.nec_cost_le`):
   the constant goes into the exponent. So the final exponent `c` is EXISTENTIAL, not `16·e`; the result is stated
   as `c·size m ≤ size k` ("`m` has at most a `1/c` of the bits of `k`").
3. **The reflection sentence is generic in the transfers.** `upTo H`, `chi r H` and the two transfers
   (`exists_use_chi`, `exists_wrap_chi`) are for any two-variable `H`; this is what makes the τ-twin free (the
   swapped reading of the family is the family at `lMap swap H`).

The ten-variable family (`rfR`), its box theorem (`exists_reflBoxes`: eight instantiations, eight numeral facts,
the reflection instance out of `χ`, ONE use of `boundedInnerNec_sixteen`) and the semantic step are as sketched.

## 4. Stage B — `ShortReflection`, from scratch

### 4.1 What Foundation has (read-only survey, 2026-12-01)

| Needed | In Foundation |
|---|---|
| a truth or satisfaction predicate for coded formulas, any level | no (only Tarski's undefinability, and Σ₁-completeness by meta-induction on a meta formula) |
| the value of a coded term in a model | no |
| a formula substituted for a relation symbol INSIDE a derivation, with a size bound | no (`Derivation.lMap` maps symbols to symbols; `Interpretation.of_provability` goes through models) |
| a proof-length measure | no (`height` only; ours is `Length/MetaLength.proofLenMeta`) |
| the coded calculus, a Σ₁ recursion scheme on coded formulas, a coded `formulaComplexity` | yes (`Bootstrapping/Syntax/Proof/Basic`, `Formula.Blueprint`, `Formula/Functions`) |

### 4.2 The truth predicates

The design of `docs/notes/bounded_consistency_exploration/positive-side.md` §2 (on paper, 2026-11-24) stands:

    Φ(R; x, s) := ∃a ∀b ∃u ∃s′ [ Γ(x, s, a, b, u, s′) ∧ R(u, s′) ]       -- ONE positive occurrence of R
    Sat_0 := truth of literals (needs the value of a coded term);   Sat_{d+1} := Φ(Sat_d)

`Γ` is a five-case graph formula (`∧`: `b` picks the conjunct; `∨`: `a` picks; `∀`: `s′ = b ⌢ s`; `∃`: `s′ = a ⌢ s`;
literal: pass down). One occurrence keeps `|Sat_d|` linear in `d`; two would make it `2^d` and kill the bound.
`TAct` has induction for `ℒₒᵣ`-formulas only, so `Sat` takes the values of `c_C`, `c_D` as parameters.

### 4.3 The proof, and where length is controlled

`Sat_d` is a different formula at every `d`, and no single formula can replace the family (Tarski). So the
"numeral in a uniform theorem" trick of the whole project does not apply across levels. The way to keep both the
semantic style and a length bound:

1. **A predicate SYMBOL `P`.** Work in `LAct + P`, with induction for all formulas of that language. Prove, ONCE
   each and by completeness (semantically, as everywhere), three sentences with a level variable `D`:
   * the step: "`P` is a truth predicate up to depth `D`" ⟹ "`Φ[P]` is one up to `D + 1`" (Tarski clauses, with the
     substitution and shift lemmas);
   * soundness: "`P` is a truth predicate up to `D`" ⟹ every sequent of a coded `TAct`-derivation whose formulas
     have depth `≤ D` is `P`-true (ten rules; the axioms: PA⁻, equality, the coded induction scheme, the four
     action sentences);
   * agreement: on the instances of the STANDARD formula `qCD`, `P` agrees with the formula itself.
2. **One syntactic lemma**: substituting a formula `θ` for `P` in a derivation gives a derivation of length at most
   `(length)·(|θ| + c)` (the `closed` rule of `Derivation2` takes any formula, so `P`-atoms cost nothing extra).
   Induction axioms of `LAct + P` become induction axioms of `TAct`.
3. **Assembly at ℕ**: instantiate the step at `P := Sat_d`, `d = 0 … L`; then soundness and agreement at
   `P := Sat_L`. Lengths add up to about `Σ_d c·|Sat_d|`, quadratic in `L` (`e = 2`), without the depth lemma
   (Krajíček's `√`), which is not needed for a polynomial.

### 4.4 Size

| Piece | Comparable | Estimate |
|---|---|---|
| `LAct + P`, its theory, completeness for its models | `Theory/TheoryAct` + readings | 400 |
| formula-for-predicate substitution on formulas and on `Derivation2`, with the length bound | `Theory/Transpose` (158 lines, for a symbol-to-symbol map) — much harder | 1,200–2,000 |
| the value of a coded term (Σ₁ recursion), its substitution/shift/numeral lemmas | `Formula.Blueprint` users | 800 |
| `Γ`, `Φ`, `Sat_d`, sizes | — | 500 |
| the step (semantic, internal syntax in an arbitrary model) | `Cells/GuardLength` (366) is the nearest in kind | 2,500 |
| soundness of the coded calculus relative to `P` | `Theory/Sound` is the meta-level analogue; the coded induction scheme is `Necessitation/IndRec` (3,458) | 3,000–4,000 |
| agreement on standard formulas | — | 600 |
| the inductions written as explicit `LAct + P` formulas (Foundation's `definability` automation does not see `P`) | — | 1,000 |
| assembly and length arithmetic | `Assembly/Family` (822) | 800 |

About 12–16 thousand hand-written lines, in territory the project has not been in (truth inside an arbitrary model;
the necessitation was syntax only). Several weeks.

## 5. Risks and unknowns

* **Stage B, the model theory of `LAct + P`.** Every induction inside a model must be exhibited as a formula by
  hand. This is the main cost driver and the estimate for it is the least certain.
* **Stage B, the coded induction scheme.** A nonstandard axiom code has a universal closure of nonstandard length;
  its `P`-truth is itself an induction. `Necessitation/IndRec` knows the shape of these codes but sits in the Löb
  tier.
* **Stage A** is on firmer ground (every tool exists), but §3.2 is a sketch.
* **What is NOT at risk:** any polynomial `e` gives a new region; constants do not matter.

## 6. What each stage buys

| After | Red cell, `size k < m`, `m^c ≲ k` | Mirror |
|---|---|---|
| today | open | open |
| Stage A | (C, C) under `ShortReflection` | (D, D) under `ShortReflection` |
| Stage B | (C, C), unconditional | (D, D), unconditional |

Between `m^c ≲ k` and the `(D, C)` band the map stays open at every stage.
