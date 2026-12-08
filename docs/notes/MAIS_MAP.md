# PA-`S'` in the vocabulary of MAIS-A1

*2026-12-08. For a reader of the agenda [MAIS-A1, "Quantitative bounded Löb"][a1] of the
[Math for AI Safety][mais] collection (problems MAIS-O1 and O10–O22), read at commit `8f6a4a6`.*

The agenda fixes a proof system, prices Löb's theorem and Critch's bounded version of it in symbols,
and asks for the prices. This repository contains a machine-checked instance of the theorems the
agenda starts from, in a concrete arithmetic. This note says which object here is which object
there, what is proved, and what is not. Lean names are in `arith/ArithS/` (namespace `ArithS`).

## 1. The short version

**Proved, in Lean 4, from Lean's three standard axioms and no hypothesis:**

* bounded inner necessitation for Peano Arithmetic in a concrete calculus, with a polynomial
  expansion of degree 16 (`boundedInnerNec_sixteen`, `closedInnerNec_sixteen`);
* an instance of the agenda's repaired parametric bounded Löb theorem (its Theorem 2.4), at the
  identity budget (`pblt_uniformF`, `family_found`);
* the conclusion of its bounded FairBot theorem (Theorem 2.3): FairBot cooperates with its copy at
  every large budget (`outcome_DupocBot_vs_DupocBot`).

**Not proved:**

* anything about the agenda's system `PA_bin`: the calculus, the length measure and the coding here
  are different (§2);
* any explicit constant or threshold: every result is "for all large `k`" with an existential
  threshold, and no number is extracted;
* an expansion function in the agenda's sense: the constant of the expansion bound depends on the
  sentence (§3);
* any lower bound.

So none of MAIS-O1, O10–O22 is solved here as stated. §7 goes through them one by one.

## 2. The system

| MAIS-A1 | here | difference |
|---|---|---|
| `S = PA_bin`: PA in Enderton's Hilbert calculus, with an abbreviation rule | `TAct`: PA over the language of ordered rings plus two constants `c_C`, `c_D` for the actions, with axioms saying that they are `0` and `1` in one of the two orders; derivations in the one-sided sequent calculus with cut of the [Foundation][foundation] library ([`Theory/TheoryAct.lean`](../../arith/ArithS/Theory/TheoryAct.lean)) | A different calculus, and a PLAIN system in the agenda's sense: there is no abbreviation rule, and a proof is at least as long as its conclusion (`formulaLenMeta_le_of_lenBoxNat`). |
| proof length: the characters of the proof file | `proofLen`: the sum, over the nodes of the derivation, of one plus the symbol count of the node's sequent, plus the witness term at each ∃-introduction ([`Length/DerivationLength.lean`](../../arith/ArithS/Length/DerivationLength.lean)) | A tree written out as its list of sequents. It is a count of symbols, never the magnitude of a Gödel number. |
| numerals `num(k)` binary | budgets and the descriptions of programs are binary-numeral terms (`binNumeral`, `codeTerm`) | The code of a formula inside the box of the Löb argument is Foundation's unary Gödel numeral. It is a constant of the argument. |
| `□_k φ := ∃m (Bew(m, ⌜φ⌝) ∧ ProofLength(m) ≤ k)` | `LenBoxUnbounded TAct k φ := ∃ d, Proof TAct d φ ∧ proofLen d ≤ k` (Σ₁), and `LenBox TAct k φ`, the same with `d` bounded by an explicit function of `k` (Δ₁); notation `□[k] φ` | The two are equivalent in every model of IΣ₁ (`lenBoxUnbounded_iff_lenBox`). In ℕ, `□[k] ⌜σ⌝` holds iff some derivation of `σ` has length at most `k` (`box_nat`). |
| `λ(k)`, the length of the numeral | `‖k‖`, the bit length (`Nat.size k` in ℕ) | |

## 3. The expansion function (Definition 2.1, MAIS-O12)

The agenda's *bounded inner necessitation* is `S ⊢ □_m φ → □_{E(m)} □_m φ`, for all `φ` and `m`.

Here ([`Necessitation/ClosedNec.lean`](../../arith/ArithS/Necessitation/ClosedNec.lean)):

```lean
theorem closedInnerNec_sixteen : ∀ σ : Sentence LAct, ∃ C : ℕ,
    ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (b : V),
      LenBoxUnbounded TAct b (⌜σ⌝ : V) →
        ∃ e : V, e ≤ (C : V) * (b ^ 16 + 1) ∧ LenBoxUnbounded TAct e (boxSentenceCode σ b)
```

In words: for every sentence `σ` there is a standard constant `C` such that, in every model of IΣ₁
and at every budget `b` of the model, a proof of `σ` of length at most `b` yields a proof, of length
at most `C·(b¹⁶ + 1)`, of the sentence "`σ` has a proof of length at most `b`" (the budget written as
a binary numeral). `boundedInnerNec_sixteen`
([`Necessitation/Package.lean`](../../arith/ArithS/Necessitation/Package.lean); the statement is
`BoundedInnerNec` in [`Assembly/Prep.lean`](../../arith/ArithS/Assembly/Prep.lean)) is the parametric
form the Löb argument uses: the same for the `k`-instance of a one-variable formula.

How this compares with the agenda:

* **It is the free-variable form.** The implication holds at every element `b` of every model of
  IΣ₁, so by completeness IΣ₁ proves it with `b` a variable. The development does not exhibit that
  derivation, so it has no length for it.
* **The outer condition follows.** Read in ℕ, the same theorem is the agenda's *bounded
  necessitation*: a proof of `σ` within `m` gives a proof of `□_m σ` within `C·(m¹⁶ + 1)`.
* **The constant depends on the sentence.** The agenda's `E(m)` is uniform in `φ`. Here `C` is chosen
  after `σ`. One cause is known: the box sentence names `σ` by a unary Gödel numeral, so its own
  length is not bounded by a fixed multiple of the length of `σ`. Whether the rest of the
  construction is uniform in `σ` has not been examined.
* **It is an upper bound.** Degree 16 is what this construction gives. Nothing here says that it is
  optimal, and nothing addresses the linear bound Critch expects.

## 4. The parametric theorem (Theorem 2.4)

The agenda's theorem has budgets `f, g, h` and a bookkeeping overhead `d`, three comparisons proved
inside `S` (`g + h + d ≤ f`, `E∘g ≤ h`, `A + λ ≤ g`, each above a standard threshold), the premise
`S ⊢ ∀k > K₀ (□_{f(k)} p(k) → p(k))`, and the conclusion `S ⊢ ∀k > k̂ p(k)`.

Here ([`Assembly/Family.lean`](../../arith/ArithS/Assembly/Family.lean)):

```lean
theorem pblt_uniformF (p : Semisentence LAct 1) {S₀ S₁ d : ℕ} (hE : BoundedInnerNec d)
    (hs : LoebSound p S₀ S₁) :
    ∃ kHat : ℕ, TAct ⊢ ∀¹ ((leF (↑kHat) #0 : Semisentence LAct 1) 🡒 psiF p)

theorem family_found (p : Semisentence LAct 1) {S₀ S₁ d : ℕ} (hE : BoundedInnerNec d)
    (hs : LoebSound p S₀ S₁) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∃ a : ℕ,
      a + S₀ + S₁ * formulaLen LAct (instB (⌜p⌝ : ℕ) k) ≤ k ∧
      LenBoxUnbounded TAct a (instB (⌜p⌝ : ℕ) k)
```

| MAIS-A1 | here |
|---|---|
| the outer budget `f` | the identity, `f(k) = k`, less a slack linear in the length of `p(k)` |
| the inner budget `g` | `gBudget k = ‖k‖³`, the cube of the bit length, with a fixed search-free Σ₁ graph (`gGraph`) |
| `h`, `d` and the three comparisons | not named separately: the whole chain of the argument costs at most `C·‖k‖^(3d+3)` in every model of IΣ₁ (`chainBoundF_poly`), and `C·‖k‖^n ≤ k` above a standard threshold in every model of IΣ₁ (`poly_size_le_eventually`) |
| the premise `S ⊢ ∀k (□_{f(k)} p(k) → p(k))` | `LoebSound p S₀ S₁`: in every model of PA, a proof of `p(k)` of length `a` with `a + S₀ + S₁·|p(k)| ≤ k` makes `p(k)` true under both readings of the two action constants. Truth under both readings in every model of PA is provability in `TAct` (`TAct_complete_of_readings`), so this is the agenda's premise in semantic form. |
| the fixed point | `psiF p`, with `TAct ⊢ ∀k (ψ(k) ↔ (□_{g(k)} ψ(k) → p(k)))`, from a parametric diagonal lemma ([`Loeb/Diag.lean`](../../arith/ArithS/Loeb/Diag.lean)) |
| the conclusion `S ⊢ ∀k > k̂ p(k)` | two statements: `TAct ⊢ ∀k (k̂ ≤ k → ψ(k))` (`pblt_uniformF`), and, for every large standard `k`, a proof of `p(k)` of length within `k` with the slack to spare (`family_found`) |

Two differences. The conclusion is stated at each large standard `k`, with its length bound, because
that is what an agent that searches within `k` needs; the uniform sentence that is proved is about the
fixed point, and `TAct ⊢ ∀k > k̂ p(k)` itself is not stated. And the theorem is not parametric in the
budgets: `f` and `g` are the two above. `family_found_on`
([`Assembly/FamilyPoly.lean`](../../arith/ArithS/Assembly/FamilyPoly.lean)) lets the slack be any
predicate that every polynomial in the bit length eventually satisfies.

`pblt` ([`Necessitation/Package.lean`](../../arith/ArithS/Necessitation/Package.lean)) is the instance
where `p(k)` says that DUPOC at budget `k` cooperates with its copy and CUPOD at budget `k` defects
against its copy, on hand-written codes of the two programs. The same outcome on the code of the
program of §6 is the theorem cited there.

## 5. The counterexample of MAIS-P2

[MAIS-P2][p2] shows that Critch's theorem is false when the growth of the budget is assumed from
outside: a budget can equal a fast-growing function at every standard input while its graph branches
to zero if a bounded proof of contradiction exists (the agenda's Remark 2.5). The repair is to demand
the comparisons as theorems of `S`.

The theorem of §4 has the repaired form, for its two budgets:

* the budgets are `k` and `‖k‖³`, given by fixed arithmetic terms; neither graph mentions a proof
  search, so there is no hidden branch;
* every comparison the argument consumes is proved at every element above a standard threshold in
  EVERY model of IΣ₁, the nonstandard ones included (`chainBoundF_poly`, `poly_size_le_eventually`).
  That is the semantic form of the agenda's `≤*`: by completeness, the comparison is a theorem.

The external growth hypothesis is used nowhere. What is NOT here: the counterexample itself is not
formalized, and there is no theorem for a general represented budget supplied with certificates.

The rule-based system `S` of `engine/`, which is the one MAIS-A1 §7 describes, is a different
object: a calculus of 33 rules with literal budgets. PA-`S'` replaced it as the system of the paper;
the engine is kept as the comparison.

## 6. FairBot (Theorem 2.3, MAIS-O16)

| MAIS-A1 | here |
|---|---|
| `FairBot_k` | `DupocBot k := .search k (.plays .opp .self .C) (.const .C) (.const .D)` ([`engine/PrisonersDilemma/Bots/DupocBot.lean`](../../engine/PrisonersDilemma/Bots/DupocBot.lean)), the name of Critch, Dennis and Russell |
| self-reference by Kleene's recursion theorem | none needed: a program has the pronouns `.self` and `.opp`, the evaluator carries the two sources, and at a search node the guard is a fixed template filled with the descriptions of the two players (`guardCodeB`) |
| the proof search of at most `k` symbols | the Δ₁ sentence `LenBox TAct k (guard)` |
| a terminating program | `EvalGraph n me opp p a`, a Σ₁ relation that mirrors the evaluator clause by clause; deterministic and monotone in the fuel `n` in ℕ. It is a definition, not executed code. |
| `FairBot_k(FairBot_k) = C` for all `k > k̂` | `outcome_DupocBot_vs_DupocBot : OutcomeSpecA .eventual (bot DupocBot) (bot DupocBot) (some (.C, .C))` ([`Outcome/Matrix/DupocBot.lean`](../../arith/ArithS/Outcome/Matrix/DupocBot.lean)) |

MAIS-O16 asks for three things, for one standard system and encoding:

1. *the standing expansion certificate*: the bound of §3, with its caveats (a constant per sentence,
   true in every model with no derivation exhibited);
2. *the threshold is finite*: yes, in this system: the theorem above;
3. *a certified numerical interval*: no. The thresholds are existential and compose through the
   constants of the coding; none is extracted, and no defecting budget is exhibited as a lower
   endpoint.

## 7. Problem by problem

| problem | status here |
|---|---|
| O1, O10, O11 (the overhead `F_S` of Löb's theorem with the unbounded box) | not addressed |
| O12 (the constants `E_S`, `d_S`) | `E`: an upper bound of degree 16, with a constant per sentence, in this calculus (§3). `d`: the cost of the diagonal lemma is not measured. |
| O13 (provable comparisons of budget terms) | not addressed; the comparisons needed are proved by hand for the two budgets of §4 |
| O14 (the Löb window) | not addressed |
| O15 (explicit thresholds) | not addressed: no explicit bound anywhere |
| O16 (the FairBot threshold) | clauses 1 and 2 in this system, with the caveats of §3; no interval (§6) |
| O17 (thresholds over families) | no bound on `r_G`. What exists is a table: 134 outcome theorems over a fixed roster of agents, each for all large `k` or for every `k`. |
| O18, O19 (a bounded Löb axiom, bounded GL) | not addressed in PA-`S'`. The engine has an abstract bounded-GL interface for its own calculus ([`Base/BoundedGL.lean`](../../engine/PrisonersDilemma/Base/BoundedGL.lean)). |
| O20 (bounded Payor) | not addressed |
| O21 (invariance under polynomial simulation) | not addressed. The two systems of this repository are not two presentations of one theory, so their disagreement on 14 outcomes is no evidence either way. |
| O22 (bounded Solovay) | not addressed |

## 8. Results outside the agenda

* **DUPOC(k) against CUPOD(k)**, Open Problem 3 of Critch, Dennis and Russell: `(D, C)` at EVERY
  shared budget `k` (`outcome_DupocBot_vs_CupodBot`). The proof uses the symmetry that exchanges the
  two actions, soundness and determinism, and no Löb argument
  ([`Tour.lean`](../../arith/ArithS/Tour.lean) §3 walks through it).
* **One open sentence behind 28 outcomes.** Twenty-eight pairs are determined only up to whether one
  bounded-provability sentence is found. Each reduces to bounded consistency: if the sentence is
  found within `k`, then `TAct` proves `Con(k − O(log k))` within `k + O((log k)²)`. The proposition
  that this never happens for large `k` is `NoShortCon`
  ([`Outcome/NoShortCon.lean`](../../arith/ArithS/Outcome/NoShortCon.lean)). It is a hypothesis of
  the 28 theorems that use it, never an axiom, and it is open.
* **Two different budgets.** FairBot at budget `k` against FairBot at budget `m`, and DUPOC at `k`
  against CUPOD at `m`: what is proved and what is open is in [`TWO_BUDGETS.md`](TWO_BUDGETS.md).

## 9. How to check

```
cd arith && lake build --try-cache            # the whole development; Foundation and mathlib come from the cache
timeout 900 lake env lean ArithS/Tour.lean    # prints the headline statements and their axioms
```

[`Tour.lean`](../../arith/ArithS/Tour.lean) is one file with no proofs: the trusted definitions read
in ℕ, the headline theorems by `#check`, and `#print axioms` on them. `ArithS/Audit/` holds every
`#print axioms` the build runs. The reading guide is
[`arith/ArithS/README.md`](../../arith/ArithS/README.md).

[mais]: https://github.com/Math-for-AI-Safety/MAIS
[a1]: https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A1/MAIS-A1.tex
[p2]: https://github.com/Math-for-AI-Safety/MAIS/tree/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/papers/P2
[foundation]: https://github.com/FormalizedFormalLogic/Foundation
