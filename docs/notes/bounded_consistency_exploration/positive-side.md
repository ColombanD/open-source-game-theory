# positive-side — obstruction

## Headline
The truth-definition proof of Con(k) costs about C·k in our measure with C around 10^3 to 10^4 (paper count, conditional on a depth lemma for Derivation2), and this family cannot reach C < 1. Its own stability derivation forces formulas deeper than any derivation of length ≤ k can force, so every proof in the family is longer than about δ²·k ≥ 9k; no o(k) trick was found.

## Statement
Let s(d) be the least proofLen of a TAct-derivation (any end sequent) whose skeleton forces a formula of depth d, and D*(k) = max{d : s(d) ≤ k}.

(S1) s(d) ≤ 1.5d² + 5.5d + 2 (explicit derivation, proved here). s(d) ≥ 1.5d² + 3.5d by a counting argument, conditional on the unification framework for Derivation2. Hence D*(k) = sqrt(2k/3)·(1+o(1)).

(S2) Conditional upper bound. If the generalization lemma (M1) holds for Derivation2 and is provable uniformly in PA, then g(k) ≤ (ν·σ/3)·k + O(sqrt(k)·polylog k). Here σ is the symbol size of one level of the truth predicate and ν ≈ 116 is the number of (node, big-formula) incidences per level in the two stability chains. Explicit designs give σ ≈ 150–360, so C ≈ 6·10^3 to 1.4·10^4; a game-semantics variant gives C ≈ 2.5·10^3. The bound is linear for TAct even though PA is not finitely axiomatized, because truth of the induction schema and the induction along the derivation each cost one induction instance, O(sqrt k).

(S3) Obstruction. Any proof of Con(k) built from a skeleton-uniform depth lemma plus an iterated partial truth predicate Sat_D = Φ^D(Sat_0) with depth(Φ) = δ ≥ 2 has proofLen ≥ 1.5·(δ·D*(k'))² = δ²·k·(1−o(1)) > k, where k' = k − O(log k). This is ≥ 25k for the explicit Φ and ≥ 9k for any Φ with a single positive occurrence that I can conceive. So the family cannot prove g(k) ≤ k − polylog, and it decides no floor on the positive side.

(S4) By-product, conditional on (M1). Any TAct-proof of Con(k) of length ≤ m can be replaced by one no longer in which every formula has depth ≤ sqrt(2m/3) + O(1). So the Target is equivalent to its restriction to proofs whose formulas all have depth ≤ sqrt(2k/3) + O(1).

## Argument
## 0. Conventions

- Measure: `proofLenMeta` (`/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Length/MetaLength.lean`). A node costs |its sequent| + 1 (+ |witness| at `exs`). Formula size: 1 per connective, quantifier or symbol; a variable of index x costs x+1. A formula of depth j has size ≥ j+1.
- Calculus: `Derivation2` (Foundation `Calculus2.lean`): closed, axm, verum, and, or, all, exs, wk, shift, cut. Sequents are finsets; the principal formula stays in the premise.
- TAct = `lMap emb PA` + four fixed sentences (`ArithS/Theory/TheoryAct.lean`). Induction is `univCl (succInd φ)` with succInd φ = ∼φ(0) ∨ ∃x(φ(x) ∧ ∼φ(x+1)) ∨ ∀x φ(x), for ℒₒᵣ-formulas φ only. An induction `axm` node costs ≥ 4|φ|.
- Nothing below was compiled or machine-checked; all counts are by hand.

## 1. (a) Depth forced in a derivation of length ≤ k

**Definition.** The skeleton of a derivation is its tree of rule names with the principal/active bookkeeping. Its most general solution (mgs) assigns to each formula position the structure forced by the constraints: a logical rule forces the top connective of its principal formula; closed/cut force duality; side formulas are identical up to shift; `free` and `/[t]` preserve logical structure; an `axm` node forces the bounded skeleton of its axiom. Forced depth = depth of the mgs. s(d) and D*(k) are as in the statement.

**Lemma 1 (PROVED-HERE): s(d) ≤ 1.5d² + 5.5d + 2.**
Let F_j = ∀^j ⊤, size j+1. Derive {F_j} by `all`; the premise {F_{j−1}, F_j} is a `wk` of {F_{j−1}}; end with `verum` on {⊤}.
- Costs: verum 2; per level (j+2) + (2j+2) = 3j+4.
- Total: 2 + Σ_{j≤d}(3j+4) = 1.5d² + 5.5d + 2.
- The mgs is ∀^d ⊤, so depth d is forced.
Hence D*(k) ≥ sqrt(2k/3) − O(1).

**Lemma 2 (PROVED-HERE given the framework; the framework is ASSUMED): s(d) ≥ 1.5d² + 3.5d.**
Work in the mgs instance, which is no longer than the original. Take a deepest path in a formula of depth d. For each height j above the bounded axiom skeleton there is a logical node n_j whose principal formula G_j is linked to the height-j subformula, so dp(G_j) = j. Its premise p_j contains G_j (persistence) and the active formula H_j of depth j−1.
- Charge level j the three incidences (n_j, G_j), (p_j, G_j), (p_j, H_j), of sizes ≥ j+1, j+1, j.
- Incidences of different depths are distinct. The only possible coincidence is (p_{j+1}, H_{j+1}) = (n_j, G_j), when there is no `wk` in between.
- In that case G_{j+1} persists into n_j and p_j, giving a fresh incidence (p_j, G_{j+1}) of size ≥ j+2 that compensates.
- Sum: Σ(3j+2) = 1.5d² + 3.5d.
- `axm` nodes do not help the refuter. Linking the inside of an axiom to a deeper forced structure requires decomposing its dual, which pays the same 3j per level. An unlinked `univCl` prefix can be replaced by a shorter instance of the schema.

So **D*(k) = sqrt(2k/3)·(1+o(1))**, that is a² = 2/3. Krajíček's generic constant for schematic Hilbert systems is a² = 2(c+1)².

**Lemma 3 = (M1) (KNOWN for schematic Hilbert systems: Krajíček 1989, Thms 2.1–2.3. ASSUMED for Derivation2.)**
Replacing every unforced subformula consistently by ⊤/⊥ turns a derivation into a derivation of the same skeleton and of no greater length, with depth = forced depth (+ depth of the end sequent). This is provable in IΣ₁ uniformly; its instance at the numeral k costs polylog(k). Krajíček's own remark (p. 164–165) uses exactly this, with cost O(log n).
Points not checked for our calculus: finset merging, `shift`, the `univCl` prefix, and the fact that unforced pieces of two induction axioms can be dual to each other (which is why the axiom skeleton must count as forced).

## 2. (b) The truth predicate and its cost

**Design (PROVED-HERE at paper level).** Object formulas are Tait NNF, so the Tarski clauses use R only positively. Take a single positive occurrence:

Φ(R; x, s) := ∃a ∀b ∃u ∃s′ [Γ(x,s,a,b,u,s′) ∧ R(u,s′)]

Γ is a five-case graph formula (∧: b picks the child; ∨: a picks; ∀: s′ = cons(b,s); ∃: s′ = cons(a,s); literal: pass down), written with polynomial pairing terms on a convenient recoding of formulas. The recoding is a PA-definable map applied to the internal refutation; it costs O(1).
- Sat_0 = truth of literals (a large fixed formula, false on compounds). Sat_{d+1} = Φ(Sat_d).
- De Bruijn binding keeps all indices ≤ 8 inside a level, so **|Sat_d| = σ·d + O(1)**.
- Symbol count of Γ with unary index costs: about 355 as written, about 150 optimized. So σ ≈ 150–360. Unary indices are a constant factor here because every variable is rebound at each level.
- TAct has induction only for ℒₒᵣ: Sat takes the values of c_C, c_D as parameters.

**What the soundness proof needs.** Only stability at the top level:
- U_{D−1}: dp(x) ≤ D−1 → (Sat_D → Sat_{D−1})
- L_{D−1}: Sat_{D−1} → Sat_D

With these, the Tarski conditions of Sat_D with itself are a one-level unfolding of Φ (O(1) nodes of size O(D)). The substitution, shift and negation lemmas are internal structural inductions (one induction instance each, O(D)). All ten rules are sound at cost O(D) each.

**The chains.** U_{D−1} needs U_{D−2}, and so on down to level 0; this meta-induction cannot be internalized (Tarski). Because Φ is monotone, U and L are two separate linear nested derivations with no big cut formula.

Level d of the U-chain has root {dp(&1) > d, A, B} with
- A = ∼Sat_{d+1}(&1,&0) = ∀a∃b∀u∀s′[∼Γ ∨ ∼Sat_d(u,s′)]
- B = Sat_d(&1,&0) = ∃a∀b∃u∃s′[Γ ∧ Sat_{d−1}(u,s′)]

Bottom-up: all(A), exs(B), all(B), exs(A), all, all (A), exs, exs (B), or(A), and(B). After each rule a `wk` drops the persisting principal formula. Counting incidences of formulas of size ≈ σd ("big units"):

| part | big units |
|---|---|
| 8 quantifier steps × (2 rule + 3 wk) | 40 |
| `or` + wk | 5 |
| `and` | 2 |
| branch {Γ, ∼Γ}: wk then `closed` | 2 |
| branch 2: wk | 3 |
| cut on the small formula "dp(u) ≤ d−1" | 2 |
| two wk | 4 |
| **total** | **58** |

The last sequent is literally the root of level d−1, because the eigenvariables u, s′ are &1, &0 after the four `all`s. No substitution is needed and free-variable indices stay ≤ 5. The L-chain is symmetric and needs no guard: 58. So **ν ≈ 116** (about 110 if wk's are merged).

Tarski part = ν·σ·Σ_{d≤D} d = 58·σ·D².

Per-level small formulas (guard, numeral arithmetic) add O(sqrt(k)·polylog).

## 3. (c) Induction along the derivation, and the schema

- Along the derivation: one induction instance on α(i) = "every sequent among the first i nodes has a Sat_D-true formula under every assignment". Cost ≈ 4|α| = O(σD). Shortening of cuts (handbook Lemma 6.3.3) is not needed in PA.
- Induction schema, uniformly: for every code φ of depth ≤ D−6, Sat_D(univCl(succInd φ)). Unfold the skeleton with the Tarski conditions; do an internal induction on the prefix length; use one induction instance on y ↦ Sat_D(φ, y::s). Cost O(σD).
- This is why the linear bound holds for PA (PROVED-HERE in outline; the handbook states only "polynomial" for PA).
- Finite axioms and the four TAct sentences: O(D).

## 4. Total

With D = D*(k)+O(1) = sqrt(2k/3):

**g(k) ≤ 58·σ·(2/3)·k + O(sqrt(k)·polylog) ≈ 38.7·σ·k**

- σ = 150: C ≈ 5.8·10³. σ = 360: C ≈ 1.4·10⁴.
- Game-semantics variant: Sat_d(h) := ∃a∃h₁(h₁ = pair(h,a) ∧ ∀b∀h₂(h₂ ≠ pair(h₁,b) ∨ Sat_{d−1}(h₂))), all bookkeeping deferred to Sat_0. Then σ ≈ 40, but three chains are needed (U, L, and invariance under position-equivalent histories), ν ≈ 190. C ≈ 2.5·10³.
- Floor of the iterated architecture: ≥ 2 chains × 2 sides × ≥ 3 steps × 4.5 units, and σ ≥ 10. C ≳ 10².
- With only Krajíček's generic constant for a², multiply by about 100.

## 5. The obstruction: self-domination

**Lemma 4 (PROVED-HERE, immediate from the definition of D*).** A derivation whose skeleton forces depth > D*(k) has proofLen > k.

**Application (PROVED-HERE for the designs of §2).** The U-chain decomposes every connective of ∼Sat_D down to level 0, so it forces depth δ·D, where δ = depth(Φ) (5 for the Φ above).
- A skeleton-uniform depth lemma, valid for all derivations, must use D ≥ D*(k′), with k′ = k − O(log k).
- By Lemma 2, the chain alone has proofLen ≥ 1.5·(δ·D*(k′))² = δ²·k·(1−o(1)).

So every proof in the family is longer than k: ≥ 25k for this Φ, and ≥ 9k for any Φ with a single positive occurrence serving both quantifier kinds (it needs ∃, ∀ and a connective, so δ ≥ 3; this "≥ 3" is an informal claim).

The mechanism is Tarski: a truth predicate for the formulas a k-refutation can force is deeper than those formulas, and proving its stability forces that depth, which by the same count that bounds refutations costs more than k. The refuter's constant b* = 3 cancels: C ≥ δ².

**Lemma 5 (PROVED-HERE given Lemma 3) = (S4).** A proof of Con(k) of length ≤ m can be generalized, end formula fixed (its depth is a constant), to one with all formulas of depth ≤ sqrt(2m/3)+O(1). So a proof within k + polylog may use no formula deeper than about 0.82·sqrt(k), the same depth a refutation of that length can force.

## 6. Savings examined (all fail or change only the constant)

1. **Graded/labelled fuel to avoid stability.** Fails: and/or need Sat_f(part) → Sat_{f−1}(part); closed/cut need both duals at one level; padding formulas to homogeneous depth moves the mismatch to the meta-level index.
2. **Uniform formula U_D(d,x,s) with d internal.** The mismatch reappears between U_D and U_{D−1}.
3. **Divide and conquer** (prove a lemma for Φ^d(R) once, use it twice). A generic proof has Θ(d) node-occurrences of R, so p(2d) = 2p(d) + Θ(d²): still D².
4. **Polarity trick** making negation definitional. It makes Φ non-monotone; U and L become mutually recursive; cost goes up.
5. **Blocks of r levels per Φ.** The quantifiers remain; unary indices make a block cost r²; constant-factor change only.
6. **Alternation-indexed truth.** ∀∃∀∃… chains force alternation = depth, so still Θ(sqrt k) levels, with a costlier level.
7. **Internal cut elimination to subformulas of induction axioms.** Free, but induction formulas can be forced to depth sqrt(2k/3) at the same 1.5d².
8. **Ordinal analysis (TI up to ω_M).** M levels of a jump formula of size O(j): the same Σ c·j.
9. **Finite-domain uniform truth.** Would prove Con(PA).
10. **A cut I with T ⊢ I(x) → Con(x).** Excluded by handbook Cor. 6.4.1 (KNOWN, given the k^ε lower bound).
11. **A refutation-specific depth lemma with o(sqrt k).** None known. It would give g(k) = o(k), which contradicts Pudlák 1987 where that bound holds; open in our calculus.

## 7. Conclusion

- Best justified upper bound: g(k) ≤ C·k + O(sqrt(k)·polylog), C between 2.5·10³ and 1.4·10⁴, conditional on Lemma 3 and on hand counts.
- C < 1 is not conceivable in this family: C ≥ δ² ≥ 9 structurally, ≳ 10² for any iterated design.
- The positive side would need a proof of Con(k) with all formulas of depth ≤ 0.82·sqrt(k) that is not a truth-predicate argument. None is known.

## Gap
1. The generalization lemma (M1, Lemma 3) is taken from Krajíček 1989 for schematic Hilbert systems. It is not proved here for Derivation2 (finset sequents, `shift`, `univCl` prefixes, dual unforced pieces of two induction axioms). The lower bound s(d) ≥ 1.5d² and the constant a² = 2/3 depend on that framework.

2. All counts (σ ≈ 150–360, ν ≈ 116, the O(D) parts) are by hand; nothing was compiled.

3. The obstruction covers proofs made of a skeleton-uniform depth lemma plus an iterated truth predicate with depth(Φ) ≥ 2. It does not exclude:
   - a short proof of Con(k) that uses no truth predicate;
   - a depth lemma that exploits the end sequent being ⊥;
   - a non-iterated truth predicate of depth D + O(1) (the hierarchy argument only gives depth ≥ D − O(1)).

4. "δ ≥ 3 for any single-occurrence Φ" is an informal claim.

5. No lower bound on g(k) is obtained: the Target stays open. This family only shows that the known upper-bound method stays far above k.

## Ideas tried
- **Depth bound in our measure: explicit forcing derivation of {∀^d ⊤} plus a count of three (node, formula) incidences per forced level** — s(d) ≤ 1.5d² + 5.5d + 2 proved here; s(d) ≥ 1.5d² + 3.5d given the unification framework. D*(k) = sqrt(2k/3)(1+o(1)), sharper than Krajíček's generic sqrt(2k)(c+1).
- **Iterated truth predicate with one positive occurrence, Φ = ∃a∀b∃u∃s'[Γ ∧ R], de Bruijn rebinding per level** — |Sat_d| = σ·d with σ ≈ 150–360; unary indices cost only a constant factor.
- **Stability as two separate nested derivations (U downward, L upward) with wk after every rule and eigenvariables arranged so the leaf is literally the next root** — 58 big-formula incidences per level per chain, no big cut formula. Tarski cost 58σD² ≈ 38.7σk, so C ≈ 6·10^3 to 1.4·10^4.
- **Induction schema and induction along the derivation handled by single induction instances (no shortening of cuts)** — Works on paper: O(sqrt k), so the bound is linear for PA/TAct although the literature states only polynomial for PA.
- **Game-semantics truth: one history variable, all decoding deferred to Sat_0** — σ ≈ 40 but three chains (ν ≈ 190); C ≈ 2.5·10^3. A constant-factor gain only.
- **Graded or labelled fuel, and padding formulas to homogeneous depth, to avoid stability chains** — Fails: and/or rules need fuel monotonicity, cut/closed need equal fuel on duals, and any internal uniformity shifts the mismatch to the meta-level index (Tarski).
- **Divide and conquer / doubling for the stability proof** — Fails: a generic lemma about Φ^d(R) has Θ(d) node-occurrences of R, giving the recurrence p(2d) = 2p(d) + Θ(d²).
- **Polarity trick making negation definitional** — Makes Φ non-monotone, so U and L become mutually recursive; cost increases. Not needed, since negation follows by internal induction from top-level stability.
- **Blocks of r levels per Φ, and prenex truth predicates** — Quantifiers per level remain; unary indices make a block or a prenex matrix cost r² or D². Constant-factor change at best.
- **Alternation-indexed truth (Σ_m truth) and internal cut elimination to subformulas of induction axioms** — No gain in order: ∀∃-chains and induction formulas can be forced to depth sqrt(2k/3) at the same 1.5d² cost; levels stay Θ(sqrt k).
- **Ordinal analysis (TI up to ω_M) instead of truth** — Same structure: M levels of a jump formula of size O(j), cost Σ c·j with a larger c.
- **Finite-domain / Herbrand uniform truth, and a definable cut I with I(x) → Con(x)** — Dead: the first would prove Con(PA); the second is excluded by Pudlák's Corollary 6.4.1.
- **Self-application: bound the method from below by what its own stability derivation forces** — Obstruction: the chain forces depth δ·D*(k) and so costs ≥ δ²·k (≥ 25k for the explicit Φ). The refuter's constant cancels. The family can never give g(k) ≤ k − polylog.
- **A depth lemma specific to refutations (using the end sequent ⊥) with bound o(sqrt k)** — Not found. It would give g(k) = o(k), which contradicts Pudlák 1987 in calculi where that bound holds; not excluded in ours, and no approach in hand.

## Next step
Prove the generalization lemma (M1) for Derivation2 with the constant D*(k) = sqrt(2k/3) + O(1), on paper and then in IΣ₁. It is the one unproved ingredient of everything above, and it gives the normal form (S4): the Target becomes a statement about proofs of Con(k) whose formulas all have depth ≤ sqrt(2k/3) + O(1), usable by the negative-side families. Do not spend more effort on the positive side through truth definitions.

## Referees
