# restricted-classes — obstruction

## Headline
No natural restricted class gives the Target: every class is either equivalent to the full problem up to a constant factor, or only inherits the lossy Gödel bound. The diagonal route is moreover provably self-defeating once the slack exceeds a fixed polylog. By-products: a lossless bound for bounded reflection (length > N − O(|N|)) and a linear-overhead simulation of cuts by vacuous induction axioms.

## Statement
Four statements, argued on paper; nothing was compiled or mechanized, and the two measure-specific accountings (the O(|N|) glue in Theorem 2, the constant in Theorem 5) are estimates, not computed.

(1) Exact-budget Gödel sentence. For Δ the parametric fixed point of "the x-instance of code y has no TAct-proof of length ≤ x", Δ(N) has no derivation of proofLen ≤ N, for every N.

(2) No lemma above the line. If ρ is a sentence and e is a derivation of {¬ρ, Δ(N)}, then every derivation of ρ has proofLen > N − |e| − |ρ| − 2|Δ(N)| − 2. In particular bounded local reflection at level N for Δ(N) has no derivation of length ≤ N − O(|N|). So a derivation of length ≤ L cannot contain, as a proved lemma, anything that yields Δ(N) by glue ε with N ≥ L + 3ε.

(3) Pumping no-go. Let θ_n be any family with (a) no derivation of θ_n within n and (b) a polylog derivation of θ_n → Con(n − x0(n)). There is a fixed ω(k) = W0 + W1|k| + W2|k|², depending only on θ and the calculus, such that for slack C(k) + D(k) > ω(k) and any glue bound E(k) ≤ k^(1/3), it is impossible that for all large k a derivation of Con(k − C(k)) → θ_n of length ≤ E(k) exists with n = k + D(k) + E(k) + cut overhead. Such glue would prove both g(k − C(k)) > k + D(k) and g(K) ≤ K − K^(2/3)/4. Hence the diagonal transfer cannot prove the Target for D2 > W2.

(4) Cuts cost only a constant factor. Every derivation whose cut formulas are sentences converts to one whose cuts are all on TAct axioms (vacuous induction axioms), with length multiplied by at most a constant c0. So the Target for "cuts on axioms only" or "at most m non-axiom cuts" implies g(k) > k/c0 for sentence-cut derivations, which is already beyond the known k^ε.

## Argument
## 0. Notation

T = TAct. |d| = proofLen of a derivation d. Con(m) = the conBelow sentence of level m. g(m) = the least |d| over derivations d of {Con(m)}. Δ(x) = `tactFixedpoint` of θ(y,x) := ¬lenBox(x, instB(y,x)) (`/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Loeb/Diag.lean`). δ_N = Δ(binNumeral N), with |δ_N| = F + O(|N|).

Combining a derivation q of {χ} with a derivation e of {¬χ, θ} by wk and cut gives a derivation of {θ} of length |q| + |e| + |χ| + 2|θ| + 2. Call the added term the cut overhead; it is O(|k|) for the sentences used here.

## 1. Lemma 1 — exact-budget Gödel sentence (lossless)

**Claim.** For every N, δ_N has no derivation of length ≤ N.

- KNOWN (repo, `tact_parametric_diagonal_inst`): T ⊢ δ_N ↔ ¬□_N⌜δ_N⌝.
- KNOWN (repo, `TAct_sound_nat`): T is sound in ℕ.
- KNOWN (repo): LenBox is Δ1, so its truth in ℕ is the meta-level LenBox.
- PROVED-HERE: if δ_N had a derivation within N, then □_N⌜δ_N⌝ is true, δ_N is true by soundness, so ¬□_N⌜δ_N⌝ is true. Contradiction.

There is no verification and no inner necessitation. This is the mechanism of the repo's soundness cells.

## 2. Theorem 2 — no lemma above the line

**Claim.** If e derives {¬ρ, δ_N}, then every derivation q1 of {ρ} has |q1| > N − |e| − |ρ| − 2|δ_N| − 2 ≥ N − 3|e|.

- PROVED-HERE: wk + cut gives a derivation of δ_N of length |q1| + |e| + |ρ| + 2|δ_N| + 2. Lemma 1 says this exceeds N. The last inequality uses |e| ≥ |ρ| + |δ_N| + 1 (the root sequent of e).

**Corollary 2a (bounded reflection).** For ρ = Rfn_N(Δ) := ¬□_N⌜δ_N⌝ ∨ δ_N, the glue is the diagonal instance plus a fixed propositional pattern.
- ASSUMED (not checked line by line): the glue has length E0 + E1|N|. The basis is that instantiating a fixed ∀-theorem at a binary numeral is linear in |N| in `exFalso_V`.
- Consequence: Rfn_N(Δ) has no derivation of length ≤ N − O(|N|).

**Corollary 2b (class form, exact line).** Let q derive Con(k − C(k)) with |q| ≤ k + D(k). Then q contains no subderivation of a sentence ρ from which δ_N follows by glue ε, for any N ≥ k + D(k) + 3ε. PROVED-HERE from Theorem 2.

So a short proof of Con must establish reflection for the single sentence ⊥ at level k − C while not establishing reflection for δ at level k + D + 3ε. That is a window of polylog width.

**Corollary 2c (the only known route).** The truth-definition proof passes through ρ_D = "every derivation of depth ≤ D is Tr_D-sound".
- ASSUMED: an analogue of Krajíček Theorem 2.3 holds in this calculus, i.e. a shortest derivation of B of length ≤ N has depth ≤ D_B(N), and its formalization is a fixed proof. Krajíček states only that similar results hold for Gentzen calculi, with non-linear estimates.
- Under that assumption, ρ_D yields δ_N with polylog glue whenever D ≥ D_δ(N). Hence the cost R(D) of proving ρ_D satisfies R(D_δ(N)) > N − polylog(N).
- This is the lossless form of Pudlák's §6.5 remark: the reflection route has constant at least 1 − o(1) in this measure. It stays on the wrong side of the line by a polylog, and does not by itself exclude the positive side.

## 3. Why the diagonal method cannot cross the line in any class

**Transfer principle (PROVED-HERE, trivial).** Let 𝒞 be a class and δ^𝒞_n the fixed point of "no 𝒞-derivation of me within n". By the argument of Lemma 1, δ^𝒞_n has no 𝒞-derivation within n. So a 𝒞-lower bound for χ at length L follows exactly when there is glue e ⊢ χ → δ^𝒞_n with q ⌢ e ∈ 𝒞 and n ≥ L + |e| + overhead.

**Level barrier (PROVED-HERE).** For χ = Con(k′) with k′ < n, the glue's semantic content is: from a 𝒞-proof p of δ^𝒞_n with |p| ≤ n, produce a T-proof of ⊥ of length ≤ k′ < n.
- The standard contradiction is p ⌢ V(p), with V the in-theory verification. It has length ≥ |p|.
- A proof q of Con(k′) with |q| > k′ is outside its own scope, so no self-application is available without compressing q or p below the level.

**Restriction does not shrink the loss.**
- If 𝒞 contains the fixed glue derivations and is closed under cut with them, the 𝒞-bound is "no 𝒞-proof of Con(m + f_𝒞(m) + polylog) within m − polylog". Here f_𝒞 is the cost of verifying 𝒞-proofs with proofs in 𝒞, and f_𝒞 ≥ f. KNOWN method: Pudlák Lemma 6.2.1.
- Reflection-assisted variant (PROVED-HERE as a sketch). If T proves soundness of 𝒞 by a derivation r of length R, then T ⊢ δ^𝒞_n within R + polylog. The contradiction becomes r ⌢ V(p), without p. The bound becomes "no 𝒞-proof of Con(R + f(m) + polylog) within m − polylog".
- Crossing the line would need V(p) ≤ |p| − R − polylog: verification cheaper than the proof verified, formalized by a polylog proof inside 𝒞. The repo's necessitation is degree 16 in proofLen. This could hold only for classes of derivations whose proofLen exceeds a polynomial of their information content. For those, the statement reduces to the plain Gödel bound applied to the compressed proof.

## 4. Theorem 4 — pumping no-go (unconditional)

**Hypotheses on θ_n** (for all large n):
- (a) no derivation of θ_n within n;
- (b) a derivation b_n of {¬θ_n, Con(n − x0(n))} with |b_n| ≤ x1(n), where x0 and x1 are polylog.

For θ_n = δ_n: (a) is Lemma 1. (b) is an instance of the repo's `tact_imp_conBelow` with r = Δ and θs = [Δ] (its hypothesis is the diagonal equivalence in every model), followed by instantiation. KNOWN shape; the instance for Δ is ASSUMED, not compiled.

ASSUMED (routine): Con(m′) → Con(m″) for m″ ≤ m′ has a polylog derivation.

**Supposition.** For all large k there is e_k deriving {¬Con(k − C(k)), θ_n} with |e_k| ≤ E(k) ≤ k^(1/3), where n = n(k) := k + D(k) + E(k) + a(k) and a is the cut overhead.

**Step 1 (transfer), PROVED-HERE.** If q derives Con(k − C(k)) with |q| ≤ k + D(k), then q ⌢ e_k derives θ_n within n. This contradicts (a). So g(k − C(k)) > k + D(k).

**Step 2 (pump), PROVED-HERE.** With m = k − C(k), composing e_k and b_n gives
g(m + Λ) ≤ g(m) + E + x1 + a′, where Λ = E + C + D + a − x0.
So one step gains Λ levels at a cost of Λ − (C + D − ω), with ω := x0 + x1 + a′ − a. ω is a fixed polynomial W0 + W1|k| + W2|k|², independent of E and of D (up to O(log) in W0).

**Step 3, PROVED-HERE.** If C + D ≥ ω + 1 eventually, each step costs at least 1 less than it gains. Reaching level K from a fixed m0 takes at least K^(2/3)/2 steps, since Λ ≤ 2K^(1/3). Hence g(K) ≤ g(m0) + K − K^(2/3)/2 + O(K^(1/3)) ≤ K − K^(2/3)/4. This contradicts Step 1 together with monotonicity, which give g(K) > K − polylog.

**Conclusion.** No such glue family exists when the slack exceeds ω. The Target quantifies over all D2, so it cannot be obtained by transfer through any self-limiting sentence: not Gödel sentences, and not any hinge-like sentence satisfying the hypothesis of `hinge_con_reduction`.

**Remark.** Without (a), the same glue would prove the positive side: g(K) ≤ K − K^(2/3)/4.

## 5. Theorem 5 — cuts are simulated by vacuous induction axioms

**Setting.** Let ψ be a sentence, possibly with action constants. Abstract the constants to parameters; PA's induction formulas are over ℒₒᵣ, and the closure is instantiated back by ∃-steps. The induction axiom for the formula ψ not depending on the induction variable is

A_ψ = ¬ψ ∨ (∃x(ψ ∧ ¬ψ) ∨ ∀x ψ) ∈ TAct

(Foundation `succInd`, `InductionScheme`, universal closure). Then ¬A_ψ = ψ ∧ (∀x(¬ψ ∨ ψ) ∧ ∃x ¬ψ).

**Simulation, PROVED-HERE.** A cut on ψ at Γ is replaced by:
1. a cut on A_ψ: left premise the axm node Γ, A_ψ; right premise Γ, ¬A_ψ;
2. `and`: the branch Γ, ¬A_ψ, ψ by wk from the old left premise;
3. `and`: the branch with ∀x(¬ψ ∨ ψ), closed by wk / all / or / closed on small sequents;
4. the branch with ∃x ¬ψ: exs with term 0, then wk from the old right premise.

That is about nine extra nodes of size ≤ |Γ| + O(|ψ|), so |d°| ≤ c0·|d|. The constant c0 is not computed; a rough count gives a few tens. Cut formulas with v free variables add v instantiation nodes.

**Consequences, PROVED-HERE.**
- The class "cuts only on axioms" and the class "at most m non-axiom cuts" prove the same theorems as all sentence-cut derivations, with a constant-factor overhead.
- The Target for either class follows from the Target, and implies g(k) > k/c0 for sentence-cut derivations. That is a linear lower bound, beyond anything known for this calculus.

## 6. Class by class

| Class | What is provable | Distance from all derivations |
|---|---|---|
| No cut at all | Cannot use axioms. Con is not derivable provided no subformula instance is an axiom and Con is not logically valid (ASSUMED, unchecked). | Trivial class |
| Cuts on axioms only; ≤ m non-axiom cuts | Nothing beyond the general bound; a proof would give a linear lower bound for all sentence-cut derivations (§5) | Constant factor c0 |
| Depth ≤ D, D ≥ normalization bound | Contains every shortest derivation (ASSUMED normalization), so its Target is the Target | None |
| Depth ≤ D, D constant or small·√k | Only the lossy Gödel bound k^ε (§3). T proves soundness of the class in poly(D), which makes restricted consistency easy for T and does not help. No implication to NP ≠ coNP is known at scale k, and no method either. | Unknown |
| Induction formulas of size ≤ s; ≤ m induction axioms | A fixed finite fragment already proves every Con(k), with long proofs, so there is no model-theoretic separation at standard k. Gödel in T_s gives the same lossy bound. "Must use large induction formulas within k" is Pudlák-conjecture-flavoured and out of reach. | Unknown |
| Bounded number of nodes | Kreisel-type generalization only, at tiny scales. The diagonal by nodes does not connect to Con(k), which bounds length. | Far |
| Passes through reflection at level N | Theorem 2: length > N − O(|N|), lossless | Contains the only known proof |

## Gap
There is no Target-shaped theorem for any natural class. The failure point is exact: a diagonal argument needs glue Con(k − C) → (a sentence unprovable within n) with n ≥ k + D + |glue|. Semantically that means turning a proof of length ≤ n into a contradiction of length < n − (C + D), i.e. in-theory verification cheaper than the object verified. Theorem 4 shows no such glue can exist uniformly once C + D exceeds the fixed polylog ω. Below ω it is not refuted, but no construction is in sight.

For classes not closed under the glue (bounded depth or size with small bounds, few nodes, small induction formulas), a non-diagonal lower bound of order k would be needed. None exists: Herbrand and cut-elimination bounds, and unification bounds, live at scales far below k.

What is unverified in the by-products:
- the O(|N|) glue length in Corollary 2a, and the instance of `tact_imp_conBelow` for r = Δ in Theorem 4, are read off the shape of the repo lemmas and were not compiled;
- the routine monotonicity lemma Con(m′) → Con(m″) with polylog cost;
- Corollary 2c depends on a Krajíček-style depth normalization for this Tait calculus, which is not proved anywhere;
- the constant c0 of Theorem 5 is not computed;
- "PA⁻ does not prove Con(k)" and "Con(k) is not logically valid" were not checked against the actual formula.

## Ideas tried
- **Relativize Gödel's second theorem with lengths to a class 𝒞 (diagonal sentence 'no 𝒞-proof of me within n'), hoping the restriction lowers the verification cost f.** — Fails. If 𝒞 is closed under the fixed glue, the bound is the same as for all derivations with f_𝒞 ≥ f: restriction makes in-class verification harder, not easier. The level barrier remains: the contradiction contains the hypothetical proof.
- **Reflection-assisted two-theory diagonal: T proves soundness of 𝒞 cheaply (bounded depth), so T proves the 𝒞-Gödel sentence outright and the contradiction no longer contains the hypothetical proof p, only its verification.** — Gives 'no 𝒞-proof of Con(R + f(m) + polylog) within m', a gain of m over the plain bound. Crossing the line would need verification V(p) ≤ |p| − R − polylog, i.e. verification cheaper than the proof. Not available: the repo's necessitation is degree 16.
- **Go through bounded reflection instead of consistency, to remove the verification loss entirely.** — Works losslessly (Lemma 1, Theorem 2): any derivation of Rfn_N for the Gödel sentence has length > N − O(|N|), and no derivation of length L can contain a lemma yielding the Gödel sentence at level ≥ L + 3·glue. It lands at N − polylog, so it does not reach 'Con(k − polylog) not within k + polylog'.
- **Cross the line for reflection-factoring proofs by comparing glue lengths (the prover's glue ρ → Con versus the glue ρ → δ_N).** — Gives the Target bound only for proofs whose lemma ρ yields δ_N at a level N ≥ k + D + 3ε, i.e. proofs that pay for more levels than they claim. For minimal-depth truth-definition proofs, N is about k′, so the result stays below the line.
- **Ask whether a cleverer glue Con(k − C) → δ_n beyond the line could exist at all (pumping argument).** — Proved impossible uniformly once the slack C + D exceeds a fixed polylog ω (Theorem 4): the glue would prove both the Target instance and g(K) ≤ K − K^(2/3)/4. The same holds for any self-limiting sentence family, including hinge-like sentences.
- **Class 'cuts only on axioms' or 'at most m cuts on non-axiom formulas'.** — Not a real restriction: a vacuous induction axiom simulates a cut with linear overhead (Theorem 5). The Target for this class would give a linear lower bound for all sentence-cut derivations.
- **Class 'all formulas of depth ≤ D'.** — For D at or above the Krajíček-type normalization bound (assumed for this calculus), the class contains all shortest proofs, so its Target is the Target. For small D only the lossy Gödel bound is available. That T proves soundness of the class in poly(D) does not transfer to a lower bound on in-class proofs of full Con(k).
- **Class 'induction formulas of size ≤ s' or 'at most m induction axioms': separate via T_{s'} ⊢ Con(T_s), or via models of weak fragments.** — A fixed finite fragment proves every Con(k) with long proofs, so there is no model-theoretic separation at standard k. The length question for a finite fragment proving Con of the stronger theory is the Pudlák-conjecture regime (unprovable today at poly scale, no method at scale k). Only the lossy Gödel bound in T_s remains.
- **Bounded number of nodes, including a Gödel sentence that bounds the node count.** — A node-bounded diagonal sentence is not implied by Con(k), which bounds length. Mixed node/length sentences hit the same level barrier. Generalization and unification arguments (Krajíček) need simple systems and give tiny scales; not pursued further (dead item 5).
- **Classes of redundant derivations (proofLen much larger than information content), so that in-theory verification is cheaper than proofLen.** — A bound is provable only when the derivation compresses below f^(-1)(k), about k^(1/16) with the repo's necessitation. That is the plain Gödel bound applied to the compressed proof: an artificial class, far from all derivations.
- **Bounded total number of cuts (few lemma shapes), hoping for a Herbrand or 'carrying cost' lower bound.** — One cut on a large conjunction simulates many lemmas at quadratic carrying cost. A lower bound would need to show that large lemma content is necessary, which is the open direct argument Pudlák asks for in §6.5. Nothing provable.
- **Measure-specific forced costs: the end formula must be principal somewhere, an axiom citation is paid twice, unary variable indices grow under 'all'.** — Only constant or O(log k) forced costs. Nothing forces order k.

## Next step
Close this family for the negative side and mechanize the two cheap facts as a record of the obstruction: (i) the exact-budget Gödel sentence is never found, ¬LenBox TAct N ⌜Δ(N)⌝, with Theorem 2's corollary for reflection; (ii) the pumping lemma of Theorem 4. Then compute the leading constant of the reflection glue ε(N) against the constants of the three two-way reductions: if ε(N) is below their sum, Theorem 2 rigorously excludes the truth-definition and reflection route from the positive side of Dupoc × DBot, × EBot and × CupodTroll.

## Referees
