# information — obstruction

## Headline
The family cannot reach the Target, and the reason is a theorem: there is a sound theory T* with exactly the same theorems as TAct, in the same calculus and length measure, for which the Target is FALSE (T* proves its own Con(k) within k + O(log k)). Any proof of the Target must therefore use the specific axiomatization of TAct; counting, Kolmogorov/Chaitin, witnessing and every "soundness + enumeration" argument hold verbatim for T* and are excluded. Paper proofs only, nothing mechanized.

## Statement
THEOREM A (barrier on the proving theory; proved here on paper). Let t_i := 0+(0+(…+0)) with r_i pluses, and let T* := TAct ∪ {ψ_i : i ∈ ℕ}, ψ_i := Con_{T*}(bin i) ∧ (0 = t_i), where Con_{T*}(x) is the bounded-consistency formula of T* itself (self-reference by the diagonal lemma) and r_i is least with 2|t_i| + |Con_{T*}(bin i)| + 5 > i. Then (1) T* is true in ℕ, has a polynomial-time axiom set, and has exactly the theorems of TAct; (2) there is c such that for every i, T* proves Con_{T*}(bin i) by a Derivation2 of proofLen ≤ i + c·|i|. So the analogue of NoShortCon for T* fails (C0 = C1 = 0, D0 = D1 = c, D2 = 0, every k).
COROLLARY A4 (transfer). If TAct proves Con_TAct(k') → φ within q, then T* proves φ within k' + q + O(|φ| + |k'|). So no sentence whose lower bound holds for every sound polynomial-time theory in this calculus can witness the Target.
THEOREM B (barrier on the derivations quantified over; known technique, not re-derived in our calculus). For each fixed D, Con^D(k) := "no TAct-proof of ⊥ of length ≤ k all of whose formulas have depth ≤ D" has TAct-proofs of length O_D(log k), though it excludes 2^{Ω(k)} derivations, the same order as Con(k).
THEOREM C (Chaitin with exact lengths; proved here). There are c, c' such that for all n and x, TAct has no proof of length ≤ n of "K^{2^{cn}}(x) > 2|n| + c'"; these are true sentences of size O(log n) for most x. No bound on proofs of Con follows from it.
LEMMA W (witnessing is blind to Con). If TAct proves Con(k') → ∃y θ(y) (θ bounded) within q, the least witness is bounded by the witness function at q + O(|θ| + |k'|), independently of how long the proof of Con(k') is.

## Argument
## 0. Conventions

Derivations are `Derivation2` (`Calculus2.lean`); length is `proofLenMeta` (`Length/MetaLength.lean`): each node pays (symbol count of its sequent) + 1, an `exs` node pays the witness term in addition. |φ| is `formulaLenMeta`; |∼φ| = |φ|. ‖φ‖_T is the least length of a T-proof of φ. Facts checked in the source: `Rew.free` sends the last bound variable to &0, keeps the other bound indices, shifts free variables; `shift` is injective and fixes sentences; in `wk` the premise is a SUBSET of the conclusion; in and/or/all/exs/cut every premise contains the conclusion (through `image shift` for `all`).

Nothing below is mechanized.

## 1. Theorem A — a sound re-axiomatization of TAct for which the Target is false

**Definition (KNOWN technique: diagonal lemma).** Let α(x) be a Δ1 formula with PA ⊢ α(x) ↔ [Ax_TAct(x) ∨ ∃i ≤ x, x = G(i, ⌜α⌝)], where G(i, a) is the code of κ_a(bin i) ∧ (0 = t_i), and κ_a(x) := ∀j (j ≤ x → ¬LenBox_a(j, ⌜⊥⌝)) is `conBelow 0 0` built on the axiom formula a. T* is the set α defines in ℕ. Write Con_i := κ_α(bin i), s_i := |t_i| = 2r_i + 1, ψ_i := Con_i ∧ (0 = t_i), so |ψ_i| = |Con_i| + s_i + 3 and |Con_i| = O(log i). r_i is least with 2s_i + |Con_i| + 5 > i, so 2s_i ≤ i + 4.

**Lemma A1 (two heavy nodes). PROVED-HERE.** Let d be a derivation, from any theory, whose root sequent does not contain ψ_i and one of whose nodes L0 does. Then proofLen(d) ≥ (|ψ_i| + 1) + (s_i + 1).

Proof. L0 costs ≥ |ψ_i| + 1. Follow the path from L0 to the root; let M be the last node on it containing ψ_i and M' the node below it. By the rule at M':
- `wk`: conclusion ⊇ premise. Impossible.
- `shift`: conclusion = image of the premise under shift, and shift ψ_i = ψ_i. Impossible.
- `cut`: ψ_i is the cut formula or its negation, so the sibling premise contains ∼ψ_i. It is off the path, so it is not L0, and costs ≥ |ψ_i| + 1.
- `and` / `or`: M' contains a formula with ψ_i as immediate subformula; cost > |ψ_i|.
- `all`: premise = insert (free φ) (Γ.image shift), M' = Γ ∋ ∀φ. If ψ_i ∈ Γ.image shift then ψ_i = shift γ with γ ∈ Γ; γ has no free variable, so γ = ψ_i ∈ Γ, contradiction. So ψ_i = free φ; φ has no free variable and no occurrence of the bound one, and the other indices are unchanged, so |∀φ| = |ψ_i| + 1.
- `exs`: premise = insert (φ/[t]) Γ, M' = Γ ∋ ∃φ, ψ_i = φ/[t]; M' costs ≥ |∃φ| + |t| + 1. φ contains an atom (u = v) with v/[t] = t_i, at top level, so |v| + occ·(|t| − 1) = s_i. If occ = 0 or t = 0 then |v| = s_i. Otherwise t is a proper suffix of the chain t_i with at least one plus, which occurs exactly once in t_i, so occ = 1 and |v| + |t| = s_i + 1. In all cases the cost is ≥ s_i + 1.
M' or the sibling is a node different from L0. ∎

**Lemma A2 (soundness). PROVED-HERE.** T* is consistent and all its axioms are true in ℕ.

Proof. Otherwise take a T*-derivation d of {⊥} of least length j0. If d cites ψ_i at an `axm` leaf, Lemma A1 gives j0 ≥ |ψ_i| + s_i + 2 = 2s_i + |Con_i| + 5 > i. By minimality no ⊥-proof has length ≤ i, so Con_i is true, and 0 = t_i is true. Every axiom used in d is true in ℕ (TAct's under a standard reading), so ⊥ is true. Contradiction. ∎

**Lemma A3 (extraction). PROVED-HERE.** T* proves Con_i within 2s_i + O(|Con_i|) ≤ i + c·|i|.

Proof. Let E := ∃x (Con_i ∧ 0 = x), |E| = |Con_i| + 5.
- Root R = {Con_i}, by cut on E.
- Left: A1 = {E, Con_i}, by `exs` on E with witness t_i, from A0 = {ψ_i, E, Con_i}, an `axm` leaf. cost(A1) = |E| + |Con_i| + s_i + 1; cost(A0) = |ψ_i| + |E| + |Con_i| + 1.
- Right: B1 = {∼E, Con_i}; by `all` from B2 = B1 ∪ {∼Con_i ∨ 0 ≠ &0}; by `or` from B3 = B2 ∪ {∼Con_i, 0 ≠ &0}, closed on Con_i / ∼Con_i. Each costs O(|Con_i|).
Total 2s_i + O(log i). ∎

**Theorem A.** By A2 and A3. Every ψ_i is a true Δ1 sentence, hence a theorem of TAct (Σ1-completeness, KNOWN), so T* and TAct have the same theorems; they differ only in what a citation costs. The axiom set is polynomial-time, so T* satisfies the hypotheses of Pudlák's theorems. The same design cannot give "within i − polylog": soundness needs citing to cost more than i.

**Corollary A4 (transfer). PROVED-HERE.** PA ⊢ ∀x (Con_{T*}(x) → Con_TAct(x)), since a TAct-derivation is a T*-derivation of the same length; one binary-numeral instance costs O(|k'|). So if TAct proves Con_TAct(k') → φ within q, then ‖φ‖_{T*} ≤ k' + q + O(|φ| + |k'|).

**What Theorem A excludes.** Any argument for the Target whose inputs hold for T*: soundness; containing PA; polynomial-time axioms; the calculus and measure; 2^{O(ℓ)} derivations of length ≤ ℓ; the derivability conditions with lengths; Σ1-completeness; bounded Löb. The diagonal method uses only these, which confirms dead end 1 by a model. A proof of the Target must use something false for T*, for instance that TAct's heavy axioms are induction instances (T* is not schematic).

## 2. Theorem B — the barrier on the derivations quantified over

**KNOWN** (partial truth definitions; stated for our calculus, not re-derived, so ASSUMED there): for each fixed D, PA proves ∀k Con^D(k), by induction along the derivation with the truth predicate for depth ≤ D. One instance costs O_D(log k). Con^D(k) and Con(k) exclude sets of derivations of the same cardinality 2^{Θ(k)} under the same length bound. So an argument that sees those derivations only through their number, length or description complexity cannot separate Con(k) from sentences with O(log k) proofs. With Krajíček's bound (KNOWN) the content of Con(k) is Con^D(k) at D ≈ √k; a non-diagonal bound must show ‖Con^D(k)‖ grows about like D², with constants. That is the direct argument Pudlák asks for in §6.5.

## 3. (a) Kolmogorov / Chaitin / Kritchman–Raz

**Theorem C. PROVED-HERE.** Fix a universal machine; K^t(x) is the least length of a program printing x within t steps. There are c, c' with: for all n and x, TAct has no proof of length ≤ n of χ_{n,x} := "K^{2^{cn}}(x) > 2|n| + c'".

Proof. p_n enumerates the 2^{O(n)} derivations of length ≤ n and prints the first y with a proof of χ_{n,y} among them. |p_n| ≤ |n| + O(1) < 2|n| + c'; time ≤ 2^{cn}. If some χ_{n,x} had such a proof, p_n would print a y with χ_{n,y} provable, hence true, while p_n witnesses the opposite. ∎

The bound is exact and embeds no verification, but it is theory-independent: it holds for T* with other constants. By A4, χ_{n,x} with n > k' + polylog and constants at least those of T* is not a polylog consequence of Con_TAct(k'). Blocked.

**Kritchman–Raz with lengths derives nothing. PROVED-HERE (parameter count).** The step "exactly one x of length L+2 is incompressible ⇒ χ_{x0} is provable" refutes 2^{L+2} − 1 instances, each by a computation of up to t steps, so it needs a proof budget N ≥ 2^L·t. Chaitin at budget N needs a search time t ≥ 2^{cN}. No t satisfies t ≥ 2^{c·2^L·t}. With nondeterministic descriptions, refuting an instance needs a uniqueness certificate (coNP-type, cost 2^{poly}); without uniqueness, descriptions are not functional, the counting step fails, and "x has no description" becomes Gödel's sentence with a dummy parameter. Chaitin's sentence is Gödel's with a deterministic search; determinism replaces the verification cost f(n) by 2^{O(n)}. So this line is weaker than the diagonal method for Con.

## 4. (b) What a proof of Con(k') in ℓ symbols makes cheap; counting

**Catalogue (KNOWN derivations, length ℓ + polylog):**
1. Con(j) for j ≤ k'. So ‖Con(k)‖ ≤ ‖Con(k'')‖ + O(log k'') for k ≤ k'': the family {Con(k) : K ≤ k ≤ 2K} costs one proof.
2. Bounded Π1-reflection: Pr_j(σ) → σ for bounded σ and j ≤ k' − (cost of proving ¬σ when true) − polylog.
3. Unprovability: ¬Pr_j(ρ) for refutable ρ with refutation cost ≤ k' − j − polylog.
4. Gödel sentences δ_j for j + f(j) + polylog ≤ k'.
5. No Σ1 sentence with a new witness (Lemma W, §5).
Every exact bound known for items 1–4 sits at a level j ≤ k' − cost.

**Lemma R (the route is circular). PROVED-HERE.** "There is φ with a polylog proof of Con(k') → φ and a soundness argument that φ has no proof within L" holds iff Con(k') itself has no proof within L ∓ polylog (take φ := Con(k')). If the soundness argument is itself a polylog PA-proof of φ → ¬Pr_L(φ), the pair is equivalent to a polylog PA-proof of Con(k') → ¬Pr_{L−polylog}(⌜Con(k')⌝), a formalized second incompleteness theorem at the exact line. Its proof must turn a proof π of Con(k') into a ⊥-proof SHORTER than π. For T* no such map exists (Theorem A), so it must use what π's heavy formulas are in TAct.

**Counting. PROVED-HERE (numerics).** At most 2^{O(q)} sentences σ have a proof of Con(k') → σ within q, against 2^{Θ(ℓ)} theorems within ℓ: "too many sentences become too cheap" has no pigeonhole. K + 1 sentences Con(k) against 2^{Θ(K)} derivations: none either. Counting the excluded derivations is blocked by Theorem B.

## 5. (c) Witnessing, interpolation, communication

**Lemma W. PROVED-HERE.** Let W(q) be the largest least-witness of a Σ1 sentence with bounded matrix provable in TAct within q. ¬Con(k') is Σ1, ∃u ν(u), and false. From a q-proof of Con(k') → ∃yθ(y) one gets, with O(|θ| + |k'|) more symbols, the Σ1 sentence ∃z [ν((z)_0) ∨ θ((z)_1)], whose least witness codes a witness of θ. So the least witness of θ is ≤ W(q + O(|θ| + |k'|)), independently of ℓ. A true Π1 hypothesis is invisible to witness extraction.

Witness-size bounds exist for other sentences: bounded Σ1-reflection RFN_Σ1(j) has least witness W(j), so ‖RFN_Σ1(j)‖ > j − O(log j) (PROVED-HERE, by the sentence with witness W(j) + 1). They do not reach Con: consistency gives Π1-reflection, not Σ1-reflection (KNOWN, unbounded form).

**Interpolation / communication (KNOWN).** These work on the propositional translation of Con(k), of size N ≥ poly(k) > k, and for weak systems. A bound of k on PA-proofs is sublinear in N, and a PA-proof of length ℓ does not translate into a propositional proof of size poly(ℓ) in any system for which these methods exist. Con(k) is an O(log k) Π1 sentence with no existential quantifier and no variable split. No such theorem applies.

## 6. Summary

A proof of the Target must use both (i) a property of TAct's axiomatization that fails for T* (Theorem A) and (ii) the unbounded formula depth of the derivations Con(k) quantifies over (Theorem B). Diagonalization uses (ii) and not (i); counting, Chaitin and witnessing use neither.

## Gap
The family fails at one identifiable point: none of its tools can tell TAct from T* (same theorems, same calculus, same measure, Target false), nor Con(k) from Con^D(k) (same count of excluded derivations, O(log k) proofs).

Limits of what is claimed:
- Theorem A, Lemmas A1–A3, Corollary A4, Theorem C, Lemma R and Lemma W are paper proofs. I checked the rule shapes and the free/shift conventions against Calculus2.lean, MetaLength.lean, DerivationLength.lean and Foundation's Rew.lean; nothing was compiled.
- The self-referential definition of T* uses the standard diagonal lemma; I did not write out the formula α.
- Theorem B is the known partial-truth-definition fact; I did not re-derive it for the Derivation2 calculus with action constants.
- I did not read the three OCR source texts (Pudlák handbook, Pudlák 1986, Krajíček 1989); what I say about them comes from the repository's reading note.
- Theorem A says nothing about the positive side for TAct, and does not decide any cell.

## Ideas tried
- **Chaitin incompleteness with exact length bounds (time-bounded Kolmogorov complexity, search over proofs of length ≤ n)** — Gives a true exact theorem (Theorem C): sentences of size O(log n) with no proof within n, soundness only, no verification embedded. It is theory-independent, so by the transfer corollary it cannot be a cheap consequence of Con(k') above level k' + polylog. No bound on proofs of Con.
- **Kritchman–Raz surprise-examination derivation of the second theorem, with lengths** — Derives nothing. The elimination step needs proof budget N ≥ 2^L·t and Chaitin at budget N needs search time t ≥ 2^{cN}; no parameters satisfy both.
- **Nondeterministic descriptions to avoid the exponential search in Chaitin / Kritchman–Raz** — With a uniqueness requirement, refuting an instance costs 2^{poly}; without it the description relation is not functional, the counting step fails, and the sentence becomes Gödel's diagonal sentence with a dummy parameter. Falls back to dead end 1.
- **Counting derivations of length ≤ ℓ against the family {Con(k) : K ≤ k ≤ 2K}** — No pigeonhole: Con(2K) gives every Con(k) with O(log K) overhead, so one proof serves the family; K+1 sentences against 2^{Θ(K)} derivations.
- **A short proof of Con(k) makes too many sentences too cheaply provable** — Numerically impossible: at most 2^{O(q)} sentences follow from Con(k) within q, against 2^{Θ(ℓ)} theorems within ℓ.
- **Find a sentence φ cheaply implied by Con(k') with an exact soundness-based lower bound above ℓ (explicit speed-up catalogue)** — Circular (Lemma R): equivalent to the Target with φ = Con(k'), or to a short formalized second incompleteness theorem at the exact line, which needs a map from a proof π of Con(k') to a ⊥-proof shorter than π. Every known cheap consequence (Con(j), bounded Π1-reflection, unprovability statements, Gödel sentences) has its exact bound at a level ≤ k' − cost.
- **Test whether the Target follows from generic properties: build a sound theory in the same calculus with short self-consistency proofs** — Succeeded as a barrier (Theorem A): T* = TAct + {Con_{T*}(bin i) ∧ 0 = t_i}, padding by a term of size about i/2. Citing ψ_i costs more than i (two heavy nodes), extracting Con costs i + O(log i) (the same two heavy nodes). T* is sound, polynomial-time, has the theorems of TAct, and falsifies the Target analogue.
- **Padding the T* axioms by a conjunct or disjunct instead of a term** — Works but is not tight without a longer case analysis: extraction needs about four formula-sized nodes against an easy lower bound of two, giving only Con within 2i–4i. Replaced by term padding, where the exs witness charge makes the two counts meet.
- **Information argument on the object side: a k-symbol proof cannot examine 2^k derivations** — Blocked by Theorem B: depth-bounded consistency Con^D(k) excludes as many derivations and has O(log k) proofs. Only the formula depth of the excluded derivations distinguishes Con(k).
- **Witnessing: derive from Con(k) a Σ1 sentence with a witness too large for a proof of length k + polylog** — Impossible (Lemma W): any Σ1 sentence implied by Con(k') within q has its witness bounded by the witness function at q + small, whatever the length of the proof of Con(k').
- **Witness-size sentences (bounded Σ1-reflection) as carriers of an exact bound** — They have exact bounds (not provable within j − O(log j)), but Con gives Π1-reflection, not Σ1-reflection; no cheap derivation from Con at a comparable level.
- **Feasible interpolation / communication complexity** — Not applicable: these work on the propositional translation (size ≥ poly(k) > k) and for weak systems; the Target's bound is sublinear in that size, and Con(k) has no existential quantifier or variable split.
- **Incompressibility of k itself, or of the proof π of Con(k)** — Nothing: π is describable in log k bits plus exponential time, and the set of true Con(k) is trivial as a language; only the proof system matters.
- **Amplification: turn a proof of Con(k) within k + p into a cheaper proof of Con(2k) by splitting a ⊥-proof at its last cut** — Fails: reflection covers one half only when the cut formula is bounded, and gives no information on the other half.

## Next step
Use T* as a filter before investing in any lower-bound idea from any family: an argument that never uses a property of TAct's axiom set that fails for T* cannot prove the Target, and one that does not see the formula depth of the excluded derivations fails by Con^D. The one statement consistent with both barriers is Pudlák's §6.5 direct bound, in our measure: a lower bound on ‖Con^D(k)‖ growing like D² up to D ≈ √k, with constants.

## Referees
