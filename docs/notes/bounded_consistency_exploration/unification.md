# unification — partial_result

## Headline
The unification family does not reach the Target: it is blind above the scale log k for the numeral, and its lossless form (Gödel's second theorem in the DEPTH parameter) applies only to uniform depth-reflection, not to the length-bounded sentence Con(k). It does give, on paper, a normal form for shortest derivations in our calculus with depth at most sqrt(L) + O(log L), and a direct lower bound D^2 - O(D log D) on proofs of "the depth-D fragment of TAct is consistent", so the reflection route to Con(k) costs at least k - O(sqrt k).

## Statement
Paper-level results, not mechanized. T = TAct, lengths are proofLen, bd = block-depth (a maximal run of one quantifier counts 1).

(S1) Every derivable sentence B has a shortest derivation d* that is NORMAL: each non-atomic subformula occurrence has the labelled connective shape (up to duality) of a principal formula of an and/or/all/exs inference of d*, of a subformula of B, of a subformula of one of the finitely many non-induction axioms, or of a skeleton node of an induction-axiom leaf. For normal d* of length L: bd(d*) <= sqrt(L) + 6 log2(L+1) + h0(B) + 6, where h0(B) = max(bd(B), max bd of the non-induction axioms).

(S2) Let psi_D be the sentence "TAct has no derivation of ⊥, of any length, all of whose formulas have bd <= D" (D a binary numeral). There is D0 such that for D >= D0 every TAct-derivation of psi_D has proofLen L >= (D - 6 log2(L+1) - h0(psi) - 5)^2, hence >= D^2 - O(D log D).

(S3) With D+(k) = the S1 bound for B = ⊥ at L = k (so psi_{D+(k)} implies Con(k)), every derivation of psi_{D+(k)} has length >= k - O(sqrt k).

(S4) The Target is equivalent to: no derivation of Con(k - polylog) of length <= k + polylog all of whose formulas have bd <= sqrt(k) + O(log k). Neither the Target, nor its negation, nor any cell is decided.

(Barrier) Any formula-blind principle "a proof of phi(k-bar) of measure < mu(k) generalises to a provable forall x phi(t(x)), t unbounded" must have mu(k) <= polylog(k).

## Argument
## 0. Conventions

T = TAct, |.| = formulaLenMeta / proofLenMeta. The shape sh(φ) is the tree of φ with labels in {and, or, all, exs, atom}; terms and relation symbols are forgotten. #sh is its node count, so #sh(φ) <= |φ|. Negation dualises the shape. The rewritings used by the rules (free, shift, /[t], and the fixitr of univCl) preserve it.

bd is block-depth: atoms 0, a binary connective 1 + max, and a quantifier adds 1 unless its body starts with the same quantifier. A "top" is a non-atomic subformula occurrence that is not the body of an identical quantifier.

Axioms of T (checked in `ArithS/Theory/TheoryAct.lean` and Foundation `Arithmetic/Schemata.lean`): finitely many fixed sentences, plus the induction leaves σ_φ = univCl(succInd φ) for ℒₒᵣ-formulas φ. In negation normal form,

σ_φ = ∀^m [ ∼φ(0) ⋎ ( ∃x(φ(x) ⋏ ∼φ(x+1)) ⋎ ∀x φ(x) ) ], with m = fvSup.

Its skeleton is the m prefix nodes and five inner nodes n1..n5 (two ⋎, the ∃, the ⋏, the ∀xφ). Let c_ax be the largest bd of a fixed axiom.

## 1. Truncation lemma (PROVED-HERE, paper level)

This is Krajíček's lemma (1989, §2) redone for Derivation2 and proofLen.

For a non-atomic ψ with atom terms τ1..τn (n even, in order), let τ° be τ with variables bound inside ψ replaced by 0 and outer bound indices lowered. Define H_ψ := (τ1° + … + τ(n-1)° = τn°) if the root of ψ is ⋏ or ∀, and the same atom with ≠ if the root is ⋎ or ∃. If ψ has no terms, H_ψ := ⊤ or ⊥ by the same polarity.

Facts, each a direct computation:
- H_{∼ψ} = ∼H_ψ.
- H commutes with every rewriting.
- H_ψ has exactly the free variables of ψ.
- |H_ψ| <= |ψ|. Count: |ψ| = Σ|τ| + n − 1 + 2·#(⊤/⊥ atoms) + #quantifiers, and |H_ψ| <= Σ|τ| + n − 1.
- H_ψ is an ℒₒᵣ-formula when ψ is.

For a dual-closed set P of non-atomic shapes, Θ_P replaces, top-down, each subformula with shape in P by its H.

**Lemma.** Let d be a derivation of {B}. Suppose P contains no shape of (i) a principal formula of an and/or/all/exs inference of d, (ii) a non-atomic subformula of B, (iii) a non-atomic subformula of a fixed axiom used in d, (iv) a skeleton node of an induction leaf of d. Then Θ_P(d), applied sequent-wise, is a derivation of {B} with proofLen <= proofLen(d).

Rule by rule:
- closed and cut need only Θ(∼φ) = ∼Θφ. Nothing has to be protected for them.
- and/or/all/exs: the principal formula keeps its root; components, `free φ`, `φ/[t]` and the shifted context commute with Θ.
- wk and shift: images of sets. Merging two formulas only shortens a set-sequent.
- axm: fixed axioms are unchanged. Θ(σ_φ) = σ_{Θφ} because Θ commutes with substitution and preserves free variables, so fvSup and the ∀-prefix are unchanged.

The last point is the one place where Foundation's calculus is not "schematic" in Krajíček's sense. The closure prefix has unbounded length, and replacing subformulas by a closed atom (his choice, and the handbook's "0=0") would change fvSup and break the axiom. The variable-preserving atom H repairs it.

## 2. Normal form (PROVED-HERE)

Start from a shortest derivation. Apply Θ_P with P = all non-atomic shapes not protected by (i)–(iv). Iterate. Length never increases and the number of connectives strictly drops whenever something is truncated, so this stops at a shortest derivation d* in which every non-atomic subformula occurrence has a protected shape, up to duality. This is the normal form of S1.

## 3. The cost of depth in our measure (PROVED-HERE)

Let d* be normal of length L, and A an occurrence with bd(A) = D. Take a branch of A realising D: tops y_1 ⊋ … ⊋ y_D with bd(y_i) = D − i + 1.

For bd(y_i) > h0(B), the protecting node z_i cannot be of type (ii) or (iii). So it is either P1, the root of a principal formula F with the shape of y_i, or P4, a skeleton node of an induction leaf σ_φ.

- **P1.** The rules keep the principal formula in the premise (shifted under `all`, which only lengthens it). So F is charged at two nodes: 2|F| >= 2(bd(y_i)+1). Different i give different shapes, hence different (node, formula) pairs.
- **P4 at n5 = ∀xφ.** The leaf costs |σ_φ| >= 4·#sh(φ)+5 >= 2(bd(y_i)+1).
- **P4 at a prefix node or n1..n4.** That shape contains at least two copies of sh(φ), and within the next six tops the branch enters one copy. So #sh(y_i) >= 2·#sh(y_{i+6}) + 1. Let J be the set of such i. Sizes double along J and #sh(y_1) <= L, so |J| <= 6 log2(L+1) + 6. With labelled shapes, two nested tops cannot both match prefix nodes of one leaf.

One pair may be used twice (a leaf that is both a premise copy and an n5-protector). The slack |σ_φ| >= 4·#sh(φ) absorbs it.

Summing over i outside J with distinct block-heights above h0:

L >= (D − h0(B) − 6 log2(L+1) − 6)².

This is S1. The constant in front of sqrt(L) is 1. It comes from the persistence of principal formulas and from charging the whole sequent (Krajíček's Hilbert bound is sqrt(2|d|)·(c+1)).

Structural consequences: a derivation with L close to D² is a single decomposition tower with no budget left; the number of nodes is at most L/2; the end formula need only be carried O(bd(B)) times at polylog cost, since wk can drop it.

## 4. Gödel's second theorem in the depth parameter (KNOWN in substance; ASSUMED for our exact calculus)

Let Pr^D(x) say "x has a T-derivation with all formulas of bd <= D", with D a numeral, so that Pr^D, ψ_D = ¬Pr^D(⌜⊥⌝) and the parametric Gödel sentence γ_D have depth independent of D.

Claim: for D >= D0, no derivation of ψ_D has all formulas of bd <= D.

Argument: the Hilbert–Bernays–Löb conditions for Pr^D hold with fixed derivations of constant depth, uniform in D.
- Σ1-completeness and its formalisation build inner derivations of depth at most the depth of the Σ1 formula plus a constant.
- Closure under modus ponens is a cut on a formula of constant depth.
- So T proves ψ_D → γ_D at constant depth.

A depth-<=D derivation of ψ_D plus one cut then gives a depth-<=D derivation of γ_D. Then T proves Pr^D(⌜γ_D⌝), that is ¬γ_D, contradicting consistency.

Depths compose by MAX, not by sum. That is why this form of the theorem has no loss, unlike the length form (dead idea 1).

## 5. S2 and S3 (PROVED-HERE given §1–4)

Take a normal shortest derivation of ψ_D. By §4 it contains a formula of bd >= D+1. By §3, L >= (D + 1 − h0(ψ) − 6 log2(L+1) − 6)². This is S2.

Pudlák (handbook §6.5) says a direct argument for the Ω(d²) cost of depth-d truth/reflection "should be possible". This is one, with constant 1 in our measure.

For S3, set D = D+(k) = sqrt(k) + 6 log2(k+1) + c_ax + 6. If L <= k the logarithms cancel and L >= (sqrt(k) − c)², with c = h0(ψ) − c_ax + O(1). So L >= k − O(sqrt k).

The landing exactly at k is structural: the same depth-cost inequality bounds the depth a length-k ⊥-candidate can reach and the length a certifier of that depth must pay.

Remark (KNOWN: free-cut elimination): every derivation of ψ_D also contains an induction leaf for a φ with bd(φ) > D − O(1). This adds only O(D).

## 6. Why this stops before the Target (the obstruction)

**(a) §4 needs the uniform statement.** Con(k̄) is bounded in length and has derivations of depth O(1) (brute-force enumeration, length 2^{O(k)}). So depth-Gödel says nothing about it. Between "depth O(1), length exponential" and "depth about sqrt(k), length O(k)" the trade-off curve is unknown. By S1, a proof of Con(k−polylog) within k+polylog may be taken normal with bd <= sqrt(k)+O(log k), which gives S4. Excluding such non-uniform, same-depth certificates is a length-versus-complexity trade-off for Con(n), in the neighbourhood of Pudlák 1986 Problem 2. No method is known.

**(b) S3 is self-referentially tight, not a comparison of true constants.** If T proves a better depth lemma for ⊥-candidates (D <= sqrt(k/λ) with λ > 1, plausible since a bare tower cannot derive ⊥), the reflection route needs only ψ at that depth and S2 gives only k/λ. The Target is the comparison of the true per-level cost κ of certifying with the true λ. Counting gives only κ >= 2 and λ >= 1.

**(c) S3 misses by O(sqrt k) on the wrong side.** The Target needs +polylog on the right side.

## 7. Generalisation in the numeral (brief item b): capped at log k

1. Unification leaves unread only the part of k̄ below the reach of the skeleton. k̄ has depth O(|k|). A derivation with Ω(|k|) inferences can pin every bit. So the method is silent once length exceeds O(|k|²), exponentially below k. PROVED-HERE as an information count.
2. Even at that scale the term step is not a theorem for a language with binary + and ·. The conditions are not a first-order unification problem (KNOWN: handbook §4.4.3; Kreisel's conjecture is open for full PA; handbook §4.3: for terms, unification "works only in cut-free Gentzen sequent calculi").
3. Barrier. Let φ°(x) := Con(|x|).
   - φ°(k̄) has proofs of length polylog(k). KNOWN for a Hilbert calculus (Pudlák's polynomial upper bound applied at n = |k|); transfer to our calculus ASSUMED, by polynomial simulation.
   - Every forall x φ°(t(x)) with t unbounded implies Con(T), hence is unprovable.
   - So any formula-blind generalisation principle has threshold mu(k) <= polylog(k).
4. The natural short proofs of Con(k) do generalise, in the length parameter at frozen depth, to ψ_D, which is provable. There is no contradiction with Gödel in length; the only contradiction available is in depth, and that is §4–5.
5. Pigeonhole on skeletons: there are c^s skeletons of size s against 2^{|k|} numerals, so again only s = O(|k|).

## 8. Measure and rule quirks (brief item c): none forces length >= k

- The Target compares a budget and a threshold in the same currency. It is invariant under rescaling the measure.
- Unary indices, whole-sequent charging, set sequents and persistence inflate candidates and certifier alike. They enter only the constants κ and λ of §6(b).
- `closed` on arbitrary formulas and `cut` need no protection (§1). This is why deep formulas cost nothing unless normality is imposed.
- The `all` shift only lengthens premise copies.
- The one real quirk is the univCl prefix (§1). It is handled by H, by labelled shapes and by block-depth.

## Gap
For the Target, two things are missing.

1. A lower bound for NON-UNIFORM proofs of Con(k-bar) whose formulas have block-depth <= sqrt(k) + O(log k) (S4). Depth-Gödel (§4) applies only to psi_D, the consistency of the depth-D fragment at all lengths. Con(k-bar) is provable at depth O(1) by brute force, and nothing known excludes intermediate certificates of length about k.

2. Even for the reflection route, a comparison of true constants. S3 uses the same counting inequality on both sides and lands at k - O(sqrt k), below the line. The Target needs k + polylog. That requires showing the certifier's per-level cost exceeds what a ⊥-candidate must pay per level. Counting gives only >= 2 against >= 1.

Rigor of S1–S3: paper level, not mechanized. Checks still owed:
- H commutes with Foundation's Rew maps under binders (de Bruijn lowering) and with fixitr inside univCl.
- The double-use accounting in §3.
- The Hilbert–Bernays–Löb conditions for Pr^D with constant-depth fixed derivations in this Tait calculus (§4, labelled ASSUMED).
- For the barrier in §7.3: the polynomial upper bound on proofs of Con(n) transferred to our calculus (ASSUMED).

## Ideas tried
- **Kreisel-type generalisation in the binary numeral: a short proof of Con(k-bar) leaves bits unread, so it proves forall x Con(2^j x + r), contradicting Gödel with no loss.** — Dead above the scale log k. The numeral has depth O(|k|) and a skeleton with Omega(|k|) inferences can pin every bit. Even at that scale the term step is not a first-order unification problem for binary + and · (Kreisel's conjecture is open for the full PA language; handbook 4.3–4.4.3).
- **A barrier for any formula-blind generalisation principle, via the twin Con(|x|).** — Works as an obstruction. The twin has polylog(k) proofs (literature bound, transfer to our calculus assumed) and all its unbounded generalisations imply Con(T). So any such principle has threshold <= polylog(k).
- **Pigeonhole on skeletons: few skeletons of size s against many numerals k.** — Gives only s = O(log k). There are exponentially many skeletons of size about k.
- **Adapt Krajíček's truncation / most-general-proof lemma to Derivation2 with set sequents and proofLen.** — Works on paper (S1). Cut and closed need no protection. The obstacle is specific to Foundation: induction axioms are universally closed by univCl with a prefix of length fvSup, so replacing subformulas by a closed atom breaks the axiom. Repaired by an atom that keeps every term (size never increases), by labelled shapes up to duality, and by block-depth.
- **Depth bound with an explicit constant in our measure.** — For a normal shortest derivation, block-depth <= sqrt(L) + 6 log2(L+1) + h0 + 6. The leading constant is 1 because principal formulas persist in premises and whole sequents are charged. Induction leaves can protect only O(log L) levels cheaply, since each such use doubles the formula.
- **Gödel's second theorem in the DEPTH parameter (depths compose by max, so no loss) combined with the normal form: a direct, non-diagonal-in-length lower bound.** — Gives S2: every proof of psi_D (consistency of the depth-D fragment) has length >= D^2 - O(D log D). This is a direct argument for the Omega(d^2) cost that handbook §6.5 says should be possible. Hence S3: the reflection route to Con(k) costs >= k - O(sqrt k).
- **Transfer depth-Gödel from psi_D to the length-bounded Con(k-bar).** — Fails. Con(k-bar) has depth-O(1) brute-force proofs, so no depth is forced. The residual is a length-versus-depth trade-off for bounded consistency at depth <= sqrt(k) + O(log k) (S4), near Pudlák 1986 Problem 2. No method.
- **Push S3 from k - O(sqrt k) to above k by forcing more than one principal occurrence per level in any proof of psi_D (for example via free-cut elimination: an induction leaf of depth > D - O(1) must occur).** — Gains only O(D), not a constant factor on D^2. A per-level multiplicity theorem would be needed, and it would still have to beat the unknown true depth-cost constant of ⊥-candidates.
- **A rule- or measure-specific fact forcing length >= k (unary indices, shift in the all rule, set sequents, persistence, closed on arbitrary formulas).** — None found. The Target is invariant under rescaling the measure, and every quirk inflates candidates and certifier alike. They only move the two unknown constants.
- **Use truncation to compress the hypothetical proof inside the Gödel/Löb contradiction, to cross the line of dead idea 1.** — Fails. A shortest proof is already normal (truncation never shortens it), and any contradiction containing it costs at least its length.
- **Positive side: use the inflated cost of depth in our calculus to get g(k) <= k - polylog through truth definitions at depth sqrt(k/lambda).** — Not decidable here. The upper bound is about (kappa / 2 lambda)·k, with kappa the per-level cost of the Tarski conditions in our measure (large) and lambda only provably >= 1. The expectation is far above k.

## Next step
Stop this family for the Target. If anything is kept, write S1–S2 as a short note and check the three owed points (Rew commutation of the term-keeping atom, the double-use accounting, the derivability conditions for depth-restricted provability). S2 is a self-contained direct quadratic lower bound and S1 is the provable depth lemma that Phase 2a of the roadmap needs, with constant 1. The live residual question for other families is S4: can a derivation of Con(k-bar) with all formulas of block-depth <= sqrt(k) + O(log k) be shorter than k + polylog without containing depth-reflection?

## Referees
### logic: holds
**Flaw:** 

**Details:** No failing step found. S1 to S4 stand at paper level and decide nothing about the Target or any cell, as the author says. S2 and S3 rest on the depth form of Gödel's second theorem (§4), which I re-derived only as a skeleton. The Barrier is conditional as written.

**Files read**
- `/Users/colomband/wt/osgt-arith-m3/arith/.lake/packages/Foundation/Foundation/FirstOrder/Basic/Calculus2.lean`: the ten `Derivation2` rules. The coded rules (`Phi` in Foundation's `Bootstrapping/Syntax/Proof/Basic.lean`) match them one for one.
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Length/MetaLength.lean`: `proofLenMeta`, `formulaLenMeta`, `termLenMeta`.
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Theory/TheoryAct.lean`: `TAct` is four fixed action sentences plus `Theory.lMap emb 𝗣𝗔`.
- Foundation `Arithmetic/Schemata.lean` and `PeanoMinus/Basic.lean`: `Peano = 𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ Set.univ`; `𝗣𝗔⁻` is finite, equality axioms included; `succInd`.
- Foundation `FirstOrder/Basic/Syntax/Rew.lean`, `Formula.lean`, `Syntax/Predicate/Rew.lean`: `univCl' φ = ∀¹* (fixitr 0 φ.fvSup ▹ φ)`, `fvSup`, and the `q`, `free`, `shift`, `fixitr` conventions.
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/ConReduction.lean` (`conBelow`) and `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Outcome/NoShortCon.lean`.
- Krajíček 1989 §1–2 and handbook §6.3–6.5, for comparison.

**§1 Truncation lemma: re-derived rule by rule, correct**
- Θ is a context-free function on formulas, defined by shape. H satisfies H(∼ψ) = ∼H(ψ).
- H commutes with every `Rew`. I checked it against the `q` convention: inner-bound indices are #0..#(j−1), outer ones are shifted, so "inner to 0, outer lowered" commutes with ω.q^j.
- So Θ commutes with `free`, `shift`, `/[t]`, `fixitr`, `emb` and `lMap`.
- `closed` and `cut` need only the duality. `wk`, `shift` and `verum` are immediate. `and`, `or`, `all`, `exs` need only the principal root kept.
- Fixed axioms are untouched by (iii).
- Induction leaves: all variable occurrences sit in terms and H keeps every term, so free variables, `fvSup` and the ∀-prefix are unchanged. Hence Θ(σ_φ) = σ_{Θφ}, again an induction axiom for an ℒₒᵣ-formula.
- |H_ψ| ≤ |ψ|: every relation of `LAct` is binary; a formula with A atoms has A−1 binary connectives; `0` costs 1 and a variable costs at least 1.
- Krajíček uses a variable-free H. The author's variable-preserving H is sound here because free variables never increase and the eigenvariable condition is carried by `shift`.

**§2 Normal form: correct**
One application of Θ already gives a normal derivation, because Θ acts on shapes and protectors map to protectors.

**§3 Depth cost: re-derived, including the double-use case**
- The principal formula really is in the premise node (shifted under `all`), as the constructor types show.
- The (node, formula) pairs are distinct across indices because the shapes differ.
- The only collision is a leaf σ_φ that is both a premise copy and an n5-protector. Its charges total at most 3·bd(φ)+10, against |σ_φ| ≥ 4·bd(φ)+9, so it is absorbed once bd(φ) ≥ 1. That holds above h0.
- |J| ≤ 6·log2(L)+6 by doubling.
- So L ≥ n² with n ≥ D − h0 − |J|. The leading constant 1 is right. I did not check the additive "+6" to the unit.

**§4 Depth-Gödel: skeleton re-derived, robust, formalisation not written**
- It needs only three things: the parametric diagonal lemma; one fixed IΣ1-proof of "for all D ≥ D0, Pr(D, ⌜γ(D)⌝) → Pr(D, ⌜⊥⌝)"; and soundness of `TAct` in ℕ.
- The fixed proof uses formalised Σ1-completeness, whose inner derivations have constant depth, and inner cuts on constant-depth formulas.
- A depth-≤D derivation of ψ_D plus one cut on ψ_D gives a depth-≤D derivation of γ_D. Then Pr^D(⌜γ_D⌝) is true, so γ_D is false, against soundness.
- Depths compose by max. No length enters, so dead idea 1 is not used. No statement about a standard k is treated as uniform: the proof is one uniform proof instantiated at a numeral.
- ψ_D is provable (PA proves Con of each IΣ_m), so S2 is not vacuous.

**S2, S3, S4**
- S2 follows from §3 and §4. The regime where the parenthesis is negative is harmless for D0 large.
- S3 is arithmetic on S2.
- S4 is S1 applied to B = Con(·). The shape of `conBelow` does not depend on k, since k enters as a numeral term. Quantifier order is fine: the O(log k) constant depends only on the Target's constants.
- I confirmed that `NoShortCon` is the Target as stated. No bot evaluation is involved, since no cell is claimed.

**Non-fatal defects**
1. S3 carries no information about Con(k). D+(k) is defined by inverting the same inequality, and ψ_{D+(k)} is strictly stronger than Con(k). The author concedes this in §6(b); "lands exactly at k" must not be read as evidence for the Target.
2. The Barrier as written rests on an assumed polylog upper bound for Con(|k|) in this calculus. The handbook only asserts the polynomial bound for PA, without proof.
3. §6(a) says brute force gives length 2^{O(k)}. That is unsupported here: `conBelow` uses the unbounded Σ1 box, and the properness bound is `codeBound`. This is immaterial; only the existence of depth-O(1) proofs is used.
4. §7.1 "PROVED-HERE as an information count" is a heuristic, not a proof. §7.2 and §7.5 are remarks.
5. "This is the direct argument Pudlák asks for" is overstated. S2 bounds the consistency of the depth-D fragment through a Gödel argument in depth. It is not a bound on the Tarski conditions, and the Ω(√n) depth lower bound is untouched; S1 is the upper bound.
6. I did not open the expansion of the `“!φ x”` macro in `succInd`. I relied on it being a composition of `Rew` maps.

**Salvage:** Convinced at paper level, for `TAct`, `Derivation2` and `proofLen`:

**(A) Truncation and normal form.** Every derivable sentence B has a shortest derivation in which every non-atomic subformula occurrence has, up to duality, the labelled shape of one of:
- a principal formula of an and/or/all/exs inference;
- a subformula of B;
- a subformula of one of the finitely many non-induction axioms;
- a skeleton node of an induction leaf.

The proof is the variable-preserving truncation Θ_P, which maps derivations to derivations of the same end sequent without increasing `proofLen`.

**(B) Depth bound.** For such a derivation of length L, block-depth is at most sqrt(L) + 6·log2(L+1) + h0(B) + O(1). The leading constant is 1, because principal formulas persist in the premise and whole sequents are charged.

**(C) Reformulation of the Target.** By (A) and (B), the Target is equivalent to its restriction to derivations all of whose formulas have block-depth at most sqrt(k) + O(log k).

**(D) Cost of depth-fragment consistency.** Let ψ_D say "no derivation of ⊥ with all formulas of block-depth ≤ D". Modulo the routine, unwritten formalisation of one uniform IΣ1 proof (formalised Σ1-completeness with depth-bounded inner derivations, plus the parametric diagonal lemma):
- every `TAct`-derivation of ψ_D contains a formula of block-depth > D, for D ≥ D0;
- hence it has length at least D² − O(D log D).

**(E) Barrier, stated safely.** A formula-blind generalisation principle with threshold μ is refuted by φ°(x) = Con(g(x)) for any provably unbounded g such that Con(g(k)) has proofs shorter than μ(k). That gives μ(k) ≤ polylog(k) if Pudlák's polynomial upper bound transfers to this calculus. I believe it can be made unconditional by taking g to be a fixed iterated logarithm and using brute-force proofs, but I did not write that out.

None of this bounds the length of proofs of Con(k) itself from either side. The Target, its negation and all cells remain open.