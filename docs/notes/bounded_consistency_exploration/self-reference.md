# self-reference — obstruction

## Headline
The family cannot prove the Target: a sound oracle extension T+ of TAct (one extra leaf "Con_{T+}(k)" priced at k+1) satisfies every tool of the family (soundness, the derivability conditions with the same lengths, diagonalization, depth-restricted Gödel II, quadratic reflexivity, a Krajíček-type bound) and yet proves its own Con(k) within k+1. Exact depth statements do exist (no depth-<=D proof of Con(T_D); hence ||Con(T_D)|| > D^2/kappa^2 with no verification loss), but the only bridge from depth to length runs in the upper-bound direction, and the reflection route provably costs about k or more.

## Statement
(1) BARRIER (proved here). Let T+ be Derivation2 over TAct plus a leaf rule conAx_k (a sequent containing con+(k-bar), "T+ has no proof of ⊥ of length <= k", defined by the diagonal lemma), with length = sequent size + 1 + (k - |con+(k-bar)|). Then T+ is sound; every TAct derivation is a T+ derivation of the same length and depth; cut closure, bounded inner necessitation with TAct's own bound f, the diagonal lemma and bounded Löb hold for its box verbatim; with the grading dp+(conAx_k) = ceil(sqrt k) it also satisfies depth-restricted Gödel II, reflexivity at quadratic cost, and (assuming the bound for TAct) a Krajíček-type bound; and ||Con_{T+}(k)|| <= k+1, so the Target's analogue for T+ is false. Hence no argument using only those tools proves the Target. A same-calculus, same-measure variant (TAct'' = TAct + true axioms con''(k-bar) ∧ pad_k, pad term-free of size about k/2) is sound and has ||Con''(k)|| <= 2k + O(log k).
(2) EXACT DEPTH RESULT (proved here from known ingredients; the length half is conditional on a Krajíček-type inequality for Derivation2/proofLen). For D above a fixed threshold every TAct-derivation of Con_dp(D) ("no derivation of ⊥ with all formulas of logical depth <= D") contains a formula of depth > D; if shortest proofs d of bounded-depth sentences satisfy dp(d) <= kappa*sqrt(|d|), then ||Con_dp(D)|| > D^2/kappa^2. Consequences: the product (reflection cost constant) x kappa^2 is at least 1, and every proof of Con(k) that passes through Con_dp(D) with D >= kappa0*sqrt(k) has length > (kappa0/kappa1)^2 * k.
(3) BREAKPOINT (proved here relative to the listed tools). A lower bound for g(k) via a sentence theta with a soundness-exact exclusion region needs a derivation of Con(k) -> theta that lands inside the region; the hypothetical proofs p of theta with k - f < |p| <= N and depth within c of the region's depth bound can be treated neither by embedding (too long for Con(k)) nor by reflection (too deep for the region); covering them by reflection forces depth >= kappa*sqrt(N), i.e. cost > N.

## Argument
## 0. Notation

`|d|` = `proofLen`, `dp` = logical depth (nesting of connectives and quantifiers; terms do not count). `□_N φ` = `LenBox TAct N ⌜φ⌝`. `‖φ‖` = least length of a TAct-proof. `g(k) = ‖Con(k)‖`. `f(n)` = the length bound of bounded inner necessitation (polynomial; mechanized in `arith/ArithS/Necessitation`). "polylog" = `O(|k|²)`. All thresholds are existential.

Target (in the form used below): for every polylog slack, `g(k − polylog) > k + polylog` for all large `k`.

---

## 1. Part (a): exact-threshold sentences

**1.1 The sandwich for the bounded Gödel sentence.** Let `δ(x)` be the parametric fixed point `δ(N) ↔ ¬□_N δ(N)`.

- (S1) `‖δ_N‖ > N`. PROVED-HERE (soundness: a proof within `N` makes `δ_N` false, but TAct is sound). KNOWN.
- (S2) `TAct ⊢_{polylog} δ_N → Con(N − E₀ − E₁|N|)`. PROVED-HERE from the repository's `exFalso_V` (`arith/ArithS/Cells/ConReduction.lean`): a proof of `⊥` of length `j` gives a proof of any `θ(N)` of length `j + E₀ + E₁|N|`, so `¬Con(N−E₀−E₁|N|) → □_N δ_N → ¬δ_N`.
- (S3) `TAct ⊢_{polylog} Con(N + f(N) + polylog) → δ_N`. KNOWN (handbook Lemma 6.2.1).

So `g(N − E₀ − E₁|N|) − polylog ≤ ‖δ_N‖ ≤ g(N + f(N) + polylog) + polylog` and `N < ‖δ_N‖`. PROVED-HERE. (S2) bounds `g` from ABOVE by `‖δ‖`, the wrong direction; (S3) is dead idea 1.

**1.2 What would suffice, and why it is the Target again.** PROVED-HERE (trivial): the Target holds iff there are sentences `θ_k` with `‖θ_k‖ > k + polylog` and `TAct ⊢_{polylog} Con(k − polylog) → θ_k` (take `θ_k = Con` itself for ⇒). For `θ_k = δ_{N}` with `N ≥ k + polylog` the needed implication says, inside TAct: *a proof `p` of `δ_N` with `|p| ≤ N` yields a proof of `⊥` of length `≤ k < N`*. The contradiction must be SHORTER than `p`, so it cannot contain `p`. Every derivation in the family (Gödel, Löb `λ ↔ (□_Nλ → χ)` with `χ` refutable, Rosser, Henkin, the uniform variant `δ*(N) ↔ ∀n ≤ N ¬□_n δ*(n)`, a fixed point tailored to the shape "a proof of Con(k) followed by a fixed tail", Chaitin-style sentences) builds its contradiction by cutting `p` against a verification of `p`, or needs soundness of `p` (reflection, §3). The next section shows this is not an accident of the attempts.

---

## 2. The barrier: a sound system with all the tools where the Target fails

**2.1 Definition.** By the diagonal lemma (KNOWN; `Loeb/Diag` in the repository) fix a formula `con⁺(x)` saying "there is no T⁺-derivation of `{⊥}` of length `≤ x`", where T⁺-derivations are `Derivation2` trees over TAct with one extra LEAF rule

- `conAx_k`: any sequent `Γ` with `con⁺(k̄) ∈ Γ` (`k̄` the binary numeral), of length `sequentLen(Γ) + 1 + e(k)`, `e(k) := k − |con⁺(k̄)|` (for the finitely many `k` where this is negative put `e(k) := k+1`).

All other rules and their lengths are those of `proofLenMeta`. The proof predicate is Δ₁ (the leaf is recognized syntactically; the predicate refers to `⌜con⁺⌝`, which is what the diagonal lemma provides). `□⁺_N` is its box.

**2.2 Soundness.** PROVED-HERE. Suppose T⁺ derives `{⊥}`; take a derivation `π` of minimal length `L`. A leaf `conAx_k` in `π` costs at least `|con⁺(k̄)| + 1 + e(k) = k + 1`, and `π` has at least one more node (its root `{⊥}` is not that leaf), so `k < L`. By minimality there is no derivation of `⊥` of length `≤ k`: `con⁺(k̄)` is TRUE. So `π` is a `Derivation2` over TAct plus true sentences, which has the model ℕ (either reading of the action constants; `con⁺` is an arithmetical sentence). It cannot derive `{⊥}`. Hence T⁺ is consistent, every `con⁺(k̄)` is true, and T⁺ proves only true sentences.

The induction is well-founded exactly because the leaf costs MORE than `k`: a derivation of length `L` can only cite consistency BELOW `L`.

**2.3 The tools hold in T⁺.** PROVED-HERE (each by inspection of the standard proof).

- Every TAct derivation is a T⁺ derivation with the same length and depth; TAct proves `□_n x → □⁺_n x`.
- Cut, instantiation, ex falso with length accounting: the rules are the same, the proofs do not inspect leaves.
- Bounded inner necessitation with the SAME `f`: `□⁺_N φ` is Σ₁, so TAct's `σ → □_{f}σ` for Σ₁ `σ` gives `σ → □⁺_f σ`.
- Diagonal lemma: same language.
- Therefore bounded Löb / PBLT and Lemma 6.2.1 hold for `□⁺` with the same parameters, by the same proofs. In particular `‖Con⁺(M)‖⁺ > N − polylog` for `M = N + f(N) + polylog`.

**2.4 The Target fails in T⁺.** PROVED-HERE. The one-node derivation `conAx_k` with `Γ = {con⁺(k̄)}` has length `|con⁺(k̄)| + 1 + e(k) = k + 1`. So `‖Con⁺(k)‖⁺ ≤ k + 1`. (Pricing the leaf directly on the instance `conBelow⁺_{C₀,C₁}(k̄)` at `k − C₀ − C₁|k| + 1` gives the same soundness proof and refutes the analogue of `NoShortCon` for every choice of constants with `C₀ + D₀ ≥ 1`.)

**2.5 Consequence.** PROVED-HERE. In T⁺, if `θ` has a soundness-exact threshold `N` (no T⁺-proof within `N`) then every T⁺-proof of `Con⁺(k) → θ` has length `≥ N − k − O(|θ|)`. So a polylog derivation of an exact-threshold sentence from `Con(k)` with threshold above `k + polylog` cannot be obtained from: soundness, the calculus's closure properties, verification with lengths, fixed points — in any combination and with any number of indices (length, steps, depth: the leaf is one step of constant formula depth). This is the precise sense in which part (a) fails.

**2.6 The same barrier covers the depth toolkit.** Grade the leaf: `dp⁺(conAx_k) := ⌈√k⌉`; `T⁺_D` := derivations with all formulas and leaves of grade `≤ D`; `Con⁺_dp(D)` := "no `T⁺_D`-derivation of `⊥`".

- Depth-restricted Gödel II (`T⁺_D` has no derivation of `Con⁺_dp(D)`): same proof as B1 below. PROVED-HERE.
- Reflexivity at quadratic cost: T⁺ proves `Con⁺_dp(D)` in length `≤ (C_T + 1)·D² + polylog` and grade `D + c`: one leaf `conAx_{D²}` (cost `D² + 1`, grade `D`), monotonicity `con⁺(D²) → ∀k ≤ D² con⁺(k)`, and reflection for depth-`D` formulas (cost `C_T·D²`) whose leaf case uses exactly those `con⁺(k)`. PROVED-HERE given the reflection cost for TAct (ASSUMED, see B3).
- Krajíček-type bound: formula depth as for TAct (ASSUMED, see B2: the leaves are closed sentences of constant depth, untouched by the unification); leaf grade `⌈√k⌉ ≤ √|d| + 1` because the leaf costs more than `k`. 

So (T⁺, dp⁺) satisfies every ingredient named in part (b) of the brief and refutes the Target.

**2.7 An honest variant in the same calculus and measure.** PROVED-HERE. Let `pad_m` be a closed, TERM-FREE true formula of size about `m` (a conjunction of `⊤`), chosen so that no `pad_m` is a subformula of another. Let TAct″ := TAct ∪ {`A_k` : k}, `A_k := con″(k̄) ⋏ pad_{m(k)}`, `m(k) = ⌈k/2⌉`, with `con″` the bounded consistency of TAct″ itself (diagonal lemma). This is an ordinary Δ₁ theory in `Derivation2` with `proofLen`.

- *Forced cost.* Call a formula marked if it has `pad_m` or `∼pad_m` as a subformula. Marks survive `free`, `shift` and term substitution (the pad has no terms). Going DOWN from a leaf `axm A_k`: `and/or/all/exs` keep a marked principal formula in the conclusion, `wk` and `shift` keep marked formulas; the only rule whose conclusion can lose the mark is a cut on a marked formula, and then the sibling premise contains its marked negation. So any derivation with an unmarked end sequent that contains `axm A_k` has two distinct nodes of cost `≥ m + 1` each: length `> k`.
- *Soundness.* As in 2.2, with "length `> k`" from the forced cost.
- *Short proof.* Cut on `A_k`: leaf `{con″, A_k}`; `or` on `∼A_k = ∼con″ ⋎ ∼pad` with premise `{con″, ∼A_k, ∼con″, ∼pad}` closed. Total `4m + O(|k|) = 2k + O(log k)`.

So for a sound extension of TAct by true bounded sentences, in the repository's own calculus and measure, `‖Con(k)‖ ≤ 2k + O(log k)`: no theory-generic argument can prove even `g(k) > 2k`. The factor 2 is the gap between the forced cost I can prove (two occurrences) and the cost of actually using the axiom (four); I did not close it, which is why the exact-line barrier uses the priced leaf.

**2.8 Where the line sits.** PROVED-HERE. For oracle systems T^c (leaf priced `c(k)`): `c(k) ≥ k + 1` ⇒ sound (2.2). `c(k) + f(c(k)) + polylog ≤ k` ⇒ inconsistent (Lemma 6.2.1 applied to T^c, which proves `Con^c(k)` in `c(k) + O(log k)`). In between: undetermined by these arguments. A shortest contradiction of length `L` in T^c with `c(k) = k − t` would consist of one false leaf `Con^c(K)`, `L ≤ K ≤ L + t`, plus fewer than `t + O(log)` further symbols — a tiny proof of "T^c is inconsistent within `K`"; I could neither exclude nor produce it. The Target's line is exactly where the trivial soundness induction starts to work.

**2.9 The other side.** KNOWN (in the code, not re-verified here): the engine's `S` is a model of the abstract interface `BoundedGL` (`engine/PrisonersDilemma/Base/BoundedGL.lean`, `pfBoundedGL`) in which the floor holds by a cost stipulation (`Base/Exclusion.lean`, `no_provable_searcherElse_tail`: no proof within `K ≤ k` of a searcher's else-play). So the modal-with-lengths interface has a model with the floor and (T⁺) a model without it: the Target is independent of that interface.

---

## 3. Part (b): depth-restricted provability

`T_D` := TAct-derivations all of whose formulas have `dp ≤ D`. `Con_dp(D)` := "no `T_D`-derivation of `{⊥}`" (`D` a binary numeral; `dp(Con_dp(D̄))` does not depend on `D`). `h(D) := ‖Con_dp(D)‖`.

**B1 (Gödel II for `T_D`, no length loss).** For all `D` above a fixed threshold, every TAct-derivation of `Con_dp(D̄)`, of any length, contains a formula of depth `> D`.

*Proof.* Let `γ(y) ↔ ¬∃p Der_y(p, ⌜γ(ȳ)⌝)` ("no depth-`≤ y` derivation of me"). `γ(D̄)` is true and has no derivation of depth `≤ D` (soundness). PROVED-HERE. TAct proves `∀y ≥ y₀ (Con_dp(y) → γ(y))`: from a depth-`≤ y` derivation `p` of `γ(ȳ)`, formalized Σ₁-completeness gives a derivation of `∃p Der_y(p, ⌜γ⌝)` whose formulas are instances of finitely many schemas with terms substituted, so of depth `≤ y₀`; two cuts on formulas of constant depth give a depth-`≤ y` derivation of `⊥`. KNOWN (standard; the depth bound on the Σ₁-completeness derivations is not mechanized in the repository). Fix a derivation of that universal sentence, of depth `D₀`. Its instance at `D̄` has depth `≤ D₀`. If `e` derived `Con_dp(D̄)` with depth `≤ D`, `D ≥ max(y₀, D₀)`, one cut on `Con_dp(D̄)` would give a depth-`≤ D` derivation of `γ(D̄)`. Contradiction. ∎

**B2 (verification-free quadratic bound).** ASSUME a Krajíček-type inequality for `Derivation2` with `proofLen`: a shortest derivation `d` of a sentence `B` of depth `≤ c_B` has `dp(d) ≤ κ·√|d|` (KNOWN for schematic Hilbert systems with `κ = √2·(max(dp(B), c) + 1)`, Krajíček 1989 Thm 2.3; ASSUMED for our Tait calculus with set-sequents, `shift`, and the closed induction axioms — `proofLen` dominates his measure, so the counting step goes through a fortiori, but the unification step was not redone). Then `h(D) > D²/κ²`. PROVED-HERE: the shortest proof has depth `> D` by B1.

This is a lower bound obtained with no verification cost at all. For Hilbert-style schematic systems it is unconditional: `‖Con_dp(D)‖ ≥ D²/(2c′²)`. It is a direct argument that the Tarski conditions for depth `d` cannot be proved in `o(d²)` symbols (they yield `Con_dp(d)` in `O(d·polylog)` more), which the handbook (§6.5) obtains only up to `(log)²` and only from the diagonal bound. Novelty not checked.

**B3.** `h(D) ≤ C_T·D² + polylog` with a proof of depth `D + c`. ASSUMED (Pudlák 1986 Lemmas 3.4–3.5 and handbook Lemma 6.3.3, adapted to PA's schema and our calculus; this is the brief's "reflection at cost `O(D²)`").

**B4 (the constants cancel).** PROVED-HERE from B2, B3: `C_T·κ² ≥ 1 − o(1)`. Let `κ₀` be the constant for `B = ⊥` and `κ₁` the one for `B = Con_dp`. The known proof of `Con(k)` — "every `⊥`-proof of length `≤ k` may be taken of depth `≤ κ₀√k`" (formalized Krajíček, polylog) plus `Con_dp(κ₀√k)` — has length `> h(κ₀√k) > (κ₀/κ₁)²·k`. With one constant serving both uses the route costs MORE THAN `k`, exactly at the Target's line; in general it costs at least a fixed fraction of `k`. So roadmap Phase 2a can land below `k` only through the ratio `κ₀/κ₁ < 1`, never through a small `C_T`.

**3.1 Why no exact depth statement transfers to `Con(k)`.**

(i) *Depth-only exclusion is impossible.* If `χ` has no proof of depth `≤ D` (any length) and `Con(k) → χ` has a derivation of depth `≤ D`, then, since `Con(k)` is a true bounded sentence with a derivation of constant depth (KNOWN: Δ₀-completeness), `χ` has a derivation of depth `≤ D`. Contradiction for `D` above a constant. PROVED-HERE. So `Con(k)` implies nothing depth-exact; in particular `Con(k) → Con_dp(D)` has no derivation of depth `≤ D`, hence none of length `≤ D²/κ²`.

(ii) *Two-index exclusion: the band.* Let `θ = δ_{N,D}` ("no proof of me of length `≤ N` and depth `≤ D`"); soundness: every proof of `θ` has length `> N` or depth `> D`. Suppose `r` derives `Con(k) → θ` with `|r| = ℓ`, `dp(r) ≤ D`, and let `q` be a shortest proof of `Con(k)`. Then `|q| + ℓ > N` or `dp(q) > D`, hence (B2) `|q| > min(N − ℓ, D²/κ²)`: the Target would follow from `N ≥ k + ℓ + polylog` and `D ≥ κ√(k + polylog)`. Inside TAct, `r` must refute a hypothetical proof `p` of `θ`, `|p| ≤ N`, `dp(p) ≤ D`. The available moves:

- (E) embed `p` and its verification into a proof of `⊥` and use `Con(k)`: needs `|p| + f(|p|) + polylog ≤ k`;
- (R) reflection at depth `D′`: handles `dp(p) ≤ D′ − c`, costs `≥ h(D′ − c)`, and has depth `D′`, so `D′ ≤ D`;
- (K) replace `p` by a shortest proof `p*`: `dp(p*) ≤ κ√|p*| ≤ κ√N`.

Without (K) the hypothetical proofs with `k − f < |p| ≤ N` and `D − c < dp(p) ≤ D` are covered by nothing: (E) cannot hold them, (R) at a depth that would cover them leaves the region. With (K), (R) covers everything iff `D′ − c ≥ κ√N`, and then `ℓ ≥ h(κ√N) > N`, against `ℓ ≤ N − k − polylog`. PROVED-HERE (relative to these three moves; 2.6 shows no other relativizing move exists).

(iii) *What "replace verification by reflection" actually does.* Reflection at depth `D′` proves `δ_{N,D′−c}` outright, without `Con(k)`. It is an upper-bound device: it is the known proof of `Con(N)`. Its cost is independent of `N` but not of the depth, and the depth needed to cover proofs of length `N` is `κ√N` (tight up to a logarithm, Krajíček's remark after Thm 2.3), which brings the cost back to `≥ N` by B2.

(iv) *The bridge has one direction.* Krajíček's inequality turns a depth statement into a length statement (`Con_dp(κ√k) → Con(k)`): upper bounds for `g`. A lower bound for `g` needs the converse — from `Con(k)` to a statement about proofs LONGER than `k` — and `Con(k)` is silent about those.

---

## 4. The positive side by self-reference

PROVED-HERE. PBLT with `φ(k) := Con(k + s)` would give `⊢_k Con(k + s)` from `TAct ⊢ ∀k (□_k Con(k+s) → Con(k+s))`. That hypothesis is false in every model of TAct whose shortest contradiction has (nonstandard) length `ζ`: for `k ≥ ζ + polylog`, `Con(k+s)` fails and `□_k Con(k+s)` holds by ex falso. Such models exist (Gödel II), so the hypothesis is unprovable. The family gives nothing on the positive side either.

---

## 5. Conclusion

A proof of the Target must use a property of `Derivation2`/`proofLen` that FAILS when the leaf `conAx_k` (cost `k+1`) is added — that is, it must be a combinatorial analysis of what TAct's own rules can derive cheaply, not an argument from soundness, fixed points, verification, depth-restricted incompleteness, reflexivity or the depth–length inequality. And to beat the constant 2 it must use something that fails for sound extensions of TAct by long true axioms (2.7).

## Gap
Exact point of failure. (a) Deriving a sentence theta with soundness threshold N from Con(k) with N > k requires, inside TAct, turning a hypothetical proof p of theta (|p| up to N) into a contradiction of length <= k < |p|; every tool of the family either includes p in the contradiction (so needs |p| + f(|p|) <= k) or needs soundness of p. The barrier system T+ shows this is unavoidable for any argument that survives adding a leaf "Con_{T+}(k)" at cost k+1. (b) The exact depth statement (no depth-<=D proof of Con(T_D)) concerns proofs of unbounded length; Con(k) has constant-depth proofs, so it implies nothing depth-exact. In the two-index version the hypothetical proofs with k - f < |p| <= N and depth in (D-c, D] are covered neither by Con(k) nor by reflection inside the region; covering them by reflection needs depth >= kappa*sqrt(N), cost > N.

Unverified in what I report: (i) the Krajíček-type inequality for Derivation2 with proofLen (B2, B4 and the Krajíček clause of 2.6 depend on it; B1, the barrier 2.1-2.5 and the honest variant 2.7 do not); (ii) the O(D^2) reflection cost for PA in this calculus (B3; taken from the brief/literature); (iii) the constant-depth bound on formalized Sigma_1-completeness derivations (standard, not mechanized); (iv) that the engine's floor theorem is the right analogue of the Target for S (read from the statement only); (v) whether B2 is new. Not closed: the factor 2 in the honest variant 2.7 (forced cost proved for two occurrences of the pad, actual use needs four), and the status of oracle systems priced between k - f(k) and k (2.8). Nothing here was compiled or mechanized.

## Ideas tried
- **Plain bounded Gödel sentence delta_N with both implications to Con** — Sandwich proved: g(N - E0 - E1|N|) - polylog <= ||delta_N|| <= g(N + f(N) + polylog) + polylog and ||delta_N|| > N. The cheap implication (delta_N -> Con(N - O(log N)), by the repo's exFalso_V) bounds g from above by ||delta||, the wrong direction. The Target would follow from a polylog derivation of delta_N from Con(N - polylog), which is a compression statement (a proof of delta_N yields a strictly shorter contradiction) with no derivation in sight.
- **Löb sentence lambda <-> (box_N lambda -> chi) with chi refutable, Rosser sentences, Henkin sentences, the uniform fixed point delta*(N) <-> forall n <= N not box_n delta*(n)** — All have the same soundness threshold as delta_N and the same derivation from Con (embed the hypothetical proof plus its verification). All relativize to T+, where the Target is false, so none can work.
- **A fixed point tailored to the hypothetical short proof: 'no proof of me of the form (a proof of Con(k) of length <= k+s) followed by a fixed tail r'** — If Con(k) -> lambda were cheap this would give the Target by soundness. Deriving it inside TAct needs soundness of the hypothetical proof x of Con(k), i.e. reflection at depth dp(x), cost about kappa^2 * C_T * k, which then proves lambda without Con(k) and lands outside the excluded shape. Dead.
- **Sentences indexed by length AND depth AND number of steps** — Soundness gives an exclusion region in (length, depth, steps). T+ proves its own Con(k) with ONE step of constant formula depth and length k+1, so no multi-index exclusion region helps; in TAct the band argument (3.1 ii) is the concrete failure.
- **Chaitin/Kolmogorov-style sentences (K^t(x) > L), whose unprovability within N is exact by soundness with no verification** — Unprovability is exact, but deriving any instance from Con(M) formalizes the search program's run, a verification of cost exponential in N. Worse than Gödel.
- **Oracle extension T+ (leaf 'Con_{T+}(k)' priced k+1) as a test system** — WORKS as a barrier: sound by a one-line well-founded induction, satisfies cut closure, inner necessitation with TAct's own f, diagonalization, bounded Löb, and proves Con_{T+}(k) within k+1. With the grading dp(conAx_k) = ceil(sqrt k) it also satisfies depth-restricted Gödel II, quadratic reflexivity and the Krajíček-type bound. The Target's analogue is false in it.
- **Same barrier with honest axioms in the unchanged calculus and measure (TAct + true sentences con''(k) AND pad_k, pad term-free of size k/2)** — Sound (forced-cost lemma: any use of the axiom pays for two occurrences of the pad) and ||Con''(k)|| <= 2k + O(log k). Refutes the factor-2 version of the Target for a sound extension of TAct, not the Target itself: using the axiom costs four pad occurrences, I can force only two.
- **Oracle priced BELOW k (c(k) = k - t) to get a relativized world on the positive side** — Inconsistent when c(k) + f(c(k)) + polylog <= k (bounded Gödel II); for k - f(k) < c(k) <= k the soundness induction is circular and I could decide nothing: a shortest contradiction would be one false leaf plus a tiny proof that the system is inconsistent within K. Open; same no-man's-land as the Target.
- **Depth-restricted provability T_D: Gödel II with no length loss** — Proved (B1): every proof of Con_dp(D) contains a formula of depth > D, for any length. With a Krajíček-type inequality this gives ||Con_dp(D)|| > D^2/kappa^2, a lower bound with no verification cost (unconditional for Hilbert schematic systems, conditional for Derivation2).
- **Transfer the depth-exact statement to Con(k) directly (Con(k) -> something with a depth-only exclusion)** — Impossible: Con(k) has a constant-depth proof (Delta_0-completeness), so anything it implies by a depth-<=D derivation has a depth-<=D proof.
- **Doubly indexed sentence delta_{N,D} with verification replaced by reflection** — Reflection proves delta_{N,D'-c} outright, without Con(k): it is an upper-bound device (the known proof of Con). To make a derivation of delta_{N,D} from Con(k) land inside the excluded region, the proofs p with k - f < |p| <= N and D - c < dp(p) <= D are covered by neither tool; covering all proofs of length <= N by reflection needs depth kappa*sqrt(N) and costs > N.
- **Use Krajíček's bound on the shortest proof q of Con(k) to convert a depth lower bound into the Target** — Would need dp(q) >= kappa*sqrt(k), while the only handle is dp(q) <= kappa*sqrt(|q|): equivalent to the Target plus tightness of Krajíček's constant on q. The inequality loses its constant in both directions; the two uses cancel exactly (B4), so the reflection route costs more than (kappa0/kappa1)^2 * k and decides nothing.
- **Positive side by PBLT/Löb with phi(k) = Con(k+s)** — The uniform hypothesis forall k (box_k Con(k+s) -> Con(k+s)) is false in models with a nonstandard shortest contradiction (ex falso makes the box true past it), so it is unprovable. Dead.

## Next step
Use T+ as a filter before investing in any further route to the Target: an argument is worth pursuing only if some step fails when the leaf conAx_k (cost k+1) is added to Derivation2, and, for any claim beyond the constant 2, when long true axioms con''(k) AND pad_k are added to TAct. Every Gödel/Löb/reflection/depth argument fails this test. If one thing is to be checked on paper next, it is the Krajíček-type inequality for Derivation2 with proofLen: it would make the verification-free bound ||Con_dp(D)|| > D^2/kappa^2 unconditional and fix the ratio kappa0/kappa1 that alone decides whether roadmap Phase 2a can ever land below k.

## Referees
