# toy-model — partial_result

## Headline
Two toys are solved exactly on paper, and neither decides the Target or any cell. In a reflection-tower toy the negative side (g(k) > k) holds structurally; in a priced-axiom toy (the engine's floor in abstract form) both sides are realised by sound systems, so no argument using only the bounded-GL interface can decide the sign of g(k) - k. One lossless statement transfers to TAct: TAct does not prove "for all k, Con(2k) has a proof of length <= k".

## Statement
(A) Priced-axiom toy T(R,f,a): propositional modal logic with graded boxes, fixpoint constants, necessitation at cost f, K/4/Mon with exact costs, and an axiom Con_N = not-box_N-bot priced R(N). (i) If R(N) > N for all N, T is sound. (ii') If T certifies its own axiom cheaply (box_{R(N)} Con_N at polylog cost) and R(N) <= N - L(N) for some large N, where L is the cost of the bounded-Löb derivation, T is inconsistent. (iii) If the only certification is necessitation and f(R(N)) > N for all N, T is sound even though R(N) < N (e.g. R(N) = 0.99N when f(m) = 2m).

(B) Reflection-tower toy: levelled reflection Rfn_d priced r(d), r strictly increasing, Collapse axiom. The shortest proof of Con(k) has length r+(k) + O(|k|), where r+(k) is the least level price above k. So g(k) > k for every k and every r; the margin is the gap to the next level price. With cheap level-d usage u(d) <= r(d-1): g(k) = r(max{d : u(d) <= k}) + O(|k|), about (rho/lambda)k for quadratic u, r.

(U) For TAct, with q(x) := Con(2x): TAct does not prove "forall x, box_x q(x)". More generally, for a definable F and h with h(k) + k + O(|q_F(k)|) <= F(k) provably, TAct does not prove "forall k, box_{h(k)} Con(F(k))". On paper, from the repository's `family_found`, `lenBoxUnbounded_cut_V_TAct` and soundness; not mechanized.

None of (A), (B), (U) proves or refutes the Target or decides a floor cell.

## Argument
All proofs below are on paper; nothing was compiled and no script was run.

## 0. Conventions

A derivation is a list of lines; its length is the sum of line costs. `I` is the intended valuation: `I(box_j phi) = 1` iff `phi` has a derivation of length <= j. In every toy all axioms other than the Con axioms are `I`-true by construction, so **consistent <=> sound**.

## 1. Toy A: priced self-consistency axiom (the engine's floor, abstractly)

**System T(R,f).** Formulas: bot, ->, `box_j phi` (j in binary), constants `c` with modalized defining formulas `F_c`. Lines:
- Taut, MP, `Fix_c : c <-> F_c`, each at cost = size of the line.
- `K : box_a(phi->psi) -> box_b phi -> box_c psi` for c >= a+b+|psi|.
- `Four : box_a phi -> box_b box_a phi` for b >= f(a).
- `Mon : box_a phi -> box_b phi` for a <= b.
- `Nec`: a line `box_j phi` justified by a derivation sigma of phi with |sigma| <= j, at cost f(|sigma|), with f(m) >= m monotone.
- `Con_N : not box_N bot` at cost R(N).
- Optional `AxNec : box_{R(N)} Con_N` at cost = its size (the system recognises its own axiom).

**A(i). PROVED-HERE.** If R(N) > N for all N, T is sound (with or without AxNec).
Proof: let pi be a shortest contradiction, of length l. Every `Con_N` in it has R(N) <= l, so N < l, so `Con_N` is `I`-true by minimality of l. All other lines are `I`-true. So `I(bot) = 1`, absurd.

**A(ii'). PROVED-HERE** (the Löb derivation is the generic `bloeb` of `engine/PrisonersDilemma/Base/BoundedGL.lean`, KNOWN). With AxNec, put phi := `box_N bot` and m := N - R(N) - 1.
1. K and AxNec give `box_m phi -> phi` in polylog length s.
2. Bounded Löb (from Fix, Nec, K, Four, Mon) gives phi once m >= L(N), where L is the cost of the Löb chain, about f(O(s)).
3. With `Con_N` this derives bot.
So R(N) <= N - L(N) - 1 implies inconsistency.

**A(iii). PROVED-HERE.** Without AxNec, if f(R(N)) > N for all N then T is sound.
Proof: let pi be a shortest contradiction, of length l. Call a derivation *pure* if it hereditarily uses no `Con_N'` with N' >= l.
1. Every top-level Nec line of pi has a pure justification sigma. Otherwise |sigma| >= R(N') for some N' >= l, and then f(R(N')) <= f(|sigma|) <= l <= N', contradicting the hypothesis.
2. Pure derivations are `I`-sound: their Con axioms have index < l and are true by minimality.
3. Define `V(box_j chi) = 1` iff chi has a pure derivation of length <= j, and `V(c) := V(F_c)`.
4. V validates K, Four, Mon (pure derivations compose, and Nec of a pure derivation is pure), the Nec lines of pi (step 1), and every `Con_N'` (a pure derivation of bot would be `I`-sound).
5. So every line of pi is V-true, but `V(bot) = 0`. Contradiction.

**A(ii). PROVED-HERE** (Gödel form; this is handbook Lemma 6.2.1 in the toy). Without AxNec, if f(R(N)+q) + R(N) + q' <= N for polylog q, q', T is inconsistent: `Con_N` proves the Gödel constant delta_n within n = R(N)+q.

**Reading.**
- The price of Con is stipulated. Consistency only confines it: to [N - L(N), infinity) when the short proof is cheaply certifiable, and to about [f^{-1}(N), infinity) when it is not.
- R(N) = N+1 is a sound system in which the Target analogue is false. R(N) = N + |N|^3 is one in which it is true. A(iii) gives sound systems on the far-positive side.
- All of them satisfy fixpoints, D1 at cost f, D2, D3, Mon and soundness. Hence **no argument using only that interface decides the sign of g(k) - k**. This covers dead items 1 and 2 in one statement.

**The engine.** The stipulation is `PlaysProof.search_f` (`engine/PrisonersDilemma/ProofSystem.lean`, line 205). Its conclusion costs `n + m + k + c_node`: the else-certificate pays the whole failed budget k. That is A(i); the docstring says the floor "is also what lets soundness be proven by budget induction". In the engine `boxIntro` has f(m) = m + size, so A(i) and A(ii') leave only a narrow window: prices below k minus the cost of the Löb chain are inconsistent, prices above k are sound. The engine takes the sound end.

A non-stipulated version would drop the `+ k` and require a derivation of `not box_k(guard)` from a refutation of the guard plus a reflection rule `Con(j)` with its own price r(j). Consistency then forces r(j) >= j - L(j) and permits anything above j. The value r = g is an input, not derivable inside S.

## 2. Toy B: reflection tower (non-stipulated price)

**System.** Boxes `box^d_j` (d in N or infinity; "provable within j at level <= d"). Level-wise K, Mon, Four, Nec, Fix. Axioms `Rfn_d : box^d_j phi -> phi` priced r(d), r strictly increasing. Level of a derivation := max(d+1) over its top-level `Rfn_d` lines. Let D(k) := the largest level of any derivation of length <= k; `Rfn_d` is affordable iff r(d) <= k. `Collapse : box^inf_j phi -> box^{D(j)}_j phi` at cost = size (it is true). Con(k) := `not box^inf_k bot`.

**Soundness. PROVED-HERE**, for every r: induction on d, since level-<=d derivations use only `Rfn_{d'}` with d' < d.

**Upper bound. PROVED-HERE.** `Collapse_k[bot]` and `Rfn_{D(k)}[bot]` give Con(k) at cost r(D(k)) + O(|k|). Also r(D(k)) > k, because using `Rfn_{D(k)}` would make the level D(k)+1.

**Lower bound. PROVED-HERE.** No derivation of Con(k) has length < r(D(k)).
Proof: such a pi uses only `Rfn_{d'}` with d' < D(k).
1. Define `V(box^d_j chi) = 1` iff `I(box^d_j chi) = 1` or (d >= D(k) and j >= k). V pretends that bot is provable at level D(k) within k.
2. K, Mon, Four and Collapse stay V-valid (case check: one pretended antecedent forces a pretended consequent). Nec lines are `I`-true, hence V-true.
3. `Rfn_{d'}` for d' < D(k) is V-valid, by induction on d': level-<=d' derivations have V-true lines.
4. So the conclusion of pi is V-true. But `V(Con(k)) = 0`.

**Hence g(k) = r+(k) + O(|k|) with r+(k) = min{r(d) : r(d) > k}.**
- g(k) > k for every k and every price function. No parameter decides the sign: Con(k) speaks about every level affordable in k symbols, so its proof needs a level that is not.
- The polylog-margin form of the Target holds except for k within polylog below a level price. For r = rho d^2 that is a fraction about polylog/sqrt(k) of all k.
- Variant with junk level-d axioms priced u(d) <= r(d-1) (using a deep formula is cheaper than reflecting over it): g(k) = r(max{d : u(d) <= k}) + O(|k|), about (rho/lambda) k for u = lambda d^2, r = rho d^2.
- The positive side is impossible in any tower.

## 3. What transfers to TAct

**Proposition U. PROVED-HERE on paper**, from KNOWN repository theorems: `family_found` and `LoebSound` (`arith/ArithS/Assembly/Family.lean`), `lenBoxUnbounded_cut_V_TAct` (`arith/ArithS/Box/CutV.lean`), soundness of TAct.

Let q(x) := "no TAct-proof of bot of length <= 2x" and p := not q. Suppose TAct proves `forall x, box_x q(x)`.
1. In any model V of PA, take k, a with a + S0 + S1|p(k)| <= k and a proof code of p(k) of length <= a.
2. The hypothesis gives a code of q(k) of length <= k.
3. Cut on codes gives a code of bot of length <= a + k + O(|p(k)|) <= 2k. So V satisfies p(k).
4. This is `LoebSound p S0 S1` (p has no action constant, so the two readings agree).
5. `family_found` gives, for all large standard k, a real TAct-proof of p(k) = not Con(2k), which is false in N. This contradicts soundness.

So **TAct does not prove "forall k, Con(2k) has a proof of length <= k"**. The same proof works for any definable F and h with h(k) + k + O(statement size) <= F(k).

This is A(ii') in arithmetic: for a provably uniform family the verification loss f disappears, because Löb only necessitates the short uniform proof. Two consequences:
- (a) Any PA-verifiable construction of proofs of Con(N) has length >= N minus (statement size + Löb threshold).
- (b) The far-positive side (g(k) <= alpha k with alpha < 1 for all large k), if true, is a true Pi_1 sentence unprovable in PA.

It says nothing about the three two-way cells. The positive side for them comes with a non-positive margin: the mechanized direction (hinge found => Con(k - polylog) within k + polylog) has length above the consistency level, and the converse direction is stated on the twin sentence of `Cells/FloorDichotomy` section 5, whose exact slack I did not read.

**Padded axioms in arithmetic. PROVED-HERE as a sketch; ASSUMED:** bounded Löb for the extension, same proof as for TAct. Take TAct* := TAct + {padded Con*(N)}, where Con* speaks about TAct* itself. If the padding lets a proof use the axiom well within N, Löb makes TAct* inconsistent (a self-fulfilling proof of `box*_N bot`). If the padding exceeds N, TAct* is sound and has g*(N) = O(N) with a small constant. So A(iii) cannot be realised by adding recognisable axioms.

**Prediction for TAct. ASSUMED / heuristic.** TAct is tower-like with u much below r: a length-k proof normalises to formula depth about sqrt(k/lambda) (Krajíček-type; in `proofLen` the principal formula stays in the premise, so lambda is at least about 1), while one level of a truth definition costs many symbols on many nodes. Toy B then predicts g(k) about (rho/lambda) k with rho/lambda far above 1, i.e. the Target with a linear margin. The far-positive side would need a sporadic proof that is not a reflection over all k-affordable proofs and that TAct cannot cheaply certify (A(iii), U).

**What one would have to compute.**
1. lambda: a normalisation theorem for `Derivation2` and `proofLen` (every derivation of bot of length <= k can be replaced by one no longer with all formulas of depth <= sqrt(k/lambda)). Provable; it pins D(k).
2. rho for the truth-definition route (roadmap 2a). It gives only an upper bound on g.
3. The analogue of the valuation V of the lower bound in section 2: a pseudo-model validating every TAct-derivation of length <= k + polylog and falsifying Con(k - polylog). This is the Target itself; no construction is known.

## Gap
The toys are decidable only because of a closure stipulation, and that stipulation is the open problem.

- Toy A: the price of Con is an input. Consistency leaves it free in [N - L(N), infinity), or in [f^{-1}(N), infinity) when the short proof is not cheaply certifiable.
- Toy B: the lower bound uses a valuation V in which "bot is provable within k at the top affordable level" and every cheaper derivation stays valid. V exists because box atoms are free propositional atoms constrained by finitely many schemes.
- In TAct, Con(k) is a true bounded arithmetic sentence. A pseudo-model fooling all proofs of length <= k + polylog would have to lie about arithmetic undetectably. No such construction exists for a system with cut and full induction, and the truth-definition upper bound shows it cannot fool proofs of length C*k.
- The depth reformulation ("every proof of Con(k) of length <= k + polylog has essential depth > D(k)") is equivalent to the Target given the normalisation lemma. It is not a reduction.
- Proposition U is one-sided and uniform. It excludes only PA-provable uniform families of proofs shorter than the consistency level by more than the statement size plus the Löb threshold. It does not reach the Target (which is above the line), does not reach a non-uniform short proof, and does not reach the positive side of the three two-way cells.
- The exact threshold inside the window (N - L(N), N] of toy A with AxNec is not determined here; it depends on the fine print of the fixpoint axioms.
- All proofs are on paper. Proposition U relies on repository theorems read at statement level only.

## Ideas tried
- **Toy A: graded modal calculus with fixpoints, necessitation cost f, and Con_N as a priced axiom R(N) (abstraction of the engine's `search_f` floor).** — Solved on paper. Sound if R(N) > N; inconsistent if R(N) <= N - L(N) when the axiom is cheaply certifiable; sound down to f(R(N)) > N when it is not (pure-valuation argument). The price is an input, so the toy decides nothing by itself; it shows the bounded-GL interface is compatible with both sides.
- **Identify the stipulation in the engine S and its non-stipulated version.** — It is `PlaysProof.search_f`, whose cost includes the full failed budget k (case R > N of toy A). Since `boxIntro` has zero overhead, consistency leaves only a narrow window around k. A non-stipulated version needs a reflection rule whose price is g itself, which S cannot derive.
- **Toy B: stratified reflection tower Rfn_d priced r(d) with a Collapse axiom; optional cheap level-d usage u(d).** — Solved on paper: g(k) = least level price above k, plus O(|k|). So g(k) > k for every price function, and g is about (rho/lambda)k in the two-parameter version. The positive side is impossible in a tower. The polylog-margin form fails only for k just below a level price.
- **Transfer toy B's lower bound to TAct through formula depth: every proof of Con(k) must use depth above D(k), hence costs more than k.** — Circular. Brute-force proofs have bounded depth, so the claim must be restricted to proofs of length <= k + polylog, and with the normalisation lemma that restricted claim is equivalent to the Target.
- **Transfer toy A(ii') to TAct: Löb on phi = box_N bot with a uniformly provable hypothesis "Con(N) has a short proof".** — Works on paper (Proposition U): TAct does not prove "forall k, box_k Con(2k)", via `family_found` and cut on codes. Lossless but uniform and one-sided; silent on the Target and on the cells.
- **Realise toy A in real arithmetic: TAct plus padded self-consistency axioms.** — If the padding leaves room below N, Löb makes the theory inconsistent (self-fulfilling proof of box_N bot). If the padding exceeds N, the theory is sound with g* = O(N) and a small constant. The sound-below-the-line case A(iii) cannot be realised by recognisable axioms. No information about TAct itself.
- **Use Löb with a non-uniform hypothetical short proof pi of Con(N) (case split on whether box_h Con(N) holds).** — Fails. Certifying pi inside TAct costs f(|pi|), and the other branch gives nothing. Toy A(iii) shows the failure is real: a sound system can have an uncertifiable short proof.
- **Exact threshold inside the window (N - L(N), N] of toy A with AxNec.** — Not determined. A minimal contradiction uses exactly one false Con axiom plus fewer than L further symbols, so the question is whether a self-fulfilling Löb derivation fits. That depends on the precise fixpoint axioms and is inessential for the conclusions.

## Next step
Stop looking for the Target through modal or toy arguments: toy A shows the interface cannot decide it. If one thing is done, mechanize Proposition U from `family_found` and `lenBoxUnbounded_cut_V_TAct`. It is the only verification-loss-free bound available, and it marks the limit of any constructive attempt at the positive side. Separately, prove on paper the normalisation constant lambda for `Derivation2` and `proofLen`, which fixes D(k) and the predicted ratio rho/lambda.

## Referees
### logic: holds
**Flaw:** 

**Details:** I re-derived every step on paper and found no failing step. Nothing was compiled or run. (A), (B) and (U) stand as stated; as the author says, none of them bears on the Target or on a floor cell. The points below are looseness, not errors.

**Files read**
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Assembly/Family.lean`: `LoebSound` (l.607), `chain_core_VF`, `psiF_true_V`, `pblt_uniformF`, `family_found` (l.783).
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Box/CutV.lean`: `LenBoxUnbounded`, `cutCode`, `lenBoxUnbounded_mp`, `lenBoxUnbounded_cut_V_TAct` (l.368).
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/ConReduction.lean`: `botF`, `conCore`, `conBelow`, `eval_conBelow_iff`, `tact_imp_conBelow`.
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Outcome/NoShortCon.lean`: all of it.
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/FloorDichotomy.lean`: header and the §5 declarations (`boxK`, `negTwin`, `conjTwin`, both reductions).
- `/Users/colomband/wt/osgt-arith-m3/engine/PrisonersDilemma/ProofSystem.lean`: `search_f` (l.205), `boxIntro` (l.486).
- `/Users/colomband/wt/osgt-arith-m3/engine/PrisonersDilemma/Base/BoundedGL.lean`: declaration list only (`bloeb`).
- `/Users/colomband/wt/osgt-arith-m3/docs/notes/BOUNDED_CONSISTENCY_ROADMAP.md`.

**Toy A**
- A(i) holds. A top-level `Con_N` in a shortest contradiction of length l costs R(N) <= l, so N < l and it is I-true. Nec lines are I-true by definition; K, Four, Mon and AxNec are I-valid.
- A(ii') holds. AxNec and K with a = R(N), b = m, |bot| = 1 give `box_m phi -> phi` for m = N - R(N) - 1. I wrote out the Löb chain (Fix, Nec, K, Four, K, Mon, Nec); it needs m >= s1 + j + f(j) + polylog with j >= s', so L(N) = f(polylog N) + polylog N. The statement says "R(N) <= N - L(N)" and the proof needs one less; this is immaterial.
- A(iii) holds. Impurity at any nesting depth forces |sigma| >= R(N') because f(m) >= m, so the Nec cost is f(|sigma|) >= f(R(N')) > N' >= l. Top-level `Con_N'` with N' >= l are allowed and are V-true because pure derivations are I-sound. V validates K, Four, Mon, Fix and the Nec lines.
  - Edge: the example R = 0.99N, f = 2m fails the hypothesis at N = 0; f(m) = 2m + 1 repairs it.
- A(ii) holds: I re-derived the Gödel form with n = R(N) + q.
- "R(N) = N + |N|^3 makes the Target analogue true" is asserted without proof. It is true: with V(box_j chi) = I or j >= N, any derivation of `Con_N` must use a top-level `Con_N'` with N' >= N.
- The independence reading is correct in this scope: same f(m) = 2m, no AxNec, both signs sound. It needs f(R(N)) > N; with near-free necessitation (the engine's f(m) = m + size) or with AxNec, the positive sign is excluded.
- Engine facts confirmed: `search_f` costs n + m + k + c_node, the docstring sentence is quoted correctly, and `boxIntro` has kIn + size <= K.

**Toy B**
- D(k) = #{d : r(d) <= k} is well defined (no circularity through Collapse), and r(D(k)) > k.
- Soundness by induction on d holds; the upper bound holds.
- The lower bound holds. V validates K (one pretended antecedent forces c >= k and the level), Mon, same-level Four, Collapse (j >= k gives D(j) >= D(k)), and `Rfn_d'` for d' < D(k) by induction.
  - If Four is read with mixed levels (`box^d -> box^0 box^d`, which is I-valid), the stated V fails. The bound survives with V' = derivability in the system plus a pseudo-axiom bot of cost k and level D(k).
- The junk variant holds if junk axioms are box-free and u is increasing.
- In the plain tower the literal Target analogue (all large k, all constants) is false for every r: take k just above a level price. Only "g(k) > k" holds there, which the author's wording concedes. The literal Target holds only in the junk variant with rho/lambda bounded above 1.

**Proposition U**
- Checked against the Lean statements with p := q -> botF and q(x) := not bewB(2x, ⌜botF⌝, x). The hypothesis is `TAct ⊢ ∀¹ boxK q`.
- In any V ⊨ PA, `stdReading V` models TAct, so there is a code of q(k) within k. `lenBoxUnbounded_cut_V_TAct` gives bot within a + k + 10(|q(k)| + |bot|) + 9 <= 2k when a + 9 + 10|p(k)| <= k.
- Hence `LoebSound p 9 10`, with both readings equal because p is an lMap of an arithmetic formula. Then `family_found p boundedInnerNec_sixteen` gives real proofs of not-Con(2k) for large standard k, which contradicts the ℕ model.
- No dead step is reused: the hypothesis is PA-provability of the uniform statement, not truth at standard k. Dead item 2 concerns truth only.
- The quantifier order is correct (there is k0 such that for all k > k0).
- Precision points:
  - The boxed sentence is the term form Con(2·k̄), not Con of the numeral of 2k.
  - The general condition can be weakened to h(k) + k <= F(k); the slack is absorbed by a <= k - S0 - S1|p(k)|.
  - Consequence (b) holds; the threshold k0 is absorbed by taking S0 > k0.
  - Consequence (a), in numeral form with gap polylog(N), does not follow from `family_found` alone. Its budget is tied to the family parameter, and converting Con(F(k̄)) to Con(N̄) costs a proof of F(k̄) = N̄. It needs a general-f bounded Löb theorem or a cheap-F argument, so it is proved only for F-term families.

**Other**
- `FloorDichotomy` §5 confirms that the converse is on `conjTwin` with additive C0 + C1·size k overhead, so the remark about a non-positive margin is right.
- The padded-axiom paragraph is sound given its assumed bounded Löb for TAct*; the cheap certification is by a uniform proof.
- The "Prediction" and the "Provable" normalisation lemma are heuristic and unproved. Set sequents, the induction schema and unary variable indices all need care there.

**Salvage:** All of this is on paper. None of it proves or refutes the Target or decides a floor cell.

1. **Toy A.**
   - Sound if R(N) > N for all N.
   - With AxNec, inconsistent if R(N) <= N - L(N) - 1 for some N, where L(N) = f(polylog N) + polylog N.
   - Without AxNec, sound if f(R(N)) > N for all N >= 1, and inconsistent if f(R(N) + q) + R(N) + q' <= N for some N.
   - In the sound systems, g(N) >= min over N' >= N of R(N').
   - So for a fixed f with f(m) >= (1 + eps)m and no cheap self-certification, the interface (fixpoints, necessitation at cost f, K, Four, Mon, soundness) admits sound models with g(N) < N and with g(N) > N + polylog.

2. **Toy B.** For every strictly increasing r, the system is sound and r+(k) <= g(k) <= r+(k) + O(|k|), so g(k) > k. This is robust to mixed-level Four. The literal polylog-slack Target fails in the plain tower for k near level prices. With junk axioms priced u(d) <= r(d-1), g(k) = r(max{d : u(d) <= k}) + O(|k|).

3. **Proposition U.** For TAct, with q(x) the formula "no TAct-proof of bot of length <= 2x" (term form), TAct does not prove "for all x, box_x q(x)". More generally, for a PA-definable F and h with PA proving h(k) + k <= F(k), TAct does not prove "for all k, box_{h(k)} Con(F(k))", sentences in F-term form.
   - Proof: `LoebSound (q -> botF) 9 10` via `lenBoxUnbounded_cut_V_TAct`, then `family_found` with `boundedInnerNec_sixteen`, then soundness in ℕ.
   - Corollary: for rational alpha < 1 and any fixed k0, "for all k > k0, g(F(k)) <= alpha·F(k)" along F(k) = ceil(k/(1 - alpha)) is unprovable in PA even if true.
   - It is the bounded analogue of "PA does not prove box Con". It constrains only PA-provably uniform families of short proofs, not sporadic ones.