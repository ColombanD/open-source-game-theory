# Reading note — the length of proofs of finite consistency statements (2026-11-23)

Phase 0a of `docs/notes/BOUNDED_CONSISTENCY_ROADMAP.md`. What the literature says about the length of the
shortest proof, in a theory `T`, of `Con_T(n)` = "`T` has no proof of a contradiction of length `≤ n`", and
what it means for the floors of the `S'` matrix.

## What was read, and what was not

| source | read |
|---|---|
| P. Pudlák, *The Lengths of Proofs*, Handbook of Proof Theory (S. Buss ed.), Elsevier 1998, ch. VIII, pp. 547–637 | §6 (pp. 577–585) in full; Theorem 4.2.5; Theorem 10.4.1; the historical remark on p. 628. Text extracted from the PDF on the author's page; formulas are garbled by the extraction, the statements below were re-read against their context |
| A. Freund, F. Pakhomov, *Short Proofs for Slow Consistency*, Notre Dame J. Formal Logic 61 (2020), arXiv:1712.03251 | abstract and introduction only |
| P. Pudlák, *On the length of proofs of finitistic consistency statements in first order theories*, Logic Colloquium '84, North-Holland 1986, pp. 165–196 | introduction, Theorems 3.1 and 5.5, §6 (Problems 1–2, Proposition 6.2). OCR text of the scan on the author's page; the displayed formulas did not survive the OCR |
| J. Krajíček, *On the number of steps in proofs*, Ann. Pure Appl. Logic 41 (1989) 153–178 | Theorems 2.2–2.3 and the remark after them, §4. OCR text of the scan on the author's page |
| P. Pudlák, *Incompleteness in the finite domain*, Bull. Symb. Logic 2017, arXiv:1601.01487 | through the start of §3.2 (the part on a theory's own consistency); the rest only through an automatic summary, not relied on |
| Pudlák 1987 (*Improved bounds…*, Contemp. Math. 65) | NOT read: no copy found. Its content below is the account of the three papers above |
| Friedman 1979 (*On the consistency, completeness, and correctness problems*) | unpublished; not read |

The handbook measures a proof by its SIZE, the number of symbols of its code, in a Hilbert-style calculus
(§2). Ours is a Tait sequent calculus where each node pays for its whole sequent, with unary variable
indices (`Length/MetaLength.proofLenMeta`). No bound below is established for our calculus and measure.

## The lower bound

* **Theorem 6.2.3** (Friedman 1979, Pudlák 1986). For `T` a sufficiently strong fragment of arithmetic
  with an NP set of axioms, there is `ε > 0` with `‖Con_T(n)‖_T ≥ n^ε` for all `n`.
* The best bound is in Pudlák 1987: `Ω(n/(log n)²)`, proved for first-order logic with Rosser's C-rule
  (names for objects proved to exist).
* **How it is proved — Lemma 6.2.1.** If `T` proves that a proof of length `≤ n` of a sentence `φ` can be
  VERIFIED by a proof of length `≤ f(n)` (of `Pr_T(n, φ)`), then `n = O(f(‖Con_T(n)‖))`. The proof is the
  second incompleteness theorem with lengths: for the diagonal sentence `δ(n)` ("I have no proof of length
  `≤ n`"), a proof of `δ(n)` within `n` yields a contradiction of length
  `g(n) = O(n + (log n)^{O(1)} + f(n))` — the proof itself, the fixed-point instance, and the verification —
  and so `‖Con_T(g(n))‖ ≥ ‖δ(n)‖ − (log n)^{O(1)} ≥ n − (log n)^{O(1)}`.

**For us.** The whole loss is `f`. Even with `f = 0` the argument gives "`Con(n + polylog)` has no proof
within `n − polylog`", which is on the wrong side of the line the floors need ("`Con(k − polylog)` has no
proof within `k + polylog`"). With any real `f` (at least the length of the proof being verified; degree 16
in `arith/`) it is a constant factor or a power below. This is the handbook's own proof, not an estimate.

## The upper bound

* **Theorem 6.3.2** (Pudlák 1986). For `T` sequential and finitely axiomatized, `‖Con_T(n)‖_T = n^{O(1)}`.
  The handbook adds that it "has been proved also for some theories which are not finitely axiomatized,
  namely for theories axiomatized by a certain kind of axiom schemas", Peano Arithmetic and ZF included.
* **For finitely axiomatized sequential theories the bound improves to `O(n)`**, by three ingredients:
  1. Tarski's conditions for the truth definition of formulas of depth `d` have proofs of size `O(d²)`;
  2. **Theorem 4.2.5** (Krajíček 1989, Pudlák 1987): a proof of `φ` of smallest size `m` has depth
     `O(√(m·(dp(φ)+1)))` — so a shortest proof of a contradiction of length `n` has formulas of depth
     `O(√n)` only, and the truth definition is needed for that depth only;
  3. **Lemma 6.3.3**: if `T` proves `α(0) ∧ ∀x(α(x) → α(Sx))` then `α(n̄)` has a proof of size
     `O((log n)²)` (shortening of cuts) — the induction along the length of the proof costs almost nothing.
* §6.5: the two bounds are "quite close", so ingredients 1 and 2 cannot be substantially improved (not
  below `n²/(log n)²` and `√n/log n`); Pudlák adds that direct arguments for the sharp bounds "should be
  possible". Whether that has been done since 1998 was not checked.

**For us — this changes the plan.** The natural proof of `Con(n)` uses formulas of depth about `√n`, not
formulas as large as the ones a length-`n` proof can contain. Its cost is linear because it pays for about
`√n` levels of a truth definition at about `d` symbols each. So:

* `g(k)`, the length of the shortest proof of `Con(k)`, is linear up to logarithmic factors wherever these
  theorems apply. The floors ask on which side of `1·k` it falls: a question about a CONSTANT FACTOR.
* An argument of the form "a `k`-symbol proof cannot afford the induction formula that `Con(k)` needs"
  cannot work: the formulas needed have size about `√k`, far below anything a `k`-symbol proof can afford.
  The roadmap's first plan for Phases 1–2 rested on that form and is withdrawn.

## The conjecture that carries Pudlák's name

* Freund–Pakhomov, introduction: "Pudlák conjectures that T does not have polynomial proofs for the finite
  consistency of considerably stronger theories"; his Problem I asks whether `T` proves
  `Con(T + Con(T))↾n` with proofs polynomial in `n`; "the expected negative answer remains open" and it
  "would imply co-NP ≠ NP and hence P ≠ NP" (they cite Pudlák 1986, Proposition 6.2).
* **Theorem 10.4.1** (Krajíček–Pudlák 1989): there is a consistent finitely axiomatized `T ⊇ S¹₂` proving
  `Con_S(n)` with polynomial proofs for every consistent finitely axiomatized `S`, if and only if there is
  an optimal propositional proof system.

This is a different problem from ours: a theory against a STRONGER theory, polynomial or not. Ours is a
theory against itself, where polynomial proofs exist, and asks for the constant.

## One historical line

p. 628: Kreisel reports that Gödel asked what the lengths of proofs of finite consistency statements are;
nothing was written on it until Friedman 1979.

## The check for later work (2026-11-23)

Asked: has anything appeared after the handbook (1998) that sharpens the bounds for a theory's OWN
consistency, or proves them by a method other than Gödel's? Three searches and the sources above. Found:
nothing.

* **Pudlák 2017** restates the same bounds — `n^ε` (his Theorem 3.1), `Ω(n/log²n)` "for a proof system with
  Rosser's C-rule", a polynomial upper bound for finitely axiomatized sequential theories and for PA and ZF,
  "a linear upper bound for finitely axiomatized sequential theories and proofs using the C-rule" — and
  says of the lower bounds: "The idea of the proofs of these lower bounds is to adapt the original proof of
  Gödel to the finite setting." The gap is not discussed; the open conjectures of that paper are all about
  a theory against a DIFFERENT theory.
* **Krajíček 1989** gives the depth bound with its constant — a shortest proof `d` of `B` has depth at most
  `√(2|d|)·(max(dp(B), c) + 1)` (Theorem 2.3, by unification) — and derives from Pudlák's lower bound that
  this cannot be improved below `c·√|d| / log|d|`. The lower bound on DEPTH is obtained FROM the diagonal
  bound, not by a direct argument. His lower bounds on the number of steps are obtained the same way.
* **Pudlák 1986, §6.** Problem 2 asks whether `Con_A(n)` has proofs of polynomial length using only
  formulas of bounded quantifier complexity; he conjectures not, and Proposition 6.2 shows that a negative
  answer to it (or to Problem 1, about `A` proving `Con` of `A + Con_A`) would imply NP ≠ coNP. So even a
  trade-off between the complexity of the formulas and the length of a proof of `Con(n)` is out of reach at
  the polynomial scale. (Our Target asks for less than that scale — length `k`, not superpolynomial — and
  no such implication is known for it.)
* One 2026 preprint (arXiv:2604.07406) was returned by the searches; by the search summary it re-derives
  the diagonal bound with explicit accounting. Not read, not relied on.

**Limits of this check.** Web searches and the papers above; Krajíček's 2019 book *Proof Complexity*
(ch. 21) and Pudlák 1987 were not accessible. "Nothing found" is not "nothing exists".
