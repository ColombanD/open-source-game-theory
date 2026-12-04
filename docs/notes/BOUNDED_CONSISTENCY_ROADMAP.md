# Bounded consistency — a roadmap for attacking the floors (2026-11-23)

Bonus work, after the paper's submission. The goal is to decide the floors of the `S'` matrix by settling
the one question they all reduce to. The honest forecast is at the end of §1: a full proof is unlikely;
every phase is built to leave something usable if the next one fails.

Status words used below: **in the code** (a Lean theorem today), **on paper** (argued in the session of
2026-11-23, not checked by anyone, not mechanized), **literature, unverified** (read from secondary
sources only).

## 1. The question

Write `Con(k)` for "the system has no proof of `⊥` of length at most `k`" (`conBelow`, `Cells/ConReduction`),
and `g(k)` for the length of the shortest `TAct`-proof of `Con(k)`. Lengths are `proofLen`.

**The question: is `g(k)` above or below `k`?**

The precise form, with the slack the reductions need:

> **Target (negative side).** For all constants `C₀ C₁ D₀ D₁ D₂` there is `k₀` such that for every `k > k₀`,
> `TAct` has no proof of length `≤ k + D₀ + D₁·‖k‖ + D₂·‖k‖²` of `Con(k − C₀ − C₁·‖k‖)`.

What it decides (all in the code):

* **Every hinge of ALL 28 floors** yields such a short proof of `Con`: the nine floors of the 12-bot ladder
  (`hinge_con_reduction`, `Cells/ConReduction`, `Cells/NestedReduction`) and, since 2026-11-24, the nineteen
  floors off the ladder (`Cells/OffLadderReductions`, 25 hinges). So the Target makes every hinge NOT found:
  each floor takes its engine-side value (`Outcome/NoShortCon.lean`, 28 theorems `noShortCon_<L>_vs_<R>`).
* For **three floors** the link is two-way (Dupoc × DBot, × EBot, × CupodTroll): the question IS the cell.

**Forecast.** The Target is almost certainly true (`g(k)` should be about `C·k` with `C` well above 1).
Proving it needs a lower-bound method that does not exist today (§3). Phase 0 is done (§4); after it the
honest position is that no route to the Target is in hand.

## 2. What is known

| fact | status |
|---|---|
| Hinge found ⇒ short proof of `Con`, for every ladder hinge | in the code |
| The converse for three floors | in the code |
| No lower bound on proofs of `Con` in `arith/` (no bounded second incompleteness theorem) | in the code (absence checked by search) |
| `g(k) ≥ k^ε` (Friedman 1979, Pudlák 1986); `k/(log k)²` for a calculus with the C-rule (Pudlák 1987) | literature, read in the handbook chapter (`docs/readings/PUDLAK_FINITE_CONSISTENCY.md`) |
| `g(k) ≤` a polynomial, PA included; `O(k)` for finitely axiomatized sequential theories (Pudlák 1986) | same |
| The same bounds for OUR calculus and OUR symbol count | not established anywhere |
| The exact comparison `g(k)` versus `k` | open; a question about a constant factor; not found stated in the literature |

**Not the same problem.** "Pudlák's conjecture" proper is about a theory proving the bounded consistency of
a much STRONGER theory, polynomial length or not. It says nothing about our floors (same theory, exact
line), and a negative answer to its Problem I would imply co-NP ≠ NP (Freund–Pakhomov, citing Pudlák 1986).
It is out of scope.

## 3. The two obstacles (both on paper)

1. **Gödel's method stops at the line.** It turns a short proof of `Con(k)` into a contradiction that
   CONTAINS a hypothetical proof of the Gödel sentence. Even if verifying a proof inside the theory were
   free, the method gives "not within `k` minus a bit"; the Target is "not within `k` plus a bit". With the
   real verification cost (degree 16 in the code) it stays far below.
2. **No other method for a strong system.** The Target is an exponential lower bound in the length of the
   statement (`Con(k)` is `O(log k)` symbols long). For systems as strong as PA with cut, the only such bounds
   known come from Gödel's method.


## 4. Phases

### Phase 0 — Ground: DONE (2026-11-23)

* **0a, the reading**: `docs/readings/PUDLAK_FINITE_CONSISTENCY.md`. Read: the handbook chapter (§6 in
  full), the introduction of Freund–Pakhomov; then, the same day, Pudlák 1986, Krajíček 1989 and the
  relevant part of Pudlák 2017. Not read: Pudlák 1987, Krajíček's 2019 book.
* **0b, the Lean statement**: `arith/ArithS/Outcome/NoShortCon.lean`. `NoShortCon` is the Target as a
  `Prop`; `NoShortCon.hinge_not_found` is the generic step; 28 theorems `noShortCon_<L>_vs_<R>` give EVERY
  floor of the ledger as an eventual cell at its engine-side value, under that one hypothesis (nine on
  2026-11-23, the nineteen off-ladder ones on 2026-11-24 with `Cells/OffLadderReductions`). Three standard
  axioms (`Audit/Outcome.lean`, `Audit/Cells.lean`), tiers green, full build green. `NoShortCon` is a
  hypothesis, never an axiom; no cell and no export depends on it.

**What the reading changed.**

1. Obstacle 1 is confirmed by the primary source: it is Lemma 6.2.1 of the handbook, with its proof.
2. **The plan for the next phases was wrong.** It assumed that proving `Con(k)` needs induction on a formula
   about as large as the formulas a `k`-symbol proof contains, so that counting what a short proof can
   afford would block it. The literature's proof needs formulas of depth about `√k` only (a shortest proof
   of size `m` has depth `O(√m)`, Theorem 4.2.5) and is linear because it pays for `√k` levels of a truth
   definition at about `d` symbols each. A `k`-symbol proof can afford formulas of size `√k` many times over.
3. So the question is about a CONSTANT FACTOR: `g(k)` is linear up to logarithms wherever those theorems
   apply, and the floors ask whether the constant is above 1 in our calculus and our symbol count.

### Phase 1 — withdrawn as a step towards the Target

The cut-counting lemma (a proof pays at least twice for an axiom it cites) is still true and cheap, but its
consequence — a bound on the size of the induction formulas a short proof can use — does not obstruct the
proof of `Con(k)` (point 2 above). Not worth doing for this programme.

### Phase 2 — what is left to try (to be decided before starting)

* **2a. The constant of the known proof, in our measure.** Write the truth-definition proof of `Con(k)`
  for `TAct` on paper with `proofLen` accounting: depth needed, symbols per level, total. It gives an UPPER
  bound `g(k) ≤ C·k`. If `C` came out below 1 the hinges would be FOUND and the floors decided on the
  positive side; the expectation is `C` far above 1, which decides nothing but measures the distance.
  A long, careful computation (PA is not finitely axiomatized: the linear bound is not in the literature
  for it).
* **2b. A direct lower bound with a constant.** What the Target needs: a non-Gödelian argument that a proof
  of `Con(k)` costs at least `k`. Pudlák (§6.5) asks for direct arguments for the two ingredients (depth
  `Ω(√n)`, cost `Ω(d²)`), open as of 1998; even those would give the order of growth, not the constant.
  No idea in hand.
* **Stop rule:** do not start 2b without a concrete idea. 2a is optional.
* **Checked 2026-11-23: no later work helps.** Pudlák's 2017 survey states the same bounds as in 1987 and the
  same single method; the known lower bounds on depth and on the number of steps are derived FROM the
  diagonal bound (Krajíček 1989). Details and limits of the check: the reading note, last section.

### The exploration of 2026-11-24 (eight agents, read-only)

`docs/notes/bounded_consistency_exploration/` holds the eight reports. Outcome: the Target is not proved, its
negation is not proved, no floor is decided. Kept from it:

* None of the nineteen off-ladder floors is decided by over-determination, self-duality or transposition (each
  fails for a stated reason; half of this was refereed). Their reductions to bounded consistency, argued on
  paper there, are now Lean theorems (above).
* On paper, refereed: a shortest derivation of length `L` in our calculus has formula depth at most
  `√L + O(log L)`, so the Target need only be proved for derivations of shallow formulas; and proving "the
  depth-`D` fragment is consistent" costs at least `D² − O(D log D)`, so the reflection route to `Con(k)` costs
  about `k` or more.
* On paper, refereed: `TAct` does not prove "for every `x`, `Con(2x)` has a proof of length `≤ x`" (from
  `family_found`); mechanizable, not done.
* Three agents independently found that no argument can prove the Target unless it uses the specific form of
  PA's axioms.

### Phase 3 — only if the Target is proved

* Mechanize it; discharge `NoShortCon`; the conditional theorems of 0b become `@[outcomeA]` cells.
* Blast radius to plan then, not now: the export (cells and floors counts), the floor census, the tau floor
  bits, the Python pins (`eval/sprime_floors`, the count tests), the hinge-side policy, the notes.
* All 28 floors are discharged the same way: the reductions are done.

## 5. What is kept

* Phase 0b: the exact logical dependence of all 28 floors on one `Prop`, in Lean.
* Phase 0a: the literature, read at the source, and the correct shape of the question (a constant factor).

## 6. Out of scope

* Changing `TAct`, adding any axiom to the Lean development, or studying variants of the system.
* Pudlák's conjecture proper (§2).
* Mechanizing the known `k^ε` lower bound in a staggered regime: it decides no shared-budget cell and
  nothing in `body8` (Dupoc × DBot and × EBot have one budget only).
