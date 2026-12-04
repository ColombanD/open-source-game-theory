# Two budgets in PA-`S'`: DupocBot `k` × DupocBot `m`, and DupocBot `k` × CupodBot `m`

*Record of 2026-11-27 … 2026-11-30 (branch `bounded-consistency`, commits `af13791`, `d8a952b`, `222cf11`,
`ade553a`; §5 after them: `f977c0e`, `800aa6b`, `c5ceaca`, `0a2c22a`, `05de213`). Post-submission work; none of it is a matrix cell — the ledger, the census and the two JSON exports are
unchanged.*

Throughout, `k ≤ m` are the two budgets, `size m` is the bit length of `m`, and "for large `k`" means above an
existential threshold. By symmetry of the pair the order of the players does not matter.

## 0. At a glance (2026-12-01)

`k` and `m` are the two budgets, `size m` the number of bits of `m`. "Large" means above a threshold that exists and
is never quoted; `T` is one fixed constant, never quoted either. Theorem names are in §1 and §5.

**Self-play, DupocBot `k` × DupocBot `m`, with `k ≤ m`** (the order of the players does not matter):

| Budgets | Outcome | Status |
|---|---|---|
| `m = k` | (C, C) | proved, large `k` (the matrix cell) |
| `T·(size m)² ≤ k` — `m` up to about `2^√(k/T)` | (C, C) | proved, large `k` |
| `size m < k < T·(size m)²` | (C, C) or (D, D), never mixed | **open** — only the either/or is proved |
| `k ≤ size m` — `m` at least about `2^k` | (D, D) | proved, every `k` |

`NoShortCon` says nothing about the open row: it is a different kind of question (§3.3).

**The red cell, DupocBot `k` × CupodBot `m`** (the order matters). At every pair the outcome is (C, C), (D, D) or
(D, C), never (C, D); and `(k, m)` is (C, C) exactly when the swapped pair `(m, k)` is (D, D).

| Budgets | Outcome | Status |
|---|---|---|
| `m ≤ size k` — Cupod tiny | (C, C) | proved, large `k` |
| `size k < m`, and `c·size m ≤ size k` (about `m^c ≤ k`) | (C, C) | proved **under `ShortReflection`**, large `k` (2026-12-02) |
| `m < k`, between that and the band | (C, C) or (D, C) | **open** |
| `m < k`, both within `E·(size)²` of each other | (D, C) | proved **under `NoShortCon`**, large budgets, every constant `E` |
| `m = k` | (D, C) | proved, every `k` (the red cell itself) |
| `k < m`, both within `E·(size)²` of each other | (D, C) | proved **under `NoShortCon`** |
| `k < m`, between the band and the next row | (D, D) or (D, C) | **open** |
| `size m < k`, and `c·size k ≤ size m` | (D, D) | proved **under `ShortReflection`**, large `m` |
| `k ≤ size m` — Dupoc tiny | (D, D) | proved, large `m` |

The either/or in the two open rows is itself proved only under `NoShortCon` (the smaller bot never sees through the
larger one); without it those rows are only known to be one of the three outcomes. `ShortReflection` is a second
named hypothesis, of a different status: not an open problem but a theorem of the literature in kind (polynomial
proofs of bounded reflection, by partial truth predicates), not mechanized and not checked for our calculus (§5.5).

**What the open rows wait for:**

| Open row | What would close it |
|---|---|
| self-play gap | (C, C) side: a proof shorter than a bit-by-bit recursion allows. (D, D) side: a lower bound on proof length; no method known. |
| red cell, the two rows under `ShortReflection` | the hypothesis itself: bounded reflection at Cupod's level with a polynomial proof — Pudlák's method, a from-scratch development of 12–16 thousand lines (`RED_CELL_UPPER_BOUND_SCOPE.md`, stage B). The Löb half is done. |
| red cell, the two open rows next to them | the exact exponents: where `m^c ≤ k` can be relaxed to, and where the band ends |
| red cell, where the (D, C) band ends | the exact proof length of bounded consistency — the open problem itself |
| `NoShortCon` | still a hypothesis; it also decides the 28 floors of the matrix |

## 1. What is proved

| Regime | Outcome | Theorem | Scope |
|---|---|---|---|
| `m = k` | (C, C) | `outcome_DupocBot_vs_DupocBot` (the matrix cell) | large `k` |
| `m = 2k` | (C, C) | `Cells/DupocDouble.loeb_DupocBot_vs_DupocBot_double` | large `k` |
| `k ≤ m ≤ 2k` | (C, C) | `Cells/DupocTwoBudget.loeb_DupocBot_vs_DupocBot_twoBudget` | large `k`, one threshold for the window |
| `k ≤ m`, `(size m)⁵ ≤ k` | (C, C) | `Cells/DupocWideBudget.loeb_DupocBot_vs_DupocBot_wideBudget` | large `k`, one threshold for the window |
| `k ≤ m`, `(size m)³ ≤ k` | (C, C) | `Cells/DupocCubeBudget.loeb_DupocBot_vs_DupocBot_cubeBudget` | large `k`, one threshold for the window; contains the rows above |
| `k ≤ m`, `T·(size m)² ≤ k` | (C, C) | `Cells/DupocSquareBudget.loeb_DupocBot_vs_DupocBot_squareBudget` | ONE standard constant `T` (existential), large `k`; contains the rows above for large `k` |
| any `k`, `m` | (C, C) or (D, D), on one hinge | `Cells/DupocRegimes.dich_DupocBot_twoBudgets`, `dupocHinge_comm` | every `k`, `m` |
| `k ≤ size m` | (D, D) | `Cells/DupocRegimes.far_DupocBot_twoBudgets` | every `k` |

Each row has its transposed twin for CupodBot (`(C, C) ↔ (D, D)`), and the windows are stated on the outcome
template in `Outcome/Staggered.lean`. Three standard axioms, no `sorry`.

**Open:** the hinge `DupocHinge k m` ("`DupocBot k` finds its guard within `k`") for
`√(k/T) < size m < k`, i.e. `size m < k < T·(size m)²`.

## 2. How the (C, C) windows are proved

Löb stays in ONE budget variable; necessitation (`Necessitation/`, ~90k generated lines) is used unchanged.

* **`m = 2k`.** The binary numeral of `2k` is a term in the numeral of `k`, so the guard is one sentence with one
  budget hole. Löb at the smaller budget on the conjunction of the two guards, then monotonicity of the box.
* **A window.** The second budget is universally quantified INSIDE the family:
  `P(k) := ∀ m, [m in the window] → the four guards at (m, k)`. The one-variable Löb theorem finds a proof of
  `P(k)`; each searcher instantiates the quantifier at its own numeral and cuts the window condition away with
  short proofs of closed numeral facts (`Assembly/NumeralCompare`, from the provers of `Necessitation/Num*`).
* **The wide window.** A bound on the bit length is not a comparison of numerals, so the family also quantifies
  the intermediate VALUES `l = ‖m‖`, `l²`, `l⁴`, `l⁵` and states the window as six facts between variables; at the
  numerals each is exactly what a prover delivers. The cost is not polynomial in `size k`, so the Löb premise is
  taken at half the budget (`Assembly/FamilyPoly.family_found_on` at `HalfFits`).
* **The cube window.** The same device with the values `l`, `l²`, `l³` and five facts, once the facts are cheap:
  the two comparisons and the bit length have QUADRATIC proofs (`Cells/QuadCompare`, `Cells/QuadLength`), and the
  two products are bounded at their own scale (`Cells/CubeBudget.length_mul_le`, `cube_scale_pow`). The cost is
  `S·(size m + 2)²`.
* **The square window.** The cube spends one power of `size m` to absorb the constant `S`, which the window could
  not mention: a formula that mentions `T` gets longer with `T`, and `S` is made of formula lengths. The way out:
  the constant is DATA, not syntax. The window's constant is a variable `t` of ONE formula, the family at `T` is
  that formula with the numeral of `T` for `t`, and in the model its instance is the `(k, T)`-instance of the one
  formula (`Cells/SquareBudget.instB_pSq`). The proof steps are charged by the length of that formula: ONE `S` for
  every `T` (`exists_sq_box`), and `T := 18·S + 1` is chosen after `S`. No constant had to be made explicit.

A Löb theorem in two budget variables was NOT built and would be worse: its necessitation step would be paid in
`size m` (degree 16 and up) instead of `size k`.

## 3. The bottlenecks

Write `L := size m`. The gap is `L < k < T·L²`.

### 3.1 From below: the cost of handling the numeral of `m`

`(C, C)` means EXHIBITING a proof of the guard of length `≤ k`. The Löb part costs a polynomial in `size k`; the
whole cost is in specializing the family to the actual `m`:

1. plugging in the numeral of `m`: linear in `L`, unavoidable (the guard contains it);
2. proving that `m` is in the window: the family is only true for `m` in a window, so this cannot be skipped;
3. the window cannot name its own cost: the cost is `S·L^e` with a constant `S` that depends on the family, so one
   extra power of `L` absorbs it (`WideBudget.wide_cost_le`, `CubeBudget.cube_cost_le`) — unless the constant is
   passed as data (`SquareBudget.sq_cost_le`).

| Version | Window | What it took / would take | Status |
|---|---|---|---|
| first | `L⁵ ≤ k` | comparisons and bit length cubic (`leCode` goes through an addition; `lengthEqCode` proves `0 < m/2` at each bit), products bounded at the scale of `m`, quartically | proved (`Cells/WideBudget`) |
| then | `L³ ≤ k` | a quadratic comparison (`QuadCompare.exists_cmp_quad`: `≤` and `<` together, bit by bit); a quadratic length proof (`QuadLength.exists_lengthFact_proofs_quad`: three-variable rows, `1 ≤ ‖x‖` instead of `0 < x`, the successor of the length numeral as a closed fact); the products at their own scale (`‖a·b‖ ≤ ‖a‖ + ‖b‖`, `‖l‖² ≤ 3l`) | proved (`Cells/CubeBudget`) |
| **current** | `T·L² ≤ k` | no power spent on the constant: `T` is a variable of the family's formula, filled with a numeral, so `S` does not depend on `T`; `T := 18·S + 1` | proved (`Cells/SquareBudget`) |
| floor of the method | about `L² ≲ k` — reached, up to the constant `T` | a bit recursion on a binary numeral has `L` steps, each writing a formula of about `L` symbols | an argument, not a theorem |
| absolute floor | about `L ≲ k` | the guard has about `L` symbols | `far_DupocBot_twoBudgets` |

The quadratic comparison alone would not have moved the window: the fifth power came from the products (as bounded)
and the length fact, not from the comparison. All three had to go down together.

Between `L²` and `L` this method says nothing; a new idea would be needed — a window condition provable in close
to linear length, or a family that needs none.

### 3.2 From above: no lower bound on proof length

`(D, D)` means showing that NO proof of the guard has length `≤ k`. The only tool is "a proof is at least as long
as its conclusion", which is exactly the far regime. Anything below `L ≥ k` is a lower bound on the proofs of one
specific sentence, beyond its own length; no method is known.

### 3.3 The hinge is not a floor hinge

It has the form of the floors' hinges (`LenBox TAct k` of a guard; a hypothesis-free dichotomy with two cell
values) but not their nature:

| | Floor hinges (`Cells/FloorDichotomy`, `Outcome/NoShortCon`) | `DupocHinge k m` |
|---|---|---|
| the guard is true | whatever the hinge | iff it is found |
| "true but not found" | the negative side | impossible |
| finding it certifies | that a search FAILS | that a search SUCCEEDS |
| the statement | bounded consistency (Gödelian) | "I am provable within the budgets" (a Henkin sentence, Löbian) |
| decided by `NoShortCon` | all 28 | no |
| scale | a constant factor around `k` | a polynomial gap, `L` to `L²` |

That the hinge does not reduce to bounded consistency is a reading of the structure, not a theorem.

## 4. Reusable pieces

* `Assembly/FamilyPoly`: the family-parametric Löb theorem at any eventually-available slack (`LoebSoundOn`,
  `family_found_on`); the polynomial slack and `HalfFits` are instances.
* `Assembly/NumeralCompare`: short proofs, in every model, of `binNumeral a ≤ binNumeral b`, of the length fact and
  of products (cubic and quartic), of the successor of a numeral. `Cells/QuadCompare`: `≤` and `<` between binary
  numerals within `O(‖b‖²)`. `Cells/QuadLength`: the length fact within `O(‖m‖²)`; the proof steps of `WideBudget`
  at their linear cost (`exists_inst_step_lin`, `exists_mp_step_lin`), a three-variable theorem at three numerals
  (`exists_inst3`), `renN`.
* `Cells/SquareBudget`: a standard constant passed to a family as a numeral in the instance vector (`stdNumA`,
  `instB_pSq`) — the pattern for any window whose constant must dominate the cost of using the family.
* `Cells/TwoBudget`: `inst2`, `ren` (a one-variable description read at a variable of the two-variable context),
  `qT2` and its instance and truth equations — two numerals in one guard.
* `Cells/WideBudget`: `numVec` and one quantifier instantiated at a time, `fact2S`, the two proof steps with
  existential costs (`exists_inst_step`, `exists_mp_step`).
* The kit is generic in the two guards (`found_pWW`, `found_pWide`); only DupocBot/CupodBot are instantiated.

## 5. DupocBot `k` × CupodBot `m`: the red cell at two budgets (2026-11-30)

This pair is NOT Löbian. Dupoc's guard says "Cupod cooperates with me", and Cupod cooperates only when its search
FAILS; Cupod's guard says "Dupoc defects against me", and Dupoc defects only when its search FAILS. Each must
certify the other's failure: bounded consistency, the nature of the floors (§3.3).

### 5.1 Proved

| Statement | Theorem | Scope |
|---|---|---|
| both guards cannot be found | `Cells/DupocCupodRegimes.not_dupocSees_and_cupodSees` | every `k`, `m` |
| three cases: Dupoc finds ⇒ (C, C); Cupod finds ⇒ (D, D); neither ⇒ (D, C) | `tri_DupocBot_vs_CupodBot` | every `k`, `m` |
| the outcome (C, D) never occurs | `DupocBot_vs_CupodBot_never_CD` | every `k`, `m` |
| duality: the pair `(k, m)` is (C, C) iff the pair `(m, k)` is (D, D) | `dupocSees_iff_cupodSees_swap` | every `k`, `m` |
| `m = k`: (D, C) | `Cells/RedCellEngine.snd_DupocBot_vs_CupodBot` (the matrix cell); here `not_dupocSees_self` | every `k` |
| `m ≤ size k`: (C, C) | `Cells/DupocCupodFar.far_DupocBot_vs_CupodBot_CC` | large `k` |
| `k ≤ size m`: (D, D) | `Cells/DupocCupodFar.far_DupocBot_vs_CupodBot_DD` | large `m` |

All three outcomes occur. On the outcome template: `Outcome/Staggered.staggered_DupocBot_vs_CupodBot_tinyCupod`,
`staggered_DupocBot_tiny_vs_CupodBot`.

**Method of the extreme regimes — the positive one, no Löb.** The tiny bot cannot write its guard (symbol
counting). The big bot must FIND a proof of that, and does, because the counting argument holds in every model
(`Cells/GuardLength.oppGuard_not_found_V`: a variable that occurs in a formula is written out by the
substitution; the description of a searcher writes its budget; a proof is at least as long as its conclusion), so
by completeness it is a theorem of `TAct`, uniformly in the two budgets (`tact_proves_pFar`). The big bot
instantiates it at three numerals and cuts two numeral facts away, with the kit of §4.

### 5.2 The hinge is bounded consistency at the other budget

`Cells/DupocCupodReduction`, at EVERY pair of budgets, with ONE standard constant `C`:

| Statement | Theorem |
|---|---|
| `DupocSees k m` ⇒ `TAct` proves within `k + C·(size k + size m + 1)` that Cupod's guard has no proof within `m` | `hinge_reduces_to_bounded_consistency_DupocBot_vs_CupodBot` |
| a proof of that within `j`, with `j + C·(size k + size m + 1) ≤ k` ⇒ `DupocSees k m` | `bounded_consistency_reduces_to_hinge_DupocBot_vs_CupodBot` |
| at ℕ that sentence says exactly `¬ CupodSees k m` | `negTwin2_true_iff`, `conjTwin2_true_iff` |
| `DupocSees k m` ⇒ `TAct` proves `Con_TAct(m − C·(size k + size m + 1))` (no proof of `⊥`) within `k + D·(…)` | `hinge_reduces_to_literal_consistency_DupocBot_vs_CupodBot` |

So, up to an additive `O(size k + size m)`: **`DupocBot k` sees through `CupodBot m` iff `TAct` proves, at length
`k`, the consistency of length-`m` proofs for one sentence** (Cupod's guard). By the duality of §5.1 the other hinge
is the same statement with `k` and `m` exchanged. The pair measures the proof length of bounded consistency.

How: the evaluator's search clause holds in every model, so `TAct` proves uniformly in `k`, `m` that "Cupod
cooperates" and "Cupod's guard is not found within `m`" are the same thing (`tact_qDC_imp_negTwin2`,
`tact_conjTwin2_imp_qDC`; a τ-twin on the consistency side, because `TAct` cannot tell its two readings apart). The
instance at two numerals costs a length linear in the two bit lengths (`exists_transfer2`). The box at the second
budget is a formula (`box2`).

The first two rows are an equivalence with the SENTENCE-SPECIFIC consistency statement. The fourth is one-directional:
from literal consistency back to the hinge one would have to prove the guard's negation shortly, which is the
other hinge.

### 5.3 The band `(D, C)` around the diagonal, under `NoShortCon`

`Outcome/NoShortConBand`. `NoShortCon` (`Outcome/NoShortCon`) is the one open proposition behind the 28 floors: for
large `m`, `TAct` has no proof of `Con_TAct(m − O(size m))` within `m + O((size m)²)`. It is a HYPOTHESIS of each
theorem below, never an axiom.

| Statement (under `NoShortCon`) | Theorem | Scope |
|---|---|---|
| `DupocBot k` does not see through `CupodBot m` when `k ≤ m + E·(size m)²` | `NoShortCon.not_dupocSees_near` | every `E`, large `m` |
| the smaller Dupoc never sees through the larger Cupod; the smaller Cupod never sees through the larger Dupoc | `noShortCon_DupocBot_blind_below`, `noShortCon_CupodBot_blind_below` | large budgets |
| (C, C) needs `m < k`; (D, D) needs `k < m` | `noShortCon_DupocBot_vs_CupodBot_order` | large budgets |
| (D, C) when `k ≤ m + E·(size m)²` and `m ≤ k + E·(size k)²` | `noShortCon_DupocBot_vs_CupodBot_band` | every `E`, large budgets |
| `DupocBot k × CupodBot (k + c)` and `DupocBot (k + c) × CupodBot k` are (D, C) | `noShortCon_staggered_DupocBot_vs_CupodBot_shift`, `…_shift_vs_CupodBot` | every constant `c`, large `k` |

Without the hypothesis, one theorem: `hinge_reduces_to_conBelow_DupocBot_vs_CupodBot` — if `DupocBot k` sees through
`CupodBot m` and `k ≤ 2m`, then `TAct` proves `Con_TAct(m − C₀ − C₁·size m)`, the sentence of `NoShortCon`, within
`k + E·(size m + 2)²`.

**What had to be built.** §5.2 produces `con2 C (m, k)`, whose slack carries `size k`; `NoShortCon` speaks of
`conBelow C₀ C₁ (m)`. `TAct` proves `k ≤ 2m → con2 C (m, k) → conBelow (2C) (2C) (m)` uniformly (`tact_bridge`), and
the instance at two numerals leaves the closed comparison `k ≤ 2m` to prove. The prover at hand was cubic in the bit
length (`Assembly/NumeralCompare.exists_leFact_proofs`, through an addition); `NoShortCon` allows a quadratic
overhead. So: **`Cells/QuadCompare`, a comparison of binary numerals with a QUADRATIC proof**
(`exists_cmp_quad`, in every model of `𝗜𝚺₁`): `≤` and `<` proved together by recursion on the bits of both
numerals, eight doubling rows (`2x ≤ 2y` from `x ≤ y`, `2x + 1 ≤ 2y` from `x < y`, …), each a theorem of `TAct` by
completeness; `binNumeral (2x)` and `binNumeral (2x + 1)` are built from `binNumeral x` as terms, so one step is two
instantiations and one modus ponens, linear in the bit length. `NoShortCon` itself is unchanged.

### 5.4 Not proved, and what it would take

| Budgets | Outcome | Why | Status |
|---|---|---|---|
| `m ≤ size k` | (C, C) | symbol counting, certified by Dupoc | proved |
| `size k < m ≪ k` | (C, C) expected | Dupoc proves "Cupod's search fails": reflection at level `m` (a short proof exists by Pudlák's method) PLUS a Löb argument, because Cupod's guard is false only if Dupoc itself succeeds | not mechanized; scoped in `RED_CELL_UPPER_BOUND_SCOPE.md` (the upper bound alone does not suffice — corrected 2026-12-01) |
| `m` within `E·(size)²` of `k` | (D, C) | neither can certify the other's failure | `m = k` proved; the band proved under `NoShortCon` (§5.3) |
| `size m < k ≪ m` | (D, D) expected | mirror image of the second row | as the second row |
| `k ≤ size m` | (D, D) | mirror image | proved |

Under `NoShortCon` only two questions remain, mirror images of each other: for `m < k`, is it (C, C) or (D, C)?
That is exactly "does `TAct` prove the consistency of length-`m` proofs within `k`", for Cupod's guard — the proof
length of bounded consistency, with its constant: the band of §5.3 has width `(size)²` because that is the margin
`NoShortCon` states; where it really ends (`k = 2m`? `k = m^{1+ε}`?) is the open problem itself, not a gap of the
mechanization.

### 5.5 The polynomial region, under `ShortReflection` (2026-12-02)

`Cells/{ReflKit,ReflFamily,ReflBudget}`, `Outcome/ShortReflection`; the plan and its correction are in
`RED_CELL_UPPER_BOUND_SCOPE.md`.

| Statement | Theorem | Hypothesis |
|---|---|---|
| the reflection family is found for all large `k` (the Löb argument, in every model) | `Cells/ReflBudget.found_refl` | none |
| (C, C) for large `k` and `c·size m ≤ size k` | `Outcome/ShortReflection.shortReflection_DupocBot_vs_CupodBot_CC` | `ShortReflection e` |
| (D, D) for large `m` and `c·size k ≤ size m` | `shortReflection_DupocBot_vs_CupodBot_DD` | `ShortReflection e` |
| the same on the outcome template | `shortReflection_staggered_…` (two) | `ShortReflection e` |

**Why reflection alone was not enough.** Dupoc's guard `A` and Cupod's guard `G` satisfy `A ↔ ¬□_m G` and
`G ↔ ¬□_k A`. "Proofs of length `≤ m` are sound" gives `□_m G → G`, which does not refute `□_m G`: `G` is false only
if Dupoc itself succeeds. It gives `□_k A → ¬G → ¬□_m G → A`: a Löb premise.

**The device.** The Löb premise must hold in every model, where nothing produces a proof of the reflection
instance at a nonstandard `m`. So the family ASSUMES that the instance holds and that it has a short proof; the
second assumption is a box, which the searcher must cut by inner necessitation — and the one in the code works at
the budget `‖n‖³` of a one-variable sentence. Its variable becomes PADDING: a number `n` of which only the bit
length matters, tied to `m` by `r·‖m‖ ≤ ‖‖n‖‖`. Necessitation is used once, unchanged.

**The hypothesis.** `ShortReflection e`: `TAct` proves, within `C·(L + 1)^e`, reflection for Cupod's guard at
every Cupod budget `m ≤ L` (every Dupoc budget). True, and a theorem of `TAct` for each `L`; only the length is
assumed. A hypothesis of each theorem, never an axiom.

