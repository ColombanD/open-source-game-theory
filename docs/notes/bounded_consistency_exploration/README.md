# Bounded consistency — the exploration of 2026-11-24

Eight agents, one family of ideas each, on the Target of `../BOUNDED_CONSISTENCY_ROADMAP.md`
(`NoShortCon`, `arith/ArithS/Outcome/NoShortCon.lean`). Read-only run: nothing was compiled, nothing in the
repository was changed. Each file is one agent's report as returned, followed by its referee when it had one.

**Everything here is on paper and unverified by a kernel.** "Refereed: holds" means a second agent re-derived
the argument and found no failing step; it is not a proof check.

| file | status | refereed |
|---|---|---|
| `unification.md` | partial result (depth normal form; a quadratic bound for depth-fragment consistency) | holds |
| `floors-just-guardian.md` | partial result (nine floors: none decided; all hinges reduce to bounded consistency) | holds, one sub-statement corrected |
| `toy-model.md` | partial result (two toys; Proposition U for `TAct`) | holds |
| `floors-prudent.md` | obstruction (ten floors: none decided; all hinges reduce) | no |
| `self-reference.md` | obstruction | no |
| `positive-side.md` | obstruction (the truth-definition proof costs far more than `k`) | no |
| `restricted-classes.md` | obstruction | no |
| `information.md` | obstruction | no |

Outcome: the Target is not proved, its negation is not proved, no floor is decided.

**Follow-up (same day).** The reductions argued on paper in the two `floors-*` reports are mechanized:
`arith/ArithS/Cells/OffLadderReductions.lean` (25 hinges) and `arith/ArithS/Outcome/NoShortCon.lean` (28 floors).
The verdict tables of those two reports (no floor decided, and why) remain paper arguments.
