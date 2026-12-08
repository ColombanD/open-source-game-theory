# floors-just-guardian — partial_result

## Headline
No cell is decided: all nine floors are GENUINE, and methods (i) over-determination, (ii) self-duality and (iii) transposition fail on each for an exact, stated reason. On paper, all 12 hinges of these nine floors reduce to bounded consistency (so NoShortCon would give each floor its engine value), and the six single-hinge floors are two-way equivalent to the bounded-consistency question up to polylog slack.

## Statement
For the floors JustBot × DBot, JustBot × EBot, JustBot × CupodTrollBot, JustBot × CupodBot, GuardianBot × CIMCIC, GuardianBot × DupocBot, GuardianBot × JustBot, WaryBot × JustBot, WaryBot × DupocBot:

(A) Forward reduction. For each of the 12 hinges H there are constants such that for all large k: H found within k implies TAct proves conBelow C0 C1 (k) within k + D0 + D1·|k| + D2·|k|². Hence NoShortCon implies each of the nine floors is an eventual cell at its engine-side value: (D,C), (D,C), (D,C), (D,C), (C,D), (C,D), (C,D), (C,D), (C,D) in the order listed.

(B) Converse for the six single-hinge floors (Just × DBot, × EBot, × CupodTroll; Guardian × CIMCIC, × Dupoc, × Just). A TAct-proof within m of "no proof of ⊥ of length ≤ k + polylog(k)" yields the hinge within m + polylog(k). So each of these six cells is the question "is g(n) above or below n", up to polylog shifts. Deciding one negatively would prove g(n) > n − polylog(n); deciding one positively would prove g(n) ≤ n + polylog(n). If the positive side holds, all six become (C,C).

(C) No-go for the three elementary methods.
- (i) For every one of the 12 hinges, TAct does not prove the uniform statement "for all k ≥ k̂, hinge(k)", by Gödel's second theorem. The CupodOBot method therefore cannot apply.
- (ii)/(iii) None of τ(JustBot), τ(GuardianBot), τ(WaryBot) is a roster bot or the partner. No pair is self-dual and none is the transposition of another floor.
- For the six single-hinge floors the hinge is true in ℕ whatever is found, so no argument from τ plus soundness can refute "found".

Not proved: any cell value. The three two-hinge floors (Just × Cupod, Wary × Just, Wary × Dupoc) have only the forward reduction; each keeps three consistent scenarios.

## Argument
## 0. Conventions

- □_k φ means `LenBox TAct k φ`. "Found" means found at the shared budget k.
- S_k := `.bot (DupocBot k)` is JustBot's frozen snapshot.
- τ is the C/D transposition.
- The "⊤-world at x" is any model of PA with an element x such that ⊥ has a proof of length j with j + E0 + E1·‖x‖ ≤ x. There, every guard of a fixed finite list is found within x (`exFalso_list_V`, `Cells/ConReduction.lean`).
- Labels: PROVED-HERE means argued on paper here from the definitions and from in-repo lemmas that I name. Nothing was compiled.

Bot definitions (read from `engine/PrisonersDilemma/Bots/`):
- Dupoc k = search k (opp plays C vs self) C D
- Cupod k = search k (opp plays D vs self) D C
- Just k = search k (opp plays C vs S_k) C D
- Guardian k = search k (opp plays D vs .bot CooperateBot) D C
- Wary k = search k (¬(opp plays C vs self)) D C
- CIMCIC k = search k (self plays C vs opp → opp plays C vs self) C D
- CupodTroll k = search k (opp = CupodBot k) D C
- DBot = if (opp vs .bot DefectBot) = C then D else C
- EBot = if (opp vs .bot DB) = C then D, else if (opp vs .bot CB) = C then C, else if (opp vs .bot Mirror) = C then C, else D

Evaluator facts used (`Dynamics.eval`, mirrored by `EvalGraph`): `.bot p` runs p in the SAME frame, so S_k behaves as Dupoc whose self-description is `pBot (Dupoc k)`. A searcher with constant branches plays its then-constant iff its guard is found, in every model (`EvalGraph.search_iff₆`, `not_found_of_SV_play`, `Tau.SM.not_found_of_play`, `SV_then_V`, `botSV_then_V`).

## 1. Per-floor analysis

### 1. JustBot × DBot (engine (D,C))
- **Hinge** J = □_k "DBot plays C against S_k".
- **In words.** DBot cooperates with the snapshot iff the snapshot does not cooperate with `.bot DefectBot`, iff the snapshot's guard σ^S_k = "`.bot DefectBot` plays C against S_k" is not found within k. σ^S_k is false and refutable in TAct (a constant's play).
- **Both branches.** σ^S found ⇒ snapshot C ⇒ DBot D, hinge sentence false. σ^S not found ⇒ snapshot D ⇒ DBot C, hinge sentence true. The two branches give opposite plays: NOT over-determined.
- **τ.** τ(Just k) = search k (opp plays D vs .bot(Cupod k)) D C, which is not a roster bot. τ(DBot) = "cooperate iff opp defects vs .bot CB", not a roster bot. Not self-dual, not a transposition of a floor.
- **Verdict: GENUINE.** Two-way with ¬□_k σ^S_k, exactly as Dupoc × DBot is with its σ_k. Same question as Dupoc × DBot up to polylog slack; not an exact SAME-AS, because the sentences differ by the `.bot` wrapper.
- Worlds: not found (D,C); found (C,C).

### 2. JustBot × EBot (engine (D,C))
- **Hinge** J = □_k "EBot plays C against S_k".
- **Both branches.** Rung 1: σ^S found ⇒ snapshot C vs .bot DB ⇒ EBot D. σ^S not found ⇒ rung 2: the snapshot's guard "`.bot CB` plays C vs S_k" is a uniform TAct theorem, found above a threshold in every model (the snapshot analogue of `dupoc_botCB_V`; the consulted guard is `qJB0` of `Cells/KhatCells.lean`) ⇒ snapshot C ⇒ EBot C. Rung 3 is never reached.
- So EBot C iff σ^S not found. NOT over-determined. Contrast OBot in `CupodOBot.lean`, which ends on D in both branches.
- **τ.** As floor 1; τ(EBot) is not a roster bot.
- **Verdict: GENUINE.** It rests on the same false sentence σ^S_k as floor 1; one question for both, up to slack. Worlds: (D,C) / (C,C).

### 3. JustBot × CupodTrollBot (engine (D,C))
- **Hinge** J = □_k "CupodTroll k plays C against S_k".
- **Both branches.** The troll is one search node on ε^S_k = "S_k IS CupodBot k". ε^S_k is false: a `pBot` code against a `pSearch` code, as in `progCode_botDupocBot_ne_CupodBot`. Found ⇒ D; not found ⇒ C. No second route to C. NOT over-determined.
- **τ.** τ(CupodTroll k) = search k (opp = Dupoc k) C D, which is not DupocTrollBot (branches reversed) and not a roster bot.
- **Verdict: GENUINE.** Two-way with ¬□_k ε^S_k; the snapshot version of `Cells/TrollReduction.lean`. Worlds: (D,C) / (C,C).

### 4. JustBot × CupodBot (engine (D,C); two hinges)
- **Hinges.** J = □_k "Cupod k plays C against S_k" (Just's guard). Cu = □_k "Just k plays D against Cupod k" (Cupod's guard).
- **Truth conditions, in every model.**
  - J-sentence ⟺ ¬□_k X, where X = "S_k plays D vs Cupod k" (Cupod's guard in the frame (Cupod, S_k)).
  - X ⟺ ¬□_k Y, where Y = "Cupod k plays C vs S_k" (the snapshot's guard). Y has the same content as the J-sentence but is a different sentence.
  - Cu-sentence ⟺ ¬□_k (J-sentence).
- **Over-determination.** In the ⊤-world Cupod plays its then-branch D against S_k and Just plays C, so both hinge sentences are false. Not over-determined.
- **Self-duality.** Just k is Dupoc k with `.self` replaced by `.bot (Dupoc k)`; τ(Just k) is Cupod k with `.self` replaced by `.bot (Cupod k)`. The pair is the red cell with one self-reference frozen, and τ moves the freeze to the other player. The inner game (Cupod k, .bot Dupoc k) maps to (Dupoc k, .bot Cupod k), a different game, so there is no "found together" link between X and Y. The red-cell argument fails exactly at `lenBox_guardCode_transpose`: τ(X) is "`.bot Cupod k` plays C vs Dupoc k", which is not Y.
- **Scenarios** (`dich_JustBot_vs_CupodBot`): J ⇒ (C,C); ¬J ∧ Cu ⇒ (D,D); ¬J ∧ ¬Cu ⇒ (D,C). J ∧ Cu is excluded by soundness. Nothing else is excluded.
- **Verdict: GENUINE** (bistable modulo reflection). Only the forward reduction holds for each hinge.

### 5. GuardianBot × CIMCIC (engine (C,D))
- **Guardian's side is settled.** Its guard "CIMCIC plays D vs .bot CB" is false, because CIMCIC's guard against .bot CB is found (`floor_GuardianBot_vs_CIMCIC_left`).
- **Hinge** H = □_k "CIMCIC k plays C vs Guardian k → Guardian k plays C vs CIMCIC k".
- **Both branches.** With G = Guardian's guard: H-sentence ⟺ (□_k H-sentence → ¬□_k G). It is true in ℕ either way. In the branch (H found ∧ G found) it is false. TAct cannot exclude that branch: G is refutable, so excluding it is bounded consistency.
- **GL fixed point.** p ↔ (□p → ¬□⊥) has the solution ¬□⊥.
- **τ.** τ(Guardian k) = search k (opp plays C vs .bot DB) C D is not a roster bot; τ(CIMCIC) = DIMDID. Not self-dual. `cimcic_selfref_not_found` does not apply, because Guardian cooperates.
- **Verdict: GENUINE.** Same shape as the ladder floor CIMCIC × CupodTroll (opponent cooperates only through its else-branch on a refutable guard). Worlds: (C,D) / (C,C).

### 6. GuardianBot × DupocBot (engine (C,D))
- **Guardian's side is settled.** Dupoc cooperates with .bot CB (`pos_DupocBot_vs_botCB`), so Guardian's guard is false.
- **Hinge** A = □_k "Guardian k plays C vs Dupoc k".
- **Both branches.** Guardian C iff its guard G_D = "Dupoc k plays D vs .bot CB" is not found. G_D is false in every model above a threshold (`dupoc_botCB_V`; swapped reading `cupod_botDB_V`). Found ⇒ Guardian D. NOT over-determined.
- **No Löbian link.** Guardian's guard speaks about a third party, so □_k A → A is not available.
- **τ.** τ(Guardian) is not in the roster.
- **Verdict: GENUINE**, two-way. Worlds: (C,D) / (C,C).

### 7. GuardianBot × JustBot (engine (C,D))
- **Guardian's side is settled** (`pos_JustBot_vs_botCB`).
- **Hinge** J = □_k "Guardian k plays C vs S_k". This holds iff Guardian's guard G_S = "S_k plays D vs .bot CB" is not found; G_S is false above a threshold in every model.
- NOT over-determined; τ fails as in floors 6 and 1.
- **Verdict: GENUINE**, two-way. Worlds: (C,D) / (C,C).

### 8. WaryBot × JustBot (engine (C,D); two hinges)
- **Hinges.** J = □_k "Wary k plays C vs S_k". W′ = □_k "¬(Just k plays C vs Wary k)".
- **Truth conditions.**
  - J-sentence ⟺ ¬□_k W_S, where W_S = "¬(S_k plays C vs Wary k)".
  - W_S ⟺ ¬□_k Y, where Y = "Wary k plays C vs S_k" (the snapshot's guard).
  - W′-sentence ⟺ ¬□_k (J-sentence).
- **⊤-world.** Wary D, Just C: both hinge sentences false. Not over-determined.
- **τ.** τ(Wary k) = search k (¬(opp plays D vs self)) C D is not in the roster; τ(Just) is not in the roster. No τ link between J and W′.
- **Scenarios** (`dich_WaryBot_vs_JustBot`): J ⇒ (C,C); ¬J ∧ W′ ⇒ (D,D); ¬J ∧ ¬W′ ⇒ (C,D).
- **Verdict: GENUINE.** Forward reductions only.

### 9. WaryBot × DupocBot (engine (C,D); two hinges)
- **Hinges.** W = □_k "¬(Dupoc k plays C vs Wary k)". A = □_k "Wary k plays C vs Dupoc k".
- **Truth conditions.** W-sentence ⟺ ¬□_k A-sentence; A-sentence ⟺ ¬□_k W-sentence.
- **⊤-world.** Both false. Not over-determined.
- **Relation to the red cell.** With Cupod in place of Wary this is the red cell. Wary's guard "¬(opp plays C)" and Cupod's guard "opp plays D" are TAct-equivalent by a short proof, but they are different sentences. τ(A) = "τWary plays D vs Cupod" is not W. The symmetry is lost at the exactness requirement of `lenBoxNat_swap_iff`.
- **Scenarios** (`dich_WaryBot_vs_DupocBot`): W ⇒ (D,D); ¬W ∧ A ⇒ (C,C); ¬W ∧ ¬A ⇒ (C,D).
- **GL fixed points.** w ↔ ¬□a, a ↔ ¬□w gives w ≡ a ≡ ¬□⊥.
- **Verdict: GENUINE.**

## 2. Theorem A: every hinge reduces to bounded consistency (PROVED-HERE, on paper)

KNOWN (in repo): `hinge_con_reduction` (`Cells/ConReduction.lean`). Suppose the hinge code is the binNumeral-instance of a fixed r(x). Suppose that in every PA-model above a threshold and in both readings, r(x) true implies that some θ of a fixed finite list is NOT found within x. Then for all large k: hinge found within k ⇒ TAct proves conBelow C0 C1 (k) within k + D0 + D1·|k| + D2·|k|².

PROVED-HERE: the semantic property for each of the 12 hinges. Swapped reading is by the τ-images; the list always contains each θ and τθ.

| Hinge | r(x) true forces "not found within x" for | Lemmas that carry it |
|---|---|---|
| Just × DBot | σ^S(x), the snapshot's guard vs .bot DB | `eval_gSnap`, `probe_of_dbot_C_V`, a bot-wrapped `not_found_of_SV_play` |
| Just × EBot | σ^S(x) | `probe_of_ebot_C_V` |
| Just × CupodTroll | ε^S(x), the troll's `.eq` guard in the frame (troll, snapshot) | `sm_not_found_of_play_V (sTc .D)`, as in `hinge_reduces_to_literal_consistency_DupocBot_vs_CupodTrollBot` with `DP.ofBotSV gDu 0` in place of `dpDu` |
| Just × Cupod, J | Cupod's guard vs the snapshot | `not_found_of_SV_play` |
| Just × Cupod, Cu | Just's own guard (the J-sentence) | `Tau.SM.not_found_of_play (sJc .C)` |
| Guardian × CIMCIC | H itself or Guardian's guard vs CIMCIC | `rCi_refutes_std/_swap` with opp := `DP.ofSV gG 1`; verbatim the pattern of `hinge_reduces_to_bounded_consistency_CIMCIC_vs_CupodBot` |
| Guardian × Dupoc | Guardian's guard G_D | `eval_qF_plays`, `not_found_of_SV_play`; pattern of `hinge_reduces_to_bounded_consistency_CupodBot_vs_CIMCIC` |
| Guardian × Just | Guardian's guard G_S | same, with `DP.ofBotSV` |
| Wary × Just, J | Wary's guard vs the snapshot | `not_found_of_SV_play` on `SV gW 1` |
| Wary × Just, W′ | Just's guard (the J-sentence) | `SM.then_V (sJc .C)`: if found, Just plays C |
| Wary × Dupoc, W | Dupoc's guard A | `SV_then_V gDu 0` |
| Wary × Dupoc, A | Wary's guard W | `not_found_of_SV_play` on `SV gW 1` |

ASSUMED (plumbing, not checked by compilation): each hinge code equals `instB ⌜r⌝ k` for a fixed one-variable r. The kit exists: `qF`, `qF13`, `gSnap`, `guardCodeB_plain_eq_instB`, `progCode_JustBot_sJ`, `DP.ofSV`, `DP.ofBotSV`, and `gG`, `gW`, `gGT`, `gWT` in `Cells/PrudentLoose.lean`.

Corollary (PROVED-HERE given A; KNOWN: `NoShortCon.hinge_not_found`, `FloorSpecA.eventual_of_not_hinge`): under NoShortCon no hinge of the nine floors is found for large k, so each floor is an eventual cell at its engine value. For the three two-hinge floors both hinges fail, which is the ¬(h1 ∨ h2) branch of their `@[floorA]` statements.

## 3. Lemma C1: the over-determination method (i) cannot apply (PROVED-HERE)

Theorem A gives TAct ⊢ ∀x ≥ k̂ (r(x) → conBelow C0 C1 (x)) (`tact_imp_conBelow`). If TAct proved ∀x ≥ k̂ r(x), as `tact_rOB_above` does for Cupod × OBot, then TAct would prove that ⊥ has no proof of length ≤ j for every j (take x large against j). That is Con(TAct), contradicting Gödel's second theorem (KNOWN) for the consistent theory TAct.

Equivalently: each of the 12 hinge sentences is FALSE in the ⊤-world (checked floor by floor in §1). The Cupod × OBot hinge is TRUE there.

Non-uniform short proofs of the hinge at infinitely many k are not excluded by this lemma. By Theorem A they would refute NoShortCon.

## 4. Lemma C2: τ methods (ii)/(iii) cannot apply (PROVED-HERE, by inspection)

- τ(Just k) = search k (opp plays D vs .bot (Cupod k)) D C
- τ(Guardian k) = search k (opp plays C vs .bot DefectBot) C D
- τ(Wary k) = search k (¬(opp plays D vs self)) C D

None is a roster bot, and none equals the partner in any of the nine pairs. In particular τ(Just k) ≠ Cupod k: `.bot (Cupod k)` against `.self`. Every one of the nine pairs contains Just, Guardian or Wary. Hence no pair is self-dual, and no pair's transposition is a roster pair, so `outcomeSpecA_transpose` identifies none of them with another floor.

For the six single-hinge floors the hinge sentence is true in ℕ unconditionally (`floor_*_true`). The world "hinge found" satisfies every soundness constraint, so no argument of the red-cell type (τ-invariance of the box plus soundness) can refute "found".

## 5. Theorem B: the six single-hinge floors are the consistency question (PROVED-HERE on paper)

**B1 (exact form, repo style).** For each of the six, the search clause gives, in every model and both readings (above a threshold where a found fact is needed: floors 2, 5, 6, 7): r(x) ⟸ (¬□_x σ(x) ∧ ¬□_x τσ(x)) and r(x) ⟹ (¬□_x σ(x) ∨ ¬□_x τσ(x)), where σ is the single false guard named in §1. So the hinge is inter-reducible with the twin sentence at additive cost C0 + C1·|k| (+ C2·|k|² with a threshold). This is verbatim the pattern of `bounded_consistency_reduces_to_hinge_DupocBot_vs_DBot` / `_EBot` / `_CupodTrollBot`. For Guardian × CIMCIC: Con-type ⇒ ¬□G ⇒ Guardian C ⇒ H.

**B2 (literal Con, polylog slack).** σ is refutable by a TAct proof of length polylog(k). TAct proves "that refutation exists" by bounded Σ1-completeness (KNOWN in repo: bounded inner necessitation, degree 16). The cut lemma `lenBoxUnbounded_cut_V_TAct` gives □_k σ → □_{k+polylog} ⊥ in every model. So a proof of "no ⊥-proof of length ≤ k + polylog" within m gives the hinge within m + polylog.

ASSUMED for mechanization of B2: an in-model treatment of the threshold comparison (or the necessitation route just described). B1 needs nothing new.

**Consequences (PROVED-HERE given B).** Let g(n) be the least length of a TAct-proof of "no ⊥-proof of length ≤ n".
- If one of the six hinges is not found for all large k, then g(n) > n − polylog(n) eventually. That is a linear lower bound with constant 1, far beyond the known n^ε.
- If one is found for all large k, then g(n) ≤ n + polylog(n). That is an upper bound with constant 1, also unknown.
- If the positive side holds (g(k + polylog) ≤ k − polylog), all six cells are (C,C).

So any elementary decision of one of these six cells is a new theorem on finite consistency proofs. This is the precise sense of GENUINE.

## 6. GL shadows (KNOWN modal logic; heuristic as applied to the bounded box)

Replace □_k by □. All 12 hinge sentences are GL-equivalent to ¬□⊥:
- p ↔ ¬□⊥-type: floors 1, 2, 3, 6, 7.
- p ↔ (□p → ¬□⊥): floor 5; fixed point □q → q with q = ¬□⊥.
- p ↔ ¬□¬□p: solution ◇⊤. This covers floors 4, 8, 9; the Cu and W′ sentences are ¬□(◇⊤) ≡ ¬□⊥.

No argument valid in GL (case split on a box, Löb/PBLT families) can show a hinge found. Every "found" verdict here would need a genuinely short proof of bounded consistency.

## 7. Verdicts

| Floor | Hinges | Over-determined? | Self-dual / τ of a floor? | Verdict |
|---|---|---|---|---|
| Just × DBot | 1 | no | no | GENUINE, two-way with Con; same question as Dupoc × DBot up to polylog |
| Just × EBot | 1 | no | no | GENUINE, two-way; same false sentence as Just × DBot |
| Just × CupodTroll | 1 | no | no | GENUINE, two-way |
| Just × Cupod | 2 | no | no (red cell with one frozen self-reference) | GENUINE, forward only, 3 scenarios |
| Guardian × CIMCIC | 1 | no | no | GENUINE, two-way |
| Guardian × Dupoc | 1 | no | no | GENUINE, two-way |
| Guardian × Just | 1 | no | no | GENUINE, two-way |
| Wary × Just | 2 | no | no | GENUINE, forward only, 3 scenarios |
| Wary × Dupoc | 2 | no | no (red cell with `.neg C` for `D`) | GENUINE, forward only, 3 scenarios |

## Gap
1. No cell is decided. For the six single-hinge floors this is forced: by Theorem B a decision either way is a new sharp bound on finite consistency proofs (g(n) > n − polylog or g(n) ≤ n + polylog).

2. For the three two-hinge floors (Just × Cupod, Wary × Just, Wary × Dupoc) there is no converse reduction. An elementary proof of the engine value is not excluded by any theorem here. What is shown is only that over-determination, self-duality, transposition and GL-valid Löb arguments do not apply. The exact failure point: τ maps the pair to a different pair (the `.bot` freeze moves to the other player; `.neg (plays C)` is not the τ-image of `plays C`), and length-bounded provability does not transfer between provably equivalent but different sentences.

3. Theorems A and B are paper arguments. The semantic properties are two-line evaluator arguments checked hinge by hinge. Not checked by compilation:
   - the instance equations (hinge code = `instB ⌜r⌝ k`) for Just's stored template and for Guardian and Wary as `SV gG 1` / `SV gW 1`;
   - a bot-wrapped variant of `not_found_of_SV_play`;
   - for B2, an in-model treatment of the threshold (B1 avoids it).

4. Lemma C1 excludes only UNIFORM proofs of a hinge. Sporadic short proofs at infinitely many k are excluded only by NoShortCon.

## Ideas tried
- **Over-determination (i): for each hinge, trace both branches of every undecided search of the opponent and evaluate the hinge sentence in the world where every guard at budget k is found.** — Fails on all 12 hinges: each hinge sentence is false in that world, and in each single-hinge floor the two branches of the one relevant search give opposite plays. A uniform TAct proof of any hinge would prove Con(TAct), contradicting Gödel II. Cupod × OBot passes this test; none of these does.
- **Self-duality (ii): find a pair whose two guards are τ-images, so they are found together and contradict each other.** — Fails. τ(Just), τ(Guardian), τ(Wary) are not the partner in any of the nine pairs. For the six single-hinge floors the hinge is true in ℕ unconditionally (`floor_*_true`), so soundness can never refute 'found'.
- **Transposition (iii): identify a floor with the τ-image of another floor via `outcomeSpecA_transpose`.** — Fails. Each of the nine pairs contains Just, Guardian or Wary, whose transposes are not roster bots, so no transposed pair is a roster pair.
- **Treat Just × Cupod as the red cell in the snapshot's frame (inner game Cupod k vs .bot Dupoc k).** — Fails exactly at the `.bot` wrapper. Just k is Dupoc k with `.self` frozen to `.bot (Dupoc k)`; τ moves the freeze to the other player, mapping the inner game to (Dupoc k, .bot Cupod k). The two inner guards are not found together, and three scenarios remain.
- **Treat Wary × Dupoc as the red cell, since Wary's guard ¬(opp plays C) is TAct-equivalent to Cupod's (opp plays D).** — Fails. The equivalence costs a short but nonzero proof, and the red-cell argument needs exact equality of budgets. τ(Dupoc's guard) is about τWary and Cupod, not Wary's guard.
- **Löb/PBLT families to FIND a hinge, as in the Wary × Wary and Wary × Mirror flips.** — Fails. Every hinge sentence has GL fixed point ¬□⊥ (computed for all 12), so no GL-valid argument proves it. The needed implication □_k p → p always requires excluding two simultaneous k-proofs, which is bounded consistency.
- **Soundness-only exclusion of one of the three scenarios in the two-hinge floors.** — Only 'both hinges found' is excluded, which is already in the `dich_` statements. The other three combinations are each self-consistent.
- **Exact, length-non-increasing proof transformations other than τ (inversion, term replacement across the `.bot` wrapper) to transfer the red cell's unconditional bound to these hinges.** — No such transformation found. Opponents that inspect source (the trolls) play differently against Dupoc k and .bot (Dupoc k), so the two sentences are not even the same proposition in general.
- **Reduce every hinge to bounded consistency through the generic `hinge_con_reduction`.** — Works on paper for all 12 hinges (Theorem A). NoShortCon then gives all nine floors their engine values, extending the conditional result from 9 floors to 18.
- **Converse reductions (bounded consistency ⇒ hinge).** — Works on paper for the six single-hinge floors, where the else-play runs on a cheaply refutable guard (Theorem B). Fails for the three two-hinge floors: the guard behind the else-play is itself true, so Con does not yield the hinge except through the Gödel-with-lengths step, which stops below the threshold.

## Next step
Mechanize Theorem A: twelve instances of `hinge_con_reduction`, following `hinge_reduces_to_bounded_consistency_CIMCIC_vs_CupodBot` / `_CupodBot_vs_CIMCIC` / `hinge_reduces_to_literal_consistency_DupocBot_vs_CupodTrollBot` with `DP.ofSV gG 1`, `DP.ofSV gW 1`, `DP.ofBotSV gDu 0`, `sJc .C`, then add nine `noShortCon_<L>_vs_<R>` theorems. This moves nine floors from "no reduction yet" to "decided by the Target". Guardian × Dupoc and Guardian × CIMCIC are the cheapest (existing lemmas only).

## Referees
### logic: holds
**Flaw:** No load-bearing step fails. One sub-statement is false as written, and it is outside the headline: Theorem B1, "For each of the six ... r(x) ⟹ (¬□_x σ(x) ∨ ¬□_x τσ(x)), where σ is the single false guard named in §1. So the hinge is inter-reducible with the twin sentence at additive cost C0 + C1·|k|".

For Guardian × CIMCIC (σ = G, Guardian's guard) the search clause does not give this. The author's own §1.5 has r ⟺ (□r → ¬□G). In a world where G is found and the hinge H is not found, r is true vacuously (CIMCIC defects), so r does not force ¬□G. What the search clause gives is r ⟹ (¬□r ∨ ¬□G), which is the list [r, G, τr, τG] of the Theorem A table. So floor 5 has no exact twin-sentence equivalence. Its "two-way" status holds only through literal Con (Theorem A forward, B2 converse).

Smaller inaccuracies, none load-bearing:
- B1's forward direction is a disjunction and its converse a conjunction, as in the repo. Internal τ-invariance of the box is not available, so B1 is not one sentence both ways. The literal-Con route avoids this because ⊥ is τ-invariant.
- B1 says floors 6 and 7 need a threshold. They do not; the threshold enters only in B2, where G_D and G_S are refuted above k̂.
- The third bullet of (C) ("no argument from τ plus soundness can refute found") is a heuristic about a class of arguments, not a theorem.

**Details:** Nothing was compiled; this is a paper-level re-derivation against the Lean sources.

**Files read**
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Outcome/NoShortCon.lean`
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/ConReduction.lean` (all)
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/FloorDichotomy.lean` (hinge lemmas, all the relevant `dich_*`, §5)
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Outcome/Floors.lean`
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/FloorVerdicts.lean` (§4–6)
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/JustEngine.lean` (§1–4)
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/SoundnessCells.lean` (codes, `search_*_at`)
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Cells/Common/Khat.lean` and `Probers.lean`
- `/Users/colomband/wt/osgt-arith-m3/arith/ArithS/Assembly/Prep.lean` (`BoundedInnerNec`, `gBudget`)
- Headers and signatures of `Cells/TrollReduction.lean`, `NestedReduction.lean`, `FloorReductions.lean`, `KhatCells.lean`, `PrudentLoose.lean`, `PositiveCells.lean`, `Box/CutV.lean`, `Loeb/InstV.lean`
- Engine: every bot definition under `/Users/colomband/wt/osgt-arith-m3/engine/PrisonersDilemma/Bots/`, `Dynamics.eval`, `Base/Transpose.lean`
- `/Users/colomband/wt/osgt-arith-m3/docs/notes/BOUNDED_CONSISTENCY_ROADMAP.md`

**Bots and dichotomies**
- The nine bot definitions match the claim's summary.
- `.bot p` evaluates p in the same frame (`eval`, `EvalGraph.bot_iff`), so the snapshot's consulted guard is `guardCode ⌜gDu⌝ (pBot (SV gDu 0 k)) opp`.
- The nine `dich_*` and `@[floorA]` statements have the hinges and values the claim states: (D,C) four times, (C,D) five times; the three two-hinge floors use the disjunction of both hinges.
- The transpositions of JustBot, GuardianBot and WaryBot were recomputed from `Prog.transpose`. None is in the Bots directory.

**(A), re-derived hinge by hinge**
For each of the 12 hinges I checked the hypothesis of `hinge_con_reduction` in an arbitrary PA-model, both readings. Each is a one-step search-clause argument and none needs a threshold:
- Just × DBot, × EBot: `probe_of_dbot_C_V` / `probe_of_ebot_C_V`, then `bot_iff` and the search clause, give "snapshot's guard against .bot DB not found".
- Just × CupodTroll: the troll's `.eq` guard in the frame (troll, snapshot) is not found.
- Just × Cupod: J forces Cupod's guard against the snapshot not found; Cu forces Just's stored guard (J itself) not found.
- Guardian × CIMCIC: r true and H found gives CIMCIC C, hence Guardian C, hence G not found; list [r, G, τr, τG].
- Guardian × Dupoc, × Just: Guardian's guard not found.
- Wary × Just: J forces Wary's guard not found; W′ forces J not found (`SM.then_V`).
- Wary × Dupoc: W forces A not found (`SV_then_V`); A forces W not found.

The pattern is the mechanized one of `hinge_reduces_to_bounded_consistency_CIMCIC_vs_CupodBot` and `hinge_reduces_to_literal_consistency_DupocBot_vs_DBot`.

Instance equations (hinge code = `instB ⌜r⌝ k`): not compiled, but the chain exists. `hingeB`, then `guardCodeB_templateCodeAt` (the hinge on `templateCode (phiJ k)` is the code consulted on the stored constant template), `templateAt_phiJ`, `progCode_JustBot_sJ`, `guardCodeB_qF13`, `guardCode_qF`, `DP.ofSV`, `DP.ofBotSV`, `gG`, `gW`. A described-player wrapper for closed DBot/EBot inside `qF13` has to be assembled from `describes_closed`.

The corollary under NoShortCon follows by `NoShortCon.hinge_not_found` and `FloorSpecA.eventual_of_not_hinge`. The constants are fixed per hinge before k₀, so the quantifier order is right.

**(B), re-derived**
- Converse semantics: neither σ nor τσ found gives r in both readings. Checked for all six; floor 2 needs `qJB0` found above a threshold, floor 5 uses "¬□G gives Guardian C gives the consequent".
- Literal Con, floors 1–3: σ is refutable uniformly with no threshold (a constant's play; `pBot` against `pSearch` codes). The in-model step "□_j σ(x) gives □_{j+E0+E1‖x‖} ⊥" is `exFalso_V` verbatim with the theorem ∀¹(σ → ⊥): `exists_lenBoxUnbounded_V_of_proof`, `lenBoxUnbounded_instB_V'`, `lenBoxUnbounded_cut_V_TAct`. No verification cost is dropped: only instances of uniform TAct theorems are cut.
- Literal Con, floors 5–7: the refutation of σ has a threshold (`dupoc_botCB_V`, `qJB0`, CIMCIC against .bot CB). Two valid routes:
  - an in-model version of `lenBoxNat_le_binNumeralMeta` (true by Σ1-induction, not in the repo);
  - the author's necessitation route, which I re-derived with in-repo pieces. At ℕ, `exists_instance_length_above` gives □_{gBudget k}(σ(k̄) → ⊥). `BoundedInnerNec.nec` gives a polylog proof of `Box_g`(σ → ⊥)(k̄). The uniform theorem ∀x [Box_g ρ → Box_g ρ′ → (Con(x + gBudget x + E0 + E1‖x‖) → r(x))] holds by the in-model cut. The slack is polylog of higher degree than |k|².
- The consequences for g are correct up to polylog. They also need polylog-length numeral arithmetic to pass between `conBelow`/"ConAbove" instances and a canonical Con(n̄); this is standard and unproved here.
- A negative decision of a cell gives g(n) > n − polylog, which is weaker than NoShortCon.

**(C)**
- (i) Correct. From `tact_imp_conBelow`, TAct ⊢ ∀x ≥ k̂ r(x) would give TAct ⊢ ∀x ≥ K conBelow(x), hence ∀j ¬□_j ⊥ (pick x with j + C0 + C1‖x‖ ≤ x, `linear_size_le_eventually`), which is Con(TAct). Gödel's second theorem for TAct's canonical proof predicate is standard but not mechanized in the repo. The same ⊤-world argument also excludes every uniform theorem of the form "(boxes found with slack) → r", so `found_of_box_conseq` and the Löb families cannot apply either.
- (ii)/(iii) Correct by inspection.

**Dead-step check**
No exact-threshold Gödel sentence is used. Nonstandard models are used only for uniform statements. Soundness is applied to the sentences actually proved.

**Salvage:** Paper-level; the instance-equation plumbing is uncompiled. Nothing here bounds g, so the Target itself is not advanced.

**1. Forward reduction (all 12 hinges of the nine floors).**
The floors are Just × DBot, × EBot, × CupodTroll, × Cupod; Guardian × CIMCIC, × Dupoc, × Just; Wary × Just, × Dupoc. In every PA-model and both readings, each hinge sentence, when true, forces some guard of a fixed finite τ-closed list to be not found. By `hinge_con_reduction`, for all large k: hinge found within k implies TAct proves `conBelow C0 C1 (k)` within k + D0 + D1|k| + D2|k|². So NoShortCon makes the nine floors eventual cells at (D,C), (D,C), (D,C), (D,C), (C,D), (C,D), (C,D), (C,D), (C,D).

**2. Converse to literal Con (six single-hinge floors).**
There is a polylog p such that a TAct-proof within m of "no ⊥-proof of length ≤ k + p(|k|)" yields the hinge within m + polylog(|k|).
- Just × DBot, × EBot, × CupodTroll: slack |k|², by the `exFalso_V` pattern alone.
- Guardian × CIMCIC, × Dupoc, × Just: higher-degree polylog through `BoundedInnerNec`, or |k|² given an in-model threshold lemma not in the repo.

So for these six: an eventual engine-side value gives g(n) > n − polylog(n); an eventual (C,C) gives g(n) ≤ n + polylog(n); and g(k + polylog) ≤ k − polylog makes all six (C,C).

**3. Twin-sentence form.**
An exact inter-reduction with one false guard σ (forward to ¬□σ ∨ ¬□τσ, converse from ¬□σ ∧ ¬□τσ) holds for five of the six. It fails for Guardian × CIMCIC, whose forward list must contain the hinge itself.

**4. No uniform proof.**
For each of the 12 hinges TAct does not prove ∀x ≥ k̂ r(x), by Gödel's second theorem. More generally no uniform TAct theorem "(guards found with slack) → r" exists, since r is false in every model where ⊥ has a proof short against x. This rules out the CupodOBot method and the box-consequence/Löb-family methods.

**5. No τ link.**
τ(JustBot), τ(GuardianBot), τ(WaryBot) are not roster bots, so no pair is self-dual or the transposition of a ledger cell.

**6. Two-hinge floors.**
Just × Cupod, Wary × Just, Wary × Dupoc have only item 1. Three scenarios each survive soundness, and an elementary decision is not excluded.

**7. Sporadic short proofs.**
Non-uniform short proofs of a hinge at infinitely many k are excluded only by NoShortCon.