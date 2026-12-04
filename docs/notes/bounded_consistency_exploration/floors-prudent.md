# floors-prudent — obstruction

## Headline
None of the ten floors is decided by over-determination, self-duality or transposition: all ten are GENUINE (Cupod x Prudent and Prudent x Cupod are one pair). By-product, on paper: every hinge of the ten reduces to bounded consistency through the existing generic lemma, so NoShortCon would settle all ten at their engine-side values.

## Statement
For the ten floors Just x Prudent, CIMCIC x Prudent, Guardian x Prudent, Wary x Prudent, Cupod x Prudent, Prudent x Cupod, Prudent x Dupoc, Prudent x Prudent, Prudent x EBot, DIMDID x Prudent:

(1) No floor is self-dual and none is the transposition of another floor of the ledger, because tau(PrudentBot k) is not a zoo bot.

(2) No hinge is over-determined. Eleven hinge sentences (all hinges of Guardian/Wary/Cupod/DIMDID x Prudent and of Prudent x EBot) are "EFQ-type": in every model of PA, their truth forces some search at budget k to be NOT found. For any such sentence r, TAct does not prove "for all x above a threshold, r(x)", and LoebSound r S0 S1 fails for all S0, S1. So neither found_of_all_above nor family_found can ever find them (given Goedel's second theorem for TAct). The four remaining hinges (Prudent's outer guard against Dupoc, Prudent, CIMCIC, and Just's guard against Prudent) are Henkin-type with a side condition: found implies Prudent's prudence guard is found on an EFQ-type sentence.

(3) Paper-level conditional theorem: for every hinge H of the ten floors, H found within k implies TAct proves Con(k - C0 - C1|k|) within k + D0 + D1|k| + D2|k|^2 for all large k. Hence under NoShortCon the ten floors take their engine-side values: (D,D), (D,D), (C,D), (C,D), (C,D), (D,C), (D,D), (D,D), (D,C), (C,D). Conversely, any hinge-side decision of any of the ten refutes the Target at that k.

(4) Sharpening: in dich_CIMCIC_vs_PrudentBot the sub-branch "A found, prudence not found" (outcome (C,D)) is impossible; the cell is (D,D) or (C,C).

## Argument
## 0. Notation

P = PrudentBot k = search k [opp C vs self] (search k [opp D vs .bot DefectBot] C D) D. T = TAct. "found[s]" means LenBox TAct k of the guard code, at the shared budget k. Po(X) = found["X plays C vs P"] (phiPo, frame (P,X)). Pi(X) = found["X plays D vs .bot DefectBot"] (phiPi, frame (P,X)). botDB, botCB, botMirror are the frozen probes. All statements are for all large k with existential thresholds.

Tools, all KNOWN (in the repository):
- Soundness chain: `play_of_found_opp_self`, `play_of_found_opp_bot`, `play_of_found_neg`, `play_of_found_cimcic`, `found_of_search_play`, `not_found_of_search_play`, `prudent_of_verdicts`.
- tau: `lenBox_guardCode_transpose` (a guard is found iff its transposition is found in the transposed frame, same budget).
- Uniform finding: `tact_all_above_of_both` + `found_of_all_above`.
- Loeb: `family_found` from `LoebSound`.
- EFQ reduction: `tact_imp_conBelow`, `con_reduction_of`, `hinge_con_reduction` (Cells/ConReduction). If, in every model of PA above a threshold and in both readings, r(x) true implies some guard of a fixed list is NOT found within x, then a proof of r(k) within m gives a proof of conBelow C0 C1 (k) within m + D0 + D1|k| + D2|k|^2.

Call r "EFQ-type" when it satisfies that hypothesis.

## 1. Lemma B (PROVED-HERE, modulo KNOWN Goedel II for TAct, i.e. PA does not prove Con_TAct)

If r is EFQ-type with list thetas, then (a) there is no kHat with T proving "for all x >= kHat, r(x)"; (b) LoebSound r S0 S1 is false for all S0, S1, and likewise for any family whose truth implies r.

Proof. Take V a model of PA with some j such that LenBoxUnbounded TAct j of bottom holds. Take x in V above the thresholds with j + E0 + E1|x| + S0 + S1*formulaLen(r(x)) <= x (for example x = 2j + N with N standard and large; the lengths are O(|x|)). By `exFalso_list_V`, every theta(x) and r(x) itself has a proof of length j + E0 + E1|x| <= x in V. So every theta is found within x, hence r(x) is false in V (EFQ hypothesis). (a) follows since stdReading V is a model of T. (b) follows since r(x) has a proof with the LoebSound slack yet is false. QED.

Consequence: an EFQ-type hinge can be found by neither of the repository's two positive methods. Cupod x OBot escaped because its hinge is not EFQ-type (OBot still defects when every search is found).

Quick test: evaluate the hinge sentence in the "all-then world" (every searcher plays its then-branch). False there is necessary for EFQ-type.

## 2. Arguments (ii) and (iii) (PROVED-HERE)

tau(P) = search k [opp D vs self] (search k [opp C vs .bot CooperateBot] D C) C. No zoo bot has this shape (the only nested searchers are PrudentBot and OptimBot). So:
- No pair (X, P) has tau(X) = P or tau(P) = X with X in the zoo, and tau(P) != P. No pair is self-dual.
- The transposition of any floor containing P contains tau(P), so it is not a ledger cell. No floor is identified with another by `outcomeSpecA_transpose`.
- For the record, tau(Just), tau(Guardian), tau(Wary), tau(EBot) are not zoo bots either.
- tau acts on the whole "world" of found-facts of a pair and sends it to the world of the transposed pair. These interact only if the pairs coincide, so tau yields no constraint here.

The only identification is Cupod x Prudent = Prudent x Cupod (same pair, `dich_CupodBot_vs_PrudentBot_core`).

## 3. The ten floors

Pi(X) is FOUND (KNOWN) for X = Guardian, Wary, Cupod, EBot, DIMDID. For each floor: hinges in words, the guarded play as a function of the undecided searches, verdict, and the data (r, thetas) for `hinge_con_reduction`. The chains are PROVED-HERE from the KNOWN lemmas above; the reductions are paper-level, not compiled.

**1. Just x Prudent** (engine (D,D)).
- Hinge J = found["P plays C vs .bot(DupocBot k)"]. Not J gives (D,D). J gives Just C, and P plays C iff Po(Just) and Pi(Just).
- Trace: P against the snapshot S plays C iff both its searches are found: u1 = "S plays C vs P" and u2 = "S plays D vs botDB". u2 is true only through Dupoc's else-branch on the false guard sigma_S = "botDB plays C vs S". If u2 is not found, P plays D. The play is not forced; all-then world: true (Henkin-type).
- Chain: J, then (`play_of_found_opp_bot`) P plays C vs S, then (`found_of_search_play` twice) u2 found. u2's sentence is EFQ-type with thetas = {sigma_S, tau sigma_S} (`not_found_of_SV_play` with a general `me`).
- Verdict: GENUINE.

**2. CIMCIC x Prudent** (engine (D,D)).
- Hinge A = Po(CIMCIC). Not A gives (D,D).
- Trace: CIMCIC plays C iff its own guard v = "I play C vs P implies P plays C vs me" is found; otherwise D. Not forced; Henkin-type.
- Chain: A, then CIMCIC plays C, then v found (`found_of_search_play phiC`), then P plays C (`play_of_found_cimcic`), then Pi(CIMCIC) found. So A implies Pi(CIMCIC): the branch "A and not Pi" of `dich_CIMCIC_vs_PrudentBot` is vacuous and the A-world is exactly (C,C).
- Pi(CIMCIC)'s sentence beta_C = "CIMCIC plays D vs botDB" = qPiS (gI .C) 0. It is EFQ-type with thetas = [qCiB1, swap qCiB1]. All definitions exist.
- Remark (PROVED-HERE): beta_C implies qCiB1 uniformly (if CIMCIC plays D it does not play C), so T does not prove beta_C within k - c(k), c = O(|k|^2). Otherwise CIMCIC's self-refuting guard against botDB would be found. The open window is proofs of length in (k - c(k), k]: dead idea 1 exactly.
- Verdict: GENUINE.

**3. Guardian x Prudent** (engine (C,D)).
- Hinges G = found["P plays D vs botCB"] and A = Po(Guardian). G gives (D,D); neither gives (C,D); A gives (C,C). G and A are exclusive by soundness.
- Trace G: P vs botCB. The outer guard is found uniformly. The inner guard iota = "botCB plays D vs botDB" is false and refutable. iota found gives C; not found gives D. Flips: EFQ-type, thetas = P's two guards vs botCB and their twins.
- Trace A: Guardian's only search is G. Found gives D, not found gives C. EFQ-type, theta = Guardian's guard against P.
- Remark: G is also two-way (by `prudent_of_verdicts`, clause 3, in every model). A proof within k - O(|k|) that iota and tau iota are unprovable within k makes G found, so the positive side is (D,D).
- Verdict: GENUINE, two EFQ hinges.

**4. Wary x Prudent** (engine (C,D)).
- Hinges A = Po(Wary) and W = found["not (P plays C vs Wary)"]. In T: a iff not W; w iff not A (Pi found).
- Trace: each sentence flips with the other's search. Both EFQ-type (thetas: Wary's guard; P's two guards vs Wary). Worlds: A gives (C,C); W gives (D,D); neither gives (C,D); both is impossible.
- No Loeb premise holds: box a implies not w, but a needs not box w, a consistency statement.
- Structurally the same as floor 5, but Wary's guard and Cupod's are T-equivalent only with polylog overhead, so this is not SAME-AS.
- Verdict: GENUINE.

**5/6. Cupod x Prudent = Prudent x Cupod** (engine (C,D) / (D,C)).
- Hinges Cu = found["P plays D vs Cupod"] and A = Po(Cupod). c iff not Cu; d iff not A.
- Both EFQ-type; three worlds as in floor 4. The unbounded GL fixed point is c = d = Con, the engine world.
- Verdict: GENUINE; SAME-AS each other.

**7. Prudent x Dupoc** (engine (D,D)).
- Hinge A = Po(Dupoc). Not A gives (D,D); A gives (C,C).
- Trace: Dupoc plays C iff Du = found["P plays C vs Dupoc"], and that sentence holds iff A and Pi(Dupoc). Not forced; Henkin-type.
- Chain (inside the proof of `dich_PrudentBot_vs_DupocBot`): A, then Du, then P plays C, then Pi(Dupoc) found. Its sentence "Dupoc plays D vs botDB" = qPiS gDu 0 is EFQ-type with thetas = [qDuB1, swap qDuB1] (`eval_qPiS_iff_V`, `eval_qPiS_swap_iff_V`, `not_found_of_SV_play`, `guardCode_DuB1`, `guardCode_DuB1_swap`; instance equation `guardCode_PiS` above KP). Only existing definitions.
- The mutual Loeb for the positive side needs "box_k Pi" inside T, which costs a verification. Not available.
- Verdict: GENUINE.

**8. Prudent x Prudent** (engine (D,D)).
- Hinge A = Po(P), one sentence r for both sides; r iff box r and box beta, with beta = "P plays D vs botDB". Henkin-type.
- Chain: A implies Pi(P) found. beta is EFQ-type: P plays D vs botDB implies one of P's two guards against botDB is not found.
- Verdict: GENUINE.

**9. Prudent x EBot** (engine (D,C); EBot's C is a theorem).
- Hinge A = Po(EBot) = found["EBot plays C vs P"].
- Trace of EBot's ladder. Rung 1: P vs botDB; P's outer guard o1 = "botDB plays C vs P" is false and refutable. o1 found gives P C, hence EBot D. o1 not found gives P D, then rung 2: P vs botCB; inner guard iota. iota found gives EBot C; iota not found gives rung 3: P vs botMirror = C by Loeb, EBot C.
- So EBot's C is over-determined with respect to iota but not with respect to o1. Hinge sentence iff not o1.
- EFQ-type via `probe_of_ebot_C_V` / `probe_of_ebotT_D_V`; thetas = P's guards vs botDB and their twins.
- Sketch (ASSUMED: P plays C vs botMirror in every model above a threshold, a V-uniform form of `loeb_PrudentBot_vs_botMirror`): the converse reduction also holds, as for Dupoc x EBot, so this cell would be two-way with bounded consistency.
- Verdict: GENUINE.

**10. DIMDID x Prudent** (engine side (C,D)).
- Hinges Dd = found[delta], delta = "DIMDID plays D vs P implies P plays D vs DIMDID", and A = Po(DIMDID). In T: DIMDID plays D iff Dd; P plays D iff not A. So delta iff not (Dd and A).
- delta is true in the standard model at every k. It fails exactly when both searches are found: EFQ-type, thetas = {delta, P's guards vs DIMDID, twins}.
- A's sentence "DIMDID plays C" iff not Dd: EFQ-type.
- Worlds: Dd gives (D,D); neither gives (C,D); A gives (C,C).
- CIMCIC x Prudent is not its transposition (P != tau P).
- Verdict: GENUINE.

## 4. Theorem A (PROVED-HERE on paper; NOT mechanized)

For each hinge H above there are constants with: H found within k implies LenBox TAct (k + D0 + D1|k| + D2|k|^2) (conBelow C0 C1 at k), for all large k.

- EFQ hinges: `hinge_con_reduction` directly.
- Henkin hinges (floors 1, 2, 7, 8): the soundness chain gives the prudence guard found within the same k, then `hinge_con_reduction` on it.

Hence NoShortCon implies, by `FloorSpecA.eventual_of_not_hinge` as in Outcome/NoShortCon.lean: Just x P = (D,D); CIMCIC x P = (D,D); Guardian x P = (C,D); Wary x P = (C,D); Cupod x P = (C,D); P x Cupod = (D,C); P x Dupoc = (D,D); P x P = (D,D); P x EBot = (D,C); DIMDID x P = (C,D).

Conversely, a proof that any of these hinges is found for all large k would give Con(k - O(|k|)) within k + O(|k|^2): the negation of the Target.

Mechanization caveats (unchecked):
- Fixed-formula presentations of P's guards against botDB, botCB, Wary, Cupod, Guardian, DIMDID, P (pattern of qPM/qPP/qPB1/qPB2, valid above KP).
- A description of the opponent `.bot (DupocBot k)` for floor 1.
- Use `tact_imp_conBelow` + `con_reduction_of` with a threshold above KP instead of `hinge_con_reduction`'s all-k instance equation.

## 5. Why no elementary decision exists here

- Hinge side: excluded for every hinge unless the Target fails (Theorem A). For the eleven EFQ hinges the two positive methods are provably inapplicable (Lemma B).
- For the four Henkin hinges Lemma B does not apply. But a uniform or Loeb finding would make the prudence sentence found for all large k, the positive side of the Target for all large k. The Loeb premise needs "box_k (prudence sentence)" inside T, which no cheap argument supplies.
- Engine side: "hinge not found" is, for every hinge, a lower bound on proofs of a true sentence that is at least as easy as Con. The only exact-budget tools (soundness chains, tau) produce no contradiction: every world listed is consistent with soundness, and tau does not act within a pair.

## Gap
No cell is decided. The exact point of failure, per method:

(i) Over-determination needs the guarded play to be the same on both branches of every undecided search. In all ten floors the play flips on at least one search whose guard is false-but-refutable or self-referential: P's inner or outer search against a probe, the partner's own search, or P's prudence search on an else-play. Lemma B shows this is structural for the eleven EFQ-type hinges.

(ii)/(iii) tau(PrudentBot) is not in the zoo, so tau never maps a floor's set of hinges to itself or to another ledger floor.

What remains is the constant-factor question itself. Every hinge found implies a short proof of Con; "not found" needs the Target, or a lower bound of the same kind.

Unverified parts of the by-products:
- Theorem A is a paper argument. The fixed-formula descriptions (Prudent as `me` against each opponent; `.bot (DupocBot k)` as opponent in Just x Prudent, where JustBot's k-dependent template is a known obstruction for Just's own guard, though not needed for the prudence guard) were not compiled.
- Lemma B uses Goedel II for TAct with the LenBoxUnbounded predicate (standard; I did not check it is mechanized).
- The two-way reduction for Prudent x EBot assumes a model-uniform form of the Prudent x .bot MirrorBot Loeb cell.
- For the four Henkin hinges, impossibility of a Loeb or uniform finding is NOT proved; only that it would imply the positive side of the Target for all large k.

## Ideas tried
- **Over-determination (i) on each hinge: write the guarded play as a function of the verdicts of every search not settled uniformly, in an arbitrary model of TAct.** — Fails for all ten. Each play flips on some search. The only partial over-determination is in Prudent x EBot: EBot's C does not depend on Prudent's inner search against botCB (rungs 2 and 3 both end in C), but it does depend on Prudent's outer search against botDB.
- **All-then test: evaluate each hinge sentence in the world where every search is found. False there is necessary for the hinge to force an unfound search (EFQ-type).** — Eleven hinges are EFQ-type: G and A of Guardian x P; A and W of Wary x P; Cu and A of Cupod x P; Dd and A of DIMDID x P; A of P x EBot. Four are true in that world (Henkin-type): A of P x Dupoc, P x P, CIMCIC x P and J of Just x P.
- **Lemma B: an EFQ-type hinge cannot be proved uniformly, and no LoebSound family can contain it (a model of PA + not Con(TAct), plus exFalso_list_V).** — Proved on paper modulo Goedel II for TAct. Explains why Cupod x OBot was findable and these are not.
- **Self-duality (ii) and transposition (iii): compute the tau-images of Prudent, Just, Guardian, Wary, EBot and look for a ledger partner.** — None exists: tau(PrudentBot) is not a zoo bot. Only the trivial identification Cupod x Prudent = Prudent x Cupod.
- **Exact-budget soundness chains (found, then true, then a play, then another search found or not found at the same k) to exclude a world.** — Gives implications only: the hinge of P x Dupoc, P x P, CIMCIC x P, Just x P each implies the prudence guard found. One sharpening: in CIMCIC x Prudent, A found implies the prudence guard found, so the (C,D) sub-branch of dich_CIMCIC_vs_PrudentBot is impossible. No world of any floor is otherwise excluded.
- **Goedel-sentence argument on CIMCIC x Prudent: the prudence sentence 'CIMCIC plays D vs botDB' is CIMCIC's bounded Goedel sentence in another frame.** — Yields only 'not provable within k minus O(|k|^2)'; the conversion between the two frames costs a cut. This is dead idea 1; the window (k - polylog, k] stays open.
- **Loeb for the three-world cells (Wary/Cupod/DIMDID/Guardian x Prudent): try the families a, w, a-and-not-w, and so on.** — Every candidate premise needs 'not box_k (false sentence)', a consistency statement. Lemma B confirms no family works. The unbounded GL fixed point is Con on both sides, i.e. the engine world.
- **Mutual Loeb for the Henkin cells with the prudence fact as side hypothesis (P x Dupoc, P x P).** — The premise needs 'box_k (prudence sentence)' inside T. Obtaining it from an actual proof costs a verification (degree 16), far above k. Not available; not refuted either.
- **Reduce every hinge of the ten floors to bounded consistency with the existing generic lemma hinge_con_reduction.** — Works on paper for all hinges (EFQ ones directly, Henkin ones after the soundness chain). Gives the conditional theorem: NoShortCon implies the ten engine-side values. P x Dupoc and CIMCIC x Prudent need only existing definitions (qPiS, qDuB1, qCiB1).
- **Two-way reduction for Prudent x EBot (hinge equivalent to 'Prudent's outer guard against botDB is not found').** — Sketch only; needs a model-uniform version of the Prudent x .bot MirrorBot Loeb cell.

## Next step
Mechanize the reductions and add ten theorems `noShortCon_<L>_vs_<R>` to Outcome/NoShortCon.lean, so the Target covers 19 floors. Start with Prudent x Dupoc and CIMCIC x Prudent: hinge, then prudence guard found by the chain already inside the dich_ proofs, then `tact_imp_conBelow` + `con_reduction_of` on `qPiS gDu 0` with [qDuB1, swap qDuB1] and on `qPiS (gI .C) 0` with [qCiB1, swap qCiB1]. Independently, record the all-then test and Lemma B as the criterion that screens any remaining floor before looking for an elementary decision.

## Referees
