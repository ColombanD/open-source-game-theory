import ArithS.Cells.CIMCIC
import ArithS.Cells.Common.Bots
import ArithS.Cells.Common.Families
import ArithS.Cells.Common.Khat
import ArithS.Cells.Common.Probers
import ArithS.Cells.Common.Syntax
import ArithS.Cells.Common.Templates
import ArithS.Cells.DIMCID
import ArithS.Cells.DimcidFlips
import ArithS.Cells.DupocEngine
import ArithS.Cells.Transposition
import ArithS.Cells.DimcidEngine
import ArithS.Cells.CimcicEngine
import ArithS.Cells.JustEngine
import ArithS.Cells.CupodTrollEngine
import ArithS.Cells.DupocTrollBot
import ArithS.Cells.DupocTrollPrudent
import ArithS.Cells.DimdidTroll
import ArithS.Cells.Dimdid
import ArithS.Cells.FlipCells
import ArithS.Cells.FloorDichotomy
import ArithS.Cells.CupodOBot
import ArithS.Cells.FloorReductions
import ArithS.Cells.SelfDual
import ArithS.Cells.TrollReduction
import ArithS.Cells.ConReduction
import ArithS.Cells.NestedReduction
import ArithS.Cells.OffLadderReductions
import ArithS.Cells.DupocDouble
import ArithS.Cells.TwoBudget
import ArithS.Cells.DupocTwoBudget
import ArithS.Cells.WideBudget
import ArithS.Cells.DupocWideBudget
import ArithS.Cells.DupocRegimes
import ArithS.Cells.DupocCupodRegimes
import ArithS.Cells.GuardLength
import ArithS.Cells.DupocCupodFar
import ArithS.Cells.DupocCupodReduction
import ArithS.Cells.QuadCompare
import ArithS.Cells.QuadLength
import ArithS.Cells.CubeBudget
import ArithS.Cells.DupocCubeBudget
import ArithS.Cells.SquareBudget
import ArithS.Cells.DupocSquareBudget
import ArithS.Cells.ReflKit
import ArithS.Cells.ReflFamily
import ArithS.Cells.ReflBudget
import ArithS.Cells.FloorVerdicts
import ArithS.Cells.JustSlot
import ArithS.Cells.KhatCells
import ArithS.Cells.PositiveCells
import ArithS.Cells.PrudentLoose
import ArithS.Cells.PrudentMirror
import ArithS.Cells.RedCellEngine
import ArithS.Cells.SearchFree
import ArithS.Cells.SoundnessCells
import ArithS.Outcome.Matrix.CIMCIC
import ArithS.Outcome.Matrix.CooperateBot
import ArithS.Outcome.Matrix.CupodBot
import ArithS.Outcome.Matrix.CupodTrollBot
import ArithS.Outcome.Matrix.DBot
import ArithS.Outcome.Matrix.DIMCID
import ArithS.Outcome.Matrix.DIMDID
import ArithS.Outcome.Matrix.DefectBot
import ArithS.Outcome.Matrix.DupocBot
import ArithS.Outcome.Matrix.DupocTrollBot
import ArithS.Outcome.Matrix.EBot
import ArithS.Outcome.Matrix.GuardianBot
import ArithS.Outcome.Matrix.JustBot
import ArithS.Outcome.Matrix.MirrorBot
import ArithS.Outcome.Matrix.OBot
import ArithS.Outcome.Matrix.PrudentBot
import ArithS.Outcome.Matrix.TitForTatBot
import ArithS.Outcome.Matrix.WaryBot
import ArithS.Outcome.Spec
import ArithS.Outcome.Attr
import ArithS.Outcome.Floor
import ArithS.Outcome.Floors
import ArithS.Outcome.Lint
import ArithS.Outcome.NoShortCon
import ArithS.Outcome.NoShortConBand
import ArithS.Outcome.ShortReflection
import ArithS.Outcome.Staggered
import ArithS.Tau.Spec
import ArithS.Tau.Attr
import ArithS.Tau.Columns
import ArithS.Tau.Described
import ArithS.Tau.Quine
import ArithS.Tau.ClosedProbe
import ArithS.Tau.Watch
import ArithS.Tau.Stored
import ArithS.Tau.ClosedWatch
import ArithS.Tau.Watch2
import ArithS.Tau.ClosedWatch2
import ArithS.Tau.Watch3
import ArithS.Tau.ClosedWatch3
import ArithS.Tau.NeverFitsSys
import ArithS.Tau.NeverFits
import ArithS.Tau.Lint
import ArithS.Tau.Rows.Coop
import ArithS.Tau.Rows.Defect
import ArithS.Tau.Rows.TftSim
import ArithS.Tau.Rows.DBot
import ArithS.Tau.Rows.OBot
import ArithS.Tau.Rows.CupodTroll
import ArithS.Tau.Rows.EBot
import ArithS.Tau.Rows.Dupoc
import ArithS.Tau.Rows.Cupod
import ArithS.Tau.Rows.CIMCIC
import ArithS.Tau.Rows.DIMCID
import ArithS.Tau.Rows.Prudent
import ArithS.Tau.Rows.MaxConfidence
import ArithS.Tau.Rows.MinConfidence
import ArithS.Tau.Entangled.Base
import ArithS.Tau.Entangled.Order
import ArithS.Tau.Entangled.Tower
import ArithS.Tau.Entangled.Family
import ArithS.Tau.Entangled.Loeb
import ArithS.Tau.Entangled.Congr
import ArithS.Tau.Entangled.Dimcid
import ArithS.Tau.Entangled.DupocDupoc
import ArithS.Tau.Entangled.DimcidDupoc
import ArithS.Tau.Entangled.DimcidCupod
import ArithS.Tau.Entangled.DimcidCimcic
import ArithS.Tau.Entangled.DupocCimcic
import ArithS.Tau.Entangled.DupocPrudent
import ArithS.Tau.Entangled.CupodPrudent
import ArithS.Tau.Entangled.CimcicPrudent
import ArithS.Tau.Entangled.CupodCimcic
import ArithS.Tau.Entangled.DupocCupod
import ArithS.Tau.Entangled.Mirror
import ArithS.Tau.Entangled.EBotPrudent
import ArithS.Tau.Entangled.Generic
import ArithS.Tau.Entangled.DimcidPrudent
import ArithS.Tau.Entangled.DimdidSys
import ArithS.Tau.Dimdid
import ArithS.Tau.ClosedWatchDd
import ArithS.Tau.ClosedWatchCu
import ArithS.Tau.Rows.DupocTroll
import ArithS.Tau.Rows.Dimdid

/-!
# ArithS.Matrix — the results: every cell of PA-`S'` (`lake build ArithSMatrix`)

`Outcome/Matrix/<L>.lean` states the cells in the engine's vocabulary; `Cells/` carries the mathematics.

**Where a proof lives (the header rule of `Cells/`).** UNIFORM methods are filed BY METHOD — `SearchFree`
(transfer at the engine's fuel), `SoundnessCells` (a false guard is never found), `PositiveCells` and
`KhatCells` (a `TAct`-theorem's instance fits the budget), `FlipCells` (where `S'` contradicts the engine),
`FloorVerdicts`/`FloorDichotomy` (the floors). LÖB cells are filed BY BOT — `DupocMirror`, `JustBot`,
`JustSlot`, `CIMCIC`, `DIMCID`, `DimcidFlips`, `PrudentMirror`, `PrudentLoose` — because each needs its own
description layer and conjunction family; the re-runs of the hand-twin cells on the engine's own codes are
`DupocEngine`, `CimcicEngine`, `DimcidEngine`, `JustEngine`, `CupodTrollEngine` (every matrix cell is on
`progCode` since 2026-10-02). `Common/` holds what several files share (bot codes, templates,
probers, families, the `k̂`-chain); `Names` the deprecated aliases. Theorem heads name the method
(`sf_`, `snd_`, `pos_`, `khat_`, `loeb_`, `floor_`, `dich_`); the cell name is the `outcome_` one.

Imports the core, frozen and Löb tiers; of `Necessitation/` only `Package` and `ClosedNec`
(`scripts/check_tiers.py`).
-/
