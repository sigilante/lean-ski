import Lean
import Ski.Basic
import Ski.Fuel
import Ski.Trace
import Ski.Heap
import Ski.Air
import Ski.AirCheck
import Ski.HeapOpen
import Ski.AirOpen
import Ski.AirCheckOpen
import Ski.Inst
import Ski.SmallLemma
import Ski.AirJet
import Ski.JetTable
import Ski.JetPublic
import Ski.JetRun
import Ski.InstOpen
import Ski.ProbeTree
import Ski.AirProbe
import Ski.Witness
import Ski.WitnessExamples
import Ski.Compose
import Ski.ComposeExamples
import Ski.ComposeX
import Ski.ComposeXExamples
import Ski.ComposedX
import Ski.Chain
import Ski.ChainExamples
import Ski.DataJet
import Ski.BitArith
import Ski.ZK.Poseidon2SKI
import Ski.Circuit.P2Air
import Ski.P2Jet
import Ski.ComposedP
import Ski.Circuit.CompPFinal
import Ski.P2PreSound
import Ski.P2Commit
import Ski.P2Chain
import Ski.P2Complete
import Ski.P2Once
import Ski.DecJet
import Ski.ComposedDText
import Ski.DecPreSound
import Ski.DecInd
import Ski.DecTerm
import Ski.Circuit.CompDCompleteFinal
import Ski.Circuit.CompDCompleteDec
import Ski.Circuit.DecAir
import Ski.ZK.CompPHonest
import Ski.Circuit.CompPCompleteFinal
import Ski.ZK.CompP
import Ski.Composed
import Ski.Circuit.BaseSound
import Ski.Circuit.BaseComplete
import Ski.Circuit.Selectors
import Ski.Circuit.CompAir
import Ski.Circuit.CompFinal
import Ski.Circuit.CompComplete
import Ski.Circuit.WitAir
import Ski.Circuit.WitComplete
import Ski.Circuit.SudAir
import Ski.Circuit.SudSound
import Ski.Circuit.SudComplete
import Ski.Circuit.JetAir
import Ski.Circuit.CompJAir
import Ski.Circuit.CompJFinal
import Ski.Circuit.CompJComplete
import Ski.ZK.CompJ
import Ski.ZK.LogUpCJ
import Ski.ZK.MaskOOD
import Ski.ZK.MaskPCS
import Ski.ZK.PRG
import Ski.ZK.Reject
import Ski.ZK.Honest
import Ski.ZK.Heights
import Ski.ZK.MaskMulti
import Ski.ZK.MaskQuot
import Ski.ZK.MaskChunk
import Ski.ZK.MaskRand
import Ski.ZK.Fri
import Ski.ZK.MaskFri
import Ski.ZK.MaskGen
import Ski.ZK.MaskCom
import Ski.ZK.MaskRec
import Ski.ZK.MaskCoset
import Ski.ZK.MaskSplit
import Ski.ZK.MaskCis
import Ski.ZK.QuotPoly
import Ski.ZK.VanishPow
import Ski.ZK.QuotSat
import Ski.ZK.QuotFold
import Ski.ZK.QuotOpen
import Ski.ZK.QuotInst
import Ski.ZK.QuotP3
import Ski.ZK.QuotBase
import Ski.ZK.QuotTwo
import Ski.ZK.LogUpAir
import Ski.ZK.LogUpBase
import Ski.ZK.HideP3
import Ski.ZK.HideWire
import Ski.ZK.BbGroup
import Ski.ZK.SudRun
import Ski.ZK.SudInst
import Ski.ZK.WitRun
import Ski.ZK.WitInst
import Ski.ZK.CompRunSat
import Ski.ZK.CompInst
import Ski.ZK.PreOpen
import Ski.ZK.Interleave
import Ski.ZK.FSZK
import Ski.ZK.FSInst
import Ski.ZK.FSOpen
import Ski.ZK.FSOpenFri
import Ski.ZK.FSOpenInst
import Ski.ZK.FSRounds
import Ski.ZK.FSRound2
import Ski.ZK.FSRound2Inst
import Ski.ZK.FSOpen2
import Ski.ZK.FSOpenFri2
import Ski.ZK.FSOpen2Inst
import Ski.ZK.FSOpen2Inst2
import Ski.ZK.FSRounds3
import Ski.ZK.FSOpen3
import Ski.ZK.FSOpen3Inst
import Ski.ZK.FSQuery
import Ski.ZK.FSQueryInst
import Ski.ZK.FSMulti
import Ski.ZK.FSMultiInst
import Ski.ZK.ROMHide
import Ski.ZK.ROMRounds
import Ski.ZK.ROMInst
import Ski.ZK.ROMMulti
import Ski.ZK.FSQueryAbs
import Ski.ZK.ROMFamily
import Ski.ZK.ROMMerkle
import Ski.ZK.ROMMerkleOpen
import Ski.ZK.ROMWitness
import Ski.ZK.ROMMerkle4
import Ski.ZK.ROMMerkleColl
import Ski.ZK.FSOpenA
import Ski.ZK.FSQueryA
import Ski.ZK.ROMInstMC
import Ski.ZK.FSQueryAbsA
import Ski.ZK.ROMFamilyMC
import Ski.ZK.ROMMerkleRowsP
import Ski.ZK.ROMMerkleIdxC
import Ski.ZK.CompJInst
import Ski.ZK.CompJHiding
import Ski.ZK.FSQueryJ
import Ski.ZK.FSQueryJA
import Ski.ZK.ROMInstMCJ
import Ski.ZK.ROMMerkleIdxCJ
import Ski.ZK.BbGroupD
import Ski.ZK.CompPInst
import Ski.ZK.CompPHiding
import Ski.ZK.FSQueryP
import Ski.ZK.ROMInstMCP
import Ski.ZK.ROMMerkleIdxCP
import Ski.P2Twice
import Ski.ZK.ROMInstM
import Ski.ZK.ROMFamilyM
import Ski.ZK.ROMMerkleRows
import Ski.ZK.ROMMerkleIdx
import Ski.ZK.ROMAbort
import Ski.ZK.ROMFSRead
import Ski.ZK.ROMFSRead2
import Ski.ZK.ROMFSRead4
import Ski.ZK.FSQueryT
import Ski.ZK.ROMInstT
import Ski.ZK.FSQueryQ
import Ski.ZK.ROMInstQ
import Ski.ZK.FSMultiT
import Ski.ZK.FSMultiReads
import Ski.ZK.FSMultiQueries
import Ski.ZK.FSMultiInterleave
import Ski.ZK.FSMultiViews
import Ski.ZK.FSMultiOpen
import Ski.ZK.FSMultiStop
import Ski.ZK.FSMultiOpenRd
import Ski.ZK.FSMultiMix
import Ski.ZK.FSMultiMixSud
import Ski.ZK.FSMultiOpenROM
import Ski.ZK.FSMultiPost
import Ski.ZK.FSMultiAdapt
import Ski.ZK.SudDraws
import Ski.ZK.SudAdapt
import Ski.ZK.SudChallenger
import Ski.ZK.FriCommit
import Ski.ZK.SpongeSpread
import Ski.ZK.SpongeRandom
import Ski.ZK.SpongePerm
import Ski.ZK.SpongePermT
import Ski.ZK.SpongeIndex
import Ski.ZK.SpongeAvg
import Ski.ZK.SpongeMany
import Ski.ZK.SpongeLoad
import Ski.ZK.SpongeLoadL
import Ski.ZK.SpongeTree
import Ski.ZK.SpongeUnion
import Ski.ZK.FriProof
import Ski.ZK.SudEndToEnd
import Ski.ZK.WitCompEndToEnd
import Ski.ZK.JetEndToEnd
import Ski.ZK.SpongeAbsorb
import Ski.ZK.SpongeRoot
import Ski.ZK.SpongePrefix
import Ski.ZK.SpongeAlign
import Ski.ZK.SpongeSqueeze
import Ski.ZK.SpongeProgram
import Ski.ZK.SpongeProgramN
import Ski.ZK.SpongeRestate
import Ski.ZK.SpongeOOD
import Ski.ZK.SpongeDuplex
import Ski.ZK.SpongeDuplexFS
import Ski.ZK.SpongeDuplexSud
import Ski.ZK.AdaptDraws
import Ski.ZK.FSQueryAbsT
import Ski.ZK.FSQueryPowT
import Ski.ZK.ROMFamilyT
import Ski.ZK.FSQueryAbsQ
import Ski.ZK.ROMFamilyQ
import Ski.ComposeDist
import Ski.ZK.ComposeZK
import Ski.ZK.CompPSD
import Ski.ZK.HeightsJ
import Ski.ZK.CompRun
import Ski.ZK.CompRunEx
import Ski.ZK.FSRound
import Ski.ComposedJ
import Ski.Circuit.Flow
import Ski.Circuit.JetKind
import Ski.Circuit.JetSound
import Ski.Circuit.JetComplete
import Ski.Circuit.JetCore
import Ski.Circuit.ProbeAir
import Ski.Circuit.ProbeKind
import Ski.Circuit.ProbeSound
import Ski.Circuit.ProbeRows
import Ski.Circuit.ProbeComplete
import Ski.BoolProbe
import Ski.Statement
import Ski.Sudoku
import Ski.SudokuCheck
import Ski.Weak
import Ski.Lambda
import Ski.Quote
import Ski.Requote
import Ski.Unquote
import Ski.Ifix
import Ski.SelfInterp
import Ski.SelfInterpErr
import Ski.NoLift
import Ski.LiftBool
import Ski.Search
import Ski.CantorLift
import Ski.NatLift
import Ski.Coalgebra
import Ski.CantorTotal
import Ski.NatFan
import Ski.OracleFan
import Ski.Univ
import Ski.KleeneTree
import Ski.OracleBar
import Ski.Fan
import Ski.FanReverse
import Ski.HnfS
import Ski.HnfSound
import Ski.HnfDeath
import Ski.HnfProd
import Ski.HnfB0
import Ski.HnfQ5
import Ski.HnfCertFinal
import Ski.TopTermMain
import Ski.HeadRec
import Ski.HeadRecF
import Ski.InfSN
import Ski.InfProd
import Ski.WordProblem
import Ski.SmallJoin
import Ski.D2
import Ski.Graph
import Ski.RWMem
import Ski.GraphMem
import Ski.Open
import Ski.Abs
import Ski.Transfer
import Ski.Realize
import Ski.Tait
import Ski.Stratum
import Ski.Stratum2
import Ski.Stratum2C
import Ski.BridgeA
import Ski.Stratum3
import Ski.Sigma
import Ski.Census
import Ski.Outcome
import Ski.Bridge
import Ski.Cost
import Ski.CostAdd
import Ski.Compile
import Ski.Front
import Ski.Check
import Ski.TypeCheck
import Ski.Source
import Ski.Kernel
import Ski.Laws
import Ski.Programs
import Ski.Simulation
import Ski.SourceEval
import Ski.SourceJoy
import Ski.SourceRun
import Ski.Adequacy
import Ski.SourceTables
import Ski.Scott
import Ski.Words
import Ski.Decode
import Ski.Leaf
import Ski.Composition
import Ski.Apply
import Ski.Converse
import Ski.Total
import Ski.Corpus
import Ski.Table
import Ski.Examples
import Ski.ZK.Circuits
import Ski.ZK.Generic
import Ski.ZK.Abort
import Ski.Circuit.CompPred
import Ski.Entropy
import Ski.Door
import Ski.ZK.Transcript
import Ski.ZK.Tree
import Ski.ZK.TranscriptN
import Ski.ZK.Poseidon2Grain
import Ski.ZK.Poseidon2Generic
import Ski.ZK.Poseidon2Inv
import Ski.ZK.Blocks
import Ski.Circuit.SendsFast
import Ski.Circuit.JetCntFast
import Ski.Circuit.CpuFast
import Ski.Circuit.TraceCheck
import Ski.BExp
import Ski.Phi
import Ski.PsiSkel
import Ski.GCertSound
import Ski.Conv
import Ski.Full
import Ski.TowerFin
import Ski.Tower
import Ski.Ncfp
import Ski.NcfpTheta
import Ski.NcfpLeafless
import Ski.NcfpN
import Ski.NcfpN2
import Ski.NcfpDepth2
import Ski.NcfpScheme
import Ski.NcfpThree
import Ski.NcfpXplus
import Ski.NcfpN12
import Ski.NcfpPlain
import Ski.NcfpC
import Ski.Lock1Tables
import Ski.Congruence
import Ski.FFBlock
import Ski.NoImp
import Ski.PureSBasics
import Ski.SmallestDivergent
import Ski.FireSkip
import Ski.ParityReader
import Ski.ParitySwitch
import Ski.ParityLoad
import Ski.ParityStack
import Ski.Fold
import Ski.Unit
import Ski.TransferLoop
import Ski.NoLetter
import Ski.Successor
import Ski.AddrStack
import Ski.SteeredLoop
import Ski.Race
import Ski.Divide
import Ski.HeadTypes
import Ski.SlotToll
import Ski.Forget
import Ski.SelfCount
import Ski.DoubleLetter
import Ski.RaceRound
import Ski.OpenLetter
import Ski.SelfWrite
import Ski.Travel
import Ski.OneStack
import Ski.Register
import Ski.EvenOdd
import Ski.RegisterReads
import Ski.ReturnBase
import Ski.RightRank
import Ski.BranchReturn
import Ski.TwoSides
import Ski.OwnRacer
import Ski.OneUnknown
import Ski.Nesting
import Ski.SelfStop
import Ski.CodedLetter
import Ski.SameCopy
import Ski.PushPop
import Ski.OldestFirst
import Ski.ReadReturn
import Ski.Launch
import Ski.TruePop
import Ski.StackStop
import Ski.StackTable
import Ski.TableStrength
import Ski.StateRead
import Ski.OneStackCollatz
import Ski.MuPair
import Ski.FirstReader
import Ski.LastingPair
import Ski.EndOfPass
import Ski.CarriedNumber
import Ski.ReusedLoop
import Ski.TwoStateLoop
import Ski.Subtract
import Ski.CounterTransfer
import Ski.TakeUnits
import Ski.PausedCounter
import Ski.NoFlip
import Ski.MonoRank
import Ski.GrowthWall
import Ski.EntryCalc
import Ski.UnitShapes
import Ski.UnitMaker
import Ski.NoUnitSharp
import Ski.UpDown
import Ski.WalkExit
import Ski.UpThenDown
import Ski.ReRead
import Ski.ReRead2
import Ski.ReReadText
import Ski.WriteLaw
import Ski.GateLaw
import Ski.KeepWalk
import Ski.OrderLaw
import Ski.WalkWrite
import Ski.JoinLoop
import Ski.JoinText
import Ski.ReaderCompare
import Ski.WriteCompare
import Ski.MoveParts
import Ski.MoveLoop
import Ski.StallLaw
import Ski.FirstArrival
import Ski.MoveStep
import Ski.MoveData
import Ski.TriDec
import Ski.FetchLoop
import Ski.Adjacency
import Ski.ReturnLaw
import Ski.ArrNotRegular
import Ski.SpineLift
import Ski.Rebase
import Ski.SlotLaw
import Ski.SlotRound
import Ski.SlotParts
import Ski.Predecessor
import Ski.Taint
import Ski.NoWriter
import Ski.FreeRound
import Ski.NoQuine
import Ski.FirstTouch
import Ski.PassiveNoGo
import Ski.CopyRegress
import Ski.Koopman
import Ski.Eden
import Ski.PackageBody
import Ski.SpineQueue
import Ski.ForLoop
import Ski.WordReader
import Ski.SelectorReader
import Ski.WordLoop
import Ski.Token
import Ski.ArrivalTime
import Ski.SweepTypes
import Ski.TokenLaws
import Ski.BorrowCounter
import Ski.CompactCounter
import Ski.FirstCall
import Ski.Routes
import Ski.Seal
import Ski.SealClosed
import Ski.SealLayouts
import Ski.TwoStones
import Ski.TwoMark
import Ski.OneStone
import Ski.CcHalve
import Ski.ValueLaw
import Ski.Firing
import Ski.RoundCert
import Ski.PeriodicCerts
import Ski.SpineStream
import Ski.PeriodicLabel
import Ski.PeriodicLabels
import Ski.StateCounter
import Ski.Halve
import Ski.Handover
import Ski.NoGrowth
import Ski.Invisible
import Ski.Horizon
import Ski.Trail
import Ski.WriteOnlyMono
import Ski.BareLookahead
import Ski.BareShift
import Ski.BareSubst
import Ski.Routing
import Ski.ColourOrd
import Ski.PrefixThm
import Ski.Opaque
import Ski.FinBT
import Ski.SimGroup
import Ski.SimFront
import Ski.Univwild
import Ski.FireSemidec
import Ski.MultiCert
import Ski.LinearCerts
import Ski.MultiCounter
import Ski.TwinLaw
import Ski.PassengerTouch
import Ski.OrbitAlg
import Ski.OrbitNest
import Ski.OrbitImage
import Ski.OrbitLaw
import Ski.OrbitArith
import Ski.OrbitPrim
import Ski.OrbitHeis
import Ski.DupCert
import Ski.NoDec
import Ski.NoDec2
import Ski.NoDec3
import Ski.NoDec4
import Ski.OrbitCouple
import Ski.OrbitNestS
import Ski.OrbitClosed
import Ski.KControl
import Ski.EndlessBridge
import Ski.ProtectedTower
import Ski.RaceForget
import Ski.FreeInput
import Ski.UnitLaw
import Ski.UnitProtocol
import Ski.SpecBound
import Ski.RoutingQ
import Ski.RoutingLaw
import Ski.FifthArg
import Ski.FifthGoal
import Ski.InputBlind
import Ski.OneLoop
import Ski.SelfCall
import Ski.Dilemma
import Ski.Gluing
import Ski.Horn
import Ski.GluingK
import Ski.CBlockLaw
import Ski.CBlockLaw2
import Ski.DriverPiece
import Ski.BlockShape
import Ski.FrontHeight
import Ski.CrossItem
import Ski.OrbitJordan
import Ski.OrbitTimes
import Ski.DriverValid
import Ski.GainDup
import Ski.Conserve
import Ski.CoupledDesign
import Ski.GainTwin
import Ski.ClassTwoK
import Ski.DriverSig
import Ski.ZAbsorber
import Ski.Arrival
import Ski.SecondArg
import Ski.GapB
import Ski.InverseTable
import Ski.Ledger
import Ski.UntouchedSuffix
import Ski.ReadBranchReturn
import Ski.LawTwo
import Ski.NonDriverHead
import Ski.BadWindow
import Ski.LeakReach
import Ski.RestTidy
import Ski.LeakDescent
import Ski.LetterCell
import Ski.TapeCell
import Ski.LeakLift
import Ski.ClosedFree
import Ski.DriftOne
import Ski.GaugeDrift
import Ski.WrapRest
import Ski.TapeHead
import Ski.ChainGate
import Ski.RenewCell
import Ski.Alternation
import Ski.Interleave
import Ski.TagAfter
import Ski.HeadPersist
import Ski.LaterRead
import Ski.LoopBody
import Ski.VaryTest
import Ski.ReLoop
import Ski.TwoCalls
import Ski.ShiftLaw
import Ski.OuterLists
import Ski.RowFour
import Ski.ReloadBase
import Ski.ReloadRun
import Ski.ReloadFix
import Ski.ReloadKeep
import Ski.NoInstall
import Ski.ReloadFamily
import Ski.Installer
import Ski.NoInstaller
import Ski.NoInstallerLate
import Ski.GapInstall
import Ski.NoInstallerAll
import Ski.ClosureV
import Ski.ClosureRoute
import Ski.ClosureGrammar
import Ski.NestedLaw
import Ski.MidOK
import Ski.ChainReg
import Ski.TrapModel
import Ski.TrapModelAll
import Ski.RFed
import Ski.ConstClock
import Ski.RTail
import Ski.B1Spec
import Ski.LayerShape
import Ski.TowerFreeze
import Ski.StoredMaterial
import Ski.NoSelfRebuild
import Ski.LoopContract
import Ski.LazyHolder
import Ski.SpineOrder
import Ski.BareAdjacency
import Ski.Step2Reload
import Ski.PureSObstructions
import Ski.RouterCost
import Ski.VisitorAdjacency
import Ski.RouterEscape
import Ski.RouterHead
import Ski.RouterFirstArg
import Ski.RouterProvenance
import Ski.ActiveGrow
import Ski.ThirdArgObstruction
import Ski.FireDecidable
import Ski.FireUnbounded
import Ski.PointwiseFixedPoint
import Ski.A6Frontier
import Ski.A6Close
import Ski.TwoStoreObstruction
import Ski.ChurchObstruction
import Ski.WeakNormBlocks
import Ski.ActiveScalingObstruction
import Ski.FireTwoState
import Ski.FireTwoStateComplete
import Ski.FireGlobal
import Ski.FireNonCollapsing
import Ski.FireSubgrammar
import Ski.FireCertComplete
import Ski.FireTwoState27
import Ski.FireStep3
import Ski.Step2Count
import Ski.A2Parts
import Ski.Step2Calls
import Ski.FireXnorShield
import Ski.A6Walls
import Ski.SDynamics
import Ski.ClassicOpen
import Ski.WeakBases
import Ski.CubeInterior
import Ski.SI3Decidability
import Ski.HelperComplete
import Ski.SDynamicsMin
import Ski.SINoCompose
import Ski.ChurchFloor
import Ski.HelperTable
import Ski.BConfluence
import Ski.ConvUpgrade
import Ski.FullTable
import Ski.TypedTable
import Ski.TypedWeight
import Ski.TypedLogic
import Ski.KTable
import Ski.KNeg
import Ski.KTab
import Ski.KTyped
import Ski.KInter
import Ski.KJK
import Ski.A6Close2
import Ski.SDynamicsGrowth
import Ski.SpineConsecutive
import Ski.A6Wall2Diag
import Ski.SDynamicsSharp
import Ski.ClassicOpen2
import Ski.A6Wrap
import Ski.WordProblemBot
import Ski.CtNine
import Ski.SDynamicsSuper
import Ski.SI4HnfIndex
import Ski.ChurchFloorMany
import Ski.HnfIndexS
import Ski.WordProblemBot10
import Ski.CtTen
import Ski.SDynamicsAtlas8
import Ski.SI5HnfIndex
import Ski.SDynamicsHighGrowth
import Ski.SI6Power
import Ski.SI3Raise
import Ski.JumpW8
import Ski.JumpE9
import Ski.JumpWm
import Ski.JumpAtlasB
import Ski.JumpAtlasC
import Ski.A6Wall2Close
import Ski.A6W30Close
import Ski.LamIBasis
import Ski.ChurchFloorAny
import Ski.LamIFpBohm
import Ski.LamIConservation
import Ski.CubeReify
import Ski.SFReify
import Ski.A6B14Wall3
import Ski.SFConfluence
import Ski.QuoteTwo
import Ski.SI7InfIndex
import Ski.SFBasis
import Ski.A6Wall3

/-!
# The audit manifest — build-enforced

Adopted from `lean-nock`.  Every name below is cited or citable, so it is
API; a rename fails elaboration.  Every footprint is checked at `lake
build`: a theorem whose axioms grow past `{propext, Quot.sound}`, or a
`sorry` (`sorryAx`), fails the build.  There is no `native_decide` and no
runtime bridge in this repository yet; when a bridge to Avon arrives it
gets its own quarantined allow-list, as `Nock/RuntimeBridge.lean` does.
-/

open Lean Elab Command

namespace Ski.Audit

/-- Lean 4's standard foundations.  Nothing here may exceed this. -/
def allowed : List Name := [``propext, ``Quot.sound]

private def auditAgainst (allowed : List Name) (ids : Array Ident) : CommandElabM Unit := do
  for id in ids do
  let n ← liftCoreM <| realizeGlobalConstNoOverload id
  let axs ← liftCoreM <| collectAxioms n
  let bad := axs.filter (fun a => !allowed.contains a)
  unless bad.isEmpty do
  throwError
  "AUDIT FAILURE for {n}\n \
  disallowed axioms: {bad.toList}\n \
  full footprint: {axs.toList}\n \
  allowed here: {allowed}\n\
  If this is an intended change, update Ski/Audit.lean deliberately — \
  do not widen the allow-list to make a build pass."

/-- Fails the build unless every named constant's axiom footprint is contained
    in `{propext, Quot.sound}`.  Also catches `sorryAx`. -/
elab "#audit_clean " ids:ident+ : command => auditAgainst allowed ids

end Ski.Audit

open Ski.Audit

-- L0: the calculus
#audit_clean Whnf.no_step Step.det progress Steps.single Steps.trans Steps.left
  steps_whnf_det Eval.deterministic

-- L0: the fuel interpreter agrees with the relation
#audit_clean step?_none step?_sound step?_complete step?_iff whnf_iff_step?_none iter_sound
  evalF_sound evalF_mono evalF_complete diverges_iff_fuel runF_evalF

-- L1: trace certificates
#audit_clean certified_sound certified_complete traceF_certified
  padStep_of_some padStep_of_none certifiedPad_stutter evalF_pad pad_of_evalF
  certified_pad_iff certifiedPad_sound certifiedPad_unique evalF_of_runF certified_pad_budgets

-- Weak reduction: standardization, normalization transfer, confluence
#audit_clean WSteps.single WSteps.trans WSteps.left WSteps.right WSteps.app Step.weak Steps.weak
  Par.refl WStep.par Par.wsteps ParI.par
  par_split parI_step par_step par_steps standardization
  ParIs.wsteps wsteps_split ParI.whnf ParIs.whnf eval_back diverges_of_wsteps
  par_dev Pars.trans WSteps.pars Pars.wsteps par_strip pars_confluent church_rosser
  par_step_le Par.whnf

-- The Scott constructors, as compiled
#audit_clean Scott.Zero_elim Scott.Suc_elim Scott.Num_elim Scott.Quot_elim
  Scott.Empty_elim Scott.Push_elim Scott.QCons_elim Scott.QUnit_elim Scott.QThen_elim
  Scott.RVal_elim Scott.RErr_elim Scott.RTime_elim
  Scott.Zero_oelim Scott.Suc_oelim Scott.Num_oelim Scott.Quot_oelim Scott.Empty_oelim
  Scott.Push_oelim Scott.QCons_oelim Scott.QUnit_oelim Scott.QThen_oelim Scott.RVal_oelim
  Scott.RErr_oelim Scott.RTime_oelim

-- Canonicity: the pasted word terms against the corpus compilation
#audit_clean canon_wDup canon_wSwap canon_wPop canon_wDip canon_wDo canon_wIfz
  canon_wLit canon_wQuote canon_wAdd canon_add canon_seq canon_idW canon_applyU_differs
  canon_wQcons_differs canon_wCat_differs canon_wUnit_differs

-- Open terms: head reduction, substitution, closing, symbolic runs, the split
#audit_clean OSteps.single OSteps.trans OSteps.left ONeutral.no_step
  OStep.no_S2 OStep.no_K1 OStep.no_I OStep.det osteps_neutral_det
  fresh_toO fresh_exists OStep.subst OSteps.subst subst_agree
  OStep.close OSteps.close close_toO toO_close close_appO subst_appO shiftAt_at subst_shiftAt
  ostep?_sound oiter_sound
  OWSteps.trans OWSteps.left OWSteps.right OWSteps.app OWSteps.appO OStep.weak OSteps.weak
  WStep.toO WSteps.toO OWStep.occ Fresh.of_owsteps
  OPar.refl OWStep.par OPar.wsteps OParI.par opar_split oparI_step opar_step opar_steps
  owsteps_split OParIs.var0 OParIs.var1 OParIs.var2 owsteps_var0 owsteps_var1 owsteps_var2

-- Bracket abstraction (G2): skijack's four rules, β, and fidelity to skijack's terms
#audit_clean mem_var mem_app OTerm.mem_of_occ OTerm.not_occ mem_toO single_self single_ne
  subst_var subst_single_of_not_mem abs_var abs_app abs_of_not_mem abs_beta abs_beta_head
  mem_subst_single subst_eq_var_iff abs_subst absN_subst OWSteps.appL absN_beta
  OWStep.subst OWSteps.subst OWStep.close OWSteps.close close_agree occ_abs single_var
  abs_beta_subst absN_beta_subst WSteps.appT appT_append close_appL abs_beta_close
  absN_beta_close updC_self overrideC_self overrideC_append
  absO_eq mem_abs OTerm.mem_vars absNV_eq absNF_eq wrapLiftF_eq compF_eq compLamF_eq
  compDefF_eq compRecF_eq ctorOF_eq
  Scott.Zero_abs Scott.Suc_abs Scott.Num_abs Scott.Quot_abs Scott.Empty_abs Scott.Push_abs Scott.QCons_abs Scott.QUnit_abs Scott.QThen_abs Scott.RVal_abs Scott.RErr_abs Scott.RTime_abs
  CorpusTable.Q1_abs CorpusTable.Q2_abs CorpusTable.QCons_abs CorpusTable.QUnit_abs CorpusTable.QThen_abs LoopTable.Q1_abs LoopTable.QCons_abs LoopTable.QUnit_abs LoopTable.QThen_abs
  SumTable.Q1_abs SumTable.Q2_abs SumTable.Q3_abs SumTable.Q4_abs SumTable.Q5_abs
  SumTable.QCons_abs SumTable.QUnit_abs SumTable.QThen_abs

-- The kernel's source, compiled (G3): read from the text skijack compiled by the front end,
-- which agrees with skijack on every term; skijack's compilation modeled, pinned to its terms
#audit_clean Front.refuses_incomplete Front.refuses_mixed Front.refuses_repeated
  Front.lowers_in_declaration_order kernel_agrees kernel_formals kernel_wUnit kernel_wQcons kernel_wCat kernel_applyU
  KernelSrc.wUnit_def KernelSrc.wQcons_def KernelSrc.wCat_def KernelSrc.armCons_def
  KernelSrc.armUnit_def KernelSrc.armThen_def
  NoQuot.front_agrees CorpusTable.front_agrees LoopTable.front_agrees SumTable.front_agrees
  wPop_compiles wDup_compiles wSwap_compiles wDip_compiles wDo_compiles wIfz_compiles
  wLit_compiles wQuote_compiles wAdd_compiles add_compiles seq_compiles idW_compiles
  wQcons0_compiles wCat0_compiles wUnit0_compiles NoQuot.table_QCons NoQuot.table_QUnit
  NoQuot.table_QThen NoQuot.table_wQcons NoQuot.table_wCat NoQuot.table_wUnit
  NoQuot.table_applyU CorpusTable.table_Qs0 CorpusTable.table_Qs1 CorpusTable.table_QCons
  CorpusTable.table_QUnit CorpusTable.table_QThen CorpusTable.table_wQcons
  CorpusTable.table_wCat CorpusTable.table_wUnit CorpusTable.table_applyU
  CorpusTable.table_bodyT0 CorpusTable.table_bodyT1 LoopTable.table_Qs0
  LoopTable.table_QCons LoopTable.table_QUnit LoopTable.table_QThen LoopTable.table_wQcons
  LoopTable.table_wCat LoopTable.table_wUnit LoopTable.table_applyU LoopTable.table_bodyT0
  SumTable.table_Qs0 SumTable.table_Qs1 SumTable.table_Qs2 SumTable.table_Qs3 SumTable.table_Qs4
  SumTable.table_QCons SumTable.table_QUnit SumTable.table_QThen SumTable.table_wQcons
  SumTable.table_wCat SumTable.table_wUnit SumTable.table_applyU SumTable.table_bodyT0
  SumTable.table_bodyT1 SumTable.table_bodyT2 SumTable.table_bodyT3 SumTable.table_bodyT4

-- The decode relation: probing at fresh variables; substitution, closure under backward
-- weak reduction (G1b), the closed probes, constructors, encodings, functionality
#audit_clean probe_subst subst_end
  DecNatO.subst DecItemO.subst DecQuotO.subst DecStackO.subst DecodesO.subst
  DecNatO.of_owsteps DecItemO.of_owsteps DecQuotO.of_owsteps DecStackO.of_owsteps
  DecodesO.of_owsteps
  DecNat.of_wsteps DecItem.of_wsteps DecQuot.of_wsteps DecStack.of_wsteps Decodes.of_wsteps
  Steps.app2 Steps.app3 Steps.appF
  DecNat.of_steps DecItem.of_steps DecQuot.of_steps DecStack.of_steps Decodes.of_steps
  decodes_iff probe_close DecNatO.close DecItemO.close DecQuotO.close DecStackO.close
  DecNat.probe_zero DecNat.probe_succ DecItem.probe_num DecItem.probe_quot
  DecQuot.probe_stat DecQuot.probe_cons DecQuot.probe_unit DecQuot.probe_then
  DecStack.probe_nil DecStack.probe_cons Decodes.probe_val Decodes.probe_err
  steps_thunk1 steps_thunk2 owsteps_thunk1 owsteps_thunk2
  dec_zero dec_suc dec_num dec_quot dec_stat dec_qcons dec_qunit dec_qthen dec_empty dec_push
  dec_rval dec_rerr rtime_decodes_nothing
  encNat_dec encItem_dec encQuot_dec encStack_dec
  ONeutral.v1 ONeutral.v2
  DecNatO.functional DecItemO.functional DecQuotO.functional DecStackO.functional
  DecodesO.functional
  DecNat.functional DecItem.functional DecQuot.functional DecStack.functional
  Decodes.functional

-- Leaf contracts: shared steps, their weak forms, then per word its stages and leaves
#audit_clean Contract.of_steps Contract.of_wsteps eval_rval dec_rvalW contract_val contract_err
  stack_err stack_push item_num_err item_quot item_quot_err item_num nat_zero nat_succ
  contract_valW contract_errW stack_errW stack_pushW item_num_errW item_quotW
  wPop_stages leafD_pop leaf_pop
  dupD_push wDup_stages leafD_dup leaf_dup
  swapC_push swapT_push wSwap_stages leafD_swap leaf_swap
  leafD_unit leaf_unit leafD_cons leaf_cons leafD_cat leaf_cat
  wDip_stages cw_dip leafD_dip_run leafD_dip leaf_dip
  wDo_stages leafD_i_run leafD_i leaf_i
  litC_push quoteC_push wLit_run wQuote_run leafD_lit leafD_quote
  wIfz_stages leafD_ifz leaf_ifz

-- Class C: the compiled add, by fixpoint induction, and its word
#audit_clean add_self addB_unfold addSelf_step addF_stages addSelf_dec add_dec
  addC_push addN_num addT_tail wAdd_stages leafD_add leaf_add

-- Composition: the word table, compiled forms, the two schemas, the theorem
#audit_clean leaf_correct compiles_N idW_contract seq_stages seq_contract Csem_single
  composition composition_agree composition_enc apErr_sound

-- apply: the fixpoint, the relational semantics, Run, and the table's compiled applyU
#audit_clean fix_unfold fixB_unfold fixSelf_step fixSelf_inv
  apSoundR_empty apSoundR_only leafR_i leafR_dip leafR_ifz leafR composition_rel
  Run.word_cwR CwR.run Run.prog_csemR CsemR.run
  applySelf_cases run_sound applySelf_sound apply_sound composition_apply ApplyRel.det

-- The converse and the divergence biconditional
#audit_clean StepsN.steps Steps.counted StepsN.tail StepsN.after_step StepsN.tail_lt
  StepsN.par StepsN.wtail StepsN.wtail_lt
  Whnf.fn StepsN.app_left Converges.of_steps Converges.app_left Converges.app3_left
  StepsN.app3_left path_i path_dip path_ifz fixSelf_first fixSelf_rest
  word_complete_at prog_complete_at applySelf_soundR apply_complete_at apply_complete_all
  apply_complete apply_diverges applyU_claim
  composition_complete composition_diverges composition_exact

-- Without static quotations, nothing diverges
#audit_clean cw_ok apply_total_bound apply_total word_total program_total
  program_converges program_not_diverges

-- The laws for every table (G4): compiled source under β, the constructors, the words, apply
#audit_clean close_comp_ev compLam_body wrapLift_beta lam1_beta lam2_beta compDef1_beta
  appL_append subst_appL appO_eq override_append override_range ctor_beta
  Table.wUnit_stages Table.wQcons_stages Table.wCat_stages Table.kit_elim Table.kit_words
  Table.appF_agree Table.armsK_lt Table.armsK_n Table.armsK_n1 Table.armsK_n2 Table.appF_armsK
  Table.ev_arms Table.applySrc_ev Table.armCons_beta Table.armUnit_beta Table.armThen_beta
  Table.kit_applyU_unfold Table.kit_applyF_stages Table.encItem_eq Table.encQuot_eq
  Table.ev_wordSrc Table.ev_bodySrc Table.kit_body_compiles Table.kit_apply

-- The compiler simulates the source semantics: λ-lifted β, δ with Y for recursion, Scott
-- case; the fixedness of each compiled source; `wPop` on a push, from the source
#audit_clean Front.CSrc.occurs_resolve Front.CSrc.peel_resolve compLam_chain
  All2.length All2.append All2.split All2.getD Tr.apps Tr.apps_inv Tr.override Tr.junk tr_inst
  ycomb_step fixSelf_unroll getD_app_left getD_app_right map_getD_range overrideC_range
  ctor_close_beta Tr.unroll simulation simulation_steps lookup_some_mem fixed_of_check
  kernel_fixed corpus_fixed loop_fixed sum_fixed prog_wPop prog_Push prog_RVal genv_kernel
  wPop_source wPop_push

-- The front end's agreement check: what `agrees` establishes (the coverage itself, every
-- file checked against skijack, is the separate project coverage/)
#audit_clean Front.FEqn.compileF_eq Front.takeEntry_lookup
  Front.agreeEnv_lookup Front.agreeEnv_lookup_rev Front.agrees_termOf Front.agrees_termOf_rev
  Front.lookup_cons_self Front.lookup_cons_ne Front.agreeEnv_cons

-- skijack's checker: Stage A and Stage B, ported; where it passes the checked compilation
-- is the unchecked one (that it passes exactly where skijack's does is coverage/)
#audit_clean Front.checkedWith_of_pass Front.checkedWith_of_fail

-- L2: the write-once heap machine refines L1 contraction for contraction
#audit_clean Mach.get_append Mach.termAt_append Mach.termAt_mono Mach.stackAt_append
  Mach.stackAt_mono Mach.getElem?_concat Mach.termAt_cell Mach.stackAt_cell Mach.apps_cons
  Mach.step?_apps Mach.decode_eq Mach.decode_of Mach.length_concat Mach.mstep_none
  Mach.termAt_grow Mach.stackAt_grow Mach.mstep_some Mach.mrunC_sound Mach.mrunC_of_reach
  Mach.reach_of_evalF Mach.build_spec Mach.decode_load Mach.machine_eval Mach.machine_count
  Mach.mstep_append

-- The λ-calculus: substitution fusion, Church–Rosser by complete development, a sound
-- normalizer; and Proposition 3.1 of the metacircular paper: no combinator quotes live terms
#audit_clean Lam.ren_ren Lam.sub_ren Lam.ren_sub Lam.sub_sub Lam.sub_var Lam.sub_beta1
  Lam.ren_beta1 Lam.LPar.refl Lam.LStep.par Lam.LPar.steps Lam.LPar.sub Lam.LPar.dev
  Lam.lpar_diamond Lam.lpars_confluent Lam.lsteps_confluent Lam.LNormal.steps_eq
  Lam.normal_unique Lam.lstep?_sound Lam.lstep?_none Lam.lnf_sound
  tr_sub tr_ren tr_S tr_K tr_I tr_wstep tr_wsteps tr_SK no_quote_of_separated
  quote_separated no_quote

-- Part II's transfer lemmas: standardization (qualitative; the counted form refuted in the
-- kernel), and counted β for the compiler's bracket abstraction
#audit_clean eval_of_wsteps counted_standardization_false OWStepsN.weak OWStepsN.trans
  OWStepsN.left OWStepsN.right OWStepsN.app OWStepsN.appL vsize_pos vsize_of_closed
  vsize_app_open vsize_app_le mem_of_closed closed_of_mem closedB_toO subst_closed vsize_subst
  closedB_abs_of_closed vsize_abs abs_beta_count vsize_absN vsize_substL absN_beta_count

-- Part II's logic: realizability, soundness of the combinator system, completeness by
-- bracket abstraction (Curry's theorem)
#audit_clean Real.back Whnf.wstep Whnf.wsteps_K real_atom_iff real_atom_diverges lam_beta
  pairT_beta fstT_beta sndT_beta inlT_beta inrT_beta caseT_beta K_beta KI_beta soundness
  OTypes.congr toO_ne_var OTypes.var_inv OTypes.app_inv abs_types OTypes.close OTypes.real
  nd_compile completeness completeness_closed nd_realizes
  unpackT_beta subst_toO abs_subst_self compile_substW close_subst_single ndx_realizes
  NDX.exElim exElim_realizes

-- Part II's realizer language: simply typed λ with products and sums, strongly
-- normalizing by Tait's method
#audit_clean Rz.Tm.upr_comp Rz.Tm.ren_ren Rz.Tm.up_ren_comp Rz.Tm.sub_ren Rz.Tm.ren_up_comp
  Rz.Tm.ren_sub Rz.Tm.up_comp Rz.Tm.sub_sub Rz.Tm.up_var Rz.Tm.sub_var Rz.Tm.sub_beta1
  Rz.Tm.ren_beta1 Rz.Tm.beta1_up Rz.Tm.Steps.single Rz.Tm.Steps.trans Rz.Tm.Steps.map
  Rz.Tm.Step.ren Rz.Tm.Step.sub Rz.Tm.SN.step Rz.Tm.SN.steps Rz.Tm.SN.of_map Rz.Tm.SN.of_sub
  Rz.Tm.SN.of_app Rz.Tm.SN.of_fst Rz.Tm.inl_step_inv Rz.Tm.inr_step_inv Rz.Tm.sn_inl
  Rz.Tm.sn_inr Rz.Tm.inl_steps_inv Rz.Tm.inr_steps_inv Rz.Tm.app_step_neutral
  Rz.Tm.fst_step_neutral Rz.Tm.snd_step_neutral Rz.Tm.neutral_steps_first
  Rz.cr Rz.Red.sn Rz.Red.step Rz.Red.steps Rz.Red.neutral Rz.Red.var Rz.Red.const Rz.Red.lam
  Rz.Red.fst_pair Rz.Red.snd_pair Rz.Red.inl Rz.Red.inr Rz.Red.case Rz.Red.pair_inv
  Rz.Red.split Rz.fundamental
  Rz.strong_normalization Rz.omega_not_sn Rz.omega_untyped

-- Stratum 1 at the source: call-by-name steps of an additively affine realizer shrink its
-- additive size
#audit_clean Rz.asz_pos Rz.asz_ren Rz.upr_inj Rz.acnt_ren_inj Rz.succ_inj Rz.acnt_shift
  Rz.acnt_sub_self Rz.affA_ren Rz.affA_sub Rz.VarsBut.up Rz.asz_sub_zero Rz.asz_sub_le
  Rz.beta1_varsBut Rz.beta1_affA Rz.WH.affA Rz.WH.asz_lt Rz.wh_bound Rz.wh_steps_lt

-- The bridge: a typed realizer, written as SKIjack source and compiled by `comp`, converges
#audit_clean Rz.Converges.back Rz.RS.back Rz.converges_whnf Rz.pairG_beta Rz.inlG_beta
  Rz.inrG_beta Rz.RS.inh_conv Rz.RS.conv Rz.RS.pair Rz.RS.inl Rz.RS.inr Rz.absN_append
  Rz.wrapLift_close Rz.comp_lam_close Rz.projS_beta Rz.EnvOK.cons Rz.sem Rz.compiled_RS
  Rz.compiled_converges Rz.compiled_apply_converges Rz.glue_converges

-- The normal-order cost of compiled affine realizers: graded types, each combinator firing once
#audit_clean StepsN.left' StepsN.trans' Rz.Q.mono Rz.Q.backN Rz.Q.back Rz.Q_prodE Rz.Q_sumE
  Rz.Sub.sound Rz.Q.garr_app Rz.Q_K Rz.Q_I Rz.Q_S1 Rz.Q_S2 leaves_toO envsum_toO count_eq_zero
  mem_of_count count_pos mem_false_of_count Rz.OG.sound Rz.OG.congr Rz.toO_ne_var' Rz.OG.var_inv
  Rz.OG.app_inv Rz.Sub.garr_lin Rz.abs_OG Rz.count_abs_ne Rz.count_absN Rz.absN_OG
  Rz.oiter_stepsN Rz.Q_pairG Rz.Q_inlG Rz.Q_inrG Src.cnt_peel Src.cnt_pos_of_occurs
  Src.sizeOf_peel count_toO count_absN_mem count_appL count_comp_aux count_comp Src.occurs_peel
  Rz.Src.cnt_projS Rz.Src.cnt_trS Rz.trS_peel Rz.distinct_of_nodup Rz.nodup_of_distinct
  Rz.CtxOK.cons Rz.overrideG_self Rz.OG.var' Rz.OG.appL_vars Rz.filter_false_nil Rz.projS_occurs
  Rz.projS_OG Rz.og_usual Rz.ogsem
  Rz.envsum_zero Rz.leaves_close Rz.compiled_Q Rz.glue_head_bound Rz.fstPairT_typed
  Rz.fstPairT_leaves Rz.fstPairT_bound

-- The source semantics, run: normal-order proof search, the words' meaning from their
-- source, every Run derivation a source run, and adequacy for the four compiled sources
#audit_clean Cl.apps_append Cl.spine_apps SStep.apps_left SSteps.single SSteps.trans SSteps.left
  SSteps.right SStep.mono SSteps.mono headStep_sound sstep?_sound seval_sound Cl.substC_apps
  inst_substC overrideCl_substC getD_map_substC junk_substC SStep.substC SSteps.substC
  holeT_ne_K fill_K kernel_mono kernelDefs_sources add_source dup_source swap_source pop_source
  cons_source cat_source unit_source lit_source quote_source add_word_source plain_source
  i_run_source i_bad_source dip_stages outS_val_cases outS_err_cases SSteps.apps_left
  dip_run_source dip_bad_source ifz_zero_source ifz_succ_source ifz_bad_source cwR_source
  inst_natC inst_itemCS inst_quoteCS inst_wordC inst_bodyC seq_source_stages seq_source
  armsOf_length inst_arms applyU_dispatch getD_map_range getD_armsOf_static getD_armsOf_last
  arm_fill3 arm_fill4 armCons_source armUnit_source armThen_source idW_source run_source
  tr_gref_eq tr_natS tr_itemS tr_quotS tr_stackS tr_wordS tr_progS tr_ctor_inv dec_of_tr_natS
  dec_of_tr_itemS dec_of_tr_quotS dec_of_tr_stackS contract_of_tr_outS converges_of_tr_outS
  tr_srcRun run_of_source exact_iff diverges_iff_source of_tableCheck NoQuot.adequate
  CorpusTable.adequate LoopTable.adequate SumTable.adequate SumTable.source_six
  SumTable.source_exact LoopTable.source_diverges

-- Every program over every table (G6): divergence invariant under weak reduction, and
-- the forward theorem, the biconditional and agreement for the kernel's compilation
#audit_clean diverges_iff_of_wsteps Table.progT_wsteps Table.program_apply
  Table.program_diverges Table.program_exact

-- The quotation tables as data (G5): each valid, its laws the generic ones; each
-- program's term the kernel's compilation of its words (G6)
#audit_clean NoQuot.table_valid NoQuot.elim NoQuot.words NoQuot.apply NoQuot.cp_eq
  CorpusTable.table_valid CorpusTable.elim CorpusTable.words CorpusTable.apply
  CorpusTable.cp_eq CorpusTable.cq_eq CorpusTable.cr_eq
  CorpusTable.compiled_up_eq CorpusTable.compiled_uq_eq CorpusTable.compiled_ur_eq
  LoopTable.table_valid LoopTable.elim LoopTable.words LoopTable.apply LoopTable.cloop_eq
  SumTable.table_valid SumTable.elim SumTable.words SumTable.apply SumTable.cs_eq
  SumTable.cs_run SumTable.sumto_us_eq

-- End to end: the corpus programs, and a compiled program that diverges
#audit_clean NoQuot.up_six NoQuot.quote_i NoQuot.cat_i
  CorpusTable.uq_six CorpusTable.ur_over
  CorpusTable.stat1_run CorpusTable.omega_loop CorpusTable.omega_no_run CorpusTable.omega_diverges
  LoopTable.loop_run LoopTable.loop_no_run LoopTable.cloop_diverges
  SumTable.us_six SumTable.us_exact

-- The normal-order cost of additively affine realizers: shared variables threaded through
-- each case's continuations
#audit_clean Rz.Src.cnt_zero_of_not_occurs Rz.Src.cnt_appS Rz.Src.cnt_lamsS Rz.Src.cnt_brS
  Rz.mem_downFrom Rz.nodup_downFrom Rz.sharedS_lt Rz.sharedS_nodup Rz.sharedS_occurs
  Rz.not_sharedS Rz.Src.cnt_trA Rz.appS_app Rz.comp_appS Rz.lamsS_peel Rz.comp_brS
  Rz.overrideG_ext Rz.brS_OG Rz.trA_peel Rz.og_usualA Rz.ogsemA Rz.compiledA_Q
  Rz.glue_head_bound_add Rz.sharedT_not_aff Rz.sharedT_affA Rz.sharedT_typed
  Rz.sharedT_leaves Rz.sharedT_bound

-- Stratum 2: contraction normalizes, with no elementary bound on call-by-name steps
#audit_clean Rz.WH.no_lam Rz.WH.no_pair Rz.WH.no_inl Rz.WH.no_inr Rz.WH.det Rz.IsInj.no_step
  Rz.case_dec Rz.LB.back Rz.LB.backN Rz.LB_case Rz.LB_tog Rz.sub_beta1_shift Rz.LB_two
  Rz.iterN_succ' Rz.iterN_add Rz.iterN_sq Rz.LB_towerT Rz.iterN_succ_zero Rz.evalT_lower
  Rz.twoT_typed Rz.togT_typed Rz.towerT_typed Rz.evalT_typed Rz.asz_towerT Rz.asz_evalT
  Rz.Typed.ren Rz.Typed.sub Rz.WH.typed Rz.closedAt_ren Rz.closedAt_sub Rz.WH.closed
  Rz.WH.step Rz.WH.wh? Rz.wh?_sound Rz.Tm.SN.wh_normal Rz.Typed.const_inv Rz.canonical
  Rz.WHN.typed Rz.WHN.closed Rz.evaluates_inj Rz.closedAt_twoT Rz.closedAt_togT
  Rz.closedAt_towerT Rz.closedAt_evalT Rz.evalT_terminates Rz.two_pow_pos' Rz.lt_two_pow'
  Rz.two_pow_lt Rz.expT_lt Rz.tw_add Rz.pow_le_tw Rz.tw_beats_linear Rz.no_elementary_bound

-- The threaded compilation converges: convergence and cost speak of the same compiled term
#audit_clean Rz.lamsS_occurs_out Rz.lamsS_occurs_in Rz.brS_closed Rz.brS_trA_closed
  Rz.overrideC_brS Rz.EnvOK.upd_depth Rz.brS_beta Rz.semA Rz.compiledA_RS Rz.compiledA_converges
  Rz.compiledA_apply_converges Rz.glueA_converges

-- Stratum 2 on the compiled trace: the tower's lower bound, under both compilations
#audit_clean Rz.LBS.back Rz.LBS.back_succ Whnf.app_fun Rz.head_first Rz.LBS_case
  Rz.compiled_togT Rz.compiledA_togT Rz.compiled_twoT Rz.compiledA_twoT Rz.LBS_togC Rz.LBS_twoC
  Rz.compiled_towerT Rz.compiledA_towerT Rz.compiled_trueT Rz.compiledA_trueT Rz.compiled_evalT
  Rz.compiledA_evalT Rz.LBS_towerC Rz.evalC_lower Rz.compiled_evalT_lower
  Rz.compiledA_evalT_lower Rz.evalC_converges Rz.leaves_towerC Rz.leaves_evalC
  Rz.compiled_no_elementary_bound Rz.compiled_evalT_converges Rz.compiledA_evalT_converges
  Rz.compiledA_no_elementary_bound

-- Stratum 3: the fixed point breaks strong normalization; Y ⬝ I diverges, compiled
#audit_clean Ycomb_eq iI_steps Bterm_steps chainT_step Y_I_chain chainT_no_whnf Y_I_diverges
  Rz.omegaF_typed Rz.WHF.no_lam Rz.WHF.no_const Rz.omegaF_reducts Rz.omegaF_diverges
  Rz.fixConst_evaluates Rz.compiled_omegaF Rz.compiled_omegaF_diverges
  Rz.compiled_omegaF_timeout Rz.compiled_fixConst_converges Rz.fixfree_evaluates

-- The Σ-protocol algebra: AND, OR and threshold (a fold); its glue lies in stratum 1
#audit_clean Rz.thrPlan_isSome Rz.Stratum1.app Rz.Stratum1.source_bound Rz.Stratum1.compiled_bound
  Rz.closedAt_mono Rz.acnt_closed Rz.idT_s1 Rz.andI_s1 Rz.fstE_s1 Rz.sndE_s1 Rz.inlI_s1
  Rz.inrI_s1 Rz.caseE_s1 Rz.splitE_s1 Rz.andComm_s1 Rz.orComm_s1 Rz.thrTake_s1 Rz.thrSkip_s1 Rz.thrWeaken_s1
  Rz.Plan.build_typed Rz.Plan.build_closed Rz.Plan.build_acnt Rz.Plan.build_affA
  Rz.acnt_lams Rz.closedAt_lams Rz.lams_typed Rz.lams_affA Rz.Plan.compose_s1
  Rz.thr_compose_s1 Rz.glue_stratum1 Rz.glue_bounds Rz.swapT_not_affA Rz.orDist_s1 Rz.orDist_needs_additive Rz.intros_raw_affine Rz.thrPlan_extract

-- The circuit: an AIR over the write-once heap, accepting exactly the machine's runs
#audit_clean Air.mstep_eq Air.rd_eq Air.take_length Air.take_one_more Air.take_of_wrs
  Air.wrs_of_take Air.get_st Air.stepRow_mstep Air.mstep_stepRow Air.haltRow_mstep
  Air.stackAt_pos Air.haltRow_of Air.Reach.snoc Air.st_row0 Air.air_sound Air.air_sound_eval
  Air.iterM_succ' Air.adv_prefix Air.iterM_prefix Air.iterM_of_reach Air.take_of_prefix
  Air.st_regs Air.air_complete Air.air_budgets Air.Accepts.ctr_le Air.rd_pad Air.wrs_pad
  Air.stepRow_pad Air.short_pad Air.haltRow_pad Air.Accepts.pad

-- The AIR's constraints decided on a table, over a list and over an array
#audit_clean Air.chainB_trans Air.getLast_eq_getD Air.checkB_sound Air.checkB_eval Air.rd_G
  Air.wrs_G Air.stepRow_G Air.short_G Air.haltRow_G Air.chainB_G Air.checkA_eq Air.checkA_sound
  Air.rowFn_cons Air.chainB_of_trans Air.checkB_complete Air.checkA_iff

-- Atoms as probe markers: the heap machine and the AIR on open terms, and the probe binding
#audit_clean Mach.otermAt_append Mach.otermAt_mono Mach.ostackAt_append Mach.ostackAt_mono
  Mach.otermAt_grow Mach.ostackAt_grow Mach.otermAt_cell Mach.ostackAt_cell Mach.odecode_eq
  Mach.odecode_of Mach.OStep.appL Mach.ONeutral.appL Mach.omstep_some Mach.atom_head
  Mach.obuild_spec Mach.odecode_oload Mach.MSteps.snoc Mach.omachine_run Air.accepts_iff
  Air.AcceptsFrom.st0 Air.AcceptsFrom.reach Air.air_sound_open Air.air_probe
#audit_clean Air.checkFromB_sound Air.checkFromB_complete Air.checkFromA_eq Air.checkFromA_iff
  Air.checkOA_iff Air.checkOA_open Air.checkOA_close

-- Supercombinator jets: instantiation is weak reduction, and a jetted run proves evaluation
#audit_clean Mach.overrideN_notin Mach.overrideC_notin Mach.override_ptr Mach.PtrsOK.mono
  Mach.popN_spec Mach.ibuild_spec Mach.apps_eq_appT Mach.inst_sound_g Mach.inst_sound
  Mach.JStep.ofTemplate Mach.jsteps_wsteps
  Mach.jet_run_eval

-- The small lemma: weak reduction keeps a stuck spine's head and arity
#audit_clean nhead_step nhead_steps nhead_appL appL_snoc nhead_inv small_lemma whnf_wstep
  small_lemma_whnf jet_run_shape

-- The AIR with instantiation rows: licensed roots, a row that is a jetted step, soundness, the checker
#audit_clean Air.termAt_G Air.rootsOKB_sound Air.popR_popN Air.ibuild_icells Air.termAt_take Air.instRow_jstep
  Mach.JSteps.snoc Air.AcceptsJ.reach Air.air_sound_jet Air.chainJ_trans Air.checkJA_sound
  JetTable.overrideN_argIx JetTable.symCells_icells

-- Probe segments: jets on open terms, probe trees, and the output bound by the AIR
#audit_clean Probe.AllW.refl Probe.AllW.trans Probe.AllW.snoc Probe.AllW.length OParI.spineN
  OParI.spine OParIs.spine Probe.owsteps_spine Probe.subst_appL Probe.DecV.subst Probe.DecVs.subst
  Probe.DecV.of_owsteps Probe.DecVs.of_allw Probe.DecV.of_probe Probe.decNat_of_decV
  Probe.decStack_of_decV Probe.mapM_num Probe.decodes_of_decV Mach.override_notin Mach.override_optr
  Mach.OPtrsOK.mono Mach.popN_ospec Mach.ibuild_ospec Mach.appL_app Mach.oinst_sound_g
  Mach.otermAt_of_termAt Mach.ojsteps_owsteps Air.kSum_append Air.Consec.append Air.planGo_consec
  Air.planKids_consec Air.Consec.head Air.Consec.next Air.planGo_parent Air.planKids_parent
  Air.planOf_consec Air.planOf_parent Air.Slice.cons Air.Slice.append Air.decV_go Air.decV_kids
  Air.AB.append Air.AB.mono Air.AB.take Air.fresh_of_AB Air.stkCells_AB Air.pcells_AB Air.stepG_AB
  Air.icells_AB Air.load_AB Air.wrs_len Air.probeRow_spec Air.normRow_spec Air.stkCells_ostack
  Air.appL_range Air.markers_ok Air.probeRow_decode Air.endRow_decode Mach.JSteps.snoc_all
  Air.otermAt_take Mach.OPtrsOK.get Mach.OPtrsOK.map_getD Mach.OPtrsOK.length Air.load_otermAt
  Air.pmono_le Air.not_start Air.AcceptsP.c0 Air.AcceptsP.ctrs Air.AcceptsP.ctr_mono
  Air.AcceptsP.run Air.AcceptsP.readF Air.AcceptsP.segs Air.AcceptsP.segsOK Air.air_probe_sound
  Air.air_probe_decodes Air.normB_sound Air.checkPA_sound Air.checkPA_decodes

-- A hidden term: knowing a realizer of an atom, proved by the AIR from the witness machine
#audit_clean Wit.wfB_sound Wit.wf_termAt Wit.witnessOf_some Wit.odecode_wMachine Wit.odecode_K Wit.wit_sound Wit.wit_realizes Wit.build_shape Wit.wMachine_public Wit.witCheck_sound Wit.witCheck_realizes WitEx.neg_real WitEx.neg_not_I WitEx.neg_fake WitEx.sat_real WitEx.sat_not_TTT WitEx.sat_fake

-- Zero knowledge, composed: a formula's statement, exact both ways, and the composition theorem
#audit_clean Compose.ws1 Compose.sI_app Compose.pairT_app Compose.pairT_fst Compose.pairT_snd
  Compose.inlT_app Compose.inrT_app Compose.K_wsteps Compose.eval_K_iff Compose.wsteps_K_iff
  Compose.F_not_K Compose.boolT_sel Compose.BT.sub_append Compose.enc_proj_step Compose.close_appL
  Compose.close_appP Compose.env0 Compose.env1 Compose.stmt_beta Compose.proj_sub Compose.fm_red
  Compose.phi_iff Compose.leaf_iff Compose.leaves_prefix Compose.leaf_path Compose.readBack_real
  Compose.real_of_accepted Compose.clear_shape Compose.clear_leaves Compose.good_of_real
  Compose.accepted_of_good Compose.accepted_of_real Compose.compose ComposeEx.negOr_accepts
  ComposeEx.negOr_real ComposeEx.negOr_refuses_clear ComposeEx.negOr_refuses_I

-- The circuit's statement for a composed proof: segments of evaluation, and its checker
#audit_clean CompM.sbool_boolT CompM.encO_fill CompM.fillB_shape CompM.addStmts_spec CompM.slots_wf
  CompM.cMachine_decode CompM.emono_le CompM.segStart_le CompM.not_end CompM.halt_K
  CompM.AcceptsC.segment CompM.msteps_len CompM.AcceptsC.runs CompM.composed_sound
  CompM.addStmts_shape CompM.getElem_agree CompM.cMachine_public CompM.checkC_sound
  CompM.shape_of_same CompM.checkC_realizes

-- Boolean statements: a formula compiled to Scott Booleans, read by a probe, and proved by the AIR
#audit_clean BExpr.sbool_sel BExpr.fill_tt BExpr.fill_ff BExpr.bool_reduce BExpr.probe_true
  BExpr.eval_all BExpr.eval_any Stmt.pbuild_spec Stmt.slotHeap_length Stmt.slotHeap_get
  Stmt.slot_reads Stmt.compile_occ Stmt.subst_probe Stmt.odecode_stmt Stmt.stmt_sound
  Stmt.pbuild_shape Stmt.stmtMachine_public

-- Sudoku: the formula is the checker, a passing grid solves the puzzle, and the AIR proves it
#audit_clean Sudoku.eval_sudoku Sudoku.bounded_all Sudoku.bounded_any Sudoku.idx_lt
  Sudoku.mem_nine Sudoku.mem_cells Sudoku.mem_pairs Sudoku.boxCell_lt Sudoku.mem_groups
  Sudoku.bounded_sudoku Sudoku.gridOf_eq Sudoku.mem_pairs_iff Sudoku.mem_cells_iff
  Sudoku.valid_cell Sudoku.valid_grid Sudoku.valid_group Sudoku.valid_digits
  Sudoku.valid_values Sudoku.row_mem Sudoku.col_mem Sudoku.box_mem Sudoku.valid_clues
  Sudoku.solves_of_valid
  Sudoku.sudoku_sound Sudoku.cluesOK_of Sudoku.wiki_clues_ok Sudoku.wiki_valid Sudoku.wiki_swapped Sudoku.wiki_solves

-- The Sudoku table check: a table produced outside Lean, decided from the statement machine
#audit_clean Air.getElem?_fun Air.checkFromA_sound Stmt.pbuildA_eq Stmt.stmtMachineA_eq
  Sudoku.sudokuCheck_sound

-- The three-valued outcome: structured formulas demand a normal form, an atom need not
#audit_clean Real.and_converges Real.or_converges Real.ex_converges atom_divergent_realizer

-- The census: the strata decided by the additive count, each with its theorem
#audit_clean Rz.affB_iff Rz.census_one_iff Rz.census_two_iff Rz.census_three_iff Rz.hasFix_ren
  Rz.hasFix_sub Rz.WHF.of_fixFree Rz.WHFN.of_fixFree Rz.WH.toWHF Rz.WHN.toWHFN
  Rz.census_hasFix Rz.census_one_bound Rz.Typed.unfix Rz.census_le_two_evaluates
  Rz.census_three_diverges Rz.census_le_two_normalizes Rz.additive_rule_needed_glue Rz.additive_rule_needed Rz.census_evalT Rz.census_table

-- The Plonky3 circuit as data: its normal forms, the field, and the corpus circuit's
-- soundness and completeness against the Lean AIR, with the export comparison's meaning
#audit_clean Circuit.noDiv_sound Circuit.euclid Circuit.mul_eq_zero Circuit.sub_eq_zero Circuit.bit_of
  Circuit.E.eval_poly Circuit.E.eval_norm Circuit.E.eval_eq_of_norm
  Circuit.sameAirB_sound Circuit.sameAirB_symm Circuit.sameAirsB_symm Circuit.accepted_transfer
  Circuit.kind_of Circuit.kindOK_all Circuit.kind_facts Circuit.mem_addr Circuit.lookup
  Circuit.BaseOK.read Circuit.BaseOK.step Circuit.BaseOK.halt
  Circuit.base_sound Circuit.baseAirs_sound Circuit.export_sound
  Circuit.shape Circuit.cpu_sat Circuit.mem_sat Circuit.prog_sat Circuit.balanced
  Circuit.cpu_honest Circuit.prog_honest Circuit.mstep_fits
  Circuit.base_complete Circuit.fits_pad Circuit.base_complete_padded Circuit.eval_complete
  Circuit.export_complete
-- Plonky3's selectors as they are: any values of their zero pattern
#audit_clean Circuit.guarded_iff Circuit.satP_iff Circuit.satP_transfer Circuit.base_guarded
  Circuit.acceptedP_iff Circuit.export_sound_P Circuit.export_complete_P

-- The composed circuit: the bus lemma for any tables, and soundness against the composed statement
#audit_clean Circuit.bus_hit Circuit.kind_ofC Circuit.kindOKC_all Circuit.kind_factsC
  Circuit.CompOK.memHit Circuit.CompOK.segHit Circuit.CompOK.read Circuit.CompOK.step Circuit.CompOK.halt
  Circuit.cMachine_fits Circuit.CompOK.witCell Circuit.CompOK.heap0 Circuit.CompOK.regionWF
  Circuit.endRow_mono Circuit.endRow_of_one Circuit.CompOK.restart Circuit.CompOK.stepOrHalt
  Circuit.CompOK.acceptsC Circuit.CompOK.sound Circuit.comp_guarded Circuit.compExport_sound

-- The composed circuit's completeness: honest tables for every run of the AIR with segments
#audit_clean Circuit.cntS_end Circuit.cntS_after Circuit.valid_rowP Circuit.cpuC_kind Circuit.cpuC_read
  Circuit.cpuC_sat Circuit.cpuC_memSend Circuit.foldBits_val Circuit.wit_sat Circuit.AcceptsC.ctr_le
  Circuit.AcceptsC.stk_le Circuit.progC_honest Circuit.witT_honest Circuit.cpuC_honest Circuit.cpuC_segsHonest
  Circuit.balancedC Circuit.memC_sat Circuit.comp_complete Circuit.comp_complete_log Mach.buildA_eq
  Mach.build_eq_buildFast

-- The hidden-term circuit: soundness against the atom's realizer, and completeness
#audit_clean Circuit.RowOK.read Circuit.RowOK.step Circuit.RowOK.halt Circuit.RowOK.acceptsFrom
  Circuit.witCellG Circuit.WitOK.row Circuit.wMachine_fits Circuit.WitOK.heap0 Circuit.WitOK.sound
  Circuit.wit_guarded Circuit.witExport_sound Circuit.cpuW_sat Circuit.cpuW_honest Circuit.progW_honest
  Circuit.balancedW Circuit.wit_complete

-- The Sudoku circuit: soundness against the puzzle's solution
#audit_clean Circuit.stmt_fitsB Circuit.stmt_take Circuit.SudOK.input Circuit.SudOK.pubCell
  Circuit.SudOK.heap0 Circuit.SudOK.accepts Circuit.SudOK.sound Circuit.sud_guarded Circuit.sudOK_of
  Circuit.sudExport_sound

-- The Sudoku circuit: completeness
#audit_clean Circuit.cpuS_sat Circuit.progS_honest Circuit.witS_sat Circuit.witS_honest Circuit.balanced4
  Circuit.sud_complete

-- Chains on a balanced bus: no supply, no flow; one supply, one path
#audit_clean Circuit.pigeon Circuit.Edges.walk_stops Circuit.Edges.noFlow Circuit.Edges.sumTo_path Circuit.Edges.path

-- The jet CPU's rows: the eleven kinds are corpus rows; an instantiation's parts
#audit_clean Circuit.bus_hit_on Circuit.bus_hit Circuit.inst_facts Circuit.kind_ofJ Circuit.flags_zero
  Circuit.rowSat_ofJ Circuit.next_regsJ Circuit.clk_eq

-- The jet circuit: soundness against the AIR with instantiation rows
#audit_clean Circuit.provider_row Circuit.JetOK.memHit Circuit.JetOK.row Circuit.JetOK.rootsHit Circuit.JetOK.hdrHit
  Circuit.JetOK.tmplHit Circuit.JetOK.argHit Circuit.JetOK.popConserve Circuit.JetOK.wchConserve
  Circuit.JetOK.popPath Circuit.JetOK.popR_path Circuit.JetOK.wchPath Circuit.JetOK.resolve Circuit.JetOK.rootRes
  Circuit.JetOK.cellAt Circuit.JetOK.inst Circuit.JetOK.acceptsJ Circuit.JetOK.heap0 Circuit.JetOK.sound
  Circuit.jet_guarded Circuit.jetOK_of Circuit.jetExport_sound

-- The jet circuit: completeness, the honest tables satisfying and balancing
#audit_clean Circuit.JRun.base_trans Circuit.JRun.inst_spec Circuit.JRun.cpu_sat Circuit.JRun.pop_sat
  Circuit.JRun.instw_sat Circuit.sends_rows Circuit.JRun.bal_popch Circuit.JRun.bal_wch Circuit.JRun.bal_arg
  Circuit.prov_sends Circuit.JRun.bal_roots Circuit.JRun.bal_hdr Circuit.JRun.bal_tmpl Circuit.JRun.cpu_honestJ
  Circuit.JRun.pop_honest Circuit.JRun.instw_honest Circuit.bal_mem4 Circuit.JRun.balanced Circuit.AcceptsJ.stk_le
  Circuit.jet_complete Circuit.AcceptsJ.pad Circuit.fits_pad_nil

-- An instantiation row from the buses' facts; the probe CPU's rows
#audit_clean Circuit.JetCore.inst Circuit.JetOK.core Circuit.probe_facts Circuit.kind_ofP Circuit.rowSat_ofP
  Circuit.next_regsP Circuit.clk_eqP

-- Probe soundness: the buses' facts, the chains, the probe rows, and the output bound
#audit_clean Circuit.ProbeOK.memHit Circuit.ProbeOK.rootsHit Circuit.ProbeOK.hdrHit Circuit.ProbeOK.tmplHit
  Circuit.ProbeOK.argHit Circuit.ProbeOK.planHit Circuit.ProbeOK.popConserve Circuit.ProbeOK.popConserveL
  Circuit.ProbeOK.wchConserve Circuit.ProbeOK.pwConserve Circuit.ProbeOK.core Circuit.cnt_eq Circuit.pr_later
  Circuit.pRow_spec Circuit.pr_eq Circuit.pRow_mono Circuit.ProbeOK.row Circuit.ProbeOK.readHead
  Circuit.ProbeOK.nilRead Circuit.ProbeOK.sSeg Circuit.ProbeOK.eSeg Circuit.ProbeOK.probeWrites
  Circuit.ProbeOK.probeStep Circuit.ProbeOK.popPathL Circuit.ProbeOK.endLater Circuit.ProbeOK.endLast
  Circuit.ProbeOK.segendHit Circuit.ProbeOK.childPtr Circuit.ProbeOK.norm Circuit.ProbeOK.acceptsP
  Circuit.ProbeOK.heap0 Circuit.ProbeOK.sound Circuit.probe_guarded Circuit.probeOK_of
  Circuit.probeExport_sound_tree Circuit.probeExport_sound

-- Probe completeness: the honest tables satisfy the AIRs and balance
#audit_clean Circuit.PRun.jok Circuit.PRun.probe_spec Circuit.PRun.later_end Circuit.PRun.probe_rowSat
  Circuit.PRun.norm_rowSat Circuit.PRun.cpu_satP Circuit.PRun.pop_satP Circuit.PRun.pw_satP Circuit.mem5_sat
  Circuit.bal_mem5 Circuit.PRun.cpuP_split Circuit.PRun.bal_popch_probe Circuit.PRun.bal_pwch Circuit.PRun.bal_plan
  Circuit.PRun.bal_segend Circuit.PRun.bal_arg_probe Circuit.PRun.cpu_honestP Circuit.PRun.pw_honest
  Circuit.PRun.pop_honestP Circuit.PRun.balancedP Circuit.PRun.hd_lt Circuit.PRun.stk_le Circuit.probe_complete
  Circuit.AcceptsP.pad Air.planOf_last Circuit.probe_complete_planOf

-- Zero knowledge: BabyBear's quartic extension, the combiner, the blinding chain, and the terminals
#audit_clean Circuit.fermat Circuit.euler_11 Circuit.nonsquare_11 Circuit.EF.mul_inv Circuit.EF.inv_inv
  Circuit.EF.inv_ne_zero Circuit.Mat4.mulT_inv Circuit.Mat4.inv_mulT Circuit.horner_combInv Circuit.combInv_horner
  Circuit.blindTerm_pre Circuit.blindPre_term Circuit.Tup.dec_enc Circuit.Tup.enc_dec Circuit.sumTo_perm
  Circuit.count2_bij Circuit.chain_hides Circuit.pole_count Circuit.chain_hides_valid Circuit.logup_sum
  Circuit.terminal_setBlind Circuit.chain_terminals
  Circuit.sud_zk Circuit.sud_zk_valid Circuit.wit_zk Circuit.wit_zk_valid Circuit.comp_zk Circuit.comp_zk_valid
  Circuit.vdm_eq Circuit.generic_iff Circuit.det_zero_iff Circuit.nongeneric_count
  Circuit.den_one Circuit.abort_count Circuit.entries_length

-- Predicates over literal bits: the composed circuit for any evaluation statement, and a
-- verifier that reads the constrained bits, not the witness
#audit_clean Circuit.compG_guarded Circuit.compOK_ofG Circuit.compExportG_sound Circuit.comp_completeG_log
  CompM.combBT_nleaves CompM.fillB_combBT CompM.slotBits_length CompM.pred_iff
  Circuit.predExport_sound Circuit.checkPred_sound

-- The whole transcript, simulated over an ideal hiding PCS
#audit_clean Circuit.transcript_zk Circuit.pcsHides_unit Circuit.pcsClose_of_hides
  Circuit.allEntries_length Circuit.comp_transcript Circuit.sud_transcript Circuit.wit_transcript
  Circuit.rowSends_one Circuit.foldr_single Circuit.cpuC_rowSegs Circuit.cpuC_segsCount Circuit.segs_honest

-- A blinding tree hides the terminals: any spanning tree of blinding buses, one tuple an edge
#audit_clean Circuit.countN_last Circuit.viewT_congr_x Circuit.viewT_congr_t Circuit.sumL_updF
  Circuit.edge_shift Circuit.tree_hides Circuit.viewT_sum Circuit.tree_chain Circuit.chain_hides_tree

-- The whole transcript over any number of blinded tables
#audit_clean Circuit.countN_eq_sumN Circuit.sumN_add Circuit.sumN_const Circuit.sumTo_sumN Circuit.xrefN_sum
  Circuit.inner_pcsN Circuit.inner_chainN Circuit.transcript_zkN Circuit.comp_transcriptN
  Circuit.chain_viewT Circuit.viewT_xrefN Circuit.tsum_tsumN

-- Public closures: jets over a heap with private cells, licensed over the blank heap and every filled one
#audit_clean Air.termAtG_public Air.termAt_public Air.publicB_sound Air.rootsOK_public Air.privC_false
  Air.rootsOK_filled Air.jetStmtC_sound

-- The composed circuit with jets, as data: the composed tables carry over, a blinded table keeps its own
#audit_clean Circuit.compJAirs_composed Circuit.withBlocks_cons

-- Soundness of the composed circuit with jets: the machine with jets and segments, its rows and kinds, the
-- jet core from its tables, the memory's prefix, the restarts and instantiations, the export
#audit_clean CompM.chead_K CompM.AcceptsCJ.runs CompM.composedJ_sound CompM.checkCJ_sound
  Circuit.kind_ofCJ Circuit.kindOKCJ_all Circuit.kind_factsCJ Circuit.next_regsCJ Circuit.clk_eqCJ
  Circuit.rowSends_withBlocks Circuit.CJOK.memHit Circuit.CJOK.segHit Circuit.CJOK.rootsHit Circuit.CJOK.hdrHit
  Circuit.CJOK.tmplHit Circuit.CJOK.argHit Circuit.CJOK.read Circuit.CJOK.step Circuit.CJOK.halt
  Circuit.CJOK.popConserve Circuit.CJOK.wchConserve Circuit.CJOK.core Circuit.CJOK.heap0 Circuit.CJOK.regionWF
  Circuit.CJOK.blank_le Circuit.CJOK.restart Circuit.CJOK.norm Circuit.CJOK.acceptsCJ Circuit.CJOK.sound
  Circuit.compJ_guarded Circuit.compJOK_of Circuit.compJExport_sound Circuit.predJExport_sound Circuit.checkCJ_pred

-- Completeness of the composed circuit with jets: the honest CPU satisfies its AIR and sends honestly, the
-- blinded tables send as their bases, the ten tables balance, and the main theorem with its statement form
#audit_clean CompM.AcceptsCJ.ctr_le CompM.AcceptsCJ.jok CompM.AcceptsCJ.stk_le CompM.AcceptsCJ.hd_lt
  Circuit.CRun.cpuCJ_sat Circuit.CRun.cpuCJ_honest Circuit.CRun.cpuCJ_jetSends Circuit.CRun.cpuCJ_blindZero
  Circuit.CRun.cpuCJ_segsHonest Circuit.CRun.segs_honestCJ Circuit.JRun.bal_rootsCJ Circuit.JRun.bal_hdrCJ
  Circuit.JRun.bal_tmplCJ Circuit.sends_provCJ Circuit.sends_quiet_tail Circuit.sends_withBlocks_quiet
  Circuit.sat_withBlocks Circuit.honest_withBlocks Circuit.provCJ_sat Circuit.sends_memC5 Circuit.memC5_sat
  Circuit.bal_segsC Circuit.JRun.pop_wide Circuit.JRun.instw_wide Circuit.CRun.balancedCJ
  Circuit.compJ_complete_log Circuit.compJStmt_complete_log

-- Zero knowledge of the composed circuit with jets: the tree of eight tables and seven tuples, each blinded
-- table's terminal, the published view as the tree's, the sum, the transcript, and the honest tables' fit
#audit_clean Circuit.jetPar_ok Circuit.viewT_jet Circuit.ef_mid Circuit.ef_last Circuit.ef_cpu
  Circuit.blindInter_avoids Circuit.terminal_wb2 Circuit.terminal_wb1 Circuit.terminal_cpuCJ Circuit.compJ_chain
  Circuit.compJ_sum Circuit.compJ_transcript Circuit.witT_flag Circuit.CRun.honest_zk

-- LogUp is sound: a polynomial's roots, the fingerprints of Plonky3's buses, the sum of fractions over the
-- distinct messages; tables that do not balance pass the check for few challenges; for the circuit with jets
#audit_clean Circuit.roots_lt Circuit.root_count Circuit.cval_divq Circuit.alpha_count Circuit.npoly_at
  Circuit.group_sum Circuit.group_count Circuit.group_nodup Circuit.kpoly_cval Circuit.kpoly_inj
  Circuit.collide_count Circuit.countOf_mem Circuit.countOf_relabel Circuit.terminals_pts Circuit.logup_sound Circuit.logup_accept Circuit.compJAirs_ok
  Circuit.compJ_logup_sound

-- The hiding PCS's algebraic core: interpolation over F, a column interleaved with random rows opens with one
-- distribution whatever its trace, at points of F and out of domain, one column or many
#audit_clean Circuit.froots_lt Circuit.finterp_eval Circuit.fagree_zero Circuit.fagree Circuit.vsum_shift
  Circuit.vsum_append Circuit.vsum_comm Circuit.mask_hides Circuit.mF_root Circuit.mF_ne Circuit.mask_hides_ood
  Circuit.masks_hide

-- Re-encoding is definable: one closed term takes ⟨t⟩ to ⟨⟨t⟩⟩
#audit_clean Requote.quoteS_elim Requote.quoteK_elim Requote.quoteI_elim Requote.quoteApp_elim
  Requote.R_unroll Requote.R_case Requote.requote Requote.requote_iter
#audit_clean Unquote.E_unroll Unquote.E_case Unquote.appCase Unquote.unquote
  Unquote.counit_delta Unquote.box_counit_delta

-- Intensional fixed points and a quine: fixQ g ↠ g ⟨fixQ g⟩, quineT ↠ ⟨quineT⟩
#audit_clean Ifix.hG_beta Ifix.ifix Ifix.ifix_exists Ifix.quineT_spec Ifix.quine

-- The paper's self-interpreter whnfF (618 atoms) and unquoter UQ (43): step adequacy (Lemma 5.1),
-- fuel adequacy (Theorem 5.2), exactness, value independence
#audit_clean SelfInterp.whnfF_eq_paper SelfInterp.whnfF_atoms SelfInterp.quote_eq_paper
  SelfInterp.nil_elim SelfInterp.cons_elim SelfInterp.nothing_elim SelfInterp.just_elim
  SelfInterp.zero_elim SelfInterp.suc_elim SelfInterp.resS_elim SelfInterp.resK_elim
  SelfInterp.resI_elim SelfInterp.spApp_beta SelfInterp.spGen_beta SelfInterp.rb1_beta
  SelfInterp.rbGen_beta SelfInterp.stepI1_beta SelfInterp.stepI_beta SelfInterp.stepK2_beta
  SelfInterp.stepK1_beta SelfInterp.stepK_beta SelfInterp.stepS3_beta SelfInterp.stepS2_beta
  SelfInterp.stepS1_beta SelfInterp.stepS_beta SelfInterp.stepT_beta SelfInterp.wf1_beta
  SelfInterp.wfGen_beta SelfInterp.fixY_self SelfInterp.selfT_unroll SelfInterp.spX_case
  SelfInterp.rbX_case SelfInterp.wfX_case SelfInterp.rbX_spec SelfInterp.rb_spec SelfInterp.just_rb
  SelfInterp.stepI_nil SelfInterp.stepI_one SelfInterp.stepK_nil SelfInterp.stepK_cons
  SelfInterp.stepK_one SelfInterp.stepK_two SelfInterp.stepS_nil SelfInterp.stepS_cons
  SelfInterp.stepS_one SelfInterp.stepS_cons2 SelfInterp.stepS_two SelfInterp.stepS_three
  SelfInterp.disp_mono SelfInterp.spX_app SelfInterp.walk_S SelfInterp.walk_K SelfInterp.walk_I
  SelfInterp.step_appT SelfInterp.walk SelfInterp.stepT_walk SelfInterp.step_whnf
  SelfInterp.step_step SelfInterp.wfX_suc SelfInterp.wfX_evalF SelfInterp.whnfF_evalF
  SelfInterp.down_evalF SelfInterp.down_timeout SelfInterp.evalF_down SelfInterp.fuel_adequacy_value
  SelfInterp.fuel_adequacy_timeout SelfInterp.S_normal SelfInterp.K_normal
  SelfInterp.just_nothing_apart SelfInterp.fuel_exact SelfInterp.UQ_eq_paper SelfInterp.UQ_atoms
  SelfInterp.UQA_beta SelfInterp.UQGen_beta SelfInterp.uqX_case SelfInterp.uqX_unquote
  SelfInterp.UQ_unquote SelfInterp.Joinable.app SelfInterp.Joinable.red SelfInterp.Joinable.symm
  SelfInterp.Joinable.app4 SelfInterp.I_normal SelfInterp.S_K_apart SelfInterp.S_I_apart
  SelfInterp.K_I_apart SelfInterp.appK SelfInterp.leaf_app_apart SelfInterp.quote_inj
  SelfInterp.just_joinable SelfInterp.fuel_exact_value SelfInterp.down_det
  SelfInterp.value_independent SelfInterp.fuel_adequacy_decoded SelfInterp.t0

-- Faithfulness at a site (Lemma 5.3): the five-symbol interpreter with the Err arm a parameter
#audit_clean SelfInterp.Whnf5.no_step SelfInterp.Step5.det SelfInterp.Whnf5.head
  SelfInterp.Step5.head SelfInterp.step5_appT SelfInterp.head5_appT SelfInterp.quote5S_elim
  SelfInterp.quote5K_elim SelfInterp.quote5I_elim SelfInterp.quote5E_elim SelfInterp.quote5App_elim
  SelfInterp.errArm_eq_paper SelfInterp.wf5_atoms SelfInterp.r5S_elim SelfInterp.r5K_elim
  SelfInterp.r5I_elim SelfInterp.r5E_elim SelfInterp.sp5Gen_beta SelfInterp.rb51_beta
  SelfInterp.rb5Gen_beta SelfInterp.stepped_elim SelfInterp.done_elim SelfInterp.errd_elim
  SelfInterp.q5I1_beta SelfInterp.q5I_beta SelfInterp.q5K2_beta SelfInterp.q5K1_beta
  SelfInterp.q5K_beta SelfInterp.q5S3_beta SelfInterp.q5S2_beta SelfInterp.q5S1_beta
  SelfInterp.q5S_beta SelfInterp.st5_beta SelfInterp.wf51_beta SelfInterp.wf5Gen_beta
  SelfInterp.sp5X_case SelfInterp.rb5X_case SelfInterp.wf5X_case SelfInterp.rb5X_spec
  SelfInterp.stepped_rb5 SelfInterp.q5I_nil SelfInterp.q5I_one SelfInterp.q5K_nil
  SelfInterp.q5K_cons SelfInterp.q5K_one SelfInterp.q5K_two SelfInterp.q5S_nil SelfInterp.q5S_cons
  SelfInterp.q5S_one SelfInterp.q5S_cons2 SelfInterp.q5S_two SelfInterp.q5S_three
  SelfInterp.disp5_mono SelfInterp.sp5X_app SelfInterp.walk5_S SelfInterp.walk5_K SelfInterp.walk5_I
  SelfInterp.walk5_E SelfInterp.walk5 SelfInterp.st5_walk SelfInterp.st5_whnf SelfInterp.st5_step
  SelfInterp.st5_err SelfInterp.trichotomy5 SelfInterp.run5_total SelfInterp.wf5X_suc
  SelfInterp.wf5X_run SelfInterp.wf5_run SelfInterp.faithful_run SelfInterp.run5_crash
  SelfInterp.faithful_site SelfInterp.wf5Abs_run
#audit_clean NoLift.sim NoLift.omega_steps NoLift.omega_whnf0 NoLift.omega_whnf1 NoLift.G_num NoLift.G_omega NoLift.eqT_spec NoLift.eqT_conv NoLift.G_succ' NoLift.no_lift_core NoLift.no_lift_conv NoLift.no_lift
#audit_clean NoLift.code_unique
#audit_clean LiftBool.canon_spec LiftBool.lift_bool LiftBool.lift_canonical
#audit_clean LiftBool.bool_codes_distinct
#audit_clean Search.cons_sel Search.hd_local Search.local_pre Search.find_unfold Search.search Search.search_decides Search.nth_spec Search.flocal_stream Search.tab_spec
#audit_clean CantorLift.every_spec CantorLift.const_spec CantorLift.D_congr CantorLift.tree_spec CantorLift.eval_spec CantorLift.liftTree_spec CantorLift.cantor_lift CantorLift.cantor_canonical CantorLift.fun_lift CantorLift.fun_canonical
#audit_clean CantorLift.hasPrefix_take CantorLift.local_succ CantorLift.local_mono CantorLift.constB_take CantorLift.D_succ_take CantorLift.D_mono CantorLift.cantor_canonical'
#audit_clean NatLift.omega_atLeast NatLift.nlocal_shift NatLift.search_nat NatLift.everyN_spec NatLift.constN_spec NatLift.DN_congr NatLift.treeN_spec NatLift.evalN_spec NatLift.liftTreeN_spec NatLift.nat_lift NatLift.nat_canonical NatLift.nlocal_total NatLift.G_num_nlocal NatLift.G_omega_not_local NatLift.no_lift_local_plus_one
#audit_clean NatLift.atLeast_pred NatLift.atLeast_mono NatLift.nlocal_succ NatLift.nlocal_mono NatLift.DN_succ_min NatLift.DN_mono NatLift.nat_canonical' NatLift.nat_canonical_ext
#audit_clean NatLift.code_agrees NatLift.nat_codes_distinct
#audit_clean Coalgebra.lift_code Coalgebra.bool_idem Coalgebra.nat_idem Coalgebra.cantor_idem Coalgebra.coalg2 Coalgebra.bool_coalg2 Coalgebra.nat_coalg2 Coalgebra.cantor_coalg2
#audit_clean Coalgebra.quoteT_ne_app Coalgebra.coalg2_strict_fails
#audit_clean CantorTotal.no_lift_family CantorTotal.wordStream_isStream CantorTotal.walk_num CantorTotal.walk_omega CantorTotal.no_lift_cantor_total
#audit_clean CantorTotal.length_pre CantorTotal.cantor_canonical_ext CantorTotal.cantor_codes_distinct
#audit_clean NatFan.simW NatFan.whnf_to_I NatFan.whnf_to_KI NatFan.finite_choice NatFan.fan_value NatFan.nat_fan NatFan.nat_lift_inf NatFan.nat_lift_inf' NatFan.G_omega_no_value NatFan.local_iff_total_inf
#audit_clean OracleFan.StepO.det OracleFan.simO OracleFan.relO_emb OracleFan.oracle_local OracleFan.relO_Kx OracleFan.oracle_local_w OracleFan.oracleTotal_weak
#audit_clean Univ.fb_spec Univ.stepC_spec Univ.bnd_mono Univ.bnd_mono_le Univ.bnd_of_run Univ.bnd_sound Univ.evalC_spec Univ.walk_surj Univ.dec_surj Univ.next_spec Univ.walkC_spec Univ.decC_num Univ.liftN_spec
#audit_clean KleeneTree.T_closed KleeneTree.T_infinite KleeneTree.T_noPath KleeneTree.checkWith_spec KleeneTree.checkC_spec KleeneTree.goK_spec KleeneTree.tau_decides KleeneTree.kleene KleeneTree.no_lift_cantor_total'
#audit_clean OracleBar.obar_table OracleBar.obar_local OracleBar.local_obar OracleBar.obar_iff_local
-- OracleBar.pointwise_obar and cantor_fan_bar use Classical.choice: the fan theorem is the one classical step.
-- OracleFan.fan, cantor_fan, cantor_fan_w and cantor_lift_oracle use Classical.choice (the fan theorem is classical); not in the gate.
#audit_clean Fan.agree_iff_pre Fan.pre_take Fan.pre_wordBits Fan.headStep_sound Fan.headStep_app_of_step Fan.stepO?_whnf Fan.stepO?_sound Fan.stepO?_complete Fan.runO_whnf Fan.runO_of_steps Fan.runO_steps
#audit_clean Fan.Rel.refl Fan.Rel.mono Fan.Rel.emb_left Fan.Rel.step Fan.Rel.stepsN Fan.transfer Fan.isBoolT?_emb Fan.isBoolT?_some Fan.barF_sound Fan.barF_bar
#audit_clean Fan.fanDelta_localO Fan.fanDelta_cantor_fan Fan.fanDelta_cantor_lift Fan.kleene_refutes_fan
-- Fan.fanDelta_classical proves FanDelta from OracleFan.fan: classical, and the only place the fan theorem is used as a fact.
-- Fan.fanDelta_cantor_fan reproduces cantor_fan with FanDelta as a hypothesis in place of Classical.choice.
#audit_clean FanReverse.stepsNO_headO FanReverse.HeadO.trans FanReverse.stepsNO_left FanReverse.HeadO.left FanReverse.HeadO.of_run FanReverse.HeadO.ora FanReverse.shiftN_apply FanReverse.shiftN_shiftN
#audit_clean FanReverse.M_unroll FanReverse.iterI_head FanReverse.Xk_unroll FanReverse.shifts_tl FanReverse.shifts_Ktl FanReverse.shifts_double FanReverse.isIdx_c0 FanReverse.isIdx_headO FanReverse.isIdx_succ FanReverse.isIdx_dbl FanReverse.isIdx_upd
#audit_clean FanReverse.look_spec FanReverse.hd_spec FanReverse.w_spec FanReverse.bs_spec FanReverse.enc_append FanReverse.decode_encStep FanReverse.decode_foldl FanReverse.decode_enc FanReverse.βB_enc
#audit_clean FanReverse.append_pre_succ FanReverse.loop_run FanReverse.loopSem_spec FanReverse.FB_run FanReverse.FB_total FanReverse.boolT_emb_inj FanReverse.headO_stepsNO_eq FanReverse.pre_flip
#audit_clean FanReverse.localO_localO' FanReverse.localO'_fanDelta FanReverse.localO_fanDelta FanReverse.fanDelta_iff FanReverse.fanDelta_iff'
-- FanReverse.fanDelta_iff, fanDelta_iff': the decidable fan theorem is equivalent, over this gate, to "every oracle-total oracle functional has a modulus over the oracle points" (with or without the bound on the run). Equivalence, not independence: that FanDelta is unprovable in the gate is not a theorem here.

-- Head normal forms of pure S (Dance of the Starlings Q10): the fold invariant, completeness, Fig. 5.14 is a homomorphic image of the fold; the hard direction (soundness of the fold) is a hypothesis of q10_of_soundness, discharged in HnfSound
#audit_clean HnfS.PureS.app_inv HnfS.PureS.not_K HnfS.PureS.not_I HnfS.ontoB_eq HnfS.phi_onto HnfS.closedB_eq HnfS.compatB_eq HnfS.hnfB_eq HnfS.homB_eq HnfS.rejectB_eq HnfS.β_lt HnfS.compat HnfS.hnf_blocks HnfS.hom HnfS.reject
#audit_clean HnfS.fold_lt HnfS.wstep_pure HnfS.fold_wsteps HnfS.fold_hnf HnfS.no_hnf_of_bot HnfS.dance_fold HnfS.dance_rejects_iff HnfS.dance_wsteps HnfS.q10_rejecting HnfS.q10_of_soundness

-- Soundness of the fold, so Dance of the Starlings Q10 outright (HnfSound.q10): a weight summed along the frame's walk, checked on windows
#audit_clean HnfSound.windowB_eq HnfSound.potB_eq HnfSound.zeroB_eq HnfSound.towerB_eq HnfSound.absorbB_eq HnfSound.window HnfSound.pot HnfSound.beta_ne_zero HnfSound.tower_entry HnfSound.absorb HnfSound.spine_foldl HnfSound.pure_eq_foldl HnfSound.spine_pure HnfSound.walk_append HnfSound.walk_spine
#audit_clean HnfSound.AllH.head HnfSound.walk_bot HnfSound.allH_of_walk HnfSound.allH_spine HnfSound.walk_lt HnfSound.wt_append HnfSound.wt_le_pot HnfSound.nS_append HnfSound.fold_eq_zero HnfSound.wstep_foldl HnfSound.root_step HnfSound.lex3 HnfSound.measure_dec HnfSound.isHnf_of_short HnfSound.sound HnfSound.sound_head HnfSound.headChain_uniq HnfSound.q10

-- Fold death certificates (UNIV-P4-DEATH): Claim D (K ≤ 5), LIVE-S in fold form (K ≤ 8·|β|, rank certificate), fold(𝓛 Sⁿ) = 12, DEPTH-2 (a)–(c), Theorem EX; depth2_iff and depth2_one use HnfSound.sound
#audit_clean HnfDeath.dB_eq HnfDeath.potB_eq HnfDeath.topB_eq HnfDeath.langB_eq HnfDeath.deadB_eq HnfDeath.depthAnyB_eq HnfDeath.depthB_eq HnfDeath.eAliveB_eq HnfDeath.sedB_eq HnfDeath.seeB_eq HnfDeath.exB_eq
#audit_clean HnfDeath.fold_ne_zero HnfDeath.appS_pure HnfDeath.pure_of_appS HnfDeath.fold_appS HnfDeath.it0_add HnfDeath.getD_pure HnfDeath.chainT_pure HnfDeath.it0_lt HnfDeath.D_fold HnfDeath.pot_step HnfDeath.bot_of_pot HnfDeath.chain_mono HnfDeath.chain_strict HnfDeath.liveS_fold
#audit_clean HnfDeath.lang_facts HnfDeath.it0_A0 HnfDeath.it0_twelve HnfDeath.fold_InL HnfDeath.fold_InL_four HnfDeath.depth2_any HnfDeath.depth2 HnfDeath.depth2_iff HnfDeath.depth2_one HnfDeath.survivors HnfDeath.ex_drain

-- Productive S-terms (Dance of the Starlings Q5), the easy half: every term of a non-rejected class of the 39-class S-model is productive (HnfProd.easy)
#audit_clean HnfProd.closedB_eq HnfProd.slawB_eq HnfProd.absorbB_eq HnfProd.startB_eq HnfProd.reachBitsB_eq HnfProd.pairsClosedB_eq HnfProd.b1B_eq HnfProd.γ_lt HnfProd.slaw HnfProd.absorbL HnfProd.absorbR HnfProd.cls_lt HnfProd.wstep_cls HnfProd.wsteps_cls HnfProd.reach_of_bits HnfProd.pair_mem HnfProd.b1 HnfProd.spine_absorb HnfProd.headChain_wsteps HnfProd.easy

-- Lemma B0: a term with an hnf-less subterm is not productive (its Boehm tree stops at a finite depth)
#audit_clean HnfB0.BotAt.succ HnfB0.foldl_bot HnfB0.app_left HnfB0.step HnfB0.chain HnfB0.not_Pk HnfB0.botAt_of_sub HnfB0.B0

-- Dance of the Starlings Q5 given hypothesis (A) (MinimalPairs, discharged by HnfCert.minimalPairs below): productive iff class != 37
#audit_clean HnfQ5.wstep_S HnfQ5.wstep_Sa HnfQ5.wstep_Sab HnfQ5.wsteps_S HnfQ5.wsteps_Sa HnfQ5.wsteps_Sab HnfQ5.items_join HnfQ5.pk_succ_iff HnfQ5.fold_ne_of_chain HnfQ5.transport HnfQ5.pk_wsteps HnfB0.Sub.trans HnfB0.Sub.pure HnfQ5.sub_of_spine HnfQ5.sub_wsteps HnfQ5.prod_sub HnfQ5.hard_of_A HnfQ5.q5_of_A

-- Dance of the Starlings Q5, unconditionally: hypothesis (A) discharged by the kernel-checked certificate (HnfCert*, HnfCertK/*); size laws L0/L1/LA; checker soundness
#audit_clean HnfCertLaws.chain_factor HnfCertLaws.L0 HnfCertLaws.L1 HnfCertLaws.LA HnfCert.pst_app HnfCert.exact_size HnfCert.minsz_le HnfCert.splits_complete HnfCert.unf_s2 HnfCert.run_sound HnfCert.claims_sound HnfCert.minimalPairs_of_checks HnfCert.minimalPairs HnfCert.q5
-- The certificate's supporting lemmas (tables, instances, run and split soundness, chunk reassembly)
#audit_clean HnfCertLaws.tsz_pos HnfCertLaws.foldl_append_one HnfCertLaws.chain_spine HnfCertLaws.spine_S_app HnfCertLaws.spine_S HnfCertLaws.L1aux HnfCert.γN_eq HnfCert.βN_eq HnfCert.pst_div HnfCert.pst_mod HnfCert.pst_S HnfCert.accN_pst HnfCert.eq_S_of_pst HnfCert.pst_wsteps
#audit_clean HnfCert.reach_eq HnfCert.pst_reach HnfCert.accs_eq HnfCert.pst_accs HnfCert.exactOK_all HnfCert.exact_S HnfCert.minsz_S HnfCert.shapes01 HnfCert.unf_s0 HnfCert.unf_s1 HnfCert.Inst.pure HnfCert.Inst.st HnfCert.mkV_zero HnfCert.mkV_ne
#audit_clean HnfCert.mkVR_zero HnfCert.mkVR_ne HnfCert.inst_mkV HnfCert.InstR.pure HnfCert.InstR.st HnfCert.mkA_inst HnfCert.mkVR_inst HnfCert.eval_const HnfCert.eval_add HnfCert.eval_shift HnfCert.sz_bound HnfCert.F2.append HnfCert.F2.length HnfCert.F2.get
#audit_clean HnfCert.build_inst HnfCert.spine_inst HnfCert.np_of_sub HnfCert.np_of_wsteps HnfCert.wsteps_foldl HnfCert.sub_foldl_head HnfCert.sub_foldl_arg HnfCert.hasBot_sound HnfCert.gen_sound HnfCert.find_sub HnfCert.lookup_sound HnfCert.grade_sound HnfCert.claimOK_sound HnfCert.pairClose_sound
#audit_clean HnfCert.F2.inv3 HnfCert.step_inst HnfCert.arg_inst HnfCert.cls_args HnfCert.eq_SS HnfCert.exact1 HnfCert.unfold_inst HnfCert.foldl_bind_none HnfCert.foldl_bind_mem HnfCert.hnf_sound HnfCert.occ_len HnfCert.occ_mem HnfCert.eval_unit HnfCert.comp_szOf
#audit_clean HnfCert.toRT_spec HnfCert.mins_le HnfCert.replaceK_none HnfCert.replaceK_spec HnfCert.split_sound HnfCert.CBST.sub_append HnfCert.all_node HnfCert.all_at HnfCert.all_take_drop HnfCert.all_step HnfCert.rootsCovered_eq HnfCert.all_claims

-- Top-termination of pure S (Waldmann 1998, ch. 7): no reduction of closed S-terms rewrites the root infinitely often (TopTerm.top_termination); standardization bridge, Waldmann 7.3 and 7.5 in block language
#audit_clean TopTerm.RSteps.of_wsteps TopTerm.HRun.of_steps TopTerm.RSteps.first TopTerm.parI_S3 TopTerm.parIs_S3 TopTerm.bridge TopTerm.perpetual_from TopTerm.perpetual_rsteps TopTerm.not_perpetual TopTerm.HRun.pred TopTerm.HRun.step TopTerm.fin_of_step
#audit_clean TopTerm.fin_of_steps TopTerm.step_foldl TopTerm.headChain_steps TopTerm.no_step_hnf TopTerm.fin_of_hnf TopTerm.fin_of_fold TopTerm.hrun_bot_fun TopTerm.fin_of_bot_fun TopTerm.qAppB_eq TopTerm.qqqB_eq TopTerm.q_app TopTerm.qqq
#audit_clean TopTerm.qqq_bot TopTerm.qt_S TopTerm.ne_S_of_qt TopTerm.qt_app_ne TopTerm.qt_app_right TopTerm.qt_app_left TopTerm.qt_of_S_app TopTerm.qq_qt TopTerm.qq_pure TopTerm.qq_mk TopTerm.RC.pure TopTerm.rc_of_not_qt
#audit_clean TopTerm.reach_qqq_app TopTerm.reach_qq_head TopTerm.reach_bot_head TopTerm.reach_rc TopTerm.reach_q2 TopTerm.reach_R1 TopTerm.reach_R2 TopTerm.step_two TopTerm.steps_two TopTerm.steps_S1 TopTerm.hnf_of TopTerm.steps_STS
#audit_clean TopTerm.steps_STT TopTerm.steps_T TopTerm.stp2 TopTerm.hnf2_cases TopTerm.reach_qqq_qq TopTerm.reach_T TopTerm.reach_hnf2 TopTerm.reach_qqq TopTerm.qt_sub TopTerm.ne_S_of_sub_app TopTerm.last2_step TopTerm.inv_steps
#audit_clean TopTerm.seg TopTerm.isHnf_S1 TopTerm.root_next TopTerm.reach_L4 TopTerm.reach_L3 TopTerm.reach_L2 TopTerm.reach_L1 TopTerm.reach_all TopTerm.top_termination

#audit_clean TopTerm.reach_of_step TopTerm.reach_of_steps TopTerm.reach_of_hnf TopTerm.reach_of_bot_fun TopTerm.reach_of_fold TopTerm.fin_of_reach

-- No head recurrence in pure S, the cases k = 0 and k = 1 (HeadRec): no closed S-term t has
-- t →h⁺ t (no_head_cycle) or t →h⁺ t X (no_head_recurrence_one); the last-argument lemmas
-- (split, last_wrap, last2) and the two self-reference lemmas (no_snd_self, no_fst_self).
-- The case k ≥ 2 is in the third HeadRec block (no_head_recurrence).
#audit_clean HeadRec.sz_pos HeadRec.sz_arg_lt HeadRec.sz_fun_lt HeadRec.ne_app_arg HeadRec.steps_pure HeadRec.step_inv
  HeadRec.step_two HeadRec.steps_S HeadRec.steps_last HeadRec.step_to_S2 HeadRec.Wrap.sz_le HeadRec.Wrap.trans
  HeadRec.Wrap.app_eq HeadRec.last_wrap HeadRec.split HeadRec.last2_grown HeadRec.last2 HeadRec.no_snd_self
  HeadRec.no_fst_self HeadRec.no_head_cycle HeadRec.no_steps_self_app HeadRec.no_head_recurrence_one
-- Bottom-lex monotonicity (steps_blex), the last root redex (last_root), and EFR ⟺ NHR(k ≥ 1)
-- (nhr_iff_efr): no t →h⁺ t X⃗ with |X⃗| ≥ 1 iff no x z →h⁺ S x y z Y⃗.  Both sides are proved in the next block.
-- Self Front Return with ≥ 2 arguments is a recurrence (recurrence_of_sfr); it follows from EFR (sfr_of_efr), proved below.
#audit_clean HeadRec.BLex.trans HeadRec.BLex.ne HeadRec.BLex.last HeadRec.BLex.inv HeadRec.step_blex HeadRec.steps_blex
  HeadRec.BLex.rargs HeadRec.steps_rargs HeadRec.last_wrap_of_blex HeadRec.no_head_cycle_of_blex
  HeadRec.Plus.steps HeadRec.plus_of_steps_ne HeadRec.apps_snoc HeadRec.steps_apps HeadRec.sz_le_apps HeadRec.sz_lt_apps
  HeadRec.pure_apps HeadRec.apps_eq_app HeadRec.last_root HeadRec.efr_of_recurrence HeadRec.recurrence_of_efr
  HeadRec.app_ne_S3_apps HeadRec.ne_apps HeadRec.nhr_iff_efr HeadRec.recurrence_of_sfr HeadRec.sfr_of_efr
-- No ground loops (Waldmann 2000, Thm 8 – Cor. 17), by labelling: the labelled system terminates (acc_all),
-- bounded reduction terminates (bsn), no closed S-term has t →⁺ C[t] under weak reduction (no_ground_loop).
-- Hence no head recurrence for every k (no_head_recurrence, nhr), and efr, sfr, no_self_subterm.
#audit_clean HeadRec.acc_app_aux HeadRec.acc_app HeadRec.acc_all HeadRec.BStep.mono HeadRec.BSteps.mono HeadRec.BStep.weak
  HeadRec.bstep_of_wstep HeadRec.bsteps_of_wsteps HeadRec.forget_app_inv HeadRec.forget_S_inv HeadRec.forget_tag
  HeadRec.cons_tag HeadRec.rd_bstep HeadRec.lift HeadRec.bsn HeadRec.Sub.trans HeadRec.BSteps.left HeadRec.BSteps.right
  HeadRec.sub_replay HeadRec.no_ground_loop HeadRec.sub_apps HeadRec.no_head_recurrence HeadRec.nhr HeadRec.efr HeadRec.sfr
  HeadRec.no_self_subterm
-- Theorem H (HeadRecF): for closed S-terms, t ->>_f u by f-steps (no contracted redex is the argument of an
-- application), t ->> w by weak reduction and u a subterm of w force w = u (theorem_H).  By confluence and unique
-- normal forms of the labelled system (confluent, nf_unique), exact lifting of f-steps (fstep_tag), label monotonicity (le_sim).
#audit_clean HeadRec.IStep.weak HeadRec.FStep.weak HeadRec.FSteps.weak HeadRec.FStep.left
  HeadRec.fstep_of_step HeadRec.fsteps_of_steps HeadRec.lsz_pos HeadRec.LSteps.single HeadRec.LSteps.trans
  HeadRec.LSteps.left HeadRec.LSteps.right HeadRec.LStep.mono HeadRec.LSteps.mono HeadRec.lsz_lstep
  HeadRec.lsz_lsteps HeadRec.s2_dec HeadRec.lstep_dec HeadRec.nf_exists HeadRec.Normal.steps_eq
  HeadRec.root_join HeadRec.local_confluent HeadRec.confluent HeadRec.nf_unique HeadRec.Le.lsz_eq
  HeadRec.le_sim HeadRec.le_sims HeadRec.cons_le_tag HeadRec.rd_istep HeadRec.istep_tag HeadRec.fstep_tag
  HeadRec.fsteps_tag HeadRec.lifts HeadRec.sub_lift HeadRec.h_core HeadRec.theorem_H HeadRec.no_f_loop
  HeadRec.no_head_reduct_inside HeadRec.no_proper_ground_loop HeadRec.nhr_of_theorem_H

-- Infinitary normal forms of pure S (S2): every infinite reduction of a finite S-term converges (InfSN.not_weakInf); prefixes of t^inf exist, are unique and redex-free (InfNF.nf_exists, nf_unique, nf_redexFree); productive iff no node of t^inf has an infinite left spine (InfNF.prod_iff_nodes), decided by the 39-state automaton (InfNF.nodes_iff_cls)
#audit_clean InfSN.WStepD.weak InfSN.wstep_depth InfSN.hrun_hnf InfSN.hrun_bound InfSN.root_bound InfSN.red_wsteps InfSN.red_le InfSN.red_pure InfSN.root_of_stepLe0 InfSN.weakInf0_rsteps InfSN.not_weakInf0 InfSN.eventually_none
#audit_clean InfSN.stepLe_succ_inv InfSN.wstepD_app InfSN.wstepD_app_inv InfSN.red_S InfSN.not_weakInf InfNF.steps_pure InfNF.steps_fold InfNF.steps_cmp InfNF.steps_from_S InfNF.steps_from_hnf InfNF.steps_bot_fun InfNF.stable_pure_bot
#audit_clean InfNF.nf_bwd InfNF.nf_exists InfNF.nf_unique InfNF.PT.isS2_true InfNF.nf_shape InfNF.root_not_redex InfNF.nf_redexFree InfNF.nf_approx InfNF.nf_coherent InfNF.wstep_from_S InfNF.wsteps_from_S InfNF.wstep_app_result
#audit_clean InfNF.wsteps_app InfNF.wsteps_to_S InfNF.stable_wstep InfNF.stable_wsteps InfNF.nf_wsteps InfNF.nf_wsteps_back InfNF.normal_left InfNF.normal_right InfNF.normal_fold InfNF.normal_hnf InfNF.nf_normal InfNF.cut_full
#audit_clean InfNF.normal_of_cut InfNF.nf_finite_iff InfNF.leftInf_of_bot InfNF.left_short InfNF.leftInf_iff InfNF.node_pure InfNF.node_trans InfNF.node_prod InfNF.prod_iff_nodes InfNF.nodes_iff_cls

-- The word problem for S, floor theorems (WordProblem; S3 phase 1): conversion is joinability (conv_iff_join); convertible terms have equal t^inf (infEq_of_conv); Lock 1 when one side normalizes (lock1_normalizing); a computable fuel-indexed prefix function, sound, monotone, total and equal to NF (pre, pre_sound, pre_mono, pre_total, pre_iff); the two searches (conv_iff_joinWithin, differ_iff_apart, not_conv_of_differ) and what Lock 1 gives (lock1_conv_iff, lock1_not_conv_iff; with Markov's principle as a hypothesis, lock1_mp_decides); the hnf decomposition (infEq_hnf, hnf_decomp, conv_of_children, lock1_hnf_children).  Lock1 itself is a definition, not a theorem.  Definitions are listed too, so that the computable functions are seen to use no choice.
#audit_clean WordProblem.Conv WordProblem.Conv.of_wsteps WordProblem.conv_iff_join WordProblem.Conv.appL WordProblem.Conv.appR WordProblem.Conv.app WordProblem.InfEq WordProblem.InfApart
#audit_clean WordProblem.Lock1 WordProblem.InfEq.refl WordProblem.InfEq.symm WordProblem.InfEq.trans WordProblem.infEq_of_imp WordProblem.infEq_iff_common WordProblem.infApart_not_infEq WordProblem.infEq_iff_not_apart
#audit_clean WordProblem.infEq_of_wsteps WordProblem.infEq_of_conv WordProblem.cut_inj WordProblem.lock1_normalizing WordProblem.isHnfB WordProblem.isHnfB_iff WordProblem.stableB WordProblem.stableB_iff
#audit_clean WordProblem.mkApp WordProblem.mkApp_some WordProblem.pre WordProblem.pre_zero WordProblem.pre_S WordProblem.pre_app WordProblem.pre_K WordProblem.pre_I
#audit_clean WordProblem.pre_app_zero WordProblem.pre_sound WordProblem.pre_mono WordProblem.pre_mono_add WordProblem.pre_mono_le WordProblem.pre_stable WordProblem.pre_total WordProblem.pre_iff
#audit_clean WordProblem.rootRed WordProblem.reducts WordProblem.rootRed_sound WordProblem.mem_reducts WordProblem.reachN WordProblem.reachN_sound WordProblem.reachN_self WordProblem.reachN_succ
#audit_clean WordProblem.reachN_le WordProblem.reachN_complete WordProblem.joinWithin WordProblem.joinWithin_iff WordProblem.conv_iff_joinWithin WordProblem.prefixDifferAt WordProblem.prefixDifferAt_iff WordProblem.prefixDiffer
#audit_clean WordProblem.differ_iff_apart WordProblem.not_conv_of_differ WordProblem.lock1_conv_iff WordProblem.lock1_not_conv_iff WordProblem.Lock1Sep WordProblem.lock1Sep_not_conv_iff WordProblem.MP WordProblem.lock1Sep_of_lock1
#audit_clean WordProblem.lock1_of_lock1Sep WordProblem.lock1_mp_not_conv_iff WordProblem.lock1_mp_decides WordProblem.lock1_mp_em WordProblem.nf_hnf_app WordProblem.nf_hnf_app_inv WordProblem.not_infEq_S_app WordProblem.infEq_hnf_app
#audit_clean WordProblem.HnfMatch WordProblem.infEq_hnf WordProblem.hnf_decomp WordProblem.infEq_fold WordProblem.hnf_decomp_ex WordProblem.HnfMatch.conv WordProblem.conv_of_children WordProblem.lock1_hnf_children

-- The word problem for S, Small Join (SmallJoin; S3 route 1): a weak step never shrinks a pure term (sz_wstep); the reducts of size <= s are a computable finite list (reductsUpTo, mem_reductsUpTo; the fuel bound uses no_ground_loop via path_nodup); under the hypothesis SmallJoin g, convB g decides conversion (smallJoin_decides, smallJoin_em, smallJoinDecidable), with no Markov principle.  The family t_k, u_k: convertible (conv_family, common reduct of size 6k+12), and every common reduct has size >= 3k+10 = max + k (family_lower), so no bound max + c is a Small Join bound (not_smallJoin_max_add).  SmallJoin itself is a definition, not a theorem.  Definitions are listed too.
#audit_clean WordProblem.sz_app_ge WordProblem.sz_wstep WordProblem.sz_wsteps WordProblem.gen WordProblem.mem_gen WordProblem.rm WordProblem.length_rm WordProblem.mem_rm
#audit_clean WordProblem.length_le_of_nodup_subset WordProblem.path_nodup WordProblem.reductsUpTo WordProblem.reductsUpTo_sound WordProblem.mem_reductsUpTo WordProblem.convWithin WordProblem.convWithin_iff WordProblem.conv_of_convWithin
#audit_clean WordProblem.SmallJoin WordProblem.convB WordProblem.smallJoin_decides WordProblem.smallJoin_em WordProblem.smallJoinDecidable WordProblem.ArgS WordProblem.argS_pure WordProblem.no_step_S
#audit_clean WordProblem.no_step_SS WordProblem.no_step_SSS WordProblem.argS_wstep WordProblem.cr WordProblem.cr_app WordProblem.cr_app_pos WordProblem.cr_pos_normal WordProblem.rk
#audit_clean WordProblem.rk_app WordProblem.cr_le_rk WordProblem.cr_app_le WordProblem.rk_step WordProblem.argS_rk WordProblem.pot_wsteps WordProblem.Family.P WordProblem.Family.Q
#audit_clean WordProblem.Family.R WordProblem.Family.fk WordProblem.Family.gk WordProblem.Family.tk WordProblem.Family.uk WordProblem.Family.wk WordProblem.Family.sz_fk WordProblem.Family.sz_gk
#audit_clean WordProblem.Family.sz_tk WordProblem.Family.sz_uk WordProblem.Family.sz_wk WordProblem.Family.PR_step WordProblem.Family.tk_join WordProblem.Family.uk_join WordProblem.Family.conv_family WordProblem.Family.fk_ne
#audit_clean WordProblem.Family.gk_ne WordProblem.Family.argS_fk WordProblem.Family.argS_tk WordProblem.Family.argS_Q WordProblem.Family.argS_gk WordProblem.Family.argS_uk WordProblem.Family.pure_tk WordProblem.Family.pure_uk
#audit_clean WordProblem.Family.cr_fk WordProblem.Family.rk_tk WordProblem.Family.tk_clean_lower WordProblem.Family.family_lower WordProblem.Family.smallJoin_lower WordProblem.Family.not_smallJoin_max_add

-- Graph reduction with update in place, sound and complete against L1, never more contractions
#audit_clean Graph.Dec.det Graph.dec_spine Graph.spine_dec Graph.spine_ne Graph.dec_update Graph.gstep_sound
  Graph.gstep_inv Graph.gstep_none Graph.grun_sound Graph.grun_halts Graph.grun_mono Graph.grun_le
  Graph.loadT_spec Graph.inv_load Graph.graph_sound Graph.graph_complete Graph.graph_leaf
  Graph.wstep_whnf Graph.wsteps_whnf Graph.graph_spine

-- The read-write memory argument: timestamped multiset balance gives last-write reads, and honest runs balance
#audit_clean RWMem.cnt_le_one RWMem.least RWMem.lastW_of RWMem.left_le_one RWMem.no_double RWMem.rw_step
  RWMem.rw_sound RWMem.cnt_set RWMem.rw_complete

-- The graph machine under the memory argument: one access a step, an accepted trace is the honest run,
-- honest runs are accepted at every budget from the halt, and the accepted trace is unique
#audit_clean GraphMem.ustep_halt GraphMem.sim_some GraphMem.sim_none GraphMem.halts_of_steps
  GraphMem.steps_of_halts GraphMem.expected_memAt GraphMem.accepts_honest GraphMem.accepts_sound
  GraphMem.lastW_congr GraphMem.expected_congr GraphMem.memAt_honest GraphMem.accepts_halted GraphMem.accepts_of_halted GraphMem.accepts_complete
  GraphMem.accepts_unique

-- The masked-column PCS satisfies the transcript simulator's PCS hypothesis exactly
#audit_clean Circuit.sumTo_digitsF Circuit.pcsCloseN_masked

-- The prover's randomness from one seed: counts move from uniform draws to the seed's at the generator's cost
#audit_clean Circuit.sumTo_mulR Circuit.sumTo_bound Circuit.prg_transfer Circuit.transcript_prg

-- Rejecting the non-generic challenges: the transcript at every generic β, without the P^2/P^4 term
#audit_clean Circuit.genB_iff Circuit.sumTo_sumN_zero Circuit.transcript_zkG Circuit.comp_transcriptG
  Circuit.sud_transcriptG Circuit.wit_transcriptG Circuit.compJ_transcriptG Circuit.compP_transcriptG

-- The composed, Sudoku and hidden-term circuits' honest tables meet the transcript theorems' hypotheses
#audit_clean Circuit.comp_honest_zk Circuit.sud_honest_zk Circuit.wit_honest_zk

-- The trace heights in the view: fixed by the statement, emitted by the simulator
#audit_clean Circuit.setBlind_h Circuit.transcript_zkGH Circuit.comp_heights Circuit.sud_heights
  Circuit.wit_heights Circuit.compJ_heights Circuit.compP_heights Circuit.comp_honest_heights
  Circuit.sud_honest_heights Circuit.wit_honest_heights

-- Masked columns of several heights: the openings hide, the PCS meets PCSCloseN exactly, every circuit's transcript has no PCS term
#audit_clean Circuit.masks_hide_multi Circuit.shaped_zero Circuit.pcsCloseN_multi Circuit.transcript_zkG_masked
  Circuit.comp_transcriptG_masked Circuit.sud_transcriptG_masked Circuit.wit_transcriptG_masked
  Circuit.compJ_transcriptG_masked Circuit.compP_transcriptG_masked
#audit_clean Circuit.PCSCloseN.post Circuit.QGroup.ext_OK Circuit.colsAt_openAll Circuit.QGroup.view_quot
  Circuit.pcsCloseN_quot Circuit.transcript_zkG_quot Circuit.comp_transcriptG_quot
  Circuit.sud_transcriptG_quot Circuit.wit_transcriptG_quot Circuit.compJ_transcriptG_quot
  Circuit.compP_transcriptG_quot

-- The quotient's chunks: a polynomial over F through one point of the extension, the chunks hide all but what the
-- verifier recombines, the simulator's canonical chunks, the PCS with chunks, every circuit's transcript
#audit_clean Circuit.M4.sol0 Circuit.M4.sol1 Circuit.M4.sol2 Circuit.M4.sol3 Circuit.solve_spec Circuit.mz_gen_det
  Circuit.interpSZ_spec Circuit.wsumR_vadd Circuit.wsumR_vaddE Circuit.shiftK_spec Circuit.chunks_hide
  Circuit.agree_of_shows Circuit.canon_shows Circuit.chunks_sim Circuit.chunks_recombine Circuit.chunks_recombineE Circuit.csets_sim
  Circuit.pcsCloseN_chunks Circuit.transcript_zkG_chunks Circuit.comp_transcriptG_chunks
  Circuit.sud_transcriptG_chunks Circuit.wit_transcriptG_chunks Circuit.compJ_transcriptG_chunks
  Circuit.compP_transcriptG_chunks
#audit_clean Circuit.sumTo_split Circuit.PCSCloseN.indep Circuit.pcsCloseN_rand
#audit_clean Circuit.ev_add Circuit.ev_smul Circuit.ev_split Circuit.ev_ffold Circuit.fold_formula Circuit.friPath_add
  Circuit.friLast_add Circuit.friView_add Circuit.fri_hides_of_cancel
#audit_clean Circuit.mask_shift_ood Circuit.masks_shift Circuit.masks_shift_multi Circuit.openMulti_eq
  Circuit.openMulti_of_rel Circuit.four_gam Circuit.wcomb_cwShift Circuit.mat_cancel Circuit.cwShift_vanish
  Circuit.cw_rel Circuit.cws_rel Circuit.chunkPolys_rel Circuit.batch_eq Circuit.cwOpen_eq Circuit.fri_hides
#audit_clean Circuit.chunks_shiftV Circuit.chunksView_eq Circuit.vanish_of_open_rel Circuit.vsum_dshift
  Circuit.wsumR_rcomb Circuit.lcv_chunkPoly Circuit.rows_rel Circuit.firstPolys_get Circuit.firstDiffs_get
  Circuit.rcomb_sl Circuit.cwShift_get Circuit.chunkDiffs_get Circuit.cw_entry Circuit.cw_rows
#audit_clean Circuit.csets_shift Circuit.csView_sets Circuit.tab_rel Circuit.relAll_append Circuit.cwRel_append
  Circuit.relAll_of_get Circuit.cwRel_of_get Circuit.pieces_vadd Circuit.tab_all
#audit_clean Circuit.tabs_all Circuit.trace_all Circuit.recOK_canon Circuit.tabsOK_of Circuit.pcsCloseN_fri
  Circuit.PCSCloseN.family Circuit.pcsCloseN_friR Circuit.transcript_zkG_fri Circuit.comp_transcriptG_fri
  Circuit.sud_transcriptG_fri Circuit.wit_transcriptG_fri Circuit.compJ_transcriptG_fri Circuit.compP_transcriptG_fri
#audit_clean Circuit.M4.det_rev Circuit.mz_det_eq Circuit.mz_generic Circuit.generic_ofF_ne Circuit.generic_apow_ne
  Circuit.pcsCloseN_fri_generic Circuit.cset_ok_of_generic Circuit.nongeneric_count
#audit_clean Circuit.PCSCloseN.commit
-- Honest chunks meet RecOK: the recombination is the quotient
#audit_clean Circuit.rpoly_val Circuit.rpoly_on Circuit.rpoly_len Circuit.rpoly_quot Circuit.rpoly_valE
  Circuit.nsum_allL Circuit.nsumE_allL Circuit.shows_of_quot Circuit.shows_of_honest Circuit.shows_congr
  Circuit.recOK_of_honest
-- On cosets the selectors are normalized from each first point
#audit_clean Circuit.fval_coset Circuit.pr_rot Circuit.pr_inv Circuit.coset_const Circuit.opv_congr
  Circuit.sel_of_coset Circuit.quotOK_of_coset Circuit.cdiv Circuit.cdivE Circuit.qtg_ctg Circuit.qtgE_ctgE
  Circuit.chunkOf_eval Circuit.dis_of_nodup Circuit.quotOK_honest
-- Plonky3's split domains: cosets of one subgroup, no repeated points (BabyBear's generators)
#audit_clean Circuit.fpow_inj Circuit.split_nodup Circuit.split_pow Circuit.quotOK_split Circuit.bbGen_chain
  Circuit.bbGen_half Circuit.bb_split
-- Plonky3's selector weights normalize at each first point
#audit_clean Circuit.opv_ne Circuit.first_of_cis
-- The honest quotient of an AIR: its identity, its size, its targets from the openings
#audit_clean Circuit.fval_fshift Circuit.fvalE_fshift Circuit.fval_epoly Circuit.fvalE_epoly Circuit.epoly_length
  Circuit.fval_fdivH Circuit.fdivH_length Circuit.fdivH_rel Circuit.fval_cpoly Circuit.fvalE_cpoly Circuit.cpoly_length
  Circuit.air_quot Circuit.fval_stdRho Circuit.fvalE_stdRho Circuit.shows_air
-- A coset's vanishing polynomial is xⁿ - sⁿ; Plonky3's selectors
#audit_clean Circuit.fval_lowv Circuit.fvan_coset_pow Circuit.sel_first Circuit.sel_last
-- The constraints vanish on the trace domain, from Sat
#audit_clean Circuit.p3Sels Circuit.hvan_of_sat Circuit.quot_length_le Circuit.shows_sat Circuit.p3_deg
  Circuit.epoly_plen Circuit.cpoly_plen Circuit.quot_fits
-- The base coordinates fold back to the verifier's check
#audit_clean Circuit.recomb_step Circuit.fold_back Circuit.recomb_mul Circuit.airTgE_back Circuit.wq_step
  Circuit.fold_ext Circuit.airTgE_ext Circuit.hvan_eq4 Circuit.foldEE_append Circuit.airTgE_mixed
-- The targets from the opened values
#audit_clean Circuit.idxIn_spec Circuit.eval_win Circuit.ρOpen_honest Circuit.ρOpenE_honest Circuit.airTg_open
  Circuit.airTgE_open Circuit.mcol_on_T Circuit.mpolys_getD Circuit.sat_cut Circuit.shows_open
-- An AIR's quotient table in the composed hiding PCS
#audit_clean Circuit.ppoly_allL Circuit.airTg_qs Circuit.airTgE_qs Circuit.openMulti_at Circuit.coord_shows
  Circuit.recOK_air Circuit.tabsHonest_air Circuit.pcsCloseN_fri_air Circuit.tabsHonest_cons
  Circuit.friN_air Circuit.pcsCloseN_fri_air_draw Circuit.fallback Circuit.tabsHonest_list Circuit.pcsCloseN_fri_tabs
-- Plonky3's chunks built; BabyBear's trace domain and masks
#audit_clean Circuit.airQTab_ok Circuit.opv_hc Circuit.p3_doms Circuit.p3_allL Circuit.p3_static Circuit.bb_trace Circuit.bb_masks
  Circuit.pcsCloseN_fri_bb
-- The corpus circuit's AIR facts
#audit_clean Circuit.base_p3ok Circuit.base_facts Circuit.pcsCloseN_fri_base Circuit.base_lup
-- Quotient tables over several groups (the main and permutation traces)
#audit_clean Circuit.openAll_honest Circuit.honest_append Circuit.ρOpen_honest_gen Circuit.ρOpenE_honest_gen
  Circuit.airTg_open_gen Circuit.airTgE_open_gen Circuit.coord_shows_gen Circuit.colsOn_mpolys Circuit.honest_cat
  Circuit.colsOn_cat Circuit.recOK_airG Circuit.tabsHonest_gen Circuit.tabsHonest_canon Circuit.pcsCloseN_fri_gen
-- LogUp's constraints as constraints: completeness and shape
#audit_clean Circuit.fracQ_eval Circuit.lup_rows Circuit.lup_sat Circuit.QP_mul Circuit.lup_shape
  Circuit.corpus_lup_ok Circuit.base_lup_shape Circuit.corpus_withLup_shape Circuit.combV_horner
  Circuit.accV_terminal Circuit.lup_sat_terminal Circuit.cols_withPerm Circuit.hsatT_lup Circuit.corpus_plain
  Circuit.tabsHonest_corpus Circuit.goodLup_of_noAbort Circuit.pcsCloseN_fri_corpus Circuit.p3_facts Circuit.base_P3
-- The hiding circuits' AIRs meet the composed PCS's checks
#audit_clean Circuit.sud_P3 Circuit.wit_P3 Circuit.comp_P3 Circuit.sat_setBlind Circuit.blind_ok Circuit.setBlind_h_pre
  Circuit.sud_wire Circuit.wit_wire Circuit.comp_wire Circuit.preInterp_spec Circuit.tabsHonest_corpus_ite
-- A BabyBear trace group; one private table, every domain, chunk and group fact discharged
#audit_clean Circuit.bbGroup_OK Circuit.bbGroup_hgrp Circuit.bb_chunks Circuit.airQTabG_ok Circuit.tabsHonest_bb
  Circuit.gen31_pow27 Circuit.lde_off_trace
-- One Sudoku run: Balanced, Unblinded, Sat, the blinded tables and the terminals
#audit_clean Circuit.sud_run_sats Circuit.sud_run_wire
-- The Sudoku proof over its composed hiding PCS, end to end
#audit_clean Circuit.sudCols_shaped Circuit.sud_airs_P3 Circuit.sud_pcs Circuit.sud_hiding Circuit.preInterp_pre
  Circuit.sudPsim_pre
#audit_clean Circuit.lgF_pow Circuit.pow2From_pow Circuit.pow2From_ge_n Circuit.progS_height Circuit.sud_prog_height

-- Part II's interface with an additive distance: the errors add, the hybrid argument proved
#audit_clean Compose.lsum_le Compose.lsum_add Compose.lsum_const Compose.lsum_comm Compose.lsum_prod
  Compose.lprod_length Compose.CloseD.refl Compose.CloseD.symm Compose.CloseD.trans Compose.CloseD.mono
  Compose.closeD_prod Compose.PSD.aborts_le Compose.composeD Compose.chain2D Compose.chain2D_draws

-- The transcript theorems as the interface's zero knowledge
#audit_clean Circuit.sumTo_lsum Circuit.sumN_lsum Circuit.lsum_tdraws Circuit.closeD_of_transcriptG Circuit.comp_closeD

-- The composed circuit as a PSD, its zero knowledge proved; the jet circuits' honest heights public
#audit_clean Circuit.comp_entries Circuit.assigns_ne Circuit.tdraws_ne Circuit.compPSD Circuit.composeC
  Circuit.compJ_honest_heights Circuit.compP_honest_heights

-- From an accepted witness to an accepted run, within the budget; from a realizer to a proof
#audit_clean Circuit.termAt_of_otermAt Circuit.citer_add Circuit.citer_prefix Circuit.findIdx_least
  Circuit.decode_K Circuit.seg_run Circuit.citer_seg_mono Circuit.citer_seg_lt Circuit.decode_start
  Circuit.crun_heap Circuit.seg_from Circuit.segs Circuit.cend_eq Circuit.acceptsC_of_eval Circuit.crun_fits
  Circuit.crel_of_eval Circuit.same_of_shape Circuit.fillB_leafAt Circuit.build_len Circuit.build_wf
  Circuit.regionOf'_spec Circuit.accepted_run Circuit.realizer_run Circuit.composeC_accepted
  Circuit.composeC_realizer Circuit.or_region Circuit.or_budget Circuit.or_run

-- Fiat–Shamir round by round: adaptive hash calls, grinding, and the LogUp round under them
#audit_clean Circuit.seqSum_const Circuit.seqSum_mono Circuit.seqSum_add Circuit.fs_attempts Circuit.sumTo_pair
  Circuit.sumTo_at_zero Circuit.grind_count Circuit.logup_fs

-- Composed statements with ∃ over a hidden witness and knowledge implication through certified witness maps
#audit_clean Compose.close_inpO Compose.fmX_red Compose.phi_iffX Compose.leaf_iffX Compose.leaf_pathX
  Compose.readBackX_real Compose.real_of_acceptedX Compose.leaves_prefixX Compose.clear_shapeX
  Compose.clear_leavesX Compose.inp_red Compose.good_lift Compose.good_of_realX Compose.accepted_of_goodX
  Compose.accepted_of_realX Compose.composeX Compose.fst_real Compose.snd_real Compose.swap_real
  Compose.inl_real Compose.inr_real Compose.XS.cert Compose.real_of_acceptedXS
  CompM.shape_of_sameX CompM.checkCX_realizes
  ComposeXEx.exEq_accepts ComposeXEx.exEq_real ComposeXEx.exEq_refuses ComposeXEx.fstAnd_accepts
  ComposeXEx.fstAnd_real ComposeXEx.inlNeg_accepts ComposeXEx.inlNeg_real

-- Incremental composition without recursion: chains of proofs over public hand-offs
#audit_clean Chain.ofEval Chain.chain2 Chain.chain2_knowledge Chain.chain3_rel Chain.chainX_real Chain.chainX_knowledge
  ChainEx.stage₁_accepts ChainEx.stage₂_accepts ChainEx.chain_real ChainEx.stage₁_refuses_other

-- Data jets: the contract, closing to an implementation, Poseidon2's specification, a hidden hand-off
#audit_clean DataJet.JStep.close DataJet.JSteps.close DataJet.real_of_jet DataJet.respects_of_inj
  DataJet.notP_implements DataJet.bitsT_inj DataJet.stateT_inj DataJet.poseidon2_respects
  DataJet.hidden_chain Poseidon2.permute_matches

-- The checks of the provers' traces against Lean's tables: each view's blinding blocks as data,
-- a bus's counts in one pass, a jet run's lookup counts from its instantiations listed once
#audit_clean Circuit.compViewN_blocks Circuit.sudView_blocks Circuit.witView_blocks Circuit.compJViewN_blocks
  Circuit.compPViewN_blocks Circuit.sumMatch_append Circuit.tableSends_eq Circuit.multStep_get Circuit.multArr_go
  Circuit.multArr_get Circuit.memTable5_mult Circuit.memTableC_mult Circuit.sumTo_filterMap Circuit.sumTo_filterMap'
  Circuit.JRun.cntRoots_eq Circuit.JRun.cntHdr_eq Circuit.JRun.cntTmpl_eq Circuit.firstOcc_arr
  Circuit.TraceCheck.getD_toList

-- Every CPU row compared: each circuit's honest CPU row, its memory read from an array
#audit_clean Circuit.kindOf_G Circuit.addrAt_G Circuit.fieldsAt_G Circuit.rangeValue_G Circuit.cpuCol_G
  Circuit.foldl_cntS Circuit.cntArr_get Circuit.cpuColW_arr Circuit.cpuColC_G Circuit.cpuColC_arr
  Circuit.jetOf_G Circuit.JRun.instAt_G Circuit.JRun.cpuCol_G Circuit.JRun.insts_arr Circuit.CRun.cpuColCJ_arr
  P2Jet.boolAt_G P2Jet.bitsAt_G P2Jet.slotsOK_G P2Jet.popN_G P2Jet.take_G P2Jet.p2Row_G
  Circuit.P2Run.jetAt_G Circuit.P2Run.jetRange_G Circuit.P2Run.cpuColP_arr
  P2Jet.consecFrom_G P2Jet.stackRun_G P2Jet.p2RowS_G Circuit.P2Run.jetCAt_G Circuit.P2Run.jetSAt_G
  Circuit.P2Run.jrest_G Circuit.P2Run.js1_G

-- Poseidon2's specification: the paper's construction with Plonky3's parameters, its constants
-- the Grain LFSR's, its S-box and linear layers invertible
#audit_clean Poseidon2.Grain.rc_grain Poseidon2.Lin.dotF_unitL Poseidon2.Lin.dotF_addL
  Poseidon2.Lin.dotF_scaleL Poseidon2.Lin.lin_length Poseidon2.Lin.lin_sound Poseidon2.Lin.linRow_sound
  Poseidon2.Lin.linRows_sound Poseidon2.Lin.dot_dotF Poseidon2.Lin.matVec_rows Poseidon2.Lin.matVec_eval
  Poseidon2.Generic.plonky3_ok Poseidon2.Generic.linRows_ext Poseidon2.Generic.linRows_int
  Poseidon2.Generic.extLinear_eq Poseidon2.Generic.intLinear_eq Poseidon2.Generic.foldl_full
  Poseidon2.Generic.foldl_partial Poseidon2.Generic.permute_plonky3
  Poseidon2.Inv.gcd_7 Poseidon2.Inv.seven_e Poseidon2.Inv.pow_cycles Poseidon2.Inv.sboxInv_sbox
  Poseidon2.Inv.sbox_sboxInv Poseidon2.Inv.sbox_bijective Poseidon2.Inv.inv_of_rows
  Poseidon2.Inv.ext_inv Poseidon2.Inv.int_inv Poseidon2.Inv.extLinear_inv Poseidon2.Inv.intLinear_inv

-- Binary arithmetic in SKI, and Poseidon2 in SKI implementing the data jet
#audit_clean BitArith.wnf_sound BitArith.run BitArith.theta_unfold BitArith.add_spec BitArith.mul_spec
  BitArith.lt_spec BitArith.sub_spec BitArith.mod_step BitArith.mod_spec BitArith.mod_two_mul
  BitArith.val_bitsOf BitArith.val_lit BitArith.RepR.add BitArith.RepR.mul BitArith.RepR.mod BitArith.RepR.pow7
  Poseidon2SKI.extRound_split Poseidon2SKI.intRound_split Poseidon2SKI.bridge_sbox Poseidon2SKI.bridge_mat4
  Poseidon2SKI.bridge_mix Poseidon2SKI.bridge_sbox0 Poseidon2SKI.bridge_intLin Poseidon2SKI.comp_ok
  Poseidon2SKI.extL_ok Poseidon2SKI.intL_ok Poseidon2SKI.Ex.comp_spec Poseidon2SKI.layer_ok Poseidon2SKI.inK_spec
  Poseidon2SKI.outK_spec Poseidon2SKI.inS_spec Poseidon2SKI.outS_spec Poseidon2SKI.chain_ok
  Poseidon2SKI.rounds_ok Poseidon2SKI.rounds_fold Poseidon2SKI.P_spec Poseidon2SKI.poseidon2_implements
  DataJet.poseidon2_spec

-- The Poseidon2 table: every row whose constraints vanish computes the permutation
#audit_clean P2Air.evalF_ofN P2Air.toE_eval P2Air.eval_subst P2Air.bridge_ext P2Air.lin_ok P2Air.round_ok
  P2Air.gen_ok P2Air.rounds_spec P2Air.p2_sound P2Air.p2_sound_row
  DataJet.CSteps.close DataJet.real_of_cjet Poseidon2SKI.permute_len Poseidon2SKI.P_specN
  Poseidon2SKI.Pbits_implements Poseidon2SKI.poseidon2B_respects

-- The Poseidon2 jet in the machine, and composed statements that use it
#audit_clean P2Jet.boolAt_cases P2Jet.boolAt_ot P2Jet.bitsAt_ptrs P2Jet.bitsAt_length P2Jet.slot_ot P2Jet.push_ot
  P2Jet.pushR_length P2Jet.CStep.appL P2Jet.p2Row_cstep P2Jet.p2Row_ctr_len
  CompM.build_obuild CompM.addStmts_eq CompM.addStmtsO_spec CompM.addStmtsO_ext CompM.cHeap_eq CompM.cMachine_eq
  CompM.cMachineO_decode CompM.owstep_cstep CompM.CSteps.trans CompM.owsteps_csteps CompM.bitsAt_append
  CompM.bitsAt_det CompM.combAt_ext CompM.combAt_take CompM.normRowP_spec CompM.AcceptsCP.within
  CompM.AcceptsCP.within_ctr CompM.AcceptsCP.runs CompM.composedP_sound_of CompM.pbuild_len CompM.combRoot_public
  CompM.fill_comb CompM.range'_shift CompM.slots_bits CompM.comb_heap CompM.composedP_sound
  Poseidon2SKI.poseidon2Comb_encI Poseidon2SKI.poseidon2Comb_encO Poseidon2SKI.poseidon2Comb_spec
  Poseidon2SKI.spreadT_spec Poseidon2SKI.Pcomb_implements P2Air.permute_mod P2Air.permute_lt

-- The circuit with the Poseidon2 jet: accepted tables are a run AcceptsCP accepts
#audit_clean CompM.obuild_pbuild CompM.addStmtsO_shape CompM.cMachineO_public
  Circuit.kind_ofP2 Circuit.kindOKP_all Circuit.kind_factsP Circuit.sel_sumP2 Circuit.next_regsP2 Circuit.p2_pinsP
  Circuit.CompPOK.memHit Circuit.CompPOK.segHit Circuit.CompPOK.idxHit Circuit.CompPOK.read Circuit.CompPOK.step
  Circuit.CompPOK.halt Circuit.CompPOK.ctr_eq Circuit.CompPOK.next_ctr Circuit.CompPOK.jet_key_unique
  Circuit.CompPOK.jetReads Circuit.CompPOK.jetNext Circuit.CompPOK.pinConserve Circuit.CompPOK.poutConserve
  Circuit.CompPOK.pinPath Circuit.CompPOK.poutPath Circuit.CompPOK.pinLevel Circuit.CompPOK.poutLevel
  Circuit.accum Circuit.lowhi Circuit.canon Circuit.CompPOK.pinRead Circuit.CompPOK.poutWrite
  Circuit.CompPOK.p2vCount Circuit.CompPOK.p2Unique Circuit.CompPOK.p2wMatch Circuit.CompPOK.pinVals
  Circuit.CompPOK.poutVals Circuit.CompPOK.poutCells Circuit.CompPOK.jetOut Circuit.CompPOK.jetRow
  Circuit.cMachineO_fitsB Circuit.CompPOK.heap0 Circuit.CompPOK.regionWF Circuit.CompPOK.restart
  Circuit.CompPOK.normRow Circuit.CompPOK.acceptsCP Circuit.compPOK_ofG Circuit.verifierO_occ Circuit.compPExportG_sound
  Circuit.compPExport_sound

-- What a proof of p2pre h proves: a Poseidon2 preimage
#audit_clean P2Pre.thetaK_absorbs P2Pre.thetaK_not_K P2Pre.chk_sound P2Pre.env_J P2Pre.p2pre_meaning
  Circuit.p2preExport_sound

-- What a proof of p2commit c pat proves, and the hidden hand-off over one commitment
#audit_clean P2Commit.chkX_sound P2Commit.absorbX_steps P2Commit.selT_sound P2Commit.patO_sound
  P2Commit.cbits_inj P2Commit.p2commit_meaning P2Commit.verifierC_occ P2Commit.value_bits P2Commit.value_lt
  P2Commit.openB_commit P2Commit.handoff Circuit.p2commitExport_sound Circuit.p2commit_chain
  P2Commit.valueOnlyB_sound P2Commit.canonicalB_sound P2Commit.ok_commit P2Commit.chainB_sound
  Circuit.p2commit_chainB

-- What a proof of p2chain h proves: two jet calls, the permutation of the permutation
#audit_clean P2Chain.env_J P2Chain.env_JS P2Chain.out_length P2Chain.p2chain_meaning
  Circuit.verifierChainO_occ Circuit.p2chainExport_sound

-- The jet's verifiers accept honest bits
#audit_clean P2Complete.absorbO_K P2Complete.chk_complete P2Complete.chkX_complete P2Complete.selT_complete
  P2Complete.patO_complete P2Complete.jet_step P2Complete.p2pre_complete P2Complete.p2commit_complete

-- The verifiers with the Poseidon2 jet call it exactly once
#audit_clean P2Jet.p2Row_step P2Jet.p2Row_cstep Circuit.CompPOK.normRowSel P2Once.outer_step P2Once.outer_steps
  P2Once.outer_occ P2Once.outer_jet P2Once.partP P2Once.partC P2Once.verifierO_eq P2Once.verifierC_eq
  P2Once.once_of Circuit.compP_once Circuit.p2pre_once Circuit.p2commit_once

-- The honest tables of the circuit with the Poseidon2 jet: balance and clear flags
#audit_clean CompM.AcceptsC.runC Circuit.p2Row_inv Circuit.p2Row_halt Circuit.P2Run.runC
  Circuit.P2Run.plain_row Circuit.P2Run.jetAt_spec Circuit.P2Run.cpuP_env_plain Circuit.P2Run.cpuP_honest
  Circuit.P2Run.cpuP_segs Circuit.P2Run.segsTableP Circuit.P2Run.cpuP_blindZero Circuit.accN_succ Circuit.lowL_succ
  Circuit.hiL_succ Circuit.pin_sends Circuit.pout_sends Circuit.sum_elems Circuit.acc_last Circuit.pin_p2i_call
  Circuit.pin_idx_call Circuit.pin_p2v_call Circuit.pout_p2o_call Circuit.pout_idx_call Circuit.pout_p2w_call
  Circuit.traceAll_last Circuit.rounds_len Circuit.p2RowT_get Circuit.p2_sends_v Circuit.p2_sends_w
  Circuit.honest_ofRows Circuit.pushR_get Circuit.P2Run.pin_honest Circuit.P2Run.pout_honest Circuit.witTP_honest
  Circuit.P2Run.cpuP_p2i Circuit.P2Run.cpuP_p2o Circuit.chunk_out Circuit.P2Run.bal_p2i Circuit.P2Run.bal_p2o
  Circuit.P2Run.bal_p2v Circuit.P2Run.bal_p2w Circuit.P2Run.calls_sum Circuit.P2Run.cpuP_segsHonest
  Circuit.idx_sends Circuit.P2Run.bal_p2idx Circuit.P2Run.balancedP Circuit.P2Run.honest_zkP Circuit.filter_one
  Circuit.P2Run.calls_one Circuit.P2Run.honest_zk_one Circuit.P2Run.honest_zk_p2pre Circuit.P2Run.honest_zk_p2commit

-- Completeness of the circuit with the Poseidon2 jet: each honest table satisfies its AIR
#audit_clean Circuit.eval_cur Circuit.env_pre0 Circuit.witCons_cur Circuit.witCons_zero Circuit.witP_sat
  Circuit.sat_ofRows Circuit.bF_bool Circuit.bF_toNat Circuit.p2in_cur Circuit.p2in_zero Circuit.pinRow_cons
  Circuit.ofN_sub_of_le Circuit.bitsOf_getD Circuit.two27 Circuit.canon_bits Circuit.bF_or_and Circuit.bF_and_or
  Circuit.p2out_cur Circuit.p2out_zero Circuit.outBits_bit Circuit.out_canon Circuit.poutRow_cons Circuit.allZ_app
  Circuit.allZ_mem Circuit.range_map_getD Circuit.mapEval_getD Circuit.ev_cols Circuit.lin_zero Circuit.cube_ofN
  Circuit.triple_get Circuit.round_zero Circuit.gen_zero Circuit.p2RowT_eq Circuit.p2Pad_eq Circuit.epow_cur
  Circuit.toE_cur Circuit.stE_cur Circuit.colsFrom_cur Circuit.lcur_app Circuit.lin_cur Circuit.round_cur
  Circuit.gen_cur Circuit.p2Cons_cur Circuit.p2Row_cons Circuit.sat_ofRows_full Circuit.P2Run.pin_sat
  Circuit.P2Run.pout_sat Circuit.P2Run.p2_sat Circuit.P2Run.c_vals Circuit.P2Run.colP_eq Circuit.P2Run.colP_reg
  Circuit.P2Run.colP_hd Circuit.P2Run.colP_stk Circuit.P2Run.colP_ctr Circuit.P2Run.colP_cnt Circuit.P2Run.colP_rs
  Circuit.P2Run.colP_root Circuit.P2Run.colP_blind Circuit.P2Run.colP_p2flag Circuit.P2Run.colP_fld
  Circuit.P2Run.kindP_isKind Circuit.P2Run.rowP_stepP Circuit.P2Run.cvC Circuit.P2Run.cpuC_nextP
  Circuit.P2Run.rd_lt Circuit.P2Run.jet_row Circuit.P2Run.colP_bit Circuit.P2Run.colP_jetBit
  Circuit.P2Run.bool_mod2 Circuit.P2Run.range_zero Circuit.P2Run.readX_now Circuit.P2Run.cpuP_read
  Circuit.P2Run.last_kindCfP Circuit.P2Run.kindSumP_all Circuit.P2Run.nextHd_now Circuit.P2Run.nextStk_now
  Circuit.P2Run.nextCtr_now Circuit.P2Run.last_plain Circuit.P2Run.cpuP_sat Circuit.idx_sat Circuit.idx_pre
  Circuit.witRowsP_le Circuit.witRowsP_512 CompM.AcceptsCP.ctr_le CompM.AcceptsCP.stk_le
  Circuit.compPG_complete_log Circuit.compP_complete_log
  Circuit.runP_calls_one Circuit.compPC_complete_log

-- Zero knowledge of the circuit with the Poseidon2 jet: the blinding tree CPU —c— P2IN —d— P2OUT —e— P2
#audit_clean Circuit.viewT_p2 Circuit.terminal_cpuP2 Circuit.p2_avoids Circuit.compP_chain Circuit.compP_sum
  Circuit.compP_transcript Circuit.pinB_sends Circuit.poutB_sends Circuit.p2B_sends Circuit.tableSends_withBlocks

-- A poke whose event is an entropy reply, its bits private: the predicate circuit's bits
-- become Avon's reply [0 [id bits]], and the kernel is poked with it
#audit_clean Entropy.hd_red Entropy.tl_red Entropy.pairT_cong Entropy.consT_cong Entropy.convT_one
  Entropy.convT_succ Entropy.convT_red Entropy.entropyV_red Entropy.entropyV_iff Entropy.entropyV_iff'
  Circuit.entropyExport_sound Circuit.checkEntropy_sound
-- A kernel is a door: any axis of a tree of cells is its slot, over any leaves, and the
-- Nock 9 pull of each arm (skijack SPEC §4.1)
#audit_clean Door.pair_eq Door.hd_eq Door.tl_eq Door.fstT_eq Door.sndT_eq Door.hd_pair
  Door.tl_pair Door.pickT_cong Door.pick_at Door.pull_at Door.door_poke Door.door_peek
  Door.door_load Door.door_state Door.door_battery Door.pull_poke Door.pull_peek
  Door.pull_load Door.pokeT_eq Door.pick_omega
-- One hidden-term run: Sat at the heights 2^10, 2^10, 2^9
#audit_clean Circuit.wit_run_sats
-- The hidden-term proof over its composed hiding PCS, end to end
#audit_clean Circuit.padPow Circuit.progW_height Circuit.wit_prog_height Circuit.wCols_shaped Circuit.wit_airs_P3
  Circuit.wit_pcs Circuit.wPsim_pre Circuit.wit_hiding
-- The composed proof over its composed hiding PCS, end to end
#audit_clean Circuit.comp_run_sats Circuit.progC_height Circuit.segsC_height Circuit.cCols_shaped Circuit.comp_airs_P3
  Circuit.comp_pcs Circuit.comp_pub_heights Circuit.cPsim_pre Circuit.comp_hiding
-- The witness-free matrices: preprocessed columns and randomization
#audit_clean Circuit.sud_pcsX Circuit.wit_pcsX Circuit.comp_pcsX Circuit.sud_hidingX Circuit.wit_hidingX Circuit.comp_hidingX
  Circuit.sud_hidingXG Circuit.wit_hidingXG Circuit.comp_hidingXG
-- The masked column is Plonky3's interleaved column
#audit_clean Circuit.ileave_perm Circuit.zip_ileave Circuit.coset_ileave Circuit.ileave_mcol_coef Circuit.ileave_mcol Circuit.bb_ileave_mcol
-- Fiat–Shamir keeps the simulation, programmable random oracle
#audit_clean Circuit.split_digit Circuit.rget_rset Circuit.oracle_reprog Circuit.fs_real Circuit.fs_zk Circuit.fs_zk'
  Circuit.tsumN_ab Circuit.efIdx_efOf Circuit.sumQ2 Circuit.sm_exch Circuit.com_swap Circuit.csum_tsumN
  Circuit.fs_transcript Circuit.fs_transcript' Circuit.fs_pair Circuit.realVN_cases Circuit.simVN_some
  Circuit.sud_fs Circuit.wit_fs Circuit.comp_fs
-- Fiat–Shamir with the commitment opened
#audit_clean Circuit.sig_in Circuit.open_real Circuit.openEv_and Circuit.open_real_t Circuit.open_sim_t Circuit.fs_open
-- The opened main columns of the composed PCS
#audit_clean Circuit.quot_open Circuit.mpolysMulti_getD Circuit.zip_map_self Circuit.pcsFri_ov Circuit.psimFri_ov Circuit.opF_sdF
  Circuit.finterp_eval_cons Circuit.cw_open Circuit.pcsFri_ov2 Circuit.psimFri_ov2 Circuit.mainZ2_verifies
  Circuit.sim_opening_verifies
-- Each circuit under Fiat–Shamir, the commitment opened
#audit_clean Circuit.sudCols_main Circuit.witCols_main Circuit.compCols_main Circuit.sud_fs_open Circuit.wit_fs_open
  Circuit.comp_fs_open
-- Fiat–Shamir over two rounds
#audit_clean Circuit.fs_zkc Circuit.fs_zk2
-- The second round under Fiat–Shamir
#audit_clean Circuit.pc_two_core Circuit.pc_two Circuit.mtotal_congr Circuit.traceCw_congr Circuit.tabsCr_congr
  Circuit.tabsCw_congr Circuit.sudNR_zeta Circuit.sud_fs2 Circuit.pair_lt
-- The hidden-term and composed proofs over two Fiat–Shamir rounds
#audit_clean Circuit.wNR_zeta Circuit.cNR_zeta Circuit.wit_fs2 Circuit.comp_fs2
-- Two Fiat–Shamir rounds, both commitments opened
#audit_clean Circuit.open_real2 Circuit.openEv2_and Circuit.openEv2_some Circuit.open_two_core Circuit.fs_open2
-- The second commitment's openings: permutation groups and quotient chunks
#audit_clean Circuit.csView_setsP Circuit.tabsView_open Circuit.openPolys_fst Circuit.tabsView_ovQ Circuit.tabsPolys_congr
  Circuit.traceInfo_len Circuit.traceCws_len Circuit.tabsInfo_S Circuit.cw_openQ Circuit.tabsCws_congr Circuit.pcsFri_ovP
  Circuit.interp_vals Circuit.zipWith_fgf Circuit.op2_sd2 Circuit.pcsFri_ovR2 Circuit.psimFri_ovR2
-- The Sudoku proof over two Fiat–Shamir rounds, both commitments opened
#audit_clean Circuit.mpolysMulti_congr Circuit.traceCws_congr Circuit.SameShape.n1 Circuit.SameShape.n2
  Circuit.SameShape.dataF2 Circuit.SameShape.dataP2 Circuit.sud_same Circuit.sud_data_zeta Circuit.sud_fs_open2
  Circuit.sud_SsT Circuit.sud_SsC
-- The hidden-term and composed proofs over two Fiat–Shamir rounds, both commitments opened
#audit_clean Circuit.wit_same Circuit.wit_data_zeta Circuit.wit_SsT Circuit.wit_SsC Circuit.wit_fs_open2
  Circuit.comp_same Circuit.comp_data_zeta Circuit.comp_SsT Circuit.comp_SsC Circuit.comp_fs_open2
-- Fiat–Shamir over three rounds
#audit_clean Circuit.fs_real2 Circuit.fs_real3 Circuit.fs_zk3 Circuit.sm_add Circuit.sm_mono Circuit.fs_zk3U
-- Three Fiat–Shamir rounds, every commitment opened
#audit_clean Circuit.split_salt Circuit.ComHides.prod Circuit.ComPfHides.prod Circuit.comPair_mod Circuit.fs_open3
  Circuit.genB_count Circuit.bad3_count Circuit.fs_open3U Circuit.rev_le Circuit.fs_open3R
  Circuit.sud_same_w Circuit.sud_fs_open3 Circuit.sudTs_pre
-- The hidden-term and composed proofs over three Fiat–Shamir rounds, every commitment opened
#audit_clean Circuit.wit_same_w Circuit.wit_fs_open3 Circuit.comp_same_w Circuit.comp_fs_open3
  Circuit.wTs_pre Circuit.cTs_pre
-- The query points under Fiat–Shamir
#audit_clean Circuit.SameData.hn Circuit.SameData.ht Circuit.SameData.n1 Circuit.SameData.n2 Circuit.SameData.ms
  Circuit.SameData.ct Circuit.SameData.cr Circuit.SameData.cc Circuit.SameData.dataF2 Circuit.SameData.dataP2
  Circuit.sud_data_q Circuit.sud_same_d Circuit.fs_last Circuit.fs_lastR Circuit.fs_lastG Circuit.fs_lastGR
  Circuit.genB_count_mod Circuit.fs_pow Circuit.ComHides.post Circuit.ComPfHides.post
  Circuit.openAll_ood Circuit.openMulti_ood Circuit.quotPost_snd Circuit.pcsFri_ood Circuit.firstView_ood
  Circuit.chunksView_ood Circuit.csView_ood Circuit.sets_shape Circuit.tabsView_ood Circuit.pcsFri_oodT
  Circuit.openPolys_ood Circuit.traceInfo_Z Circuit.tabsInfo_Z Circuit.pcsFri_oodC
  Circuit.fs_open4 Circuit.fs_open4R
  Circuit.sud_fs_open4
#audit_clean Circuit.wit_data_q Circuit.wit_same_d Circuit.wit_fs_open4 Circuit.comp_data_q Circuit.comp_same_d
  Circuit.comp_fs_open4
-- Several proofs under one oracle
#audit_clean Circuit.rget_digit_ne Circuit.rget_rset_ne Circuit.smK Circuit.smC Circuit.oracle_reprog_get
  Circuit.reprog_beside Circuit.fs_zk_two Circuit.col_spread Circuit.fs_two Circuit.lin_sumN Circuit.lin_sumTo
  Circuit.lin_sm Circuit.comm_sm Circuit.comm_sum4 Circuit.lin_sum4 Circuit.fs_open4_abs Circuit.fs_open4_two
  Circuit.zkb_pair Circuit.lin_pair Circuit.comm_pair Circuit.comm_pair' Circuit.mono_pair
  Circuit.lin_pairL Circuit.comm_pairL Circuit.comm_pairL'
  Circuit.lin_smPow Circuit.lin_scPow Circuit.comm_smPow Circuit.comm_smPow' Circuit.comm_scPow' Circuit.mono_scPow
  Circuit.zkb_pow Circuit.readPow Circuit.smPow_const Circuit.hitPow_le Circuit.read4_beside Circuit.spread_sum
  Circuit.fs_open4_pow Circuit.readPowI Circuit.hitPowI_le Circuit.read4_pow
  Circuit.lin_smPowD Circuit.comm_smPowD' Circuit.comm_scPowD' Circuit.zkb_powD Circuit.readPowD Circuit.smPowD_const
  Circuit.hitPowD_le Circuit.read4_powD
-- Two proofs of each circuit under one oracle
#audit_clean Circuit.sud_fs_open4_two Circuit.wit_fs_open4_two Circuit.comp_fs_open4_two
-- A commitment drawn from the random oracle hides
#audit_clean Circuit.rom_off Circuit.rom_hide Circuit.runQ_rset Circuit.rom_offQ Circuit.rom_offQ'
  Circuit.qposQ_length Circuit.salts_in Circuit.rom_hideQ Circuit.rom_hidePfQ Circuit.ComHides.approx Circuit.ComPfHides.approx
  Circuit.open_realA Circuit.open_real_tA Circuit.fs_openA Circuit.sum_salt Circuit.sum_salt' Circuit.sum_salt_eq
  Circuit.salt_dec Circuit.comR_hides Circuit.pfR_hidesA Circuit.fs_openROM Circuit.reprog_swap Circuit.sum_digit
  Circuit.digit_dec Circuit.pfI_hides Circuit.pfR_pfI Circuit.comI_hides Circuit.rset_back Circuit.hit_rset
  Circuit.hit_bound Circuit.transferR
-- Two rounds, the first commitment drawn from the oracle
#audit_clean Circuit.transferR_in Circuit.smT_lin Circuit.smT_one Circuit.fs_open2ROM Circuit.fs_open3ROM
  Circuit.runQ_congr Circuit.comI_digit Circuit.transferRc Circuit.transferRc_in Circuit.fs_open4ROM
-- The circuits' four-round proofs over the oracle's commitment
#audit_clean Circuit.rom4_transfer Circuit.sud_fs_open4ROM Circuit.wit_fs_open4ROM Circuit.comp_fs_open4ROM
-- Two four-round proofs over the oracle's commitments
#audit_clean Circuit.sumTo_indEq Circuit.rget_spread Circuit.comR_spread Circuit.comI_spread Circuit.comI_spread_sm
  Circuit.pair_transfer Circuit.rom4_step Circuit.two_comm4 Circuit.two_le4 Circuit.fs_open4_twoROM
  Circuit.zkb_rom Circuit.pow_transfer Circuit.fs_open4_powROM
  Circuit.powD_transfer Circuit.read4_powDROM Circuit.rom4_read4
-- The circuits' proofs as simulation bounds; n composed statements
#audit_clean Circuit.sud_fs_open4_abs Circuit.wit_fs_open4_abs Circuit.comp_fs_open4_abs Circuit.fs4_powD
  Circuit.comp_fs4 Circuit.comp_fs_open4_powD Circuit.sud_fs4 Circuit.sud_fs_open4_powD Circuit.wit_fs4
  Circuit.wit_fs_open4_powD
-- n statements of each circuit over the oracle's commitments
#audit_clean Circuit.sud_fs_open4_powDROM Circuit.wit_fs_open4_powDROM Circuit.comp_fs_open4_powDROM
-- A commitment to several leaves drawn from the oracle
#audit_clean Circuit.rgetL_rset Circuit.reprog_swapL Circuit.pfIL_hides Circuit.comIL_hides Circuit.runQ_rsetL
  Circuit.hitL_false Circuit.pfRL_pfIL Circuit.rget_mul_le Circuit.rset_comm Circuit.rset_rsetL Circuit.rsetL_back
  Circuit.hitL_rsetL Circuit.any_le_sum Circuit.hitL_bound Circuit.transferRL Circuit.rgetL_lt Circuit.pfRL_hidesA
  Circuit.fs_openROML Circuit.hs_one Circuit.romMerkle_sat
-- A Merkle tree's leaves drawn from the oracle, some opened
#audit_clean Circuit.rget_rsetL_not Circuit.rget_rsetL_at Circuit.rgetL_congr Circuit.mem_lr Circuit.lr_mem Circuit.lr_nodup Circuit.nodup_filter Circuit.nodup_map_on Circuit.posU_nodup Circuit.unop_index Circuit.getD_mapN Circuit.lr_length Circuit.lr_getD_lt Circuit.posU_not_mem Circuit.pfMI_hides Circuit.pfM_pfMI Circuit.lsalt_at Circuit.lsalt_lt Circuit.lsalt_gt Circuit.sum_split_digit Circuit.lsalt_ne Circuit.shownS_eq Circuit.comM_eq Circuit.hitLeaf_bound Circuit.unop_mem Circuit.hitM_bound Circuit.transferM Circuit.pfM_hidesA Circuit.posAll_length Circuit.fs_openROMM Circuit.merkleOpen_sat Circuit.fs_openROMMR
-- Four rounds over a Merkle tree's leaves, the opened set read at the challenge
#audit_clean Circuit.mod_mul_div Circuit.rsetL_mod Circuit.unop_le Circuit.pfMIP_hides Circuit.pfMc_pfMI Circuit.any_unop_le Circuit.hitLeafc_bound Circuit.hitMc_bound Circuit.transferMc Circuit.transferMc_in Circuit.fs_open4ROMM Circuit.fs_open4ROMMR
-- Query answers shown where the proof aborts
#audit_clean Circuit.open_realQ Circuit.openEvQ_and Circuit.open_real_tQ Circuit.open_sim_tQ Circuit.fs_openQ Circuit.runQ_length Circuit.runQ_pre Circuit.runQ_split Circuit.smRT_lin Circuit.smRT_one Circuit.fs_openROMQ Circuit.open_real2Q Circuit.openEv2_andQ Circuit.openEv2_someQ Circuit.open_two_coreQ Circuit.fs_open2Q
  Circuit.ComHides_toP Circuit.ComPfHides_toP Circuit.fs_open3Q Circuit.fs_open3UQ Circuit.fs_open4Q Circuit.fs_open4ROMQ
-- The distinguisher's queries reading the Fiat–Shamir table
#audit_clean Circuit.fs_zkT Circuit.sum_pick Circuit.comPf_choose Circuit.open_real_tC Circuit.open_sim_tC Circuit.fs_openT Circuit.fs_openROMT Circuit.fs_zk2T
#audit_clean Circuit.open_real2T Circuit.openEv2T_and Circuit.openEv2T_some Circuit.open_two_coreT Circuit.fs_open2T Circuit.fs_open2ROMT Circuit.fs_zk3T Circuit.fs_open3T Circuit.fs_open3ROMT
#audit_clean Circuit.openEv2V_and Circuit.openEv2V_some Circuit.open_two_coreV Circuit.fs_zk3UT Circuit.fs_open3UT Circuit.fs_lastGT Circuit.fs_open4T Circuit.fs_open4ROMT
#audit_clean Circuit.sud_fs_open4T Circuit.wit_fs_open4T Circuit.comp_fs_open4T Circuit.rom4_transferT Circuit.sud_fs_open4ROMT Circuit.wit_fs_open4ROMT Circuit.comp_fs_open4ROMT
#audit_clean Circuit.sud_fs_open4Q Circuit.wit_fs_open4Q Circuit.comp_fs_open4Q Circuit.rom4_transferQ Circuit.sud_fs_open4ROMQ Circuit.wit_fs_open4ROMQ Circuit.comp_fs_open4ROMQ
#audit_clean Circuit.fs_twoT Circuit.zkbT_pair Circuit.zkbT_powD Circuit.read4T_beside Circuit.read2_hout Circuit.read4T_powD Circuit.fs_open4_absT
#audit_clean Circuit.rgetT_prog Circuit.outR_hout Circuit.outR_hpq Circuit.outRA_hout Circuit.outRA_hpq Circuit.runR_prog Circuit.outRQ_hout Circuit.outRQ_hpq
#audit_clean Circuit.rget4_prog Circuit.runR4_prog Circuit.outR4_hout Circuit.outR4_hpq Circuit.hpD_of_hφs
#audit_clean Circuit.zkbT_queries Circuit.readsR4_length Circuit.any_hits_le Circuit.advHit_count
#audit_clean Circuit.readPowDH Circuit.indB_or_le Circuit.reads_hits_le Circuit.hitPowDH_le Circuit.zkbT_powD_rd Circuit.advRd_hrd Circuit.advRd_length Circuit.rd4_hrd Circuit.rd4_length
#audit_clean Circuit.count_zero Circuit.adv_zkbT Circuit.length_flatMap_range_le Circuit.rdOut_length Circuit.hqR4_rdOut Circuit.rd4T_hrd
#audit_clean Circuit.zkbT_post Circuit.postRun_read Circuit.zkbT_post_pair Circuit.post_hits_le

-- The circuits' openings read the tables at their own digit (FSMultiOpen)
#audit_clean Circuit.pfRd_ok Circuit.rdOK_nxt Circuit.hqD_hpq Circuit.sudFS4T_hout Circuit.witFS4T_hout Circuit.compFS4T_hout
  Circuit.sud_fs_open4_powDR Circuit.wit_fs_open4_powDR Circuit.comp_fs_open4_powDR
  Circuit.sud_fs_open4_powDROMR Circuit.wit_fs_open4_powDROMR Circuit.comp_fs_open4_powDROMR
#audit_clean Circuit.sud_fs_open4_absT Circuit.wit_fs_open4_absT Circuit.comp_fs_open4_absT Circuit.fs4_powDT
#audit_clean Circuit.sud_fs4T Circuit.wit_fs4T Circuit.comp_fs4T Circuit.sud_fs_open4_powDT Circuit.wit_fs_open4_powDT Circuit.comp_fs_open4_powDT
#audit_clean Circuit.zkbT_rom Circuit.rom4_stepT Circuit.sud_fs_open4_powDROMT Circuit.wit_fs_open4_powDROMT Circuit.comp_fs_open4_powDROMT
#audit_clean Circuit.fs_open4_absQ Circuit.sud_fs_open4_absQ Circuit.wit_fs_open4_absQ Circuit.comp_fs_open4_absQ Circuit.sud_fs4Q Circuit.wit_fs4Q Circuit.comp_fs4Q Circuit.sud_fs_open4_powDQ Circuit.wit_fs_open4_powDQ Circuit.comp_fs_open4_powDQ
#audit_clean Circuit.rom4_stepQ Circuit.rom4_read4Q Circuit.pfIQ_hidesP Circuit.pfIQ_hides Circuit.sud_fs_open4_powDROMQ Circuit.wit_fs_open4_powDROMQ Circuit.comp_fs_open4_powDROMQ
-- The hypotheses, met
#audit_clean Circuit.inj_le_one Circuit.hposW Circuit.hsW Circuit.hndW Circuit.hlenW Circuit.hltW Circuit.hsLW Circuit.hdistM Circuit.hltM Circuit.hsM Circuit.hposOM Circuit.hφW Circuit.hφsW Circuit.hposF Circuit.hsF Circuit.hposOW Circuit.hsd1W

-- Helper lemmas (FSMultiOpen, ROMMerkleRows, SpongePerm, SpongePermT, SpongeTree)
#audit_clean Circuit.digit_mod Circuit.fval_of_map Circuit.polys_of_map Circuit.posRows_mod Circuit.nxt2_def Circuit.rget_zero' Circuit.rget_succ' Circuit.swapV_lt Circuit.swapV_ne Circuit.swapV_inj Circuit.fib_rel Circuit.rel_symm Circuit.rget_lt_n

-- A query count the distinguisher chooses (FSMultiStop; runR4_drop in FSMultiReads)
#audit_clean Circuit.runR4_drop Circuit.stopUp_ge Circuit.stopUp_le Circuit.stopUp_congr Circuit.stopTime_le Circuit.truncStop_advRun Circuit.zkbT_queries_stop Circuit.zkbT_mix
  Circuit.zkbT_queriesV Circuit.truncStop_prog Circuit.zkbT_queries_stopT Circuit.readsR4_drop Circuit.advHitS_le

-- Outputs with read lists are interleaving components (FSMultiOpenRd)
#audit_clean Circuit.rd4G_hrd Circuit.pfRdM_eq Circuit.pfRdM_ok Circuit.pfRdMReads_length Circuit.pfRdM_prog Circuit.sudFS4T_houtL Circuit.sudFS4T_hrd
  Circuit.sud_rd_length Circuit.pfRdAReads_length Circuit.pfRdA_prog Circuit.pfRdM_eq_A Circuit.sudFS4T_houtA
  Circuit.sudFS4T_hrdA Circuit.pfRdReads_length Circuit.pfRd_progD Circuit.sudFS4T_houtD Circuit.sudFS4T_hrdD

-- Proofs and query phases interleaved (FSMultiMix)
#audit_clean Circuit.lin_mul Circuit.lin_const Circuit.fs4_interleave Circuit.coord_digit Circuit.sudFS4T_hsp Circuit.sud_interleave Circuit.sud_interleaveD Circuit.sud_interleaveA Circuit.sud_powQ Circuit.wit_powQ Circuit.comp_powQ Circuit.sud_powQD Circuit.sud_powQA Circuit.wit_powQD Circuit.comp_powQD
  Circuit.witFS4T_houtL Circuit.witFS4T_hrd Circuit.witFS4T_hsp Circuit.wit_interleave
  Circuit.compFS4T_houtL Circuit.compFS4T_hrd Circuit.compFS4T_hsp Circuit.comp_interleave
  Circuit.witFS4T_houtD Circuit.witFS4T_hrdD Circuit.wit_interleaveD Circuit.compFS4T_houtD Circuit.compFS4T_hrdD
  Circuit.comp_interleaveD

-- Commitment-table queries reading the Fiat–Shamir tables (FSMultiOpenROM)
#audit_clean Circuit.nxtRd_eq_pfRd Circuit.nxtRd_prog Circuit.pfI_nxtRd Circuit.sudFS4T_houtROM Circuit.sud_fs_open4_powDROMQT
  Circuit.witFS4T_houtROM Circuit.wit_fs_open4_powDROMQT Circuit.compFS4T_houtROM Circuit.comp_fs_open4_powDROMQT

-- n proofs, each followed by queries chosen from its view (FSMultiPost)
#audit_clean Circuit.fs4_postInterleave Circuit.zkbT_postAll Circuit.zkbT_powQ Circuit.rvQ_prog Circuit.rdQ_length Circuit.zkbT_powQ_rd Circuit.fs4_powQ

-- Statements chosen after seeing the tables (FSMultiAdapt)
#audit_clean Circuit.zkbT_adaptive Circuit.indB_add_not Circuit.zkbT_rev Circuit.sum_indB_eq Circuit.zkbT_adaptive_mass Circuit.zkbT_adaptiveR Circuit.zkbT_adaptiveFR Circuit.zkbT_adaptiveV_massR Circuit.zkbT_adaptive_tight Circuit.zkbT_adaptive_joint Circuit.zkbT_adaptiveV Circuit.zkbT_adaptiveV_mass Circuit.zkbT_adaptiveF Circuit.seqPick_fix Circuit.digits_eq Circuit.seqPick_step
  Circuit.seqPick_one

-- Sudoku statements share their draws (SudDraws)
#audit_clean Circuit.pbuild_length Circuit.osz_all Circuit.osz_clues Circuit.osz_fixed Circuit.stmtMachine_heap Circuit.sudHeap_length Circuit.zipIdx_filter_length Circuit.pubCells_length Circuit.filter_length_mono Circuit.range'_filter_lt Circuit.cluesOf_length_le Circuit.sud_progTp Circuit.sudKs_eq Circuit.sudNR_eq Circuit.sudFS4T_sm Circuit.sud_sm_eq

-- Sudoku statements picked after seeing the tables (SudAdapt)
#audit_clean Circuit.zkbT_sm_congr Circuit.sudD_sm Circuit.sud_adaptive

-- The programmed points' spread, whatever the challenger (SudChallenger)
#audit_clean Circuit.spread_sumG Circuit.hφsp_of_hdg Circuit.coord_digit012 Circuit.sudFS4T_hspS Circuit.sud_interleaveS Circuit.witFS4T_hspS Circuit.wit_interleaveS Circuit.compFS4T_hspS Circuit.comp_interleaveS

-- FRI's commit phase as an opening that reads the tables (FriCommit)
#audit_clean Circuit.friBetas_length Circuit.friCommit_run Circuit.friCommitPf_eq Circuit.friCommit_reads Circuit.runR4_length Circuit.friCommitC_first3 Circuit.msg_nest Circuit.friCommitC_msgs Circuit.friCommitNxtC_layer Circuit.friBetas_c4 Circuit.friCommitQ_eq Circuit.friCommitQ_reads Circuit.friCommitQ_c4 Circuit.friCommitQ_seed Circuit.friCommitQC_c4 Circuit.friCommitQC_seed Circuit.friCommitQC_reads

-- An adding duplex sponge meets the challenger's spread; Plonky3's overwrite mode is not shown (SpongeSpread)
#audit_clean Circuit.sum_pos_exists Circuit.hφsp_of_inj Circuit.add_mod_cancel Circuit.foldlA_lt Circuit.foldlA_inj Circuit.spongeA_inj Circuit.spongeA_hφsp Circuit.spongeA_lt Circuit.spongeA_sat Circuit.foldlG_inj Circuit.spongeG_hφsp

-- Two sponge chains meet rarely under random round functions (SpongeRandom)
#audit_clean Circuit.pair_countT Circuit.sumTabs_mono Circuit.sumTabs_const Circuit.sumTabs_add Circuit.sumTabs_mul Circuit.rget_lt Circuit.chainL_meet Circuit.chainL_meet_digit Circuit.chainL_sat

-- Sponge chains under one permutation: the birthday bound (SpongePerm)
#audit_clean Circuit.sumTo_split_pos Circuit.count_mem Circuit.fresh_count Circuit.runAdp_length Circuit.runAdp_ans Circuit.runAdp_rset Circuit.colP_of_mem Circuit.colP_count Circuit.two_step Circuit.colP_cons Circuit.two_meet_col Circuit.stA_lt Circuit.stB_lt Circuit.two_meet_count Circuit.two_meet_digit Circuit.two_meet_sat Circuit.colK_of_mem Circuit.colK_cons Circuit.range_map_sum Circuit.nearK_length Circuit.colK_count Circuit.two_meet_colK Circuit.two_meet_countK Circuit.two_meet_digitK Circuit.two_meet_satK Circuit.two_meet_satKP Circuit.colR_of_mem Circuit.colR_of_colK Circuit.nearR_length Circuit.colR_count Circuit.two_squeeze_count Circuit.squeeze_sat

-- Sponge chains under a uniform permutation (SpongePermT)
#audit_clean Circuit.tab_lt Circuit.rget_tab Circuit.digit_ext Circuit.swapV_swapV Circuit.rget_vswap Circuit.vswap_lt Circuit.vswap_vswap Circuit.permB_inj Circuit.permB_of_inj Circuit.permB_vswap Circuit.le_sumTo Circuit.count_notmem Circuit.fresh_countP Circuit.runAdp_pos Circuit.runAdp_vswap Circuit.colR_countP Circuit.two_meet_countKP Circuit.two_meet_digitKP Circuit.two_squeeze_countP Circuit.permB_id Circuit.two_meet_satPT Circuit.two_meet_satPT_k0

-- The overwrite sponge's index over the first commitment (SpongeIndex)
#audit_clean Circuit.stA_chain Circuit.stB_chain Circuit.preimage_le_pairs Circuit.spread_pairs Circuit.pairs_countP Circuit.spread_countP Circuit.spread_satPT Circuit.chain1_congr Circuit.xsOf_getD Circuit.xsOf_cover Circuit.hφsp_sponge Circuit.pairsAll_countP Circuit.sponge_hsp Circuit.sponge_δs_countP

-- Composites averaged over the permutation (SpongeAvg)
#audit_clean Circuit.zkbT_avg Circuit.errPowD_avg Circuit.sud_interleaveP Circuit.errPowD_mono Circuit.avg_err_bound Circuit.nested_const Circuit.wrap_scale Circuit.zkbT_err_le Circuit.sud_interleavePN

-- Many near-collisions are rare under a uniform permutation (SpongeMany)
#audit_clean Circuit.fresh_countPG Circuit.indB_and' Circuit.chs_le_pow Circuit.chs_step Circuit.nearN_le Circuit.count_lt Circuit.weight_split Circuit.nearN_moment Circuit.chs_pos Circuit.pow_succ_ge Circuit.eS_le Circuit.nearN_tail

-- The load of one capacity value under a uniform permutation (SpongeLoad)
#audit_clean Circuit.hitN_le Circuit.hitN_moment Circuit.eC_le Circuit.hitN_tail Circuit.runAdp_nxt0 Circuit.runAdp_nxt0_fst Circuit.hitN_nxt0 Circuit.fib_length Circuit.idx1_eq Circuit.idx1_preimage Circuit.loadM_countP Circuit.load_hsp Circuit.load_δs_countP Circuit.load_satPT Circuit.zkbT_avgW Circuit.permB_of_indB Circuit.sud_interleaveL Circuit.sud_interleaveLN

-- The load over several absorptions (SpongeLoadL)
#audit_clean Circuit.rget_posJ Circuit.runJ_eq Circuit.sumTo_point Circuit.hitN_eq_sum Circuit.sum_le_one Circuit.count_inj Circuit.stepPos_succ Circuit.posJ_stepPos Circuit.stepPos_mem Circuit.runJ_ok Circuit.anc_step Circuit.preimage_good Circuit.preimage_loadML Circuit.preimage_loadMA Circuit.loadA_hsp Circuit.loadMA_countP Circuit.loadA_δs_countP Circuit.sud_interleaveLA Circuit.sud_interleaveLAN

-- Chains that all meet saw near-collisions (SpongeTree)
#audit_clean Circuit.rget_posS Circuit.runS_eq Circuit.sumTo_or Circuit.posIn_cons Circuit.clIn_cons Circuit.posIn_iff Circuit.block_count Circuit.runS_block Circuit.posIn_blockS Circuit.posS_step Circuit.posS_next Circuit.allMeet_near Circuit.allMeet_countP Circuit.rget_split Circuit.split_mod_div Circuit.injT_ne Circuit.allT_mem Circuit.ffac_le Circuit.ffac_mono Circuit.ffac_preimage Circuit.preimage_loadT Circuit.meetM_countP Circuit.loadT_countP Circuit.sep_of_tags Circuit.tagOK_xsOf Circuit.preimage_loadTA Circuit.meet_markov Circuit.loadTA_countP Circuit.loadTA_hsp Circuit.loadTA_δs_countP Circuit.tag_satPT Circuit.sud_interleaveLT Circuit.sud_interleaveLTN

-- Chains that meet saw near-collisions, without domain separation (SpongeUnion)
#audit_clean Circuit.present_merge Circuit.dcount_merge Circuit.dcount_merge_le Circuit.dcount_merge_ge Circuit.dcount_merge_both Circuit.dcount_add Circuit.dcount_add_eq Circuit.firstOld_spec Circuit.oldB_spec Circuit.labR_lt Circuit.labR_coh Circuit.visB_succ Circuit.visB_add Circuit.visB_other Circuit.dcount_id Circuit.dcount_none Circuit.present_of Circuit.visB_of Circuit.mergeL_self Circuit.labR_inv Circuit.labR_final Circuit.nearN_runS Circuit.allMeet_near2 Circuit.allMeet_countP2 Circuit.meetM_countP2 Circuit.cf_of_tags Circuit.nzOK_xsOf Circuit.preimage_loadTU Circuit.meet_markov2 Circuit.loadTU_countP Circuit.loadTU_hsp Circuit.loadTU_δs_countP Circuit.hpk2_satPT Circuit.sud_interleaveLU Circuit.sud_interleaveLUN

-- The Sudoku proofs with a commit-phase opening, its queries drawn first; Plonky3's FRI does not meet hp3 (FriProof)
#audit_clean Circuit.sud_interleaveFRI Circuit.comPf_op

-- Every hypothesis of a Merkle-committed Sudoku bound, met at once (SudEndToEnd)
#audit_clean Circuit.comSalt_hides Circuit.comSalt_pf Circuit.comSalt_lt Circuit.sudBl_std Circuit.sudStd_merkle Circuit.sud_fs_open4ROMMC_fri_sat

-- Every hypothesis of the hidden-term and composed Merkle-committed bounds, met at once (WitCompEndToEnd)
#audit_clean Circuit.topK_mem Circuit.topK_max Circuit.friS_qIdx100_fits Circuit.pow9_le Circuit.witBl_le Circuit.compBl_le Circuit.progC_tp_ge Circuit.segsC_tp_ge Circuit.comp_pub_heights_ge Circuit.witStd_merkle Circuit.compStd_merkle Circuit.pad9_le Circuit.tp_le_of_h Circuit.witBl_le10 Circuit.compBl_le20 Circuit.comp_pub_tight Circuit.wit_prog_tight Circuit.wit_fs_open4ROMMC_fri_sat Circuit.comp_fs_open4ROMMC_fri_sat

-- Every hypothesis of the jet and Poseidon2 Merkle-committed bounds, met at once (JetEndToEnd)
#audit_clean Circuit.provCJ_tp_ge Circuit.pub_bounds Circuit.jetBl_le Circuit.p2Bl_le Circuit.jetStd_merkle Circuit.compJ_fs_open4ROMMC_fri_sat Circuit.compP_fs_open4ROMMC_fri_sat

-- Plonky3 0.8's absorption meets SpongeUnion's sponge premises with the capacity's tail (SpongeAbsorb)
#audit_clean Circuit.vals08_lt Circuit.inner08_div Circuit.inner08_hpk2 Circuit.inner08_lt Circuit.κ08_lt Circuit.κ08_count Circuit.inner08_hd Circuit.inner08_full_fails Circuit.absorb08_sat

-- Chains that meet with first positions revisited, at most L merges unpaid (SpongeRoot)
#audit_clean Circuit.labR_invU Circuit.labR_finalU Circuit.sumTo_le_tail Circuit.unpS_count Circuit.allMeet_near3 Circuit.inner08_hdx Circuit.allMeet_countP3 Circuit.meetM_countP3 Circuit.preimage_loadTR Circuit.meet_markov3 Circuit.loadTR_countP Circuit.loadTR_hsp Circuit.loadTR_δs_countP Circuit.sud_interleaveLR Circuit.sud_interleaveLRN

-- Chains after a public prefix, the prefix its own label, at most m + 2L merges unpaid (SpongePrefix)
#audit_clean Circuit.rget_posPre Circuit.runP_eq Circuit.nearN_runP Circuit.posP_pre Circuit.posP_chain Circuit.posP_prev_pre Circuit.ivP_last Circuit.posP_first Circuit.posP_prev Circuit.labR_finalR Circuit.indB_le_sumTo_of Circuit.unpP_count Circuit.allMeet_nearP Circuit.allMeet_countPP Circuit.meetM_countPP Circuit.preimage_loadTP Circuit.meet_markovP Circuit.loadTP_countP Circuit.loadTP_hsp Circuit.loadTP_δs_countP Circuit.sud_interleaveLP Circuit.sud_interleaveLPN

-- A first commitment split across two absorptions, the groups' loads summed (SpongeAlign)
#audit_clean Circuit.sumTo_inj_le Circuit.loadG_hsp Circuit.loadG_δs_countP Circuit.align08_sat Circuit.sud_interleaveLG Circuit.sud_interleaveLGN

-- 0.8's empty-buffer squeeze: hpk2 survives, hdx fails (SpongeSqueeze)
#audit_clean Circuit.κ08_inner08 Circuit.mod_mul_div_eq Circuit.κ08_mod Circuit.inner08s_hpk2 Circuit.inner08s_lt Circuit.inner08s_hdx_fails

-- A challenge squeezed from the permutation, traded for an independent value (SpongeProgram)
#audit_clean Circuit.sumTo_pick Circuit.swapV_right Circuit.indB_le_one Circuit.indB_split Circuit.indB_splitG
  Circuit.squeeze_swapG Circuit.squeeze_swap
  Circuit.squeeze_bad_run Circuit.colRV_cons Circuit.colRV_countP Circuit.runAdp_pred Circuit.revisit_colRV
  Circuit.revisit_countP Circuit.squeeze_run Circuit.nxt08_lt Circuit.nxt08_κ Circuit.squeeze_run08 Circuit.indB_and
  Circuit.sumTo_rget_one Circuit.zk_squeeze Circuit.zk_squeeze_sat08

-- The fourth challenges of n proofs squeezed from the permutation (SpongeProgramN)
#audit_clean Circuit.progL_nil Circuit.progL_rset Circuit.map_rset Circuit.squeeze_tableN Circuit.badS_le
  Circuit.mem_dedupL Circuit.nodup_dedupL Circuit.length_dedupL Circuit.runsN_length Circuit.sqOf_length
  Circuit.allAnsOf_length Circuit.mem_allAnsOf Circuit.mem_sqOf Circuit.runsN_vswap Circuit.runAdp_mem_add
  Circuit.runAdp_nxtC Circuit.mem_runAdp_nxtC Circuit.mem_runAdp_posT Circuit.posT_mem Circuit.firstsN_length
  Circuit.mem_firstsN Circuit.shift_colRV Circuit.hit_colRV Circuit.badS_runs_countP Circuit.getAt_map
  Circuit.zk_squeezeN Circuit.zk_squeezeN_sat08 Circuit.lin_swap2 Circuit.hypN_of_zkbT

-- The Sudoku composite with the fourth table read at the squeeze position (SpongeRestate)
#audit_clean Circuit.loadφG_eq Circuit.loadGψ_hsp Circuit.sud_interleaveLGψ Circuit.getD_app_left Circuit.getD_app_right
  Circuit.chain1_app_left Circuit.chain1_app Circuit.posT_nxtBl Circuit.loadψG_posT Circuit.nxtBl_lt Circuit.nxtBl_κ
  Circuit.rvPowD_congr Circuit.read4T_congr Circuit.posOf_runsN Circuit.posT_mem_sqOf Circuit.listN_congr
  Circuit.sqOf_runsN Circuit.posV_rvPowD Circuit.getAt_lt Circuit.sud_rv_local Circuit.sud_hpr Circuit.lin_sum3
  Circuit.lin_sum4c Circuit.lin_scPowD Circuit.sud_squeezeN Circuit.sud_squeezeN_sat08

-- The chains absorbing the trace openings at ζ, which do not read the fourth challenge (SpongeOOD)
#audit_clean Circuit.digitsF_take Circuit.openAll_oz Circuit.mtotal_sh Circuit.openMulti_snd Circuit.view_fst_snd
  Circuit.quotPost_oz Circuit.zip_map_snd_take Circuit.pcsFri_oz Circuit.sudPcs_oz Circuit.realVN_oz Circuit.sudRvFS_oz
  Circuit.ozFS_fst Circuit.loadψG_w Circuit.posVζ_rvPowD Circuit.sud_rv_localζ Circuit.sud_hprζ Circuit.sud_squeezeNζ

-- Squeezes inside a duplex run traded for independent states, the last first (SpongeDuplex)
#audit_clean Circuit.progSeqN_congr Circuit.badSeq_eq Circuit.rget_add_high Circuit.rget_add_top Circuit.squeeze_seq
  Circuit.badAt_bound Circuit.badAt_bound08 Circuit.swapV_comm Circuit.vswap_comm Circuit.squeeze_swap_rev
  Circuit.runAdp_getD Circuit.WCr_runAdp Circuit.badAt_comm Circuit.squeeze_seq_rev Circuit.WofR_lt Circuit.rget_WofR
  Circuit.readback_seq Circuit.WofR_eq Circuit.lin_add2 Circuit.zk_duplex Circuit.zk_duplex_sat08
  Circuit.runAdp_getD_snd Circuit.consW_run Circuit.runAdp_agree Circuit.progSeqN_agree Circuit.progSeqN_lt
  Circuit.all_range_congr Circuit.readB_congr Circuit.stage_count Circuit.indB_not_all Circuit.zk_duplexC

-- A single proof's four challenges squeezed from one duplex run (SpongeDuplexFS, SpongeDuplexSud)
#audit_clean Circuit.sum4_tables Circuit.hypC_of_read4T Circuit.sum3_rev Circuit.sum_digitL Circuit.sum_W4
  Circuit.digit_lt Circuit.mod_digit Circuit.cW4_Wof4 Circuit.sum_W4c Circuit.hypW_of_hypC Circuit.zk_duplex4
  Circuit.lt_mix Circuit.sD1_out Circuit.sD1_sv Circuit.sD1_svp Circuit.sD1_q Circuit.sD1_pts4 Circuit.sD1_out_rvFS
  Circuit.sD1_ranges Circuit.consW_at Circuit.nxtD_cons Circuit.sumTo_lt_pos Circuit.timesD_mono Circuit.sud_duplex1
  Circuit.Q4_eq Circuit.sud_duplex1_sat08 Circuit.nxtD_κ

-- A picked statement's bad events, bounded at every table, cost one statement's (AdaptDraws)
#audit_clean Circuit.zkbT_adaptive_tbl Circuit.zkbT_adaptive_draws
#audit_clean Circuit.rom4_transferM Circuit.sud_fs_open4ROMM Circuit.wit_fs_open4ROMM Circuit.comp_fs_open4ROMM
#audit_clean Circuit.rom4_transferMR Circuit.sud_fs_open4ROMMR Circuit.wit_fs_open4ROMMR Circuit.comp_fs_open4ROMMR
#audit_clean Circuit.rgetL_spread Circuit.posAll_nodup Circuit.comM_spreadL Circuit.comMI_spreadL Circuit.rom4_stepM Circuit.sud_fs_open4_powDROMM Circuit.wit_fs_open4_powDROMM Circuit.comp_fs_open4_powDROMM
#audit_clean Circuit.rowAt_opF Circuit.posRows_dist Circuit.posRows_lt Circuit.posRows_spread Circuit.posRows_hposO

-- FRI's query indices pick the opened leaves (ROMMerkleIdx)
#audit_clean Circuit.qSets_getD Circuit.isOfRows_of_mem Circuit.mem_of_isOfRows Circuit.isOfRows_iff
  Circuit.isOfRows_qSets_iff Circuit.xsSh_inj Circuit.isOfRows_xsSh_iff Circuit.xsW_inj Circuit.sud_hposO_idx
  Circuit.wit_hposO_idx Circuit.comp_hposO_idx Circuit.sud_opened_iff Circuit.wit_opened_iff Circuit.comp_opened_iff
  Circuit.sud_opened_iff_xsW Circuit.revBits_lt Circuit.revBits_inj Circuit.xsL_off Circuit.mul31_cancel Circuit.xsL_inj Circuit.sud_fri_leaves Circuit.sud_fri_leaves_std Circuit.pow2From_leK Circuit.sud_progTp_le15
  Circuit.qIdx_length Circuit.qIdx_lt Circuit.qIdx_qEnc Circuit.qEnc_lt Circuit.qEnc_qIdx Circuit.qIdx_inj
  Circuit.qIdx_onto Circuit.qIdx_add_mul Circuit.qIdx_split Circuit.hB4_split Circuit.sud_fs_open4ROMM_qIdx Circuit.wit_fs_open4ROMM_qIdx Circuit.comp_fs_open4ROMM_qIdx Circuit.friS_qIdx_length Circuit.qIdx_fri_conds Circuit.sud_fs_open4ROMM_fri Circuit.wit_fri_leaves Circuit.wit_fs_open4ROMM_fri
  Circuit.comp_fri_leaves Circuit.comp_fs_open4ROMM_fri

-- Leaves that may share a hash (ROMMerkleColl)
#audit_clean Circuit.posU_nodupS Circuit.posU_not_memS Circuit.pfMI_hidesA Circuit.pfMIP_hidesA Circuit.rgetL_enc Circuit.comM_val Circuit.hitLeaf_boundC Circuit.hitM_boundC Circuit.transferMC Circuit.collB_dist Circuit.pair_count Circuit.collB_count Circuit.pfM_hidesC Circuit.fs_openROMMC Circuit.collide_sat Circuit.hitLeafc_boundC Circuit.hitMc_boundC Circuit.transferMcC Circuit.transferMc_inC Circuit.fs_open4ROMMC

-- Fiat–Shamir with the first commitment hiding up to η (FSOpenA)
#audit_clean Circuit.open_real2A Circuit.open_two_coreA Circuit.fs_open3UA Circuit.fs_open4A
#audit_clean Circuit.sud_fs_open4A Circuit.wit_fs_open4A Circuit.comp_fs_open4A Circuit.rom4_transferMC Circuit.sud_fs_open4ROMMC Circuit.wit_fs_open4ROMMC Circuit.comp_fs_open4ROMMC
#audit_clean Circuit.comM_spreadLC Circuit.comMI_spreadLC
#audit_clean Circuit.fs_open4_absA Circuit.sud_fs_open4_absA Circuit.wit_fs_open4_absA Circuit.comp_fs_open4_absA Circuit.sud_fs4A Circuit.wit_fs4A Circuit.comp_fs4A Circuit.sud_fs_open4_powDA Circuit.wit_fs_open4_powDA Circuit.comp_fs_open4_powDA Circuit.rom4_stepMC Circuit.sud_fs_open4_powDROMMC Circuit.wit_fs_open4_powDROMMC Circuit.comp_fs_open4_powDROMMC
#audit_clean Circuit.posRowsP_lt Circuit.posRowsP_spread Circuit.posRowsP_hposO Circuit.posRowsP_meet Circuit.posRowsP_of_posRows Circuit.sud_fs_open4ROMMC_fri Circuit.wit_fs_open4ROMMC_fri Circuit.comp_fs_open4ROMMC_fri

-- The circuit with jets under Fiat–Shamir: its hiding PCS (CompJInst), the
-- honest run's facts (CompJHiding), four rounds (FSQueryJ), the first
-- commitment hiding up to η (FSQueryJA), Merkle leaves that may share a hash
-- (ROMInstMCJ), FRI's leaves at Plonky3's positions (ROMMerkleIdxCJ)
#audit_clean Circuit.jCols_shaped Circuit.compJ_airs_P3 Circuit.compJ_blind_ok Circuit.compJ_pcs
#audit_clean Circuit.provCJ_height Circuit.compJ_run_facts
#audit_clean Circuit.compJ_SsT Circuit.compJ_SsC Circuit.compJ_same_w Circuit.compJ_data_q Circuit.compJ_same_d
  Circuit.compJCols_main Circuit.compJ_pcsX Circuit.compJ_fs_open4
#audit_clean Circuit.compJ_fs_open4A Circuit.compJ_fs_open4ROMMC
#audit_clean Circuit.compJ_hposO_idx Circuit.compJ_opened_iff Circuit.compJ_fri_leaves Circuit.compJ_fs_open4ROMMC_fri

-- The trace group at constraint degree D (BbGroupD): Plonky3's eight quotient
-- chunks for a degree-3 table
#audit_clean Circuit.airP3D_two Circuit.p3D_facts Circuit.airP3_lup_of_D Circuit.corpus_plainD
  Circuit.corpus_withLup_shapeD Circuit.bb_psz Circuit.bbTab_L Circuit.bbData_L Circuit.tabsHonest_corpusD
  Circuit.tabsHonest_corpus_iteD Circuit.tabsHonest_bbD

-- The `dec` data jet: skinock's decC contract over its encoding, the jet's
-- row read back as one step of the contract, the table DEC's rows, and what a
-- proof of decpre p means
#audit_clean DecJet.decB_val DecJet.decB_canon DecJet.canon_val_inj DecJet.bl_inj DecJet.encNn_inj
  DecJet.decContract_respects DecJet.decSpec_val DecJet.readCons_peel DecJet.readBits_ot DecJet.readAtom_peel
  DecJet.readCell_peel DecJet.readNn_ot DecJet.readNn_wf DecJet.readSubj_ot DecJet.readSubj_wf DecJet.out_ot
  DecJet.decRow_unfold DecJet.decRow_step DecJet.decRow_cstep DecJet.decRow_ctr_len DecJet.atomT_elim
  DecJet.cellT_elim DecJet.errT_elim
#audit_clean Circuit.decB_step Circuit.decStep_sound Circuit.dec_kinds Circuit.dec_role Circuit.dec_level
  Circuit.dec_sound_row ComposedDText.val_bitsN ComposedDText.canonB_bitsN ComposedDText.decB_bitsN
  ComposedDText.bitsN_val
#audit_clean DecPre.thetaK_not_K DecPre.chkL_sound DecPre.checkD_sound DecPre.decpre_meaning
  DecPre.decpre_meaning_eval DecPre.chkL_complete DecPre.checkD_complete DecPre.decSpec_canon
  DecPre.decpre_complete

-- The circuit with the `dec` jet is sound: the bus lemma between private
-- tables (BusMatch); the dec CPU's rows and lookups (CompDRow/Kind/Step); a DEC
-- row's columns, kind, slots and readers (CompDDec/Read); the four buses signed
-- and matched (CompDBus/Match); the counter, jet keys unique (CompDCtr); the
-- need tree finite at the read-back's fuel (CompDTree); the head's chain, no
-- stray rows, its writes and the verdict (CompDHead/Write/Fwd/Verd); the jet's
-- row is decRow (CompDJetRow); the run (ComposedD, CompDPrefix/Sound/Final);
-- and what the run of decpre p means (DecPreSound)
#audit_clean Circuit.bus_match Circuit.bus_match' Circuit.hitsAll_eq Circuit.sub_add_sub
#audit_clean Circuit.kind_ofD Circuit.kindOKD_all Circuit.kind_factsD Circuit.next_regsD Circuit.cnt_rowsD
  Circuit.CompDOK.memHit Circuit.CompDOK.segHit Circuit.CompDOK.read Circuit.CompDOK.step Circuit.CompDOK.halt
  Circuit.CompDOK.ctr_eq Circuit.CompDOK.jetReads Circuit.CompDOK.jetNext
#audit_clean Circuit.decRowF_of Circuit.dkind_of Circuit.slotOK_all Circuit.slot_kind Circuit.slot_cols
  Circuit.rangeValD_lt Circuit.dec_mem_count Circuit.CompDOK.slotRead Circuit.CompDOK.decWrite
  Circuit.CompDOK.slotS Circuit.CompDOK.cellRead Circuit.CompDOK.atomRead Circuit.CompDOK.consRead
  Circuit.CompDOK.nilRead Circuit.CompDOK.indRead
#audit_clean Circuit.CompDOK.signed Circuit.CompDOK.hit_split Circuit.CompDOK.need_recv Circuit.CompDOK.need_sent
  Circuit.CompDOK.chain_recv Circuit.CompDOK.chain_sent Circuit.CompDOK.verd_sent Circuit.CompDOK.res_sent
#audit_clean Circuit.CompDOK.chain_wc Circuit.CompDOK.verd_wc Circuit.CompDOK.res_ctr Circuit.CompDOK.jet_next_ctr
  Circuit.CompDOK.next_ctr Circuit.CompDOK.ctr_le Circuit.CompDOK.jet_key_unique
#audit_clean DecJet.pigeon DecJet.iterI_bound DecJet.iterI_det Circuit.CompDOK.chain_back
  Circuit.CompDOK.chain_back' Circuit.CompDOK.need_back Circuit.CompDOK.need_back' Circuit.CompDOK.pc_lt
#audit_clean DecJet.readNn_mono DecJet.readBits_K DecJet.readBits_cons DecJet.readBits_nil_K
  DecJet.readBitsI_mono DecJet.readNnI_mono DecJet.readCellI_ind
  Circuit.CompDOK.subj_pc Circuit.CompDOK.head_pc Circuit.CompDOK.chain_bits Circuit.CompDOK.need_nn
#audit_clean DecJet.lastAt_eq DecJet.walkS_iter DecJet.walkS_end DecJet.walkS_level0 Circuit.CompDOK.chain_term
  Circuit.CompDOK.chain_nonterm Circuit.CompDOK.chain_run Circuit.CompDOK.chain_run_K
  Circuit.CompDOK.on_walk Circuit.CompDOK.subWrites Circuit.CompDOK.errWrites
  Circuit.CompDOK.hcWrites Circuit.CompDOK.hatWrites Circuit.CompDOK.asubWrites Circuit.CompDOK.nlkWrite
  Circuit.CompDOK.consWrites DecJet.readBits_cons_inv Circuit.CompDOK.head_fwd DecJet.bitCells_len
  Circuit.CompDOK.verdict DecJet.iterI_peel DecJet.readSubjI_iter DecJet.headAtom_iter Circuit.decRowI_of
  Circuit.CompDOK.need_run Circuit.CompDOK.jetRow
#audit_clean CompM.decRowI_hstep CompM.normRowD_spec CompM.AcceptsCD.within CompM.composedD_sound_of
  Circuit.CompDOK.heap0 Circuit.CompDOK.regionWF Circuit.CompDOK.normRow Circuit.CompDOK.acceptsCD
  Circuit.compDG_guarded Circuit.compDOK_ofG Circuit.compDExportG_sound Circuit.verifierD_occ
  Circuit.compDExport_sound
#audit_clean DecPre.verifier_spine DecPre.owsteps_spineD DecPre.appL_var_inj DecPre.first_jet DecPre.HSteps.close_K
  DecPre.decpre_hsteps Circuit.decpreExport_sound
-- Completeness of the circuit with the dec jet, given honest CPU and DEC tables
-- (CompDComplete): the memory bus for any senders, every bus, the assembly
#audit_clean Circuit.memL_sat Circuit.sendsL_zero Circuit.bal_memL Circuit.bal_memD_identity Circuit.balancedD
  Circuit.compDG_complete_of
-- the honest CPU with the jet's columns (CompDHonest, CompDBal): its AIR, its
-- memory and segment lookups, its jet buses; completeness given DEC (CompDCompleteFinal)
#audit_clean Circuit.decRow_inv Circuit.decRow_halt Circuit.DRun.runC Circuit.DRun.plain_row
  Circuit.DRun.kindD_isKind Circuit.DRun.cpuC_nextD Circuit.DRun.cpuD_read Circuit.DRun.cpuD_sat
  Circuit.DRun.cpuD_honest Circuit.DRun.cpuD_segsHonest Circuit.DRun.cpuD_blindQuiet Circuit.DRun.cpuD_jetSends
  Circuit.DRun.ctr_le Circuit.DRun.stk_le Circuit.compDG_complete_dec
#audit_clean Circuit.decCons_zero Circuit.decZero_sat Circuit.decZero_sends Circuit.decProvides_none
  Circuit.compDG_complete_nojet
-- the honest DEC table (CompDTrace, CompDTraceRead/Rows/Bus/Tel/Call/Mem/Wr,
-- CompDCompleteDec), reading through K-thunks as decRowI does: a well-formed
-- row satisfies DEC, a row reads its pattern (an indirection row its thunk, a
-- Cell row its tail slot bare or behind a thunk), a call's rows are well
-- formed, telescope on the jet's chains (through the thunks, to the terminal
-- nil) to the negation of the CPU's jet row, and read and write memory cells;
-- the table provides the jet calls, and decpre's completeness
#audit_clean Circuit.DecT.sl_spec Circuit.DecT.row_sat Circuit.DecT.cellReads Circuit.DecT.atomReads
  Circuit.DecT.consReads Circuit.DecT.nilReads Circuit.DecT.indReads Circuit.DecT.readCellI_eq Circuit.DecT.ktAt_cases
  Circuit.DecT.bitsRows_ok Circuit.DecT.nounRows_ok Circuit.DecT.headRows_ok Circuit.DecT.subjRows_ok
  Circuit.DecT.callRows_ok Circuit.DecT.sendN Circuit.DecT.sendB Circuit.DecT.sendD Circuit.DecT.sendX
  Circuit.DecT.S_noun_n Circuit.DecT.S_bits_b Circuit.DecT.S_noun_b Circuit.DecT.S_bits_d Circuit.DecT.S_headA_d
  Circuit.DecT.S_headA_nb Circuit.DecT.S_headC_d Circuit.DecT.subj_chains Circuit.DecT.call_sends
  Circuit.DecT.row_mem Circuit.DecT.bitsW Circuit.DecT.headW Circuit.DecT.headCW Circuit.DecT.subjRows_W
  Circuit.DecT.call_writes Circuit.DRun.decRows_ok Circuit.DRun.decProvides_of Circuit.decProvides_exists
  Circuit.decpre_complete_log

-- A `decterm` statement: any public verifiers open in the jet's atom, read
-- off the statement's heap (DecTerm)
-- (the text's parser, `statementOfTextDG_vsOK`, reads strings through the core
-- library's `String` functions, which use `Classical.choice`; it is tooling)
#audit_clean DecTerm.occOK_sound DecTerm.vsOK_sound
  Circuit.dectermExport_sound Circuit.verT_close Circuit.dectermExport_close
-- The statement heap shared (HeapShared, ComposedOS, Layout): the hash-consing
-- builder's memo law and contract, the shared machine's three facts, the dec
-- circuit's soundness and completeness over any layout, and the shared
-- decterm statement (header dectermS)
#audit_clean Mach.Memo.find_add Mach.obuildS_spec Mach.obuildS_shape CompM.cMachineOS_decode
  CompM.cMachineOS_public Circuit.cMachineOS_fitsB CompM.composedD_sound_ofL Circuit.compDOK_ofGL
  Circuit.compDExportG_soundL Circuit.dectermExport_soundL Circuit.dectermExport_closeL
  Circuit.dectermSExport_sound Circuit.dectermSExport_close Circuit.compDG_complete_ofL
  Circuit.compDG_complete_decL Circuit.compDG_complete_nojetL Circuit.CompDOK.heap0L
  Circuit.CompDOK.normRowL Circuit.CompDOK.acceptsCDL

-- The dec jet's row reading through K-thunks (DecInd): the reader's
-- read-back up to K-contraction, the output's, the row's step, and closing a
-- run of the jet's head reduction through thunks to K
#audit_clean DecJet.ORed.close DecJet.readInd_peel DecJet.readBitsI_ot DecJet.ktAt_peel DecJet.readCellI_peel
  DecJet.readNnI_ot DecJet.readNnI_wf DecJet.headAtom_peel DecJet.readSubjI_ot DecJet.readSubjI_wf
  DecJet.bitsI_ot DecJet.out_otI DecJet.decRowI_step DecJet.decRowI_jstep DecJet.JStepsI.close_K
  DecJet.readSubj_readSubjI DecJet.decRow_decRowI

-- The circuit with the Poseidon2 jet under Fiat–Shamir: its hiding PCS, P2OUT
-- and Poseidon2 at degree 3 over eight chunks (CompPInst), the honest run's
-- facts (CompPHiding), four rounds and the one-call statements (FSQueryP), the
-- first commitment hiding up to η and Merkle leaves that may share a hash
-- (ROMInstMCP), FRI's leaves at Plonky3's positions (ROMMerkleIdxCP)
#audit_clean Circuit.pCols_shaped Circuit.compP_airs Circuit.compP_blind_ok Circuit.compP_pcs Circuit.compP_run_facts
#audit_clean Circuit.compP_SsT Circuit.compP_SsC Circuit.compP_same_w Circuit.compP_data_q Circuit.compP_same_d
  Circuit.compPCols_main Circuit.compP_pcsX Circuit.compP_fs_open4 Circuit.compP_calls_p2pre Circuit.compP_calls_p2commit
#audit_clean Circuit.compP_fs_open4A Circuit.compP_fs_open4ROMMC
#audit_clean Circuit.compP_hposO_idx Circuit.compP_opened_iff Circuit.compP_fri_leaves Circuit.compP_fs_open4ROMMC_fri

-- p2chain's verifier calls the Poseidon2 jet exactly twice (P2Twice): the
-- honest run's count (calls_two, runP_calls_two) and every accepted proof's
-- jet rows (p2chain_twice)
#audit_clean P2Once.free_var_ne P2Once.uq_jet P2Once.partQ P2Once.outerQ_head P2Once.outerQ_jet P2Once.sp_head
  P2Once.not_sp_K P2Once.sp_step P2Once.sp_steps P2Once.sp_appL P2Once.sp_appL_inv P2Once.twice_of
  P2Once.verifierChainO_eq P2Once.chain_GQ
#audit_clean Circuit.P2Run.filter_two Circuit.P2Run.calls_two Circuit.runP_calls_two Circuit.compP_twice
  Circuit.p2chain_twice P2Chain.p2chain_complete Circuit.compPChain_complete_log

-- Prefix Regularity at depth 2 (S4): the depth-2 prefix of t^inf is out2 (foldD t), foldD the fold into the 373-element S-model D (D2.d2_prefix; D2.d2_nf for InfNF.NF); D is an S-model on all 373^3 triples (D2.d2_slaw) with S1's blocks as a quotient (D2.d2_block); table conditions kernel-checked in D2K/* (D2.checks)
#audit_clean D2.checks D2.d2_closed D2.d2_slaw D2.d2_wsteps D2.d2_block D2.d1_prefix D2.d2_prefix D2.d2_nf
#audit_clean D2.allB_spec D2.force_eq D2.chunk_get D2.colsIn_spec D2.rows_len D2.out1B_eq D2.botB_eq D2.phi0 D2.slawChunk_all D2.closedRow_all D2.out2Row_all D2.homRow_all D2.colsRow_all
#audit_clean D2.τ_lt D2.col_eq D2.slaw D2.hom D2.outC_lt D2.outS D2.out_one D2.out_two D2.out_bot D2.foldD_lt D2.wstep_foldD D2.wsteps_foldD D2.steps_foldD D2.fold_eq
#audit_clean D2.k4 D2.pt2_one D2.pt2_two D2.pt2_bot D2.q4 D2.pre1 D2.pre2 D2.pre_bwd D2.pre_exists D2.trunc_zero D2.nf_S D2.pre_nf D2.pre2_iff D2.nf2

-- Bounded exposure (S4, Item-Reading): finite facts on S1's 38-block table lifted to terms: the Chain Lemma sets (BExp.chain_mem, C3_eq, C_ge4), application budgets (BExp.app_budget, long_app), shapes of the unbounded blocks, the skeleton of a productive head run (BExp.skeleton), towers, one-item chains, and the Psi counterexample to depth-bounded exposure (BExp.psi_cex)
#audit_clean BExp.C1_eq BExp.C2_eq BExp.C3_img BExp.C4_img BExp.C5_img BExp.C2_eq' BExp.C3_eq BExp.C4_eq BExp.C_ge4 BExp.row31B_eq BExp.row34B_eq BExp.row31 BExp.row34 BExp.mem_img BExp.chain_mem BExp.chain4_emitter BExp.chain3
#audit_clean BExp.budZeroB_eq BExp.budStepB_eq BExp.longB_eq BExp.A_ge6 BExp.budZero BExp.budStep7 BExp.budStep BExp.budConv BExp.app_budget BExp.unbounded_blocks BExp.long_app BExp.shapeB_eq BExp.shape_tab BExp.shape1 BExp.shape3 BExp.shape6 BExp.shape12 BExp.arityB_eq BExp.arity_blocks
#audit_clean BExp.towerShapeB_eq BExp.tower_of_fold BExp.exempt_shape BExp.headChainN_of BExp.piB_eq BExp.r1_le BExp.skeleton_r1 BExp.skeleton BExp.iterS_run BExp.fibT_pure BExp.fold_fibT BExp.fib8B_eq BExp.fibB_add BExp.fibB_bot BExp.fib_dead BExp.fold_iterS_congr BExp.deep_item BExp.psi_cex
#audit_clean BExp.tower_pure BExp.fold_tower BExp.unbounded_S BExp.unbounded_S_ne BExp.stable_step BExp.stable_steps BExp.steps_linear BExp.stable_unique BExp.iterS_pure BExp.psi_cex_stable

-- Theorem Phi (an analogue of S6's Theorem 9 for the hnf observable, with only towers S^k(S S) normalized; S6's relation does not imply it): for any S-model over S1 with periodic constants, terms related by the depth-11 labelled unfolding with towers normalized have equal hnf observables in every context (Phi.theorem_phi); S1 instance N = 10, p = 1 (Phi.theorem_phi_s1)
#audit_clean Phi.sim_zero Phi.sim_succ Phi.All₂.append Phi.All₂.mono_mem Phi.All₂.mono Phi.All₂.forall_left Phi.All₂.forall_right Phi.All₂.map_eq
#audit_clean Phi.fold_val Phi.fold_eq_of_val Phi.val_fibT Phi.val_tower Phi.Periodic.of_sIter Phi.step_foldl Phi.steps_foldl Phi.headChain_steps
#audit_clean Phi.no_step_hnf Phi.hnf_unique Phi.steps_pure Phi.steps_fold Phi.head_hnf Phi.hasHnf_iff_head Phi.pure_foldl Phi.fold_foldl_bot
#audit_clean Phi.step_spine Phi.r1_steps Phi.run_of_steps Phi.run_step Phi.run_steps Phi.tower_ne_S Phi.tower_inj Phi.towRel_succ
#audit_clean Phi.mod_pred Phi.lvl_base Phi.lvl_dead Phi.Rel.pure Phi.Rel.val_eq Phi.Rel.mono Phi.Rel.refl Phi.rel_S
#audit_clean Phi.base_tower Phi.rel_tower Phi.Good.of_steps Phi.hr_app Phi.hr_foldl Phi.hr_of_rel Phi.hr_refl Phi.hr_tower
#audit_clean Phi.good_short Phi.caseS Phi.core Phi.rel_plug Phi.obs_total Phi.obs_unique Phi.obs_transfer Phi.good_of_sim
#audit_clean Phi.theorem_phi Phi.lvl_refl Phi.fibB_dead Phi.s1_fib Phi.tower4B_eq Phi.fold_tower_ge4 Phi.s1_periodic Phi.theorem_phi_s1

-- Psi skeleton (S6): kinds of terms by block, heads of root frames, inert blocks, the last step of a productive head run, closure sets for the last frame item
#audit_clean PsiSkel.oneB_eq PsiSkel.one_iff PsiSkel.one_item_of_fold PsiSkel.fold_one_item PsiSkel.fold_two_items PsiSkel.combB_eq PsiSkel.comb_alive PsiSkel.root_head_not_comb
#audit_clean PsiSkel.inertB_eq PsiSkel.inert_iff PsiSkel.headChain_last PsiSkel.lzSelfB_eq PsiSkel.lzClosedB_eq PsiSkel.Lz_self PsiSkel.Lz_closed PsiSkel.lastArg_foldl
#audit_clean PsiSkel.last_mem_Lz

-- G certificate and the Psi-skeleton bound (S6): ranks on the coarse and fine root-frame graphs checked by the kernel (the 304 chunk checks are gated in Ski/GCertAudit.lean), soundness of the abstraction, and GCert.psi_skeleton (at most 77 non-free steps on a head run through non-stable frames)
#audit_clean GCert.bfB_eq GCert.pwfB_eq GCert.oneFB_eq GCert.combFB_eq GCert.rowLenB_eq GCert.below_zero GCert.below_succ GCert.all38
#audit_clean GCert.imp_of GCert.getD_ge GCert.rowB_eq GCert.ble_false GCert.bf_eq GCert.pwf_eq GCert.isOne_iff GCert.isComb_iff
#audit_clean GCert.valid_of GCert.fine_z GCert.all2 GCert.rank_chain GCert.rank_other GCert.or_elim_false GCert.rank_mid GCert.fine_le
#audit_clean GCert.phi_le GCert.rho1_le GCert.phi_fine GCert.phi_coarse GCert.fine_chain GCert.sK_mk GCert.sB_mk GCert.sA_mk
#audit_clean GCert.sP_mk GCert.sL_mk GCert.sH_mk GCert.mem_of_any GCert.band_left GCert.band_right GCert.beq_false GCert.inv_ok
#audit_clean GCert.inv_three GCert.inv_four GCert.fine_other GCert.step_pure GCert.step_spine GCert.headChain_pure GCert.short_ne GCert.spine_nil
#audit_clean GCert.flag_spine GCert.round_inv GCert.headChain_penult GCert.run_example GCert.other_le GCert.r1_le_pw GCert.run_hnf GCert.phase
#audit_clean GCert.root_head_app GCert.rankT_le GCert.root_valid GCert.root_bound_aux GCert.root_bound GCert.root_bound_67 GCert.psi_skeleton

-- Lemma 4 of S6 (conversion invariance of the observable, for any S-model) and uniqueness and totality of the prefix relation D2.Pre at every depth
#audit_clean Conv.Convertible.trans Conv.Convertible.symm Conv.Convertible.of_wsteps Conv.Convertible.least Conv.conv_iff_join Conv.stable_iff Conv.reach_frame Conv.hnf_not_bot
#audit_clean Conv.run_hnf_hnf Conv.run_hnf_bot Conv.run_bot_bot Conv.first_stable Conv.Inv.wsteps Conv.obs_exists Conv.obs_unique Conv.obs_bot_first
#audit_clean Conv.hnf1_wsteps Conv.hnf2_wsteps Conv.parIs_S Conv.parIs_app Conv.obs_back Conv.obs_fwd Conv.obs_wsteps Conv.obs_conv
#audit_clean Conv.lemma3 Conv.SModel.inv Conv.lemma3_model Conv.lemma3_D Conv.pre_unique Conv.pre_total Conv.pre_bot_first

-- Theorem 9 of S6: finite index of the full observable (Full.theorem_six), the signature map and its bound (sig_congruence, sigCode_inj)
#audit_clean Full.val_step Full.val_steps Full.bot_of_nohnf Full.fold_frame Full.stable_step' Full.stable_run Full.psi_unique Full.bot_of_psi
#audit_clean Full.psi_frame Full.psi_of_steps Full.stable_iff Full.stableB_iff Full.hnf_spine Full.run_steps' Full.run_of_reach Full.run_total
#audit_clean Full.psi_of_run Full.run_inv Full.run_adv Full.nsteps_left Full.list_snoc Full.foldl_snoc Full.nsteps_args Full.nsteps_burst
#audit_clean Full.nsteps_head Full.obsF_total Full.obsF_unique Full.first_stable Full.core_eq Full.coreK_coreV Full.coreV_pure Full.coreV_zero
#audit_clean Full.coreK_succ Full.core_cases Full.other_blocks Full.hnf_two Full.val_iterS Full.iterS_succ' Full.S_of_val Full.apx_base
#audit_clean Full.sIter_tow Full.simL_val Full.fibT_succ' Full.fib_vals Full.dead_frame Full.fib_pair Full.RelF.vp Full.RelF.mono
#audit_clean Full.vp_foldl Full.all2_snoc Full.GoodF.of_steps Full.headF_vp Full.hrF_app Full.hrF_foldl Full.hr_chain Full.hr_of_rel
#audit_clean Full.hr_of_free Full.rel_plugF Full.goodF_short Full.goodF_stable Full.good_or_ns Full.dead_stable Full.stepS Full.caseS
#audit_clean Full.caseT Full.coreF Full.good_of_simF Full.theorem_six Full.nextOf_step Full.nextOf_none Full.get_spec Full.none_of
#audit_clean Full.acc_of_reach Full.nxt_wf Full.headEnd_spec Full.headEnd_hnf Full.headEnd_stable Full.kcls_lt Full.kcls_tow Full.psiOf_bot
#audit_clean Full.psiOf_some Full.itemsOf_eq Full.sig0_sound Full.sig_sound Full.pairF_inj Full.optF_inj Full.optmap_inj Full.pair2_inj
#audit_clean Full.baseCode_inj Full.sigCode_inj Full.sig_congruence Full.apx_refl Full.simL_refl Full.sitB_eq Full.s1_sIter Full.sitN_const
#audit_clean Full.s1_periodicF Full.sig_congruence_s1

-- Tower combinatorics (constructive pigeonhole, partition refinement)
#audit_clean TowerFin.find_lt TowerFin.php TowerFin.iter_add TowerFin.iter_succ' TowerFin.fact_pos TowerFin.dvd_fact TowerFin.iter_step TowerFin.iter_cycle
#audit_clean TowerFin.iter_period TowerFin.iter_mod_le TowerFin.iter_mod TowerFin.cnt_le_len TowerFin.cnt_dich TowerFin.posP_lt TowerFin.posP_sat TowerFin.posP_min
#audit_clean TowerFin.posP_congr TowerFin.dedup_pw TowerFin.dedup_cover TowerFin.pw_get TowerFin.qcover TowerFin.qelt_idx TowerFin.qidx_eq TowerFin.qidx_inj
#audit_clean TowerFin.qidx_elt TowerFin.EP_refl TowerFin.EP_symm TowerFin.EP_trans TowerFin.EP_out TowerFin.stab_succ TowerFin.stab_le TowerFin.mem_pairs
#audit_clean TowerFin.stab_search TowerFin.stab_final TowerFin.EP_cong TowerFin.EP_max TowerFin.findNew_none TowerFin.findNew_some TowerFin.close_mem TowerFin.close_spec
#audit_clean TowerFin.dist_len TowerFin.closed_s TowerFin.closed_closed TowerFin.look_ex

-- Prefix Regularity (S6 Theorem 1, Tower.prefix_regularity, theorem_one), Lemma 10 (Tower.lemma7), Corollary 2 (Tower.realizable_iff, realizableDec), constants for every finite table (TModel.periodic)
#audit_clean Tower.val_inv Tower.obsF_of_hasObs Tower.obsF_iff_hasObs Tower.obsF_conv Tower.plug_pure Tower.conv_left Tower.conv_right Tower.conv_plug
#audit_clean Tower.cong_refl Tower.cong_symm Tower.cong_trans Tower.cong_of_conv Tower.plug_comp Tower.cong_ctx Tower.plug_ofTerm Tower.cong_left
#audit_clean Tower.cong_right Tower.outOf_spec Tower.obsFn_spec Tower.obsFn_iff Tower.cong_obsFn Tower.val_of_obs Tower.cong_val Tower.TModel.φ_val
#audit_clean Tower.sIter_iter Tower.fibM_iter Tower.TModel.periodic Tower.sgc_lt Tower.sgc_cong Tower.finite_index Tower.arep_mul Tower.arep_s
#audit_clean Tower.foldA_cong Tower.rl_E Tower.E_plug Tower.obs_foldA Tower.E_sound Tower.eB_refl Tower.eB_symm Tower.eB_trans
#audit_clean Tower.qe_qi Tower.qi_eq Tower.qi_qe Tower.qval_eq Tower.qrep_cong Tower.qval_iff Tower.qval_rep Tower.qlaw_aux
#audit_clean Tower.qlaw Tower.qh_val Tower.qh_app Tower.qh_s Tower.quo_val Tower.Quo.gen Tower.Quo.h_s Tower.Quo.h_app
#audit_clean Tower.reduction Tower.reduction_hom Tower.pureB_sound Tower.s1RepsB_eq Tower.s1Reps_spec Tower.pre1_block Tower.s1_rep_val Tower.prefix_regularity
#audit_clean Tower.generated Tower.block Tower.hom_val Tower.hom_s Tower.hom_app Tower.hom_φ Tower.M_zero Tower.M_one
#audit_clean Tower.M_succ Tower.M_syn Tower.theorem_one Tower.realizable_iff

-- NCFP, the proved cases: Prop. 0 (Ncfp.prop0), Lemma L (Ncfp.lemma_L), Theorem 2 (Ncfp.right_combs, right_combs_seq, right_combs_conv), comb contexts (Ncfp.ncfp_comb), no fixed-point combinator in pure S (Ncfp.ncfp_S, no_fixed_point_combinator, no_fpc)
#audit_clean Ncfp.sz_wstep Ncfp.sz_wsteps Ncfp.Normal.wsteps Ncfp.wsteps_to_normal Ncfp.wsteps_plug Ncfp.Holed.sz_le Ncfp.Holed.sz_lt Ncfp.prop0
#audit_clean Ncfp.step_app Ncfp.plus_last Ncfp.hnf1_literal Ncfp.lemma_L Ncfp.lemma_L' Ncfp.last_item_step Ncfp.link Ncfp.ss_link
#audit_clean Ncfp.SSPath.snoc Ncfp.sspath_strip Ncfp.ss_bound Ncfp.sub_sz_le Ncfp.PSub.sub Ncfp.PSub.sz_lt Ncfp.sub_psub Ncfp.sub_wsteps
#audit_clean Ncfp.psub_wsteps Ncfp.Desc.trans Ncfp.Desc.irrefl Ncfp.Next.desc Ncfp.nonlit_exists Ncfp.run_inner Ncfp.run Ncfp.small_desc
#audit_clean Ncfp.mem_enum Ncfp.right_combs Ncfp.right_combs_seq Ncfp.right_combs_conv Ncfp.CombB.mono Ncfp.Comb.bound Ncfp.ncfp_comb Ncfp.ncfp_S_aux
#audit_clean Ncfp.ncfp_S Ncfp.ncfp_S_comb Ncfp.no_fixed_point_combinator Ncfp.no_fpc
-- NCFP: Theorem F (Ncfp.first_combs), Theorem G (Ncfp.mixed_combs), Corollary G1 (Ncfp.ncfp_gcomb), Theorem B (Ncfp.teeth_unbounded), Lemma T, Lemma A, the Moves (Ncfp.bmove), Corollary B1 (Ncfp.cor_B1)
#audit_clean Ncfp.finite_descent Ncfp.desc_finite Ncfp.NextF.desc Ncfp.small_descF Ncfp.first_combs Ncfp.first_combs_seq
#audit_clean Ncfp.lemma_P Ncfp.no_pred Ncfp.Rigid.sub Ncfp.Rigid.sz_lt Ncfp.Rigid.not_appS Ncfp.sspath_rigid Ncfp.NextG.desc Ncfp.runG_inner
#audit_clean Ncfp.runG Ncfp.small_descG Ncfp.mixed_combs Ncfp.mixed_combs_seq Ncfp.mixed_combs_conv Ncfp.GCombB.mono Ncfp.GComb.bound Ncfp.Comb.gcomb
#audit_clean Ncfp.ncfp_gcomb Ncfp.steps_antisymm Ncfp.bot_app Ncfp.firstStable_exists Ncfp.lemma_T Ncfp.lemma_A Ncfp.stepsK_of_steps
#audit_clean Ncfp.stepsK_later Ncfp.steps_step_plus Ncfp.stepsK_plus Ncfp.past_root Ncfp.bmove Ncfp.step_apps Ncfp.plus_apps Ncfp.apps_append
#audit_clean Ncfp.hdesc_of_steps Ncfp.HDesc.trans Ncfp.HDesc.irrefl Ncfp.tooth_descent Ncfp.teeth_unbounded Ncfp.teeth_unbounded_seq Ncfp.fold_apps Ncfp.pure_apps_of
#audit_clean Ncfp.snoc_cases Ncfp.norm_bound Ncfp.fold_conv Ncfp.cor_B1 Ncfp.cor_B1'
#audit_clean Ncfp.mem_del Ncfp.del_length_le Ncfp.del_length_lt
-- NCFP: Lemmas TD, SS, ZA, NH, ZI (leafless sets), Theorem Θ (Ncfp.theta), Corollary Θ1 (Ncfp.ncfp_two, no_S_p_p), Theorem Θ′ (Ncfp.theta', no_S_p_Sp, no_SSS_p), Theorem Θ″ (Ncfp.theta'', no_S_Sp_p)
#audit_clean Ncfp.lemma_TD Ncfp.sz_appS Ncfp.lemma_SS Ncfp.lemma_SS_sz Ncfp.cor_SS1 Ncfp.stepsK_steps Ncfp.pure_args Ncfp.step_apps_inv
#audit_clean Ncfp.track_step Ncfp.apps_app_ne_S Ncfp.apps_eq_S1 Ncfp.apps_eq_S2 Ncfp.frame3_item Ncfp.GoodHnf.isHnf Ncfp.lemma_NH Ncfp.Leafless.fold_ne
#audit_clean Ncfp.WZ.pure Ncfp.wz_step Ncfp.wz_no_hnf Ncfp.wz_bot Ncfp.lemma_ZA_two Ncfp.lemma_ZA_one Ncfp.track_run Ncfp.lemma_ZI_i
#audit_clean Ncfp.IsItem.apps Ncfp.ItemSub.psub Ncfp.itemsub_step Ncfp.lemma_ZI_ii Ncfp.ThetaSet.leafless Ncfp.ThetaSet.k2 Ncfp.ThetaSet.not_S Ncfp.theta_chain
#audit_clean Ncfp.theta_aux Ncfp.theta Ncfp.hnf1_conv Ncfp.hnf2_conv Ncfp.ncfp_two Ncfp.no_S_p_p Ncfp.thetap_td Ncfp.theta'
#audit_clean Ncfp.no_S_p_Sp Ncfp.no_SSS_p Ncfp.theta'' Ncfp.no_S_Sp_p
-- NCFP: Fact LI (Ncfp.fact_LI), Lemma PR (Ncfp.lemma_PR, pr_members), Theorem L (Ncfp.thm_L: no leafless set meets finitely many conversion classes), Corollary L1 (Ncfp.ncfp_holes)
#audit_clean Ncfp.em_false Ncfp.fact_LI Ncfp.spine_fun Ncfp.spine_conv Ncfp.Leafless.not_S Ncfp.sz_Sj_ge Ncfp.IsItem.itemsub Ncfp.pr_members
#audit_clean Ncfp.pr_one Ncfp.leafless_chain Ncfp.lemma_PR Ncfp.thm_L_bounded Ncfp.spine_bound Ncfp.thm_L Ncfp.SubC.trans Ncfp.subs_self
#audit_clean Ncfp.SubC.mem Ncfp.HCtx.hole_sub Ncfp.ncfp_holes
-- NCFP: Lemma LL (Ncfp.lemma_LL), Corollary LL1, Theorem N1 (Ncfp.thm_N1, claim_D, no_S_SSp_p), Theorem N2 (Ncfp.thm_N2, no_S_p_Snp)
#audit_clean Ncfp.wrap_S Ncfp.lemma_LL Ncfp.cor_LL1 Ncfp.progress_bot Ncfp.claim_D Ncfp.claim_E Ncfp.thm_N1 Ncfp.no_S_SSp_p
#audit_clean Ncfp.normal_S Ncfp.Normal.app_inv Ncfp.normalizing_S1 Ncfp.finite_descent_nn Ncfp.n2_not_norm Ncfp.n2_td Ncfp.thm_N2 Ncfp.no_S_p_Snp
-- NCFP: Theorem 2' (Ncfp.right_combs'), Theorem N3 (Ncfp.thm_N3, no_S_Snp_p), Theorem N4 (Ncfp.thm_N4, no_S_Spn_p), Theorem N5 (Ncfp.thm_N5, no_S_p_Spn)
#audit_clean Ncfp.Next'.desc Ncfp.nonlit_exists' Ncfp.run_inner' Ncfp.run' Ncfp.small_desc' Ncfp.right_combs' Ncfp.not_norm_gen Ncfp.not_normalizing
#audit_clean Ncfp.thm_N5 Ncfp.hnf2_conv_right Ncfp.hnf2_conv_left Ncfp.no_S_p_Spn Ncfp.thm_N4 Ncfp.no_S_Spn_p Ncfp.claim_D'_frames Ncfp.thm_N3
#audit_clean Ncfp.no_S_Snp_p
-- NCFP: Lemma SR, Lemma D* (Ncfp.lemma_Dstar), Theorem G' (Ncfp.mixed_combs'), Theorem X (Ncfp.thm_X), Lemma LC; Theorem T at distance 0 (Ncfp.thm_T0, ncfp_scheme), the equations of N6-N10, Theorem N11 (Ncfp.thm_N11, no_S_SpSp_n)
#audit_clean Ncfp.lemma_SR Ncfp.dstar_frames Ncfp.lemma_Dstar Ncfp.NextG'.desc Ncfp.runG_inner' Ncfp.runG' Ncfp.small_descG' Ncfp.mixed_combs'
#audit_clean Ncfp.thm_X Ncfp.lemma_LC
#audit_clean Ncfp.typed_nn Ncfp.typed_not_normalizing Ncfp.slot_mism Ncfp.typed_apart Ncfp.thm_T0 Ncfp.slotok_cls Ncfp.slotok_nf Ncfp.tyok_one
#audit_clean Ncfp.tyok_two Ncfp.typed_of_reps Ncfp.ncfp_scheme Ncfp.no_S_Spp_n Ncfp.no_S_n_Spp Ncfp.no_S_Sp_Snp Ncfp.no_S_Snp_Spm Ncfp.no_S_Sp_Spn
#audit_clean Ncfp.no_S_Snp_Sp Ncfp.no_S_Spn_Sp Ncfp.no_S_Snp_Smp Ncfp.no_S_Spn_Smp Ncfp.no_S_Spn_Spm Ncfp.thm_N11 Ncfp.no_S_SpSp_n
-- NCFP: the three-hole shapes of depth 2 with one closed part (Ncfp.thm_T3a .. thm_T3d; no_S_Spp_Snp, no_S_Spp_Spn, no_S_Snp_Spp, no_S_Spn_Spp)
#audit_clean Ncfp.nonlit_form Ncfp.big_ne_S Ncfp.three_X Ncfp.thm_T3a Ncfp.thm_T3b Ncfp.thm_T3d Ncfp.thm_T3c Ncfp.no_S_Spp_Snp
#audit_clean Ncfp.no_S_Spp_Spn Ncfp.no_S_Snp_Spp Ncfp.no_S_Spn_Spp
-- NCFP: Theorem X+ (Ncfp.thm_Xplus), Corollary X1 for sets and for contexts (Ncfp.cor_X1, ncfp_X1), the nine two-hole contexts of depth 3 of Cor. X1
#audit_clean Ncfp.sz_ge_two Ncfp.lemma_P3 Ncfp.no_pred3 Ncfp.xp_cases Ncfp.xp_pred Ncfp.xp_block Ncfp.xp_small Ncfp.thm_Xplus
#audit_clean Ncfp.thm_X_of_Xplus Ncfp.cor_X1 Ncfp.SimpB.mono Ncfp.Simp.bound Ncfp.X1Ctx.holed Ncfp.X1B.mono Ncfp.X1Ctx.bound Ncfp.simpB_hnf
#audit_clean Ncfp.ncfp_X1 Ncfp.no_S_SpSnp Ncfp.no_S_Sp_SnSp Ncfp.no_S_n_SpSp Ncfp.no_S_Snp_SSmp Ncfp.no_S_SpSnp_m Ncfp.no_S_Spn_SSpm Ncfp.no_S_n_SpSmp
#audit_clean Ncfp.no_S_Snp_SmSkp Ncfp.no_S_Spn_SmSpk
-- NCFP: Lemma D* with its addendum (Ncfp.lemma_Dstar_add), Lemmas AP and PF, Claim P, Theorem N12 (Ncfp.thm_N12_1 .. thm_N12_8) and its eight equations
#audit_clean Ncfp.dstar_frames_add Ncfp.lemma_Dstar_add Ncfp.hnf2_ne_S Ncfp.hnf2_ne_S1 Ncfp.HasTy2.not_S Ncfp.HasTy2.not_S1 Ncfp.HasTy2.items Ncfp.disj_first
#audit_clean Ncfp.disj_second Ncfp.disj_kind Ncfp.norm_items2 Ncfp.norm_items1 Ncfp.nn_self Ncfp.HasTy2.nn_left Ncfp.HasTy2.nn_right Ncfp.HasTy1.nn
#audit_clean Ncfp.lemma_AP1 Ncfp.lemma_AP1_sz Ncfp.lemma_AP2 Ncfp.lemma_AP3 Ncfp.lemma_AP4 Ncfp.lemma_PF Ncfp.pform_small Ncfp.claim_P
#audit_clean Ncfp.big_arg_A Ncfp.first_A Ncfp.xp_mem Ncfp.thm_N12_1 Ncfp.thm_N12_2 Ncfp.thm_N12_3 Ncfp.thm_N12_4 Ncfp.thm_N12_5
#audit_clean Ncfp.thm_N12_6 Ncfp.thm_N12_7 Ncfp.thm_N12_8 Ncfp.cls2 Ncfp.cls2_left Ncfp.cls2_right Ncfp.cls1 Ncfp.no_S_SSnpp_p
#audit_clean Ncfp.no_S_SSpnp_p Ncfp.no_S_SSnpSp_p Ncfp.no_S_SSpnSp_p Ncfp.no_S_SSpSnp_p Ncfp.no_S_SSpSpn_p Ncfp.no_S_SpSnp_p Ncfp.no_S_SpSpn_p
-- NCFP for the plain contexts of depth at most 2 (Ncfp.ncfp_depth2)
#audit_clean Ncfp.normalizing_S2 Ncfp.PlainD.mono Ncfp.not_holed_ofTerm Ncfp.not_holed_nf2 Ncfp.plain0_cases Ncfp.plain1_cases Ncfp.ncfp_depth2
-- NCFP: Theorem C (Ncfp.thm_C, thm_C_hnf), Theorem NC (Ncfp.thm_NC, thm_NC_hnf), left combs (Ncfp.ncfp_left_comb)
#audit_clean Ncfp.rk Ncfp.walkB_eq Ncfp.walk_pair Ncfp.β_ne_zero Ncfp.β_rank Ncfp.β_loop Ncfp.hnf12B_eq Ncfp.hnf12 Ncfp.fold_eq_zero Ncfp.comb_walk
#audit_clean Ncfp.thm_C Ncfp.thm_C_hnf Ncfp.cor_C Ncfp.cor_C_sub Ncfp.cor_C_block Ncfp.comb_S_steps Ncfp.scomb_closed Ncfp.thm_NC Ncfp.thm_NC_hnf Ncfp.ncfp_left_comb
-- Lock 1, Conj. CT (notes/LOCK1-CT.md §10): the table facts T1-T5 on S1's 38-block table by kernel evaluation, and Theorem Q items 1, 2 (Lock1Tables.thmQ1, thmQ2)
#audit_clean Lock1Tables.mem_K1 Lock1Tables.mem_K2 Lock1Tables.mem_G Lock1Tables.K1_eq Lock1Tables.K2_eq Lock1Tables.G_eq Lock1Tables.T1 Lock1Tables.T2 Lock1Tables.T3a Lock1Tables.T3b Lock1Tables.T3c Lock1Tables.T4
#audit_clean Lock1Tables.u_zero Lock1Tables.u_one Lock1Tables.u_add_two Lock1Tables.T5_dies Lock1Tables.T5_one Lock1Tables.T5 Lock1Tables.fold_one Lock1Tables.fold_two Lock1Tables.eq_SS Lock1Tables.lit13 Lock1Tables.hnfless_iff Lock1Tables.T2_dead Lock1Tables.thmQ1 Lock1Tables.thmQ2
-- Lock 1, Conj. CT (notes/LOCK1-CT.md §11.4): table fact T7 and the family U_e; U_e (S U_e) and U_j U_m have no hnf (Lock1Tables.T7_hnfless, F1)
#audit_clean Lock1Tables.pure_T Lock1Tables.pure_U Lock1Tables.pure_D Lock1Tables.pure_Ufam Lock1Tables.fold_U Lock1Tables.fold_D Lock1Tables.T7_step Lock1Tables.T7 Lock1Tables.T7_cross Lock1Tables.fseq_succ Lock1Tables.fseq_mem Lock1Tables.fold_Ufam Lock1Tables.T7_hnfless Lock1Tables.F1
-- Lock 1, Conj. CT (notes/LOCK1-CT.md §12.0): table facts T8-T11; the counters on X (bases X, S X c; G_e, J_e): folds, the hnf-less terms of T8, X c_j has an hnf (T9), self-dead heaps (T10), 2-dead heaps (T11)
#audit_clean Lock1Tables.Gfam_zero Lock1Tables.Gfam_succ Lock1Tables.pure_X Lock1Tables.pure_base Lock1Tables.pure_Gfam Lock1Tables.pure_Jfam Lock1Tables.pure_comb Lock1Tables.dead_app Lock1Tables.T8_folds Lock1Tables.T8_SXc Lock1Tables.T8 Lock1Tables.fold_T Lock1Tables.fold_X Lock1Tables.fold_SX Lock1Tables.fold_SXc Lock1Tables.fold_base Lock1Tables.fold_S_base Lock1Tables.fold_SS_base Lock1Tables.fold_Gfam Lock1Tables.fold_Jfam Lock1Tables.fold_S_Gfam Lock1Tables.fold_S_Jfam
#audit_clean Lock1Tables.T8_XY Lock1Tables.T8_YSY Lock1Tables.T8_XSY Lock1Tables.T8_XG Lock1Tables.T8_XJ Lock1Tables.T8_YG Lock1Tables.T8_YJ Lock1Tables.T8_GSG Lock1Tables.T8_JSJ
#audit_clean Lock1Tables.T9_folds Lock1Tables.T9 Lock1Tables.T9_ne Lock1Tables.fold_comb_lt Lock1Tables.fold_comb_ge Lock1Tables.fold_comb_mem Lock1Tables.T9_hnf
#audit_clean Lock1Tables.mem_SELF Lock1Tables.SELF_eq Lock1Tables.SELF_fam Lock1Tables.T10_T Lock1Tables.self_dead Lock1Tables.T10_base Lock1Tables.T10_G Lock1Tables.T10_J Lock1Tables.T10_U Lock1Tables.T_not_self_dead
#audit_clean Lock1Tables.mem_STK Lock1Tables.STK_eq Lock1Tables.T12 Lock1Tables.stack_self_dead
#audit_clean Lock1Tables.mem_DEAD2 Lock1Tables.DEAD2_eq Lock1Tables.T11_not Lock1Tables.two_dead Lock1Tables.DEAD2_27 Lock1Tables.T11_SSXc Lock1Tables.T11_SSY Lock1Tables.T11_SG Lock1Tables.T11_SJ Lock1Tables.T11_SU Lock1Tables.SX_not_two_dead Lock1Tables.SU0_not_two_dead Lock1Tables.T13 Lock1Tables.T15 Lock1Tables.tee_self_dead Lock1Tables.T16 Lock1Tables.T16_dead Lock1Tables.T17 Lock1Tables.T17_dead

-- Lock 1, Theorem C (notes/LOCK1-CONG.md): tree equality (`∀ d P, NF d t P ↔ NF d u P`) is a congruence on closed S-terms (Congruence.eqv_app, eqv_ctx)
#audit_clean
  Congruence.Eqv Congruence.Eqv.refl Congruence.Eqv.symm Congruence.Eqv.trans
  Congruence.eqv_steps Congruence.node_inv Congruence.parts_dir Congruence.eqv_parts
  Congruence.eqv_bot Congruence.nargs Congruence.ptKind Congruence.nf2_kind Congruence.HnfMatch
  Congruence.factK Congruence.Cong Congruence.Cong.pure Congruence.Cong.symm Congruence.Cong.S
  Congruence.cong_S_inv Congruence.cong_hnf Congruence.cong_step Congruence.cong_steps
  Congruence.cong_fold Congruence.head_target Congruence.cong_split Congruence.cong_nf
  Congruence.cong_eqv Congruence.eqv_app Congruence.Ctx Congruence.Ctx.plug Congruence.cong_ctx
  Congruence.eqv_ctx
-- Lock 1, FF for 𝔹 (notes/LOCK1-FF.md): `Eqv t u` gives `fold t = fold u` on pure S-terms (FFBlock.fold_eqv)
#audit_clean
  FFBlock.tower FFBlock.tower_pure FFBlock.towerSet FFBlock.towerB FFBlock.towerB_eq
  FFBlock.tower_cert FFBlock.fold_ne_zero FFBlock.eq_S_of_fold FFBlock.eq_tower
  FFBlock.eqv_tower FFBlock.eqv_towerSet FFBlock.rankTable FFBlock.rank FFBlock.img0
  FFBlock.usable FFBlock.img0B FFBlock.baseB FFBlock.k1B FFBlock.k2Row FFBlock.img0B_eq
  FFBlock.baseB_eq FFBlock.k1B_eq FFBlock.k2Row_1 FFBlock.k2Row_2 FFBlock.k2Row_4
  FFBlock.k2Row_5 FFBlock.k2Row_8 FFBlock.k2Row_9 FFBlock.k2Row_10 FFBlock.k2Row_11
  FFBlock.k2Row_17 FFBlock.k2Row_18 FFBlock.k2Row_19 FFBlock.k2Row_20 FFBlock.k2Row_27
  FFBlock.k2Row_28 FFBlock.usable_iff FFBlock.img0_mem FFBlock.base_cert FFBlock.k1_cert
  FFBlock.k2_of_row FFBlock.k2_cert FFBlock.ff_core FFBlock.ff_step FFBlock.ff_le
  FFBlock.fold_eqv
/-- info: 'Congruence.eqv_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Congruence.eqv_app

/-- info: 'Congruence.eqv_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Congruence.eqv_ctx

/-- info: 'Congruence.cong_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Congruence.cong_eqv

/-- info: 'FFBlock.fold_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FFBlock.fold_eqv

/-- info: 'FFBlock.eqv_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FFBlock.eqv_tower

/-- info: 'FFBlock.eq_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FFBlock.eq_tower

-- Lock 1, Theorem NOIMP and Lock 1 on the b-family (notes/LOCK1-FFALL.md §T5, WT5.1–10): `Y (G m) ≈ G i (G m)`, `m ≥ 1`, gives `Y = G i` (NoImp.noimp); `u ≈ N n j` gives `u` convertible to `N n j` (NoImp.lock1_N)
#audit_clean
  NoImp.G NoImp.N NoImp.appS NoImp.appS_cons NoImp.G_pure NoImp.G_inj NoImp.G_ne_appS
  NoImp.normal_S NoImp.normal_S1 NoImp.normal_S2 NoImp.G_normal NoImp.normal_wsteps
  NoImp.nf_reduces NoImp.G_eqv_inj NoImp.no_step_S NoImp.no_step_S1 NoImp.step_into_S2
  NoImp.last_step NoImp.step_comb NoImp.comb_gen NoImp.comb NoImp.B3 NoImp.B4_one
  NoImp.B4_two NoImp.pre13 NoImp.pre2 NoImp.pre1 NoImp.eq_SS_of_fold NoImp.rig13
  NoImp.fold_G_succ NoImp.fold_GG NoImp.tA NoImp.tG NoImp.tA_ge NoImp.G_hnf NoImp.hnf_det
  NoImp.match_target NoImp.noimp NoImp.eqv_G NoImp.lock1_G NoImp.lock1_G_conv NoImp.lock1_N
/-- info: 'NoImp.noimp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoImp.noimp

/-- info: 'NoImp.lock1_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoImp.lock1_N

/-- info: 'NoImp.lock1_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoImp.lock1_G

/-- info: 'NoImp.eqv_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoImp.eqv_G

/-- info: 'NoImp.comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoImp.comb

/-- info: 'NoImp.nf_reduces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoImp.nf_reduces

/-- info: 'NoImp.rig13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoImp.rig13

-- Pure-S folklore for S16 (notes/LOCK1-RELCOMP.md with W1–W16): leaf-count monotonicity and no rearrangement (W4); no fixed-point combinator (Cor. RC (e) as repaired by W3); Theorem PEEL over pure S with variables (W2)
#audit_clean
  PureSBasics.leaves PureSBasics.leaves_pos PureSBasics.leaves_contract PureSBasics.wstep_leaves PureSBasics.wsteps_pure PureSBasics.wsteps_leaves
  PureSBasics.no_wsteps_of_lt PureSBasics.apps PureSBasics.lsum PureSBasics.leaves_apps PureSBasics.apps_pure PureSBasics.lsum_append PureSBasics.lsum_perm
  PureSBasics.lsum_sublist PureSBasics.Linear PureSBasics.Linear.leaves_eq PureSBasics.Linear.apps PureSBasics.no_rearrangement PureSBasics.no_rel_perm
  PureSBasics.no_rel_I PureSBasics.no_rel_K PureSBasics.no_rel_T PureSBasics.no_rel_C PureSBasics.no_rel_B PureSBasics.wsteps_S PureSBasics.wsteps_S1 PureSBasics.wsteps_S2
  PureSBasics.steps_to_S1 PureSBasics.conv_one_item PureSBasics.not_conv_SS PureSBasics.conv_YS_one_item PureSBasics.no_fixed_point_S
  PureSBasics.no_fixed_point PureSBasics.Open.VTerm PureSBasics.Open.VStep PureSBasics.Open.VSteps PureSBasics.Open.VSteps.left PureSBasics.Open.emb PureSBasics.Open.emb_wstep PureSBasics.Open.emb_wsteps
  PureSBasics.Open.occ PureSBasics.Open.vleaves PureSBasics.Open.vleaves_pos PureSBasics.Open.vstep_occ PureSBasics.Open.vstep_occ_zero PureSBasics.Open.vsteps_occ PureSBasics.Open.vstep_leaves
  PureSBasics.Open.vsteps_leaves PureSBasics.Open.vapps PureSBasics.Open.vleaves_vapps PureSBasics.Open.vsteps_vapps PureSBasics.Open.occ_two PureSBasics.Open.peel_one PureSBasics.Open.peel PureSBasics.Open.no_vsteps_of_lt PureSBasics.Open.no_short PureSBasics.Open.no_rel_perm
  PureSBasics.Open.no_rel_I PureSBasics.Open.no_rel_K PureSBasics.Open.no_rel_T PureSBasics.Open.no_rel_C PureSBasics.Open.no_rel_B

/-- info: 'PureSBasics.wstep_leaves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.wstep_leaves

/-- info: 'PureSBasics.no_rearrangement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_rearrangement

/-- info: 'PureSBasics.no_rel_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_rel_perm

/-- info: 'PureSBasics.no_rel_I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_rel_I

/-- info: 'PureSBasics.no_rel_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_rel_K

/-- info: 'PureSBasics.no_rel_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_rel_T

/-- info: 'PureSBasics.no_rel_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_rel_C

/-- info: 'PureSBasics.no_rel_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_rel_B

/-- info: 'PureSBasics.conv_one_item' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.conv_one_item

/-- info: 'PureSBasics.no_fixed_point_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_fixed_point_S

/-- info: 'PureSBasics.no_fixed_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.no_fixed_point

/-- info: 'PureSBasics.Open.peel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.Open.peel

/-- info: 'PureSBasics.Open.no_rel_I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.Open.no_rel_I

/-- info: 'PureSBasics.Open.no_rel_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.Open.no_rel_C

/-- info: 'PureSBasics.Open.no_rel_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.Open.no_rel_B

/-- info: 'PureSBasics.Open.no_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.Open.no_short

/-- info: 'PureSBasics.Open.no_rel_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSBasics.Open.no_rel_perm

-- S18 / Theorem WB (notes/DICHOTOMY-XT-LINK.md with W1–W9): W ↠ S A B; head-run lemmas L-x, L-0, L-c; phase recursion; B has no hnf by the run and by the fold
#audit_clean
  SmallestDivergent.u SmallestDivergent.c SmallestDivergent.A SmallestDivergent.B SmallestDivergent.W SmallestDivergent.a SmallestDivergent.x 
  SmallestDivergent.e SmallestDivergent.x_succ SmallestDivergent.V SmallestDivergent.U SmallestDivergent.Wj SmallestDivergent.iter_add 
  SmallestDivergent.iter_trans SmallestDivergent.iter_left SmallestDivergent.iter_apps SmallestDivergent.iter_whnf SmallestDivergent.steps_iter 
  SmallestDivergent.W_run SmallestDivergent.W_steps SmallestDivergent.A_normal SmallestDivergent.a_normal SmallestDivergent.x_normal 
  SmallestDivergent.e_normal SmallestDivergent.Lx SmallestDivergent.L0 SmallestDivergent.Lc SmallestDivergent.eRun SmallestDivergent.eRun_length 
  SmallestDivergent.Lx_run SmallestDivergent.items SmallestDivergent.items_length SmallestDivergent.state SmallestDivergent.phase 
  SmallestDivergent.peel SmallestDivergent.prel SmallestDivergent.prel_length SmallestDivergent.apps_snoc SmallestDivergent.apps_peel 
  SmallestDivergent.teq SmallestDivergent.teq_eq SmallestDivergent.prelude_check SmallestDivergent.prelude SmallestDivergent.args SmallestDivergent.run 
  SmallestDivergent.no_iter_past SmallestDivergent.B_diverges SmallestDivergent.isHnf_whnf SmallestDivergent.B_no_hnf_run SmallestDivergent.fold_app 
  SmallestDivergent.fold_S SmallestDivergent.pure_A SmallestDivergent.pure_c SmallestDivergent.pure_a SmallestDivergent.pure_B SmallestDivergent.pure_x 
  SmallestDivergent.pure_e SmallestDivergent.fold_a SmallestDivergent.fold_c SmallestDivergent.fold_x SmallestDivergent.fold_e SmallestDivergent.fold_B 
  SmallestDivergent.B_no_hnf_fold SmallestDivergent.fold_V SmallestDivergent.fold_U SmallestDivergent.fold_Wj SmallestDivergent.no_hnf_facts 

/-- info: 'SmallestDivergent.W_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.W_run

/-- info: 'SmallestDivergent.Lx' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.Lx

/-- info: 'SmallestDivergent.L0' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.L0

/-- info: 'SmallestDivergent.Lc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.Lc

/-- info: 'SmallestDivergent.Lx_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.Lx_run

/-- info: 'SmallestDivergent.phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.phase

/-- info: 'SmallestDivergent.prelude' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.prelude

/-- info: 'SmallestDivergent.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.run

/-- info: 'SmallestDivergent.B_diverges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.B_diverges

/-- info: 'SmallestDivergent.B_no_hnf_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.B_no_hnf_run

/-- info: 'SmallestDivergent.fold_x' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.fold_x

/-- info: 'SmallestDivergent.fold_e' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.fold_e

/-- info: 'SmallestDivergent.B_no_hnf_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.B_no_hnf_fold

/-- info: 'SmallestDivergent.no_hnf_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.no_hnf_facts

/-- info: 'SmallestDivergent.x_normal' does not depend on any axioms -/
#guard_msgs in #print axioms SmallestDivergent.x_normal

-- S18 Wizard follow-up: block facts of Theorem WB(c), the seven ⊥ teeth of Table 1, no normal form for B, S A B, W
#audit_clean
  SmallestDivergent.beta_0_0 SmallestDivergent.beta_0_1 SmallestDivergent.beta_2_0 SmallestDivergent.beta_0_7 SmallestDivergent.beta_11_0 SmallestDivergent.beta_2_25 SmallestDivergent.beta_0_27 SmallestDivergent.beta_0_30 SmallestDivergent.beta_0_31 SmallestDivergent.beta_27_27 SmallestDivergent.beta_27_31 SmallestDivergent.beta_27_bot SmallestDivergent.row31_bot SmallestDivergent.rowBot_bot SmallestDivergent.fold_A SmallestDivergent.fold_x_app SmallestDivergent.fold_e_app SmallestDivergent.fold_bot_app SmallestDivergent.pure_V SmallestDivergent.pure_U SmallestDivergent.pure_Wj SmallestDivergent.no_hnf_teeth SmallestDivergent.wsteps_S2_args SmallestDivergent.normal_whnf SmallestDivergent.B_no_nf SmallestDivergent.SAB_no_nf SmallestDivergent.W_no_nf

/-- info: 'SmallestDivergent.no_hnf_teeth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.no_hnf_teeth

/-- info: 'SmallestDivergent.fold_x_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.fold_x_app

/-- info: 'SmallestDivergent.fold_e_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.fold_e_app

/-- info: 'SmallestDivergent.row31_bot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.row31_bot

/-- info: 'SmallestDivergent.beta_27_bot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SmallestDivergent.beta_27_bot

/-- info: 'SmallestDivergent.B_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.B_no_nf

/-- info: 'SmallestDivergent.SAB_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.SAB_no_nf

/-- info: 'SmallestDivergent.W_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SmallestDivergent.W_no_nf

-- N2/R3 item 1 (notes/UNIV-N2-SKIP.md): the F-skip continuation [tw8, tw8, S, V] ++ R is silent and eternal (S10 Loop, binary counter); Fire_F not step-closed
#audit_clean
  FireSkip.D FireSkip.P FireSkip.A FireSkip.G FireSkip.P_succ FireSkip.b2 FireSkip.b3 FireSkip.b4 FireSkip.b5 FireSkip.b6 FireSkip.b7 FireSkip.b8 FireSkip.Gs FireSkip.ws FireSkip.tw_ne_F_2 FireSkip.tw_ne_F_3 FireSkip.tw_ne_F_4 FireSkip.tw_ne_F_5 FireSkip.tw_ne_F_6 FireSkip.tw_ne_F_7 FireSkip.tw_ne_F_8 FireSkip.S_ne_F FireSkip.P_ne_F FireSkip.A_ne_F FireSkip.b7_ne_F FireSkip.qapp FireSkip.qseq FireSkip.qcast FireSkip.quiet1 FireSkip.args_app FireSkip.rev7 FireSkip.rev FireSkip.chain FireSkip.St FireSkip.St.term FireSkip.gsSt FireSkip.gsSt_term FireSkip.next FireSkip.gap FireSkip.tl FireSkip.b2_P FireSkip.b4_A FireSkip.trans FireSkip.tl_ne_nil FireSkip.gap_pos FireSkip.seq FireSkip.cfg FireSkip.cfg_step FireSkip.skip_silent_eternal FireSkip.skip_deposit FireSkip.t0 FireSkip.t1 FireSkip.witness_step FireSkip.witness_fires FireSkip.args_t1 FireSkip.witness_silent FireSkip.witness_not_fires FireSkip.Fire FireSkip.pure_t0 FireSkip.fire_not_step_closed FireSkip.not_step_invariant FireSkip.no_fold_recognizer
-- UNIV-P4 §8 (notes/UNIV-P4-BALLAST.md §4.3): the pure-S parity reader R = S(SS)SSSS, d = S, e = E10 on the nested tape; pattern closure for dede (both phases), bases n = 2, 3, induction to all n >= 2, e-gap 12 (n even) vs 11 (n odd), reading continues (ee, ed, de); bridge to concrete head reduction
#audit_clean
  ParityReader.A ParityReader.Rdr ParityReader.d ParityReader.e ParityReader.tape ParityReader.dew ParityReader.pure_A ParityReader.pure_Rdr ParityReader.pure_d ParityReader.pure_e ParityReader.sub ParityReader.hdS ParityReader.hdK ParityReader.hdK_of_hdS ParityReader.ReadIn ParityReader.enter ParityReader.ReadsW ParityReader.start ParityReader.Run ParityReader.ReadIn.det ParityReader.ReadsW.det ParityReader.Run.det ParityReader.ReadsW.append ParityReader.Run.extend ParityReader.ReadIn.append ParityReader.subAll ParityReader.enter_append ParityReader.ReadsW.append_tail ParityReader.Run.append_tail ParityReader.rd ParityReader.rd_sound ParityReader.rdW ParityReader.rdW_sound ParityReader.reads_of_rdW ParityReader.runW ParityReader.runW_sound ParityReader.P2 ParityReader.Pe ParityReader.Po ParityReader.g0 ParityReader.g1 ParityReader.unPe ParityReader.unPo ParityReader.fuel ParityReader.resE ParityReader.resO ParityReader.rdW_closure_even ParityReader.rdW_closure_odd ParityReader.closure_even ParityReader.closure_odd ParityReader.V6 ParityReader.res2 ParityReader.res3 ParityReader.runW_base2 ParityReader.runW_base3 ParityReader.base_even ParityReader.base_odd ParityReader.dew_add_two ParityReader.rep ParityReader.even_state ParityReader.odd_state ParityReader.probe ParityReader.probes_even ParityReader.probes_odd ParityReader.eGap ParityReader.deGap ParityReader.parity_reader ParityReader.parity_separates ParityReader.sub_pure ParityReader.args_sub_S ParityReader.args_sub_K ParityReader.ReadIn.frames ParityReader.sub_sub ParityReader.enter_frames ParityReader.ReadsW.frames ParityReader.Run.frames ParityReader.pure_tape ParityReader.Run.iter ParityReader.iter_add ParityReader.hdS_foldl ParityReader.hdK_foldl ParityReader.sub_hdS ParityReader.sub_hdK ParityReader.step?_frame' ParityReader.fold_step ParityReader.ReadIn.terms ParityReader.enter_term ParityReader.ReadsW.terms ParityReader.Run.terms ParityReader.FirstK ParityReader.FirstK.cast ParityReader.sub_K ParityReader.Run.firstK ParityReader.pure_dew ParityReader.pure_dew_app ParityReader.hr ParityReader.parity_reader_hr ParityReader.args_sub_S.args_app ParityReader.ReadIn.hit ParityReader.ReadIn.step ParityReader.ReadsW.nil ParityReader.ReadsW.cons

/-- info: 'ParityReader.parity_reader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityReader.parity_reader

/-- info: 'ParityReader.parity_reader_hr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityReader.parity_reader_hr

-- UNIV-P4-FEEDBACK §22-23: the blocks keep / flip / clear are a programmable bit for the parity reader, for every program; five patterns, 15 transitions, 3 first blocks
#audit_clean
  ParitySwitch.β ParitySwitch.Q ParitySwitch.Op ParitySwitch.blk ParitySwitch.prog ParitySwitch.act ParitySwitch.bitFrom ParitySwitch.bit ParitySwitch.lastOp ParitySwitch.pure_β ParitySwitch.pure_Q ParitySwitch.pure_blk ParitySwitch.pure_prog ParitySwitch.p1 ParitySwitch.p3 ParitySwitch.p4 ParitySwitch.p3e ParitySwitch.w3 ParitySwitch.two ParitySwitch.K0 ParitySwitch.K1 ParitySwitch.C0 ParitySwitch.C1 ParitySwitch.E0 ParitySwitch.lt ParitySwitch.rt ParitySwitch.unK0 ParitySwitch.unK1 ParitySwitch.unC0 ParitySwitch.unC1 ParitySwitch.unE0 ParitySwitch.res ParitySwitch.K0_keep ParitySwitch.K0_flip ParitySwitch.K0_clear ParitySwitch.K1_keep ParitySwitch.K1_flip ParitySwitch.K1_clear ParitySwitch.C0_keep ParitySwitch.C0_flip ParitySwitch.C0_clear ParitySwitch.C1_keep ParitySwitch.C1_flip ParitySwitch.C1_clear ParitySwitch.E0_keep ParitySwitch.E0_flip ParitySwitch.E0_clear ParitySwitch.res1 ParitySwitch.first_keep ParitySwitch.first_flip ParitySwitch.first_clear ParitySwitch.St ParitySwitch.St_K0 ParitySwitch.St_K1 ParitySwitch.St_C0 ParitySwitch.St_C1 ParitySwitch.St_E0 ParitySwitch.lift ParitySwitch.trans ParitySwitch.trans_prog ParitySwitch.first ParitySwitch.state ParitySwitch.gap ParitySwitch.gap2 ParitySwitch.probes ParitySwitch.switch ParitySwitch.bitFrom_append ParitySwitch.bit_clear ParitySwitch.flips ParitySwitch.bitFrom_noclear ParitySwitch.bit_noclear ParitySwitch.bit_spec ParitySwitch.lastOp_snoc ParitySwitch.bit_keep ParitySwitch.switch_keep ParitySwitch.switch_hr ParitySwitch.switch_keep_hr

/-- info: 'ParitySwitch.switch' depends on axioms: [propext] -/
#guard_msgs in #print axioms ParitySwitch.switch

/-- info: 'ParitySwitch.switch_hr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParitySwitch.switch_hr

/-- info: 'ParitySwitch.switch_keep_hr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParitySwitch.switch_keep_hr

/-- info: 'ParitySwitch.bit_noclear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParitySwitch.bit_noclear

/-- info: 'ParitySwitch.bit_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParitySwitch.bit_spec

-- UNIV-P4-FEEDBACK §33-40: store, wait, load for the parity reader; the load sets the bit of the switch; programs mixing keep / flip / clear and loads
#audit_clean
  ParityLoad.push ParityLoad.wait ParityLoad.load ParityLoad.store ParityLoad.storeGaps ParityLoad.code ParityLoad.waits ParityLoad.threes ParityLoad.pure_push ParityLoad.pure_wait ParityLoad.pure_load ParityLoad.pure_store ParityLoad.pure_waits ParityLoad.threes_sum ParityLoad.push_read ParityLoad.wait_read ParityLoad.wt ParityLoad.sub_wt ParityLoad.wt_wait ParityLoad.waits_read ParityLoad.sub_code ParityLoad.rA ParityLoad.rB ParityLoad.load_routes ParityLoad.load_hit ParityLoad.beta_first ParityLoad.loadGap ParityLoad.Loaded ParityLoad.load_read ParityLoad.bD ParityLoad.bB ParityLoad.beta_routes ParityLoad.store_false_β ParityLoad.store_read ParityLoad.slWord ParityLoad.slGaps ParityLoad.store_load ParityLoad.loaded_ne ParityLoad.ReadIn.two ParityLoad.ReadsW.two ParityLoad.Run.two ParityLoad.load_run ParityLoad.resT ParityLoad.resF ParityLoad.T_keep ParityLoad.T_flip ParityLoad.T_clear ParityLoad.F_keep ParityLoad.F_flip ParityLoad.F_clear ParityLoad.loaded_trans ParityLoad.load_sets ParityLoad.Ins ParityLoad.cells ParityLoad.mtape ParityLoad.mact ParityLoad.mbit ParityLoad.Holds ParityLoad.St.ne ParityLoad.holds_excl ParityLoad.ld_false ParityLoad.ld_true ParityLoad.Holds.ne ParityLoad.holds_op ParityLoad.holds_ins ParityLoad.holds_prog ParityLoad.mixed ParityLoad.mtape_append ParityLoad.mixed_keep ParityLoad.pure_slWord ParityLoad.pure_mtape ParityLoad.mixed_keep_hr ParityLoad.walk_one ParityLoad.hdS_wt ParityLoad.walk ParityLoad.bare_load

/-- info: 'ParityLoad.load_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityLoad.load_run

/-- info: 'ParityLoad.load_sets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityLoad.load_sets

/-- info: 'ParityLoad.mixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityLoad.mixed

/-- info: 'ParityLoad.mixed_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityLoad.mixed_keep

/-- info: 'ParityLoad.mixed_keep_hr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityLoad.mixed_keep_hr

/-- info: 'ParityLoad.bare_load' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityLoad.bare_load

-- UNIV-P4-FEEDBACK §49-50: a stack of return addresses inside one argument of a head run; simulation with exact step counts and its converse (end K), 2^n turns, every program ends (sharp bound), bounded depth
#audit_clean
  ParityStack.Hd ParityStack.Hd.trans ParityStack.Hd.cast ParityStack.Hd.apps ParityStack.Hd.iter ParityStack.Hd.of_iter ParityStack.runH ParityStack.Hd.of_runH ParityStack.Ins ParityStack.tp ParityStack.cells ParityStack.tp_eq ParityStack.pure_cells ParityStack.Label ParityStack.Cfg ParityStack.Ev ParityStack.Step ParityStack.Exec ParityStack.Exec.append ParityStack.Step.det ParityStack.Exec.det ParityStack.Step.total ParityStack.layers ParityStack.At ParityStack.cost ParityStack.costs ParityStack.costs_append ParityStack.dd ParityStack.hd_push ParityStack.hd_wait ParityStack.hd_pop ParityStack.hd_exit ParityStack.sim_step ParityStack.sim ParityStack.full ParityStack.hd_base ParityStack.start ParityStack.reader_hd ParityStack.start_reader ParityStack.reader_empty ParityStack.tailOf ParityStack.loopOf ParityStack.waits_exec ParityStack.loop_exec ParityStack.loop_count ParityStack.loop_reader ParityStack.wts ParityStack.wt ParityStack.two_pos ParityStack.Step.wt_lt ParityStack.Exec.wt_le ParityStack.Exec.uniq ParityStack.ends ParityStack.terminates ParityStack.loop_len ParityStack.bound_sharp ParityStack.pushes ParityStack.Fits ParityStack.Step.fits ParityStack.Exec.fits ParityStack.depth ParityStack.reader_terminates ParityStack.sp ParityStack.sp_fold ParityStack.tpK_ne ParityStack.tp_inj ParityStack.layers_inj ParityStack.Sh ParityStack.At.sh ParityStack.At.inj ParityStack.no_sh ParityStack.lay_ne ParityStack.inside ParityStack.visits ParityStack.ambiguous ParityStack.Hd.refl ParityStack.Hd.step ParityStack.Ins.push ParityStack.Ins.run ParityStack.Ins.wait ParityStack.Step.push ParityStack.Step.wait ParityStack.Step.pop ParityStack.Step.exit ParityStack.Exec.nil ParityStack.Exec.cons ParityStack.Ev.push ParityStack.Ev.wait ParityStack.Ev.pop ParityStack.Ev.exit ParityStack.Cfg.mk ParityStack.Cfg.pc ParityStack.Cfg.stk

/-- info: 'ParityStack.sim' depends on axioms: [propext] -/
#guard_msgs in #print axioms ParityStack.sim

/-- info: 'ParityStack.start_reader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.start_reader

/-- info: 'ParityStack.loop_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.loop_count

/-- info: 'ParityStack.loop_reader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.loop_reader

/-- info: 'ParityStack.terminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.terminates

/-- info: 'ParityStack.reader_terminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.reader_terminates

/-- info: 'ParityStack.At.inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms ParityStack.At.inj

/-- info: 'ParityStack.visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.visits

/-- info: 'ParityStack.Exec.uniq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.Exec.uniq

/-- info: 'ParityStack.bound_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.bound_sharp

/-- info: 'ParityStack.depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ParityStack.depth

-- UNIV-P4-FEEDBACK §59: a finite state handed along a register of nested letters S (S t y); the state after n letters is n mod p, for every p
#audit_clean
  Fold.E Fold.node Fold.E_rule Fold.node_rule Fold.code Fold.handler
  Fold.Letter Fold.hnd Fold.reg Fold.rst Fold.reg_eq Fold.next
  Fold.cost Fold.run Fold.costs Fold.At Fold.hd_zero Fold.hd_succ
  Fold.letter Fold.word Fold.start Fold.fold Fold.fold_K Fold.code_inj
  Fold.pure_code Fold.sp_at Fold.At.state Fold.reg_inj Fold.not_first Fold.lab Fold.lab_inj
  Fold.run_append Fold.costs_append Fold.next_lab Fold.mod_p Fold.mod_p_zero Fold.looks
  Fold.costs_looks Fold.run_looks Fold.run_le Fold.looks_mod_p Fold.mod_p_cost Fold.fold_mod_p Fold.ones
  Fold.two_letters Fold.parity Fold.pure_reg

/-- info: 'Fold.fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fold.fold

/-- info: 'Fold.fold_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fold.fold_K

/-- info: 'Fold.At.state' depends on axioms: [propext] -/
#guard_msgs in #print axioms Fold.At.state

/-- info: 'Fold.mod_p_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fold.mod_p_zero

/-- info: 'Fold.mod_p_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fold.mod_p_cost

/-- info: 'Fold.fold_mod_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fold.fold_mod_p

/-- info: 'Fold.two_letters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fold.two_letters

-- UNIV-P4-FEEDBACK §67: the unit S (S N g), a numeral with a running result; it builds a tape and starts the reader on it, with the switch and the mixed programs (first arrivals of K pinned); it builds a register of Fold and runs the automaton on it; a countdown
#audit_clean
  UnitNum.unit UnitNum.unit_rule UnitNum.num UnitNum.acc UnitNum.prev UnitNum.left UnitNum.left_length UnitNum.tape_snoc UnitNum.acc_eq UnitNum.prev_concat UnitNum.law UnitNum.law_replicate UnitNum.pure_num UnitNum.maker UnitNum.build UnitNum.pure_build UnitNum.start UnitNum.build_run UnitNum.build_read UnitNum.firstK_uniq UnitNum.firstK_of_hd UnitNum.build_K UnitNum.switch_unit_K UnitNum.switch_unit UnitNum.pure_mixed UnitNum.mixed_unit_K UnitNum.mixed_unit UnitNum.flips_replicate UnitNum.bit_flips UnitNum.flips_unit_K UnitNum.flips_unit UnitNum.hdS_form UnitNum.hd_prefix UnitNum.ambiguous_S UnitNum.unit_eq_node UnitNum.starter UnitNum.starter_rule UnitNum.makes UnitNum.makes_starts UnitNum.regCells UnitNum.regCells_length UnitNum.reg_tape UnitNum.regNum UnitNum.makes_reg UnitNum.fold_unit UnitNum.count_unit UnitNum.count_unit_K UnitNum.pure_starter UnitNum.pure_regCells UnitNum.pure_regNum UnitNum.downCells UnitNum.downCells_length UnitNum.down UnitNum.downs UnitNum.downNum UnitNum.down_unit UnitNum.down_unit_K UnitNum.pure_downCells UnitNum.pure_downNum

/-- info: 'UnitNum.law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.law

/-- info: 'UnitNum.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.start

/-- info: 'UnitNum.switch_unit_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.switch_unit_K

/-- info: 'UnitNum.switch_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.switch_unit

/-- info: 'UnitNum.mixed_unit_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.mixed_unit_K

/-- info: 'UnitNum.mixed_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.mixed_unit

/-- info: 'UnitNum.flips_unit_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.flips_unit_K

/-- info: 'UnitNum.flips_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.flips_unit

/-- info: 'UnitNum.ambiguous_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.ambiguous_S

/-- info: 'UnitNum.makes_reg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.makes_reg

/-- info: 'UnitNum.fold_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.fold_unit

/-- info: 'UnitNum.count_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.count_unit

/-- info: 'UnitNum.count_unit_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.count_unit_K

/-- info: 'UnitNum.down_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.down_unit

/-- info: 'UnitNum.down_unit_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitNum.down_unit_K
-- Horizon: in the head reduction of x a b ρ, x closed pure S, a and b variables, ρ any terms, a variable at the head is a or b; no early stop if ρ is nonempty
#audit_clean
  Horizon.HStep Horizon.HSteps Horizon.hv Horizon.apps Horizon.apps_append Horizon.hv_apps Horizon.HStep.vstep Horizon.HStep.hv_none Horizon.step_under Horizon.no_step_two Horizon.step_list Horizon.closed_list Horizon.HV Horizon.Opn Horizon.HV.app Horizon.Opn.app Horizon.Opn.closed_app Horizon.Inv Horizon.HV.apps Horizon.inv_step Horizon.inv_steps Horizon.inv_start Horizon.horizon Horizon.horizon_ne Horizon.HStep.apps Horizon.step_of_three Horizon.horizon_total Horizon.third_after_open Horizon.first_occurs Horizon.second_occurs Horizon.HStep.S Horizon.HStep.left Horizon.HSteps.refl Horizon.HSteps.step Horizon.Opn.var Horizon.Opn.mix

/-- info: 'Horizon.horizon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Horizon.horizon

/-- info: 'Horizon.horizon_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Horizon.horizon_total

-- UNIV-P4-MONO (notes/UNIV-P4-MONO.md §2–§4, corrected statements): write-only monotonicity for pure S. Merged S-state invariant (Lemma Ω + FRONTIER + REGIME) preserved by every S-step; FIRST-HEAD (hnf head is x0 or x1); MONO 1–2; N-IND; bridge to head reduction on VTerm
#audit_clean
  WriteOnlyMono.vhd WriteOnlyMono.vargs WriteOnlyMono.isOpen WriteOnlyMono.Below WriteOnlyMono.isApp WriteOnlyMono.opens WriteOnlyMono.vhd_app WriteOnlyMono.vhd_atom WriteOnlyMono.isOpen_of_vhd_var WriteOnlyMono.vhd_of_closed WriteOnlyMono.below_mono WriteOnlyMono.below_of_closed WriteOnlyMono.closed_of_below_zero WriteOnlyMono.below_vhd WriteOnlyMono.below_vargs WriteOnlyMono.closed_vargs WriteOnlyMono.vargs_ne_nil WriteOnlyMono.fold_vargs WriteOnlyMono.vhd_foldl WriteOnlyMono.vargs_foldl WriteOnlyMono.eq_S_of_vargs_nil WriteOnlyMono.opens_append WriteOnlyMono.opens_le_length WriteOnlyMono.opens_eq_zero WriteOnlyMono.opens_of_closed WriteOnlyMono.opens_vargs WriteOnlyMono.tail WriteOnlyMono.tail_cons WriteOnlyMono.tail_length WriteOnlyMono.tail_nil WriteOnlyMono.getElem?_tail WriteOnlyMono.getElem?_tail_of_le WriteOnlyMono.tail_split WriteOnlyMono.toNat_or_left WriteOnlyMono.open_of_opens_two WriteOnlyMono.sstep WriteOnlyMono.srun WriteOnlyMono.HeadStep WriteOnlyMono.IsP WriteOnlyMono.IsQ WriteOnlyMono.Regime WriteOnlyMono.InvAt WriteOnlyMono.Inv WriteOnlyMono.Good WriteOnlyMono.IsP.isOpen WriteOnlyMono.IsQ.isOpen WriteOnlyMono.invAt_len WriteOnlyMono.inv_step WriteOnlyMono.init_step WriteOnlyMono.good_step WriteOnlyMono.good_srun WriteOnlyMono.good_init WriteOnlyMono.good_len WriteOnlyMono.isPb WriteOnlyMono.isQb WriteOnlyMono.opens_eq_countP WriteOnlyMono.countP_split WriteOnlyMono.regime_exact WriteOnlyMono.reach_inv WriteOnlyMono.first_head_frame WriteOnlyMono.run_S WriteOnlyMono.mono_frame WriteOnlyMono.getElem?_tail_split WriteOnlyMono.positions WriteOnlyMono.sstep_append WriteOnlyMono.srun_append WriteOnlyMono.headStep_append_iff WriteOnlyMono.n_ind WriteOnlyMono.hstep WriteOnlyMono.viter WriteOnlyMono.hstep_sound WriteOnlyMono.viter_sound WriteOnlyMono.hstep_var WriteOnlyMono.hstep_foldl WriteOnlyMono.sfold WriteOnlyMono.bridge_sstep WriteOnlyMono.bridge_head WriteOnlyMono.run_terms WriteOnlyMono.frameTerm WriteOnlyMono.frameTerm_eq WriteOnlyMono.hnf_of_viter WriteOnlyMono.first_head WriteOnlyMono.mono WriteOnlyMono.mono_mf 
#audit_clean WriteOnlyMono.mono_struct WriteOnlyMono.mono_x2 WriteOnlyMono.hnf_head WriteOnlyMono.hstep_emb

/-- info: 'WriteOnlyMono.hnf_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteOnlyMono.hnf_head

/-- info: 'WriteOnlyMono.mono_x2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteOnlyMono.mono_x2

/-- info: 'WriteOnlyMono.first_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteOnlyMono.first_head

/-- info: 'WriteOnlyMono.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteOnlyMono.mono

-- UNIV-P4-BARE-PROOF §10.2–10.3 (with the Wizard's corrections): the lazy bare machine for pure S on bare argument lists (pull rule, read events, segments), agreement with WriteOnlyMono.sstep without pulls, DRAIN, Ω-BARE (corrected), PULL-BUDGET, COPY, FIRST-TOUCH (strong form), SPLIT, ω₀ ≠ 1, LOOKAHEAD (V ≤ 2, W ≤ 3, ρ ≤ 3 at every read event), PULL-SOON, FRESH (corrected)
#audit_clean
  BareLookahead.occ BareLookahead.above BareLookahead.hasVar BareLookahead.cnt BareLookahead.cnt_append BareLookahead.cnt_le_length BareLookahead.cnt_mono BareLookahead.cnt_eq_zero BareLookahead.occ_closed BareLookahead.occ_below BareLookahead.occ_imp BareLookahead.toNat_or_le BareLookahead.hasVar_above BareLookahead.BState BareLookahead.Cells BareLookahead.Aux BareLookahead.Pull BareLookahead.SStep BareLookahead.Read BareLookahead.Move BareLookahead.Path BareLookahead.Init BareLookahead.Reach BareLookahead.Path.trans BareLookahead.Reach.path BareLookahead.Aux.fields BareLookahead.Pull.fields BareLookahead.SStep.fields BareLookahead.Read.fields BareLookahead.path_mono BareLookahead.move_det BareLookahead.unfold_path BareLookahead.sstep_agree BareLookahead.headStep_agree BareLookahead.srun_agree BareLookahead.wt BareLookahead.wt_of_S BareLookahead.wt_aux BareLookahead.wt_pull BareLookahead.wt_sstep BareLookahead.wt_read BareLookahead.wt_path BareLookahead.dep BareLookahead.dep_path BareLookahead.drain BareLookahead.omega_path BareLookahead.omega_bare BareLookahead.omega_pull BareLookahead.pull_budget BareLookahead.copy BareLookahead.FT BareLookahead.Inv BareLookahead.inv_init BareLookahead.ft_step BareLookahead.Inv.dest BareLookahead.Inv.mk' BareLookahead.inv_aux BareLookahead.inv_pull BareLookahead.inv_step BareLookahead.ar_window BareLookahead.ar_budget BareLookahead.ar_zero BareLookahead.inv_read BareLookahead.inv_path BareLookahead.inv_reach BareLookahead.first_touch BareLookahead.first_touch_step BareLookahead.touched BareLookahead.split BareLookahead.omega0_ne_one BareLookahead.lookahead BareLookahead.window BareLookahead.fresh BareLookahead.pull_soon BareLookahead.pull_soon' 

/-- info: 'BareLookahead.lookahead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareLookahead.lookahead

/-- info: 'BareLookahead.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareLookahead.split

/-- info: 'BareLookahead.omega0_ne_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareLookahead.omega0_ne_one

/-- info: 'BareLookahead.first_touch_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareLookahead.first_touch_step

/-- info: 'BareLookahead.pull_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareLookahead.pull_budget

-- SHIFT (simultaneous), Theorem CV and its substitution step, CLOSED-DEATH, PULL-WHNF on the lazy bare machine; capstones from HnfDeath (DEPTH-2, LIVE-S) in the machine's terms
#audit_clean
  BareShift.vspine BareShift.tspine BareShift.vspine_cons BareShift.vhd_vspine BareShift.emb_tspine BareShift.tspine_pure BareShift.toTerm BareShift.toTerm_emb BareShift.vstep_toTerm BareShift.vsteps_toTerm BareShift.vsteps_snoc BareShift.emb_closed BareShift.vstep_closed BareShift.vsteps_closed BareShift.isHnf_foldl_S BareShift.hstep_app BareShift.hstep_vspine BareShift.viter_succ' BareShift.viter_app BareShift.vsubst BareShift.vsubst_closed BareShift.vsubst_foldl BareShift.vstep_subst BareShift.vsteps_subst BareShift.vsubst_vspine_var BareShift.single BareShift.cv_subst BareShift.st BareShift.cl BareShift.img BareShift.img_aux BareShift.img_read BareShift.st_pull BareShift.img_pull_lt BareShift.img_pull_ge BareShift.img_step BareShift.shift BareShift.img_init BareShift.hnf_of_spine BareShift.step_shape BareShift.reduct_shape BareShift.vhd_img_var BareShift.cells_emb BareShift.img_start BareShift.head_le BareShift.closed_death BareShift.find_pull BareShift.hnf_of_pull BareShift.hnf_viter BareShift.settle BareShift.drive BareShift.pull_of_hnf BareShift.Live BareShift.live_iff BareShift.tspine_S BareShift.depth2_no_read BareShift.depth2_any_no_read BareShift.chainCell BareShift.tspine_chain BareShift.chain_not_live BareShift.tspine_add BareShift.tspine_glue BareShift.tspine_S_from BareShift.depth2_no_read_prefix BareShift.depth2_any_no_read_prefix BareShift.k_le_reads BareShift.live_iff_reads BareShift.up BareShift.bren BareShift.up_eq_S BareShift.up_eq_var BareShift.up_eq_app BareShift.ren_path BareShift.aux_back BareShift.pull_back BareShift.step_back BareShift.read_back BareShift.none_path BareShift.none_of_reader BareShift.tspine_shift BareShift.closed_death_none BareShift.live_iff_none 

/-- info: 'BareShift.closed_death' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareShift.closed_death

/-- info: 'BareShift.live_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareShift.live_iff

/-- info: 'BareShift.depth2_no_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareShift.depth2_no_read

/-- info: 'BareShift.depth2_no_read_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareShift.depth2_no_read_prefix

/-- info: 'BareShift.live_iff_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareShift.live_iff_reads

/-- info: 'BareShift.closed_death_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareShift.closed_death_none

/-- info: 'BareShift.live_iff_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareShift.live_iff_none

-- SHIFT (ROUTE-SEARCH §3.1) and X4 (symbolic run, opaque labels): head runs and the bare machine under substitution
#audit_clean
  BareSubst.vsubst_congr BareSubst.vsubst_comp BareSubst.vsubst_vspine BareSubst.vspine_congr BareSubst.vspine_add BareSubst.vspine_closed BareSubst.Fixed BareSubst.redex BareSubst.hstep_app_none BareSubst.redex_vsubst BareSubst.hstep_vsubst BareSubst.fixed_of_hstep BareSubst.hstep_vsubst_some BareSubst.viter_vsubst_some BareSubst.viter_vsubst BareSubst.hnf_vsubst BareSubst.vhd_vsubst BareSubst.fixed_single BareSubst.shift_start BareSubst.shift_route BareSubst.shift_route_run BareSubst.shift_route_head BareSubst.items BareSubst.items_start BareSubst.x4_term BareSubst.timg BareSubst.timg_init BareSubst.timg_pull BareSubst.timg_aux BareSubst.timg_read BareSubst.timg_step BareSubst.shift_tail BareSubst.timg_succ BareSubst.shift_machine BareSubst.bsub BareSubst.Guard BareSubst.aux_subst BareSubst.pull_subst BareSubst.step_subst BareSubst.read_subst BareSubst.path_subst BareSubst.path_subst_closed BareSubst.label BareSubst.path_label 

/-- info: 'BareSubst.viter_vsubst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareSubst.viter_vsubst

/-- info: 'BareSubst.shift_route' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareSubst.shift_route

/-- info: 'BareSubst.shift_route_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareSubst.shift_route_run

/-- info: 'BareSubst.x4_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareSubst.x4_term

/-- info: 'BareSubst.shift_machine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareSubst.shift_machine

/-- info: 'BareSubst.path_subst' depends on axioms: [propext] -/
#guard_msgs in #print axioms BareSubst.path_subst

/-- info: 'BareSubst.path_label' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareSubst.path_label

/-- info: 'BareLookahead.drain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareLookahead.drain

/-- info: 'BareLookahead.fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareLookahead.fresh

/-- info: 'BareLookahead.pull_soon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareLookahead.pull_soon

/-- info: 'WriteOnlyMono.n_ind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteOnlyMono.n_ind

/-- info: 'WriteOnlyMono.inv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteOnlyMono.inv_step

/-- info: 'WriteOnlyMono.init_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteOnlyMono.init_step

/-- info: 'WriteOnlyMono.mono_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteOnlyMono.mono_frame

-- Universality item 2: Theorem ORD, SHAPE (CP), Theorem W, NOB over pure S with variables (notes/UNIV-P-JUNK.md, notes/UNIV-P-JUNKB-W.md)
#audit_clean
  Routing.vc Routing.isV Routing.iocc Routing.Item Routing.Sub Routing.Nodes Routing.Nodes.app Routing.Nodes.mk Routing.Sub.trans Routing.nodes_sub Routing.node_of_sub Routing.sub_vapps Routing.vc_app Routing.vc_app_false_r Routing.occ_var_self Routing.pos_add Routing.vc_occ Routing.iocc_le Routing.iocc_var Routing.item_occ Routing.item_vc Routing.vstep_pos Routing.vstep_vc Routing.vstep_isV Routing.Dom Routing.dom_root Routing.dom_step Routing.dom_steps Routing.dom_closed Routing.dom_vapps Routing.ord Routing.no_order_break Routing.no_C Routing.no_junk_C Routing.no_T Routing.no_T_var Routing.Hungry Routing.Hungry.two Routing.Hungry.inv_app Routing.Hungry.isV Routing.not_hungry_of_isV Routing.not_hungry_app Routing.Good Routing.mono Routing.Desc Routing.Desc.refl Routing.Desc.of_step Routing.Rel Routing.Rel.refl Routing.Rel.app Routing.Good.transfer Routing.mkl Routing.nodes_mkl_base Routing.nodes_mkl_rel Routing.iocc_Sab Routing.vc_root Routing.occ_root Routing.iocc_root Routing.root0 Routing.root1 Routing.root2 Routing.rel_deep Routing.root Routing.good_step_ctx Routing.good_steps Routing.good_closed Routing.Spine0 Routing.good_snoc Routing.good_vapps Routing.good_reach Routing.shape Routing.shape_item Routing.theorem_W Routing.nob Routing.no_B 

/-- info: 'Routing.ord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.ord

/-- info: 'Routing.no_order_break' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.no_order_break

/-- info: 'Routing.no_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.no_C

/-- info: 'Routing.no_junk_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.no_junk_C

/-- info: 'Routing.no_T_var' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.no_T_var

/-- info: 'Routing.shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.shape

/-- info: 'Routing.theorem_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.theorem_W

/-- info: 'Routing.nob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.nob

/-- info: 'Routing.no_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routing.no_B

-- Universality item 2: statements pinned

/-- info: @Routing.ord : ∀ {t u : PureSBasics.Open.VTerm} {xs : List Nat},
  List.Pairwise (fun x1 x2 => x1 ≤ x2) xs →
    Routing.vc t = true →
      PureSBasics.Open.VSteps (PureSBasics.Open.vapps t xs) u →
        ∀ {f a : PureSBasics.Open.VTerm},
          Routing.Sub (f.app a) u →
            ∀ (n : Nat), 0 < PureSBasics.Open.occ n f → ∃ m, 0 < PureSBasics.Open.occ m a ∧ n ≤ m -/
#guard_msgs in #check @Routing.ord

/-- info: @Routing.no_C : ∀ {t u P : PureSBasics.Open.VTerm} {xs : List Nat},
  List.Pairwise (fun x1 x2 => x1 ≤ x2) xs →
    Routing.vc t = true →
      PureSBasics.Open.VSteps (PureSBasics.Open.vapps t xs) u →
        ∀ {y z : Nat},
          y < z → ¬Routing.Sub ((P.app (PureSBasics.Open.VTerm.var z)).app (PureSBasics.Open.VTerm.var y)) u -/
#guard_msgs in #check @Routing.no_C

/-- info: @Routing.shape : ∀ {t u : PureSBasics.Open.VTerm} {ys : List Nat},
  Routing.vc t = true →
    PureSBasics.Open.VSteps (PureSBasics.Open.vapps t ys) u →
      ∀ {f a : PureSBasics.Open.VTerm}, Routing.Sub (f.app a) u → Routing.vc a = true → Routing.vc f = true -/
#guard_msgs in #check @Routing.shape

/-- info: @Routing.theorem_W : ∀ {t u : PureSBasics.Open.VTerm} {ys : List Nat},
  Routing.vc t = true →
    PureSBasics.Open.VSteps (PureSBasics.Open.vapps t ys) u →
      ∀ {f a p : PureSBasics.Open.VTerm},
        Routing.Sub (f.app a) u →
          Routing.isV a = false →
            Routing.Item p f → ∀ {n : Nat}, 0 < PureSBasics.Open.occ n p → 0 < PureSBasics.Open.occ n a -/
#guard_msgs in #check @Routing.theorem_W

/-- info: @Routing.nob : ∀ {t u a : PureSBasics.Open.VTerm} {ys : List Nat},
  Routing.vc t = true →
    PureSBasics.Open.VSteps (PureSBasics.Open.vapps t ys) u →
      ∀ {v : Nat},
        Routing.Sub ((PureSBasics.Open.VTerm.var v).app a) u → Routing.isV a = false → 0 < PureSBasics.Open.occ v a -/
#guard_msgs in #check @Routing.nob

/-- info: @Routing.no_B : ∀ {t u : PureSBasics.Open.VTerm} {ys : List Nat},
  Routing.vc t = true →
    PureSBasics.Open.VSteps (PureSBasics.Open.vapps t ys) u →
      ∀ {x y z : Nat},
        x ≠ y →
          x ≠ z →
            ¬Routing.Sub
                ((PureSBasics.Open.VTerm.var x).app ((PureSBasics.Open.VTerm.var y).app (PureSBasics.Open.VTerm.var z)))
                u -/
#guard_msgs in #check @Routing.no_B

/-- info: @Routing.no_order_break : ∀ {t u : PureSBasics.Open.VTerm} {xs : List Nat},
  List.Pairwise (fun x1 x2 => x1 ≤ x2) xs →
    Routing.vc t = true →
      PureSBasics.Open.VSteps (PureSBasics.Open.vapps t xs) u →
        ∀ {f p q : PureSBasics.Open.VTerm},
          Routing.Sub (f.app q) u →
            Routing.Item p f →
              ∀ {n : Nat}, 0 < PureSBasics.Open.occ n p → (∀ (m : Nat), 0 < PureSBasics.Open.occ m q → m < n) → False -/
#guard_msgs in #check @Routing.no_order_break

/-- info: @Routing.no_junk_C : ∀ {t u : PureSBasics.Open.VTerm} {xs : List Nat},
  List.Pairwise (fun x1 x2 => x1 ≤ x2) xs →
    Routing.vc t = true →
      PureSBasics.Open.VSteps (PureSBasics.Open.vapps t xs) u →
        ∀ {x y z : Nat},
          y < z →
            ∀ (ws : List Nat),
              ¬Routing.Sub
                  (PureSBasics.Open.vapps
                    (((PureSBasics.Open.VTerm.var x).app (PureSBasics.Open.VTerm.var z)).app
                      (PureSBasics.Open.VTerm.var y))
                    ws)
                  u -/
#guard_msgs in #check @Routing.no_junk_C

/-- info: @Routing.no_T : ∀ {t u q : PureSBasics.Open.VTerm} {xs : List Nat},
  List.Pairwise (fun x1 x2 => x1 ≤ x2) xs →
    Routing.vc t = true →
      PureSBasics.Open.VSteps (PureSBasics.Open.vapps t xs) u →
        ∀ {y : Nat},
          (∀ (m : Nat), 0 < PureSBasics.Open.occ m q → m < y) → ¬Routing.Sub ((PureSBasics.Open.VTerm.var y).app q) u -/
#guard_msgs in #check @Routing.no_T

/-- info: @Routing.no_T_var : ∀ {t u : PureSBasics.Open.VTerm} {xs : List Nat},
  List.Pairwise (fun x1 x2 => x1 ≤ x2) xs →
    Routing.vc t = true →
      PureSBasics.Open.VSteps (PureSBasics.Open.vapps t xs) u →
        ∀ {x y : Nat}, x < y → ¬Routing.Sub ((PureSBasics.Open.VTerm.var y).app (PureSBasics.Open.VTerm.var x)) u -/
#guard_msgs in #check @Routing.no_T_var

/-- info: @Routing.shape_item : ∀ {t u : PureSBasics.Open.VTerm} {ys : List Nat},
  Routing.vc t = true →
    PureSBasics.Open.VSteps (PureSBasics.Open.vapps t ys) u →
      ∀ {f a p : PureSBasics.Open.VTerm},
        Routing.Sub (f.app a) u → Routing.Item p f → Routing.vc p = false → Routing.vc a = false -/
#guard_msgs in #check @Routing.shape_item

/-- info: @Routing.good_reach : ∀ {t u : PureSBasics.Open.VTerm} {ys : List Nat},
  Routing.vc t = true → PureSBasics.Open.VSteps (PureSBasics.Open.vapps t ys) u → Routing.Nodes Routing.Good u -/
#guard_msgs in #check @Routing.good_reach

-- Coloured ORD (CORD): Theorem ORD for labelled leaves (notes/UNIV-R4-TEST.md §1 with its Wizard section; S19 rem:colour)
#audit_clean
  ColourOrd.LTerm ColourOrd.LStep ColourOrd.LSteps ColourOrd.mu ColourOrd.last ColourOrd.rlab ColourOrd.Nodes ColourOrd.Sub ColourOrd.Ord ColourOrd.Nodes.app ColourOrd.Nodes.mk ColourOrd.nodes_sub ColourOrd.node_of_sub ColourOrd.mu_app ColourOrd.mu_app_of_ord ColourOrd.mu_last_le ColourOrd.mu_last ColourOrd.mu_eq_rlab ColourOrd.mu_root ColourOrd.nodes_root ColourOrd.cord_step ColourOrd.cord_steps ColourOrd.cord_node ColourOrd.ix ColourOrd.ix_lo ColourOrd.ix_hi ColourOrd.ix_nodes ColourOrd.colour_ord ColourOrd.erase ColourOrd.erase_ix ColourOrd.erase_step ColourOrd.erase_steps ColourOrd.erase_eq_app ColourOrd.erase_eq_S ColourOrd.lift_step ColourOrd.lift_steps ColourOrd.colour_ord_erase ColourOrd.paint ColourOrd.blockAux ColourOrd.block ColourOrd.apps ColourOrd.mu_paint ColourOrd.paint_nodes ColourOrd.erase_paint ColourOrd.blockAux_nodes ColourOrd.erase_blockAux ColourOrd.erase_block ColourOrd.block_nodes ColourOrd.block_ord ColourOrd.block_no_passing ColourOrd.block_ord_erase 

/-- info: 'ColourOrd.colour_ord' depends on axioms: [propext] -/
#guard_msgs in #print axioms ColourOrd.colour_ord

-- Coloured ORD: statements pinned

/-- info: @ColourOrd.colour_ord : ∀ {t : PureSBasics.Open.VTerm},
  Routing.vc t = true →
    ∀ {u : ColourOrd.LTerm},
      ColourOrd.LSteps (ColourOrd.ix 0 t) u →
        ∀ {f a : ColourOrd.LTerm},
          ColourOrd.Sub (f.app a) u →
            ColourOrd.mu (ColourOrd.last f) ≤ ColourOrd.mu a ∧ ColourOrd.mu (f.app a) = ColourOrd.mu a -/
#guard_msgs in #check @ColourOrd.colour_ord

/-- info: @ColourOrd.cord_steps : ∀ {u u' : ColourOrd.LTerm},
  ColourOrd.LSteps u u' →
    ColourOrd.Nodes ColourOrd.Ord u → ColourOrd.Nodes ColourOrd.Ord u' ∧ ColourOrd.mu u' = ColourOrd.mu u -/
#guard_msgs in #check @ColourOrd.cord_steps

/-- info: @ColourOrd.block_ord : ∀ {t : PureSBasics.Open.VTerm} {Ds : List PureSBasics.Open.VTerm},
  Routing.vc t = true →
    (∀ (D : PureSBasics.Open.VTerm), D ∈ Ds → Routing.vc D = true) →
      ∀ {u : ColourOrd.LTerm},
        ColourOrd.LSteps (ColourOrd.block t Ds) u →
          ∀ {f a : ColourOrd.LTerm}, ColourOrd.Sub (f.app a) u → ColourOrd.mu f ≤ ColourOrd.mu a -/
#guard_msgs in #check @ColourOrd.block_ord

/-- info: @ColourOrd.colour_ord_erase : ∀ {t u : PureSBasics.Open.VTerm},
  Routing.vc t = true →
    PureSBasics.Open.VSteps t u →
      ∃ u', ColourOrd.erase u' = u ∧ ColourOrd.LSteps (ColourOrd.ix 0 t) u' ∧ ColourOrd.Nodes ColourOrd.Ord u' -/
#guard_msgs in #check @ColourOrd.colour_ord_erase

/-- info: @ColourOrd.block_no_passing : ∀ {t : PureSBasics.Open.VTerm} {Ds : List PureSBasics.Open.VTerm},
  Routing.vc t = true →
    (∀ (D : PureSBasics.Open.VTerm), D ∈ Ds → Routing.vc D = true) →
      ∀ {u : ColourOrd.LTerm},
        ColourOrd.LSteps (ColourOrd.block t Ds) u →
          ∀ {f a : ColourOrd.LTerm}, ColourOrd.Sub (f.app a) u → ∀ {j : Nat}, j ≤ ColourOrd.mu f → j ≤ ColourOrd.mu a -/
#guard_msgs in #check @ColourOrd.block_no_passing

/-- info: @ColourOrd.block_ord_erase : ∀ {t u : PureSBasics.Open.VTerm} {Ds : List PureSBasics.Open.VTerm},
  Routing.vc t = true →
    (∀ (D : PureSBasics.Open.VTerm), D ∈ Ds → Routing.vc D = true) →
      PureSBasics.Open.VSteps (ColourOrd.apps t Ds) u →
        ∃ u', ColourOrd.erase u' = u ∧ ColourOrd.LSteps (ColourOrd.block t Ds) u' ∧ ColourOrd.Nodes ColourOrd.Ord u' -/
#guard_msgs in #check @ColourOrd.block_ord_erase

-- Prefix theorem: unfired data act as variables (notes/UNIV-FIRED-LAW.md §2.4, Wizard item 4)
#audit_clean
  ColourOrd.LStepLe ColourOrd.LStepsLe ColourOrd.LStepLe.toLStep ColourOrd.LStepsLe.toLSteps ColourOrd.lowS ColourOrd.lowS_of_step ColourOrd.paint_not_lowS ColourOrd.Proj ColourOrd.vsubst ColourOrd.proj_erase ColourOrd.proj_app_inv ColourOrd.proj_S_inv ColourOrd.proj_step ColourOrd.proj_steps ColourOrd.proj_paint ColourOrd.blockAux_append ColourOrd.proj_fired ColourOrd.proj_unfired ColourOrd.boxData ColourOrd.proj_start ColourOrd.prefix_proj ColourOrd.apps_vc ColourOrd.range'_sorted ColourOrd.prefix_good ColourOrd.prefix_w_nob

/-- info: @ColourOrd.prefix_proj : ∀ {t : PureSBasics.Open.VTerm} {As Bs : List PureSBasics.Open.VTerm},
  Routing.vc t = true →
    (∀ (D : PureSBasics.Open.VTerm), D ∈ As → Routing.vc D = true) →
      ∀ {u : ColourOrd.LTerm},
        ColourOrd.LStepsLe As.length (ColourOrd.block t (As ++ Bs)) u →
          ∃ V,
            PureSBasics.Open.VSteps
                (PureSBasics.Open.vapps (ColourOrd.apps t As) (List.range' (As.length + 1) Bs.length)) V ∧
              ColourOrd.Proj As.length (ColourOrd.boxData (As.length + 1) Bs) V u -/
#guard_msgs in #check @ColourOrd.prefix_proj

/-- info: @ColourOrd.prefix_good : ∀ {t : PureSBasics.Open.VTerm} {As Bs : List PureSBasics.Open.VTerm},
  Routing.vc t = true →
    (∀ (D : PureSBasics.Open.VTerm), D ∈ As → Routing.vc D = true) →
      ∀ {u : ColourOrd.LTerm},
        ColourOrd.LStepsLe As.length (ColourOrd.block t (As ++ Bs)) u →
          ∃ V,
            ColourOrd.Proj As.length (ColourOrd.boxData (As.length + 1) Bs) V u ∧
              ColourOrd.erase u = ColourOrd.vsubst (ColourOrd.boxData (As.length + 1) Bs) V ∧
                PureSBasics.Open.VSteps
                    (PureSBasics.Open.vapps (ColourOrd.apps t As) (List.range' (As.length + 1) Bs.length)) V ∧
                  Routing.Nodes Routing.Good V ∧ Routing.Nodes Routing.Dom V -/
#guard_msgs in #check @ColourOrd.prefix_good

/-- info: @ColourOrd.prefix_w_nob : ∀ {t : PureSBasics.Open.VTerm} {As Bs : List PureSBasics.Open.VTerm},
  Routing.vc t = true →
    (∀ (D : PureSBasics.Open.VTerm), D ∈ As → Routing.vc D = true) →
      ∀ {u : ColourOrd.LTerm},
        ColourOrd.LStepsLe As.length (ColourOrd.block t (As ++ Bs)) u →
          ∃ V,
            ColourOrd.Proj As.length (ColourOrd.boxData (As.length + 1) Bs) V u ∧
              ∀ {f a : PureSBasics.Open.VTerm},
                Routing.Sub (f.app a) V →
                  Routing.isV a = false →
                    (∀ {p : PureSBasics.Open.VTerm},
                        Routing.Item p f → ∀ (n : Nat), 0 < PureSBasics.Open.occ n p → 0 < PureSBasics.Open.occ n a) ∧
                      ∀ (v : Nat), f = PureSBasics.Open.VTerm.var v → 0 < PureSBasics.Open.occ v a -/
#guard_msgs in #check @ColourOrd.prefix_w_nob

/-- info: @ColourOrd.proj_step : ∀ {m : Nat} {σ : Nat → PureSBasics.Open.VTerm} {u u' : ColourOrd.LTerm},
  ColourOrd.LStepLe m u u' →
    ∀ {V : PureSBasics.Open.VTerm},
      ColourOrd.Proj m σ V u → ∃ V', PureSBasics.Open.VStep V V' ∧ ColourOrd.Proj m σ V' u' -/
#guard_msgs in #check @ColourOrd.proj_step

/-- info: @ColourOrd.proj_steps : ∀ {m : Nat} {σ : Nat → PureSBasics.Open.VTerm} {u u' : ColourOrd.LTerm},
  ColourOrd.LStepsLe m u u' →
    ∀ {V : PureSBasics.Open.VTerm},
      ColourOrd.Proj m σ V u → ∃ V', PureSBasics.Open.VSteps V V' ∧ ColourOrd.Proj m σ V' u' -/
#guard_msgs in #check @ColourOrd.proj_steps

/-- info: 'ColourOrd.prefix_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ColourOrd.prefix_good

-- Opaque Lemma: contexts see an hnf-less term only through one bit (notes/UNIV-R3-R4P.md §3, Wizard item 1)
#audit_clean
  Opaque.Ctx Opaque.Ctx.fill Opaque.Ctx.toTerm Opaque.Ctx.hd Opaque.Ctx.spine Opaque.cstep Opaque.crun Opaque.cseat Opaque.FireM Opaque.Fire Opaque.E Opaque.H Opaque.EC Opaque.HC Opaque.args_fill_S Opaque.args_fill_hd Opaque.cstep_fill Opaque.crun_fill Opaque.toTerm_fill Opaque.Sub Opaque.sub_fill Opaque.Normal Opaque.Normal.sub Opaque.PureS.sub Opaque.isHnf_of_normal Opaque.sub_hasHnf Opaque.fill_ne Opaque.pure_foldl Opaque.len_of_no_hnf Opaque.eternal_of_no_hnf Opaque.fireM_append Opaque.E.cons Opaque.H.cons Opaque.fire_frame_fwd Opaque.fire_frame Opaque.opaque_lemma Opaque.nerode Opaque.least_aux Opaque.fire_F_iff Opaque.exists_pure_no_hnf

/-- info: @Opaque.opaque_lemma : ∀ {M t : _root_.Term},
  Opaque.Normal M →
    HnfS.PureS M →
      HnfS.PureS t →
        ¬HnfS.HasHnf t →
          ∀ (C : Opaque.Ctx), Opaque.Fire M (Opaque.Ctx.fill t C) ↔ Opaque.EC M C ∨ Opaque.HC C ∧ Opaque.Fire M t -/
#guard_msgs in #check @Opaque.opaque_lemma

/-- info: @Opaque.fire_frame : ∀ {M t : _root_.Term},
  Opaque.Normal M →
    HnfS.PureS M →
      HnfS.PureS t →
        ¬HnfS.HasHnf t →
          ∀ (l : List Opaque.Ctx),
            Opaque.FireM M (List.map (Opaque.Ctx.fill t) l) ↔ Opaque.E M l ∨ Opaque.H l ∧ Opaque.FireM M (S10.args t) -/
#guard_msgs in #check @Opaque.fire_frame

/-- info: @Opaque.nerode : ∀ {M t₁ t₂ : _root_.Term},
  Opaque.Normal M →
    HnfS.PureS M →
      HnfS.PureS t₁ →
        ¬HnfS.HasHnf t₁ →
          HnfS.PureS t₂ →
            ¬HnfS.HasHnf t₂ →
              ((∀ (C : Opaque.Ctx), Opaque.Fire M (Opaque.Ctx.fill t₁ C) ↔ Opaque.Fire M (Opaque.Ctx.fill t₂ C)) ↔
                (Opaque.Fire M t₁ ↔ Opaque.Fire M t₂)) -/
#guard_msgs in #check @Opaque.nerode

/-- info: @Opaque.eternal_of_no_hnf : ∀ {t : _root_.Term}, HnfS.PureS t → ¬HnfS.HasHnf t → S10.Eternal (S10.args t) -/
#guard_msgs in #check @Opaque.eternal_of_no_hnf

/-- info: Opaque.fire_F_iff : ∀ (t : _root_.Term), FireSkip.Fire t ↔ Opaque.Fire S10.F t -/
#guard_msgs in #check @Opaque.fire_F_iff

/-- info: Opaque.exists_pure_no_hnf : ∃ t, HnfS.PureS t ∧ ¬HnfS.HasHnf t -/
#guard_msgs in #check @Opaque.exists_pure_no_hnf

/-- info: 'Opaque.opaque_lemma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Opaque.opaque_lemma

-- Half (A) of the FIN_BT structure theorem: if the 226-state S-algebra M_d rejects a closed pure-S term, its Böhm tree is not finite (MD.half_a); M_d is an S-model on all 226^3 triples (MD.md_slaw) with S1's blocks as a quotient (MD.md_block); table conditions kernel-checked in FinBTK/* (MD.checks); premise S1 (HnfSound.sound)
#audit_clean MD.checks MD.md_slaw MD.md_wsteps MD.md_block MD.half_a
#audit_clean MD.allB_spec MD.force_eq MD.chunk_get MD.colsIn_spec MD.rows_len MD.acc1B_eq MD.botB_eq MD.phi0 MD.slawChunk_all MD.closedRow_all MD.acc2Row_all MD.homRow_all MD.colsRow_all
#audit_clean MD.τ_lt MD.col_eq MD.slaw MD.hom MD.acc_s MD.acc_one MD.acc_two MD.acc_bot MD.foldM_lt MD.wstep_foldM MD.wsteps_pure MD.wsteps_foldM MD.fold_eq MD.rejected_hasHnf MD.half_a_of

-- Mutual recursion: a program with groups of mutually recursive equations is simulated by
-- the program with each group replaced by its equations (`groupEqns`), and so, through
-- `simulation_steps`, by weak reduction of its compiled terms
#audit_clean SimGroup.R.refl SimGroup.R.apps SimGroup.R.apps_inv SimGroup.R.junk
  SimGroup.R.override SimGroup.override_zero SimGroup.R.override' SimGroup.peel_gsub
  SimGroup.no0_peel SimGroup.inst_R SimGroup.inst_gR SimGroup.inst_foldl_app
  SimGroup.overrideCl_append SimGroup.overrideCl_range SimGroup.map_range_congr
  SimGroup.member_run SimGroup.member_body SimGroup.sim_group SimGroup.sim_group_steps
  SimGroup.simulation_groups

-- The hypotheses of the group simulation, decided: what `desugarsCheck` accepts satisfies
-- `Desugars`; `R` is the identity on data, so a run to a datum reduces to that datum compiled;
-- and both hypotheses for a file with a group, by kernel evaluation
#audit_clean SimGroup.lookup_mem SimGroup.mem_of_check SimGroup.grp_of_check
  SimGroup.desugars_of_check SimGroup.R_datum SimGroup.datum_run SimGroup.file_hypotheses
  SimGroup.evenOdd_groups SimGroup.evenOdd_desugars SimGroup.evenOdd_fixed

-- UNIV-P4-FEEDBACK §75: a transfer loop: one fixed tape, the number m as data, m + 1 layers, exit with the result on top
#audit_clean
  TransferLoop.hdl
  TransferLoop.dat
  TransferLoop.res
  TransferLoop.call
  TransferLoop.dat_succ
  TransferLoop.dat_zero
  TransferLoop.transfer
  TransferLoop.sz
  TransferLoop.sz_pos
  TransferLoop.ext
  TransferLoop.sz_res
  TransferLoop.ext_lt
  TransferLoop.res_inj
  TransferLoop.rd
  TransferLoop.Calls
  TransferLoop.Calls.hd
  TransferLoop.Calls.append
  TransferLoop.layer
  TransferLoop.dats
  TransferLoop.dats_length
  TransferLoop.read_back
  TransferLoop.ex
  TransferLoop.tp
  TransferLoop.tp_eq
  TransferLoop.num
  TransferLoop.out
  TransferLoop.tp_transfer
  TransferLoop.out_inj
  TransferLoop.tp_K
  TransferLoop.pure_dat
  TransferLoop.pure_ex
  TransferLoop.pure_rd
  TransferLoop.pure_tp
  TransferLoop.pure_tp_num

/-- info: 'TransferLoop.transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TransferLoop.transfer

/-- info: 'TransferLoop.res_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TransferLoop.res_inj

/-- info: 'TransferLoop.read_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms TransferLoop.read_back

/-- info: 'TransferLoop.tp_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TransferLoop.tp_transfer

/-- info: 'TransferLoop.out_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TransferLoop.out_inj

/-- info: 'TransferLoop.tp_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TransferLoop.tp_K

-- UNIV-P4-FEEDBACK §75: entry at the data, first arrival at the exit; §76: no fixed letter before the rest is run
#audit_clean TransferLoop.res' TransferLoop.direct TransferLoop.extra_call TransferLoop.arg1 TransferLoop.arg1_foldl TransferLoop.no_early TransferLoop.first_exit
  NoLetter.Has
  NoLetter.Word
  NoLetter.Ok
  NoLetter.word_no_step
  NoLetter.has_step
  NoLetter.ok_step
  NoLetter.ok_of_not_has
  NoLetter.onVars
  NoLetter.ok_onVars
  NoLetter.ok_steps
  NoLetter.args_ok
  NoLetter.no_letter
  NoLetter.occS
  NoLetter.occS_word
  NoLetter.no_fixed_letter
  NoLetter.handler

/-- info: 'TransferLoop.direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TransferLoop.direct

/-- info: 'TransferLoop.first_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TransferLoop.first_exit

/-- info: 'TransferLoop.extra_call' depends on axioms: [propext] -/
#guard_msgs in #print axioms TransferLoop.extra_call

/-- info: 'NoLetter.ok_steps' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoLetter.ok_steps

/-- info: 'NoLetter.no_letter' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoLetter.no_letter

/-- info: 'NoLetter.no_fixed_letter' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoLetter.no_fixed_letter

-- UNIV-P4-FEEDBACK §78: a successor block on the tape; numbers of one kind, made by the tape, no number given
#audit_clean
  Successor.W
  Successor.hd_W
  Successor.nb
  Successor.size
  Successor.size_nb
  Successor.layer'
  Successor.pass
  Successor.blk
  Successor.blk_tape
  Successor.succ
  Successor.blks
  Successor.adds
  Successor.adds_length
  Successor.chain
  Successor.MARK
  Successor.zero
  Successor.cnt
  Successor.made
  Successor.size_made
  Successor.count
  Successor.count_K
  Successor.adr
  Successor.through
  Successor.jump
  Successor.again
  Successor.pure_W
  Successor.pure_blks
  Successor.pure_cnt

/-- info: 'Successor.pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Successor.pass

/-- info: 'Successor.succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Successor.succ

/-- info: 'Successor.chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Successor.chain

/-- info: 'Successor.zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms Successor.zero

/-- info: 'Successor.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Successor.count

/-- info: 'Successor.count_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Successor.count_K

/-- info: 'Successor.size_made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Successor.size_made

/-- info: 'Successor.jump' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Successor.jump

/-- info: 'Successor.again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Successor.again

-- UNIV-P4-FEEDBACK §79, §80: a stack of addresses: push, look, pop; programs of these, a tape that loops, and the limits
#audit_clean
  AddrStack.Go
  AddrStack.Go.trans
  AddrStack.on
  AddrStack.go
  AddrStack.top
  AddrStack.Half
  AddrStack.Rep
  AddrStack.Half.run
  AddrStack.Half.of
  AddrStack.rep_S
  AddrStack.hd_β
  AddrStack.land
  AddrStack.hdl
  AddrStack.handler
  AddrStack.rep_push
  AddrStack.rep_nil
  AddrStack.INC
  AddrStack.TEST
  AddrStack.DEC
  AddrStack.Go1
  AddrStack.Go1.of
  AddrStack.zero
  AddrStack.inc
  AddrStack.test
  AddrStack.dec_start
  AddrStack.dec
  AddrStack.dec_nil
  AddrStack.Op
  AddrStack.tp
  AddrStack.Cfg
  AddrStack.step
  AddrStack.steps
  AddrStack.At
  AddrStack.top_map
  AddrStack.sim_step
  AddrStack.sim
  AddrStack.full
  AddrStack.run
  AddrStack.lp
  AddrStack.lp_steps
  AddrStack.loop
  AddrStack.loop_endless
  AddrStack.incs
  AddrStack.Inv
  AddrStack.inv_top
  AddrStack.inv_step
  AddrStack.steps_inv
  AddrStack.depth_le
  AddrStack.Live
  AddrStack.live_step
  AddrStack.dead

/-- info: 'AddrStack.zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms AddrStack.zero

/-- info: 'AddrStack.inc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.inc

/-- info: 'AddrStack.test' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.test

/-- info: 'AddrStack.dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.dec

/-- info: 'AddrStack.dec_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.dec_nil

/-- info: 'AddrStack.sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.sim

/-- info: 'AddrStack.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.run

/-- info: 'AddrStack.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.loop

/-- info: 'AddrStack.loop_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.loop_endless

/-- info: 'AddrStack.depth_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.depth_le

/-- info: 'AddrStack.dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.dead

-- UNIV-P4-FEEDBACK §83: an endless loop with an unbounded count whose bottom holds the return address, and its countdown
#audit_clean
  SteeredLoop.J
  SteeredLoop.W
  SteeredLoop.K1
  SteeredLoop.rd
  SteeredLoop.hh
  SteeredLoop.ee
  SteeredLoop.h0
  SteeredLoop.tp
  SteeredLoop.tp_eq
  SteeredLoop.V
  SteeredLoop.letters
  SteeredLoop.V_bottom
  SteeredLoop.take
  SteeredLoop.write
  SteeredLoop.hh_rule
  SteeredLoop.h0_rule
  SteeredLoop.on
  SteeredLoop.walk
  SteeredLoop.round
  SteeredLoop.start
  SteeredLoop.arrive
  SteeredLoop.sz_V
  SteeredLoop.sz_V_lt
  SteeredLoop.V_inj
  SteeredLoop.reader
  SteeredLoop.sub
  SteeredLoop.zero
  SteeredLoop.Down
  SteeredLoop.Down.hd
  SteeredLoop.downs
  SteeredLoop.down
  SteeredLoop.down_steps
  SteeredLoop.down_K
  SteeredLoop.pure_J
  SteeredLoop.pure_W
  SteeredLoop.pure_hh
  SteeredLoop.pure_h0
  SteeredLoop.pure_tp
  SteeredLoop.pure_V

/-- info: 'SteeredLoop.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.round

/-- info: 'SteeredLoop.arrive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.arrive

/-- info: 'SteeredLoop.V_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.V_inj

/-- info: 'SteeredLoop.V_bottom' does not depend on any axioms -/
#guard_msgs in #print axioms SteeredLoop.V_bottom

/-- info: 'SteeredLoop.sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SteeredLoop.sub

/-- info: 'SteeredLoop.zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms SteeredLoop.zero

/-- info: 'SteeredLoop.down' depends on axioms: [propext] -/
#guard_msgs in #print axioms SteeredLoop.down

/-- info: 'SteeredLoop.down_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.down_steps

/-- info: 'SteeredLoop.down_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.down_K

/-- info: 'SteeredLoop.pure_tp' does not depend on any axioms -/
#guard_msgs in #print axioms SteeredLoop.pure_tp

-- §83, after review: the run never ends, the bottom decides the address, the countdown inside the loop, a passenger
#audit_clean SteeredLoop.endless SteeredLoop.never_K SteeredLoop.walkG SteeredLoop.steer SteeredLoop.subL SteeredLoop.downG
  SteeredLoop.hh_ne_h0 SteeredLoop.at_round SteeredLoop.passenger

/-- info: 'SteeredLoop.endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.endless

/-- info: 'SteeredLoop.never_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.never_K

/-- info: 'SteeredLoop.steer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.steer

/-- info: 'SteeredLoop.subL' depends on axioms: [propext] -/
#guard_msgs in #print axioms SteeredLoop.subL

/-- info: 'SteeredLoop.downG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.downG

/-- info: 'SteeredLoop.hh_ne_h0' depends on axioms: [propext] -/
#guard_msgs in #print axioms SteeredLoop.hh_ne_h0

/-- info: 'SteeredLoop.at_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.at_round

/-- info: 'SteeredLoop.passenger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SteeredLoop.passenger

-- UNIV-P4-FEEDBACK §88: two numbers that run each other; no finite table for a marker; add and subtract one in constant time; a round that returns
#audit_clean
  Race.L
  Race.letter
  Race.num
  Race.two
  Race.race_le
  Race.race_lt
  Race.base
  Race.branch_le
  Race.branch_lt
  Race.Endless
  Race.Endless.hd
  Race.Endless.apps
  Race.Endless.of_hd
  Race.Endless.not_firstK
  Race.O
  Race.pure_O
  Race.Mill
  Race.Mill.step
  Race.Mill.long
  Race.endless_O
  Race.nK
  Race.nK_num
  Race.nK_AB
  Race.Sk
  Race.A
  Race.B
  Race.marker_yes
  Race.marker_no
  Race.marker_iff
  Race.SK
  Race.SK.of_pure
  Race.sk_num
  Race.pigeon
  Race.no_table
  Race.no_table_K
  Race.INC
  Race.DEC
  Race.INC_tape
  Race.DEC_tape
  Race.inc
  Race.dec
  Race.dec_half
  Race.dec_zero
  Race.dec_half_zero
  Race.dd
  Race.dd_tape
  Race.R
  Race.R_eq
  Race.T
  Race.T_succ
  Race.T_zero
  Race.repair
  Race.repair_zero
  Race.dec_T
  Race.visit
  Race.reach
  Race.C
  Race.EC
  Race.M
  Race.toSS
  Race.over
  Race.pair
  Race.odd
  Race.even
  Race.pure_dd
  Race.pure_num
  Race.Ch
  Race.chain_yes
  Race.chain_no
  Race.chain_iff
  Race.chain_stops
  Race.Stops
  Race.SK.hdS
  Race.SK.step
  Race.hd_of_firstK
  Race.iter_none
  Race.Endless.not_stops
  Race.no_table_stops
  Race.rule_differs
  Race.forms

/-- info: 'Race.letter' depends on axioms: [propext] -/
#guard_msgs in #print axioms Race.letter

/-- info: 'Race.race_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.race_le

/-- info: 'Race.race_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.race_lt

/-- info: 'Race.branch_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.branch_le

/-- info: 'Race.branch_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.branch_lt

/-- info: 'Race.endless_O' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.endless_O

/-- info: 'Race.marker_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.marker_iff

/-- info: 'Race.marker_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.marker_no

/-- info: 'Race.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.no_table

/-- info: 'Race.no_table_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.no_table_K

/-- info: 'Race.inc' depends on axioms: [propext] -/
#guard_msgs in #print axioms Race.inc

/-- info: 'Race.dec' depends on axioms: [propext] -/
#guard_msgs in #print axioms Race.dec

/-- info: 'Race.dec_half' depends on axioms: [propext] -/
#guard_msgs in #print axioms Race.dec_half

/-- info: 'Race.visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.visit

/-- info: 'Race.reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.reach

/-- info: 'Race.odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.odd

/-- info: 'Race.even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.even

/-- info: 'Race.chain_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.chain_iff

/-- info: 'Race.hd_of_firstK' depends on axioms: [propext] -/
#guard_msgs in #print axioms Race.hd_of_firstK

/-- info: 'Race.no_table_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.no_table_stops

/-- info: 'Race.rule_differs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.rule_differs

/-- info: 'Race.forms' depends on axioms: [propext] -/
#guard_msgs in #print axioms Race.forms

-- UNIV-P4-FEEDBACK §91: a race that restores the shorter number; the marker comes to the head iff k + 1 divides l + 1
#audit_clean
  Divide.uu
  Divide.uu_tape
  Divide.U
  Divide.V
  Divide.V_drop
  Divide.restore
  Divide.full
  Divide.restore_zero
  Divide.jump
  Divide.round
  Divide.rounds
  Divide.split
  Divide.run_dvd
  Divide.run_not
  Divide.dvd_iff
  Divide.at_full
  Divide.at_half
  Divide.at_zero
  Divide.endless_left
  Divide.Ok
  Divide.Uk
  Divide.bK
  Divide.Tc
  Divide.pass
  Divide.pass_jump
  Divide.pass_end
  Divide.pass_long
  Divide.len_Ok
  Divide.counter_run
  Divide.counter_no
  Divide.counter
  Divide.counter_stops
  Divide.sk_num'
  Divide.sk_U
  Divide.sk_Tc
  Divide.T
  Divide.T_eq
  Divide.pass_div
  Divide.pass_dvd
  Divide.divides
  Divide.divides_stops
  Divide.yes
  Divide.no
  Divide.sk_T
  Divide.sz_num
  Divide.sz_T
  Divide.counter_run.short

/-- info: 'Divide.restore' depends on axioms: [propext] -/
#guard_msgs in #print axioms Divide.restore

/-- info: 'Divide.jump' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.jump

/-- info: 'Divide.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.round

/-- info: 'Divide.rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.rounds

/-- info: 'Divide.run_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.run_dvd

/-- info: 'Divide.run_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.run_not

/-- info: 'Divide.dvd_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.dvd_iff

/-- info: 'Divide.at_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.at_full

/-- info: 'Divide.at_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.at_half

/-- info: 'Divide.at_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.at_zero

/-- info: 'Divide.counter_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.counter_no

/-- info: 'Divide.counter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.counter

/-- info: 'Divide.counter_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.counter_stops

/-- info: 'Divide.pass_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.pass_dvd

/-- info: 'Divide.yes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.yes

/-- info: 'Divide.no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.no

/-- info: 'Divide.divides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.divides

/-- info: 'Divide.divides_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.divides_stops

/-- info: 'Divide.sz_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Divide.sz_T

/-- info: 'Race.chain_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Race.chain_stops

-- UNIV-P4-FEEDBACK §95, Theorem A: intersection types for the marker and for stopping; finite sets of types are finite tables; one rule used n times
#audit_clean
  HeadTypes.Ty
  HeadTypes.flat
  HeadTypes.ofL
  HeadTypes.flat_ofL
  HeadTypes.up
  HeadTypes.raw
  HeadTypes.ap
  HeadTypes.mem_up
  HeadTypes.mem_raw
  HeadTypes.up_mono
  HeadTypes.raw_mono
  HeadTypes.ap_mono
  HeadTypes.isS
  HeadTypes.Der
  HeadTypes.Der.up
  HeadTypes.Der.ap
  HeadTypes.Hits
  HeadTypes.Hits.stops
  HeadTypes.Hits.app
  HeadTypes.sem
  HeadTypes.sem_flat
  HeadTypes.sem_exp
  HeadTypes.sem_up
  HeadTypes.sem_ap
  HeadTypes.sem_S
  HeadTypes.sound
  HeadTypes.sound_hits
  HeadTypes.sound_stops
  HeadTypes.split
  HeadTypes.splits
  HeadTypes.expand
  HeadTypes.exp_app
  HeadTypes.exp_step
  HeadTypes.exp_hd
  HeadTypes.der_hdK
  HeadTypes.complete_hits
  HeadTypes.der_none
  HeadTypes.sk_hd
  HeadTypes.complete_stops
  HeadTypes.hits_iff
  HeadTypes.stops_iff
  HeadTypes.hits_firstK
  HeadTypes.tab
  HeadTypes.mem_tab_app
  HeadTypes.mem_tab_K
  HeadTypes.mem_tab_S
  HeadTypes.der_of_tab
  HeadTypes.tab_mono
  HeadTypes.tab_up
  HeadTypes.tab_of_der
  HeadTypes.stops_union
  HeadTypes.hits_union
  HeadTypes.enc
  HeadTypes.dec
  HeadTypes.enc_lt
  HeadTypes.mem_dec_enc
  HeadTypes.enc_congr
  HeadTypes.tab_sub
  HeadTypes.st
  HeadTypes.stAp
  HeadTypes.mem_dec_st
  HeadTypes.st_app
  HeadTypes.table
  HeadTypes.no_single
  HeadTypes.Ctx
  HeadTypes.Ctx.plug
  HeadTypes.itr
  HeadTypes.st_plug
  HeadTypes.EvPer
  HeadTypes.st_itr
  HeadTypes.periodic
  HeadTypes.stops_periodic
  HeadTypes.hits_periodic
  HeadTypes.der_none.three

/-- info: 'HeadTypes.sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.sound

/-- info: 'HeadTypes.complete_hits' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.complete_hits

/-- info: 'HeadTypes.complete_stops' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.complete_stops

/-- info: 'HeadTypes.hits_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.hits_iff

/-- info: 'HeadTypes.stops_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.stops_iff

/-- info: 'HeadTypes.hits_firstK' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.hits_firstK

/-- info: 'HeadTypes.der_of_tab' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.der_of_tab

/-- info: 'HeadTypes.tab_of_der' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.tab_of_der

/-- info: 'HeadTypes.tab_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.tab_mono

/-- info: 'HeadTypes.stops_union' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.stops_union

/-- info: 'HeadTypes.hits_union' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.hits_union

/-- info: 'HeadTypes.table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.table

/-- info: 'HeadTypes.no_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.no_single

/-- info: 'HeadTypes.periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.periodic

/-- info: 'HeadTypes.stops_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.stops_periodic

/-- info: 'HeadTypes.hits_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.hits_periodic

-- HeadTypes, after the review: bounded length of Θ, races and a number against its copy need unboundedly many types
#audit_clean
  HeadTypes.no_der_I
  HeadTypes.need_SK
  HeadTypes.race_unbounded
  HeadTypes.common
  HeadTypes.st_uniform
  HeadTypes.stops_bounded
  HeadTypes.selfR
  HeadTypes.selfP
  HeadTypes.selfC
  HeadTypes.self_itr
  HeadTypes.self_zero
  HeadTypes.self_hits
  HeadTypes.self_off
  HeadTypes.no_bound
  HeadTypes.one_rule_unbounded

/-- info: 'HeadTypes.need_SK' depends on axioms: [propext] -/
#guard_msgs in #print axioms HeadTypes.need_SK

/-- info: 'HeadTypes.race_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.race_unbounded

/-- info: 'HeadTypes.stops_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.stops_bounded

/-- info: 'HeadTypes.self_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.self_hits

/-- info: 'HeadTypes.no_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.no_bound

/-- info: 'HeadTypes.one_rule_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HeadTypes.one_rule_unbounded

-- UNIV-P4-FEEDBACK §97, §100: the law of the slot, the count law, unknowns in slots and opaque probes
#audit_clean
  SlotToll.Lf
  SlotToll.LT
  SlotToll.hd
  SlotToll.args
  SlotToll.St
  SlotToll.st
  SlotToll.stp
  SlotToll.Run
  SlotToll.st_app
  SlotToll.Run.trans
  SlotToll.stp_S
  SlotToll.Run.heads
  SlotToll.Run.stuck
  SlotToll.Run.rest
  SlotToll.has
  SlotToll.cnt
  SlotToll.cnt_nil
  SlotToll.cnt_cons
  SlotToll.cnt_append
  SlotToll.cnt_le_length
  SlotToll.cnt_args
  SlotToll.count_step
  SlotToll.three
  SlotToll.has_args
  SlotToll.blocked
  SlotToll.leaves
  SlotToll.is
  SlotToll.has_is
  SlotToll.is_false
  SlotToll.after
  SlotToll.Lt
  SlotToll.one
  SlotToll.letter
  SlotToll.ons
  SlotToll.ons_args
  SlotToll.Sig
  SlotToll.Sig.arg
  SlotToll.sig_ons2
  SlotToll.never_run
  SlotToll.slot_never
  SlotToll.tower_takes
  SlotToll.tower_waits
  SlotToll.app_ne
  SlotToll.Taken
  SlotToll.slot_when
  SlotToll.slot_sig
  SlotToll.slot_iff
  SlotToll.Lt_not_sig
  SlotToll.half_not_sig
  SlotToll.exit_toll
  SlotToll.er
  SlotToll.tm
  SlotToll.tm_st
  SlotToll.stp_tm
  SlotToll.Run.toHd
  SlotToll.lift
  SlotToll.lab
  SlotToll.er_lab
  SlotToll.cut
  SlotToll.Tower
  SlotToll.tower_of_sig
  SlotToll.leaves_lab
  SlotToll.slot_term
  SlotToll.slot_term_conv
  SlotToll.K_passes
  SlotToll.two_closed
  SlotToll.sig_blocks
  SlotToll.sig_takes
  SlotToll.free_first
  SlotToll.free_second
  SlotToll.var
  SlotToll.sub
  SlotToll.Occ
  SlotToll.sub_congr
  SlotToll.args_sub
  SlotToll.sub_run
  SlotToll.sub_run_st
  SlotToll.asg
  SlotToll.asg_ne
  SlotToll.asg_not
  SlotToll.asg_map
  SlotToll.at1
  SlotToll.handed
  SlotToll.ln
  SlotToll.ln_in
  SlotToll.sub_free
  SlotToll.Free
  SlotToll.opaque_probe
  SlotToll.un
  SlotToll.un_S
  SlotToll.un_true
  SlotToll.Sealed
  SlotToll.sealed_free
  SlotToll.sealed_hd
  SlotToll.st_ons
  SlotToll.sealed_ons
  SlotToll.ons_sealed
  SlotToll.sealed_run
  SlotToll.sealed_unknown
  SlotToll.late
  SlotToll.later_argument

/-- info: 'SlotToll.count_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.count_step

/-- info: 'SlotToll.blocked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.blocked

/-- info: 'SlotToll.never_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.never_run

/-- info: 'SlotToll.slot_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.slot_never

/-- info: 'SlotToll.slot_when' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.slot_when

/-- info: 'SlotToll.slot_sig' depends on axioms: [propext] -/
#guard_msgs in #print axioms SlotToll.slot_sig

/-- info: 'SlotToll.slot_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.slot_iff

/-- info: 'SlotToll.slot_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.slot_term

/-- info: 'SlotToll.slot_term_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.slot_term_conv

/-- info: 'SlotToll.Lt_not_sig' does not depend on any axioms -/
#guard_msgs in #print axioms SlotToll.Lt_not_sig

/-- info: 'SlotToll.half_not_sig' does not depend on any axioms -/
#guard_msgs in #print axioms SlotToll.half_not_sig

/-- info: 'SlotToll.K_passes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SlotToll.K_passes

/-- info: 'SlotToll.exit_toll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.exit_toll

/-- info: 'SlotToll.lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms SlotToll.lift

/-- info: 'SlotToll.sig_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.sig_blocks

/-- info: 'SlotToll.sig_takes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SlotToll.sig_takes

/-- info: 'SlotToll.free_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms SlotToll.free_first

/-- info: 'SlotToll.handed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.handed

/-- info: 'SlotToll.opaque_probe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.opaque_probe

/-- info: 'SlotToll.sealed_unknown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotToll.sealed_unknown

/-- info: 'SlotToll.later_argument' depends on axioms: [propext] -/
#guard_msgs in #print axioms SlotToll.later_argument

-- UNIV-P4-FEEDBACK §107: what a race forgets: one round of L-numbers forgets the slots and everything below; only the difference counts
#audit_clean
  Forget.mk
  Forget.sig_un
  Forget.Good
  Forget.Good.hd
  Forget.has_app
  Forget.repl
  Forget.not_sig_app
  Forget.redex
  Forget.Dead
  Forget.split
  Forget.three_above
  Forget.args_of_dead
  Forget.never
  Forget.three_bury
  Forget.Yy
  Forget.Hh
  Forget.top3
  Forget.Hh_not_sig
  Forget.exit_dead
  Forget.Parts
  Forget.exit_good
  Forget.after_race
  Forget.NT
  Forget.NT_good
  Forget.NT_redex
  Forget.NT_repl
  Forget.NT_run
  Forget.twin
  Forget.never_tower
  Forget.put
  Forget.put_free
  Forget.put_map
  Forget.pst
  Forget.put_st
  Forget.lift_put
  Forget.put_run
  Forget.forget_gen
  Forget.put_un
  Forget.put_app
  Forget.put_S
  Forget.forget
  Forget.rd3
  Forget.rd3_dead
  Forget.rd3_good
  Forget.atom
  Forget.atom_on
  Forget.atom_tm
  Forget.free_lab
  Forget.Exit
  Forget.heads_gen
  Forget.put_lab
  Forget.exit_heads
  Forget.After
  Forget.after_heads
  Forget.hdK_atom
  Forget.to_exit_le
  Forget.to_exit_lt
  Forget.hits_hd
  Forget.after_hits
  Forget.round_hits
  Forget.nn
  Forget.race_diff
  Forget.Tl
  Forget.setup
  Forget.diff_any
  Forget.not_dvd
  Forget.not_ndvd
  Forget.not_hits
  Forget.zc
  Forget.zQ
  Forget.zero_fails
  Forget.rep_split
  Forget.exit_le
  Forget.exit_gt

/-- info: 'Forget.three_bury' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.three_bury

/-- info: 'Forget.round_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.round_hits

/-- info: 'Forget.race_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.race_diff

/-- info: 'Forget.diff_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.diff_any

/-- info: 'Forget.not_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.not_dvd

/-- info: 'Forget.not_ndvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.not_ndvd

/-- info: 'Forget.zero_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms Forget.zero_fails

/-- info: 'Forget.after_race' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.after_race

/-- info: 'Forget.never_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.never_tower

/-- info: 'Forget.forget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.forget

/-- info: 'Forget.exit_heads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.exit_heads

/-- info: 'Forget.to_exit_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.to_exit_le

/-- info: 'Forget.to_exit_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.to_exit_lt

/-- info: 'Forget.exit_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.exit_le

/-- info: 'Forget.exit_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Forget.exit_gt

-- UNIV-P4-FEEDBACK §101: a number run on its own successor; only S and S S climb two letters
#audit_clean
  SelfCount.nm
  SelfCount.nm_shift
  SelfCount.nm_add
  SelfCount.sz_nm
  SelfCount.nm_inj
  SelfCount.letter
  SelfCount.pass
  SelfCount.pass_SS
  SelfCount.pass_code
  SelfCount.q
  SelfCount.q_push
  SelfCount.turn
  SelfCount.U
  SelfCount.U_rule
  SelfCount.us
  SelfCount.add
  SelfCount.bs
  SelfCount.round
  SelfCount.rounds
  SelfCount.count
  SelfCount.endless
  SelfCount.spine_q
  SelfCount.Off
  SelfCount.off_not_q
  SelfCount.off_on
  SelfCount.off_letter
  SelfCount.off_pass
  SelfCount.off_round
  SelfCount.between
  SelfCount.only_at
  SelfCount.pure_q
  SelfCount.pure_start
  SelfCount.seventeen
  SelfCount.block
  SelfCount.climb_S
  SelfCount.climb_SS
  SelfCount.Fr
  SelfCount.fr_hd
  SelfCount.fr_app
  SelfCount.sig_or
  SelfCount.fr_of
  SelfCount.Nev
  SelfCount.nev_step
  SelfCount.nev_none
  SelfCount.dead_nev
  SelfCount.Nd
  SelfCount.nd_r
  SelfCount.nev_two
  SelfCount.Aq
  SelfCount.Bq
  SelfCount.Aq.good
  SelfCount.Bq.good
  SelfCount.ne_of
  SelfCount.nev_letter
  SelfCount.nev_A
  SelfCount.nev_Aq
  SelfCount.nev_AA
  SelfCount.nev_Bq
  SelfCount.nev_alt
  SelfCount.climb_never
  SelfCount.only_two

/-- info: 'SelfCount.pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.pass

/-- info: 'SelfCount.pass_SS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.pass_SS

/-- info: 'SelfCount.pass_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.pass_code

/-- info: 'SelfCount.turn' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfCount.turn

/-- info: 'SelfCount.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.count

/-- info: 'SelfCount.nm_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.nm_inj

/-- info: 'SelfCount.rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.rounds

/-- info: 'SelfCount.only_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.only_at

/-- info: 'SelfCount.endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.endless

/-- info: 'SelfCount.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.add

/-- info: 'SelfCount.seventeen' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfCount.seventeen

/-- info: 'SelfCount.block' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfCount.block

/-- info: 'SelfCount.climb_S' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfCount.climb_S

/-- info: 'SelfCount.climb_SS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfCount.climb_SS

/-- info: 'SelfCount.climb_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.climb_never

/-- info: 'SelfCount.only_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfCount.only_two

-- UNIV-P4-FEEDBACK §108: the letter that runs the rest twice, and the letter that carries two unknowns
#audit_clean
  DoubleLetter.D
  DoubleLetter.th
  DoubleLetter.D_rule
  DoubleLetter.th_rule
  DoubleLetter.base_rule
  DoubleLetter.dn
  DoubleLetter.ft
  DoubleLetter.pre
  DoubleLetter.Use
  DoubleLetter.Use.hd
  DoubleLetter.Use.trans
  DoubleLetter.Use.cast
  DoubleLetter.walk
  DoubleLetter.arg
  DoubleLetter.run_of
  DoubleLetter.back
  DoubleLetter.visits
  DoubleLetter.doubles
  DoubleLetter.doubles_K
  DoubleLetter.P
  DoubleLetter.P_rule
  DoubleLetter.pn
  DoubleLetter.carry
  DoubleLetter.mark
  DoubleLetter.pass
  DoubleLetter.q
  DoubleLetter.round
  DoubleLetter.count
  DoubleLetter.endless
  DoubleLetter.pure_P
  DoubleLetter.pure_start
  DoubleLetter.seventeen

/-- info: 'DoubleLetter.D_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms DoubleLetter.D_rule

/-- info: 'DoubleLetter.th_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms DoubleLetter.th_rule

/-- info: 'DoubleLetter.walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DoubleLetter.walk

/-- info: 'DoubleLetter.visits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DoubleLetter.visits

/-- info: 'DoubleLetter.doubles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DoubleLetter.doubles

/-- info: 'DoubleLetter.doubles_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DoubleLetter.doubles_K

/-- info: 'DoubleLetter.P_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms DoubleLetter.P_rule

/-- info: 'DoubleLetter.carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DoubleLetter.carry

/-- info: 'DoubleLetter.mark' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DoubleLetter.mark

/-- info: 'DoubleLetter.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DoubleLetter.count

/-- info: 'DoubleLetter.endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms DoubleLetter.endless

-- UNIV-P4-FEEDBACK §112, §113: a count that keeps a second item; a loop with a race in every round
#audit_clean
  RaceRound.t
  RaceRound.state_turn
  RaceRound.state_round
  RaceRound.state_loop
  RaceRound.state_loop_S
  RaceRound.l
  RaceRound.ls
  RaceRound.ls_shift
  RaceRound.U
  RaceRound.l_rule
  RaceRound.U_rule
  RaceRound.SS_rule
  RaceRound.wr
  RaceRound.write
  RaceRound.item
  RaceRound.item_rule
  RaceRound.first
  RaceRound.two
  RaceRound.later_le
  RaceRound.later_gt
  RaceRound.race_le
  RaceRound.race_gt
  RaceRound.to_race
  RaceRound.home
  RaceRound.back
  RaceRound.round_race
  RaceRound.round
  RaceRound.start_once
  RaceRound.loop
  RaceRound.loop_endless
  RaceRound.exit_le
  RaceRound.exit_zero
  RaceRound.spend_le
  RaceRound.spend_gt

/-- info: 'RaceRound.state_turn' depends on axioms: [propext] -/
#guard_msgs in #print axioms RaceRound.state_turn

/-- info: 'RaceRound.state_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.state_loop

/-- info: 'RaceRound.state_loop_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.state_loop_S

/-- info: 'RaceRound.write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.write

/-- info: 'RaceRound.race_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.race_le

/-- info: 'RaceRound.race_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.race_gt

/-- info: 'RaceRound.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.round

/-- info: 'RaceRound.round_race' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.round_race

/-- info: 'RaceRound.start_once' depends on axioms: [propext] -/
#guard_msgs in #print axioms RaceRound.start_once

/-- info: 'RaceRound.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.loop

/-- info: 'RaceRound.loop_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.loop_endless

/-- info: 'RaceRound.exit_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.exit_le

/-- info: 'RaceRound.exit_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.exit_zero

/-- info: 'RaceRound.spend_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.spend_le

/-- info: 'RaceRound.spend_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RaceRound.spend_gt

-- UNIV-P4-FEEDBACK §113: of a word of first-takers a program sees only the order in which the codes first occur and the last one, unless a tower comes as a later argument
#audit_clean
  Invisible.o
  Invisible.Jt
  Invisible.zn
  Invisible.core
  Invisible.letterJ
  Invisible.core_dead
  Invisible.dead_nil
  Invisible.Rch
  Invisible.Rch.after
  Invisible.Rch.drop
  Invisible.swap
  Invisible.pt
  Invisible.pt_st
  Invisible.pt_ne
  Invisible.pt_run
  Invisible.lift_or
  Invisible.fresh
  Invisible.X
  Invisible.Own
  Invisible.OwnS
  Invisible.own_st
  Invisible.own_run
  Invisible.arrives
  Invisible.put_core
  Invisible.layer
  Invisible.wd
  Invisible.Rel
  Invisible.Rel.symm
  Invisible.Rel.map
  Invisible.Rel.ne
  Invisible.firsts
  Invisible.firsts_in
  Invisible.firsts_out
  Invisible.rel_of
  Invisible.Rel.spec
  Invisible.Alike
  Invisible.rel_iff
  Invisible.R
  Invisible.R.symm
  Invisible.Jt_not_sig
  Invisible.R.sig
  Invisible.R.ns
  Invisible.R.step
  Invisible.R.core
  Invisible.R.repl
  Invisible.Cl
  Invisible.Pa
  Invisible.up
  Invisible.pass
  Invisible.cut
  Invisible.fin
  Invisible.clash
  Invisible.visit
  Invisible.redexes
  Invisible.claim
  Invisible.Nf
  Invisible.Nf.stp
  Invisible.nf_rest
  Invisible.visit_no_nf
  Invisible.claim_nf
  Invisible.Nf.same
  Invisible.second
  Invisible.arrival
  Invisible.arrival_iff
  Invisible.En
  Invisible.one_S
  Invisible.down_S
  Invisible.dead_two
  Invisible.key_S
  Invisible.tl
  Invisible.climb
  Invisible.climb_odd
  Invisible.climb_even
  Invisible.down_odd
  Invisible.key_odd
  Invisible.key_of
  Invisible.tl_sig
  Invisible.key_even
  Invisible.word
  Invisible.Same
  Invisible.lb
  Invisible.er_lb
  Invisible.map_lb
  Invisible.lb_word
  Invisible.er_wd
  Invisible.lb_nm
  Invisible.tower_er
  Invisible.not_sig_lb
  Invisible.sig_er
  Invisible.Same.toR
  Invisible.R.toSame
  Invisible.tm_lb
  Invisible.hdK_tm
  Invisible.hits_tm
  Invisible.invisible
  Invisible.Ends
  Invisible.nf_tm
  Invisible.same_end
  Invisible.Same.symm
  Invisible.invisible_ends
  Invisible.stops_or
  Invisible.invisible_stops
  Invisible.same_on
  Invisible.blind_word
  Invisible.blind_word_ends
  Invisible.firsts_mem
  Invisible.firsts_length
  Invisible.firsts_again
  Invisible.word_short
  Invisible.finite_words
  Invisible.nm_word
  Invisible.alike_one
  Invisible.Same.num
  Invisible.visitor
  Invisible.blind
  Invisible.blind_ends
  Invisible.sk_on
  Invisible.sk_nm
  Invisible.blind_stops
  Invisible.blind_base
  Invisible.nm_not_tower
  Invisible.blind_turn
  Invisible.alt
  Invisible.alt_rel
  Invisible.V_word
  Invisible.blind_V
  Invisible.tm_nm
  Invisible.tower_S
  Invisible.tower_tl
  Invisible.tower_big
  Invisible.no_hit
  Invisible.blind_needs
  Invisible.tower_sees
  Invisible.zero_seen
  Invisible.order_seen
  Invisible.last_seen

/-- info: 'Invisible.core_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.core_dead

/-- info: 'Invisible.visit_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.visit_no_nf

/-- info: 'Invisible.arrival' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.arrival

/-- info: 'Invisible.arrival_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.arrival_iff

/-- info: 'Invisible.rel_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.rel_iff

/-- info: 'Invisible.claim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.claim

/-- info: 'Invisible.invisible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.invisible

/-- info: 'Invisible.same_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.same_end

/-- info: 'Invisible.invisible_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.invisible_ends

/-- info: 'Invisible.invisible_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.invisible_stops

/-- info: 'Invisible.visitor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.visitor

/-- info: 'Invisible.blind_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.blind_word

/-- info: 'Invisible.blind_word_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.blind_word_ends

/-- info: 'Invisible.blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.blind

/-- info: 'Invisible.blind_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.blind_ends

/-- info: 'Invisible.blind_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.blind_stops

/-- info: 'Invisible.blind_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.blind_base

/-- info: 'Invisible.blind_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.blind_turn

/-- info: 'Invisible.blind_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.blind_V

/-- info: 'Invisible.tower_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.tower_S

/-- info: 'Invisible.tower_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.tower_big

/-- info: 'Invisible.blind_needs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Invisible.blind_needs

/-- info: 'Invisible.tower_sees' depends on axioms: [propext] -/
#guard_msgs in #print axioms Invisible.tower_sees

/-- info: 'Invisible.finite_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Invisible.finite_words

/-- info: 'Invisible.zero_seen' depends on axioms: [propext] -/
#guard_msgs in #print axioms Invisible.zero_seen

-- OpenLetter: OPEN, COUNTDOWN, RESET, the closed loop, FLIP, SEARCH and RETURN, codes descend (UNIV-P4-FEEDBACK §114)
#audit_clean
  OpenLetter.g
  OpenLetter.g_rule
  OpenLetter.half_rule
  OpenLetter.Lay
  OpenLetter.Lay.run
  OpenLetter.opens
  OpenLetter.rest_acts
  OpenLetter.layer_seen
  OpenLetter.opens_lay
  OpenLetter.home_lay
  OpenLetter.Reads
  OpenLetter.Reads.hd
  OpenLetter.Reads.cast
  OpenLetter.Reads.trans
  OpenLetter.Reads.one
  OpenLetter.letter_goes_home
  OpenLetter.c₀
  OpenLetter.last
  OpenLetter.count_reads
  OpenLetter.countdown
  OpenLetter.countdown_data
  OpenLetter.write_reads
  OpenLetter.H
  OpenLetter.reset_reads
  OpenLetter.reset
  OpenLetter.G
  OpenLetter.G_lay
  OpenLetter.H_ne
  OpenLetter.cycle
  OpenLetter.tri
  OpenLetter.loop
  OpenLetter.loop_endless
  OpenLetter.sz_wr
  OpenLetter.size
  OpenLetter.pure_g
  OpenLetter.pure_J
  OpenLetter.pure_wr
  OpenLetter.pure_start
  OpenLetter.cf
  OpenLetter.Y
  OpenLetter.Y_lay
  OpenLetter.flip_d
  OpenLetter.flip_c
  OpenLetter.flip_gap
  OpenLetter.alt
  OpenLetter.flip
  OpenLetter.flip_endless
  OpenLetter.flip_closed
  OpenLetter.wd
  OpenLetter.blank
  OpenLetter.mark
  OpenLetter.blanks
  OpenLetter.search
  OpenLetter.pass_wd
  OpenLetter.ret
  OpenLetter.ret_turn
  OpenLetter.return_wd
  OpenLetter.search_return
  OpenLetter.wd_blanks
  OpenLetter.self_search
  OpenLetter.w₀
  OpenLetter.writes
  OpenLetter.writes_letter
  OpenLetter.w₀_size
  OpenLetter.acts_as_old
  OpenLetter.nest
  OpenLetter.nest_acts
  OpenLetter.open_nest
  OpenLetter.open_new
  OpenLetter.Cl
  OpenLetter.Sub
  OpenLetter.PSub
  OpenLetter.Normal
  OpenLetter.Sub.trans
  OpenLetter.PSub.sub
  OpenLetter.Sub.step
  OpenLetter.Inv
  OpenLetter.Inv.closed
  OpenLetter.Inv.sub
  OpenLetter.Inv.of_sub
  OpenLetter.Inv.step
  OpenLetter.unk
  OpenLetter.unk_parts
  OpenLetter.unk_step
  OpenLetter.Inv.steps
  OpenLetter.descend
  OpenLetter.descend_letter
  OpenLetter.bad
  OpenLetter.bad_writes
  OpenLetter.badL
  OpenLetter.letter_fails
  OpenLetter.w₀_normal
  OpenLetter.occ
  OpenLetter.badH
  OpenLetter.newH
  OpenLetter.badH_size
  OpenLetter.head_fails
  OpenLetter.he_new

/-- info: 'OpenLetter.opens' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.opens

/-- info: 'OpenLetter.opens_lay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.opens_lay

/-- info: 'OpenLetter.countdown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.countdown

/-- info: 'OpenLetter.countdown_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.countdown_data

/-- info: 'OpenLetter.reset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.reset

/-- info: 'OpenLetter.cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.cycle

/-- info: 'OpenLetter.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.loop

/-- info: 'OpenLetter.loop_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.loop_endless

/-- info: 'OpenLetter.size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.size

/-- info: 'OpenLetter.pure_start' does not depend on any axioms -/
#guard_msgs in #print axioms OpenLetter.pure_start

/-- info: 'OpenLetter.flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.flip

/-- info: 'OpenLetter.flip_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.flip_gap

/-- info: 'OpenLetter.flip_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.flip_endless

/-- info: 'OpenLetter.blank' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.blank

/-- info: 'OpenLetter.mark' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.mark

/-- info: 'OpenLetter.search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.search

/-- info: 'OpenLetter.return_wd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.return_wd

/-- info: 'OpenLetter.search_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.search_return

/-- info: 'OpenLetter.descend' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.descend

/-- info: 'OpenLetter.descend_letter' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.descend_letter

/-- info: 'OpenLetter.bad_writes' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.bad_writes

/-- info: 'OpenLetter.flip_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.flip_closed

/-- info: 'OpenLetter.self_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.self_search

/-- info: 'OpenLetter.writes_letter' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.writes_letter

/-- info: 'OpenLetter.w₀_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.w₀_normal

/-- info: 'OpenLetter.open_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.open_new

/-- info: 'OpenLetter.open_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenLetter.open_nest

/-- info: 'OpenLetter.letter_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.letter_fails

/-- info: 'OpenLetter.head_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.head_fails

/-- info: 'OpenLetter.he_new' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenLetter.he_new

-- SelfWrite: a code called in full on letters written around its own state, for every N and k (UNIV-P4-FEEDBACK §117)
#audit_clean
  SelfWrite.m
  SelfWrite.c
  SelfWrite.new
  SelfWrite.written
  SelfWrite.joint
  SelfWrite.s
  SelfWrite.s_nest
  SelfWrite.round
  SelfWrite.loop
  SelfWrite.loop_endless
  SelfWrite.rest_never
  SelfWrite.second_unused
  SelfWrite.s0_visited
  SelfWrite.nest_visit
  SelfWrite.round_visit
  SelfWrite.third
  SelfWrite.c_normal
  SelfWrite.endless_from
  SelfWrite.zero_hits
  SelfWrite.to_code
  SelfWrite.succ_endless
  SelfWrite.seen
  SelfWrite.size_step
  SelfWrite.sz_s
  SelfWrite.grows
  SelfWrite.pure_U
  SelfWrite.pure_c
  SelfWrite.c_size
  SelfWrite.closed

/-- info: 'SelfWrite.joint' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfWrite.joint

/-- info: 'SelfWrite.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.round

/-- info: 'SelfWrite.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.loop

/-- info: 'SelfWrite.loop_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.loop_endless

/-- info: 'SelfWrite.rest_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.rest_never

/-- info: 'SelfWrite.grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.grows

/-- info: 'SelfWrite.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.closed

-- Travel: the writer in the rest, DEC, a tape of programs, pushes for ever, the two-entry law (UNIV-P4-FEEDBACK §119, §120)
#audit_clean
  Travel.cc
  Travel.wv
  Travel.v
  Travel.vh
  Travel.write
  Travel.hat
  Travel.J_rule
  Travel.uu
  Travel.opens_any
  Travel.runs
  Travel.Rd
  Travel.Rd.refl
  Travel.Rd.trans
  Travel.Rd.cast
  Travel.Rd.of
  Travel.dec_round
  Travel.dec
  Travel.dec_base
  Travel.pure_J
  Travel.pure_v
  Travel.pure_nm
  Travel.sz_nm
  Travel.dec_closed
  Travel.sy
  Travel.hw
  Travel.pr
  Travel.put
  Travel.hw_run
  Travel.replace
  Travel.push_one
  Travel.erase
  Travel.tp
  Travel.tp_append
  Travel.put_tp
  Travel.Runs
  Travel.Runs.rd
  Travel.Runs.cast
  Travel.Runs.base
  Travel.E
  Travel.D
  Travel.D_size
  Travel.double_run
  Travel.double_base
  Travel.Prog
  Travel.Prog.one
  Travel.runs_empty
  Travel.smaller
  Travel.not_self
  Travel.rewrite
  Travel.pop
  Travel.sy_S_run
  Travel.sy_S
  Travel.push_run
  Travel.push_state
  Travel.push_is_l
  Travel.letter
  Travel.pops
  Travel.skip
  Travel.replace_letter
  Travel.w
  Travel.down_half
  Travel.down_state
  Travel.push_half
  Travel.push_whole
  Travel.push_at
  Travel.push_next
  Travel.push_round
  Travel.pushes
  Travel.pushes_endless
  Travel.pushes_closed
  Travel.ins
  Travel.install
  Travel.two_dead
  Travel.tower_inv
  Travel.two_hits
  Travel.tower_takes
  Travel.sig_or
  Travel.isX
  Travel.low
  Travel.Cl
  Travel.Cl.app
  Travel.Wd
  Travel.Dt
  Travel.x_low
  Travel.Wd.has
  Travel.Wd.not_cl
  Travel.sig_cl
  Travel.Wd.not_sig
  Travel.Dt.inv
  Travel.Dt.repl
  Travel.Lw
  Travel.Dt.prefix
  Travel.lows
  Travel.parts
  Travel.join_low
  Travel.join
  Travel.Inv
  Travel.inv_st
  Travel.Inv.step
  Travel.Inv.run
  Travel.In
  Travel.In.dt
  Travel.In.low
  Travel.Dt.args
  Travel.Inv.entry
  Travel.Jl
  Travel.Dt.no_letter
  Travel.no_letter

/-- info: 'Travel.runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Travel.runs

/-- info: 'Travel.dec_round' depends on axioms: [propext] -/
#guard_msgs in #print axioms Travel.dec_round

/-- info: 'Travel.dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.dec

/-- info: 'Travel.dec_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.dec_base

/-- info: 'Travel.dec_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.dec_closed

/-- info: 'Travel.replace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.replace

/-- info: 'Travel.Runs.rd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.Runs.rd

/-- info: 'Travel.double_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.double_run

/-- info: 'Travel.double_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.double_base

/-- info: 'Travel.runs_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.runs_empty

/-- info: 'Travel.not_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.not_self

/-- info: 'Travel.rewrite' depends on axioms: [propext] -/
#guard_msgs in #print axioms Travel.rewrite

/-- info: 'Travel.push_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms Travel.push_state

/-- info: 'Travel.skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.skip

/-- info: 'Travel.replace_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.replace_letter

/-- info: 'Travel.pushes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.pushes

/-- info: 'Travel.push_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.push_at

/-- info: 'Travel.pushes_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.pushes_endless

/-- info: 'Travel.pushes_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.pushes_closed

/-- info: 'Travel.install' depends on axioms: [propext] -/
#guard_msgs in #print axioms Travel.install

/-- info: 'Travel.two_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.two_dead

/-- info: 'Travel.two_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.two_hits

/-- info: 'Travel.tower_takes' depends on axioms: [propext] -/
#guard_msgs in #print axioms Travel.tower_takes

/-- info: 'Travel.no_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.no_letter

-- Register: a number on its own successor, two numbers (UNIV-P4-FEEDBACK §123)
#audit_clean
  Register.Wv
  Register.Wr
  Register.Wv.cast
  Register.Wr.cast
  Register.Wv.v
  Register.Wv.hat
  Register.drop
  Register.O_rule
  Register.forgotten
  Register.O_is_K
  Register.const
  Register.X_use
  Register.Wv.body
  Register.Wr.body
  Register.num
  Register.to_letter
  Register.to_base
  Register.Calls
  Register.Calls.hd
  Register.Calls.cast
  Register.Calls.trans
  Register.calls_round
  Register.two_words
  Register.wd
  Register.calls_loop
  Register.start_base
  Register.wd_long
  Register.wd_not_periodic
  Register.p
  Register.N
  Register.N_zero
  Register.N_succ
  Register.letter_vh
  Register.base_vh
  Register.round_any
  Register.round_two
  Register.round_next
  Register.calls_count
  Register.count
  Register.pure_vh
  Register.count_closed
  Register.letter_body
  Register.letter_Q
  Register.be
  Register.a
  Register.two_letter
  Register.two_base
  Register.two_letters
  Register.two_round
  Register.tri_up
  Register.two_count
  Register.Kn
  Register.Kn_cost
  Register.two_numbers
  Register.two_closed
  Register.two_endless
  Register.for_b

/-- info: 'Register.drop' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.drop

/-- info: 'Register.Wv.body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.Wv.body

/-- info: 'Register.letter_vh' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.letter_vh

/-- info: 'Register.base_vh' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.base_vh

/-- info: 'Register.round_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.round_any

/-- info: 'Register.round_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.round_next

/-- info: 'Register.calls_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.calls_round

/-- info: 'Register.calls_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.calls_loop

/-- info: 'Register.calls_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.calls_count

/-- info: 'Register.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.count

/-- info: 'Register.count_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.count_closed

/-- info: 'Register.wd_not_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.wd_not_periodic

/-- info: 'Register.letter_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.letter_body

/-- info: 'Register.letter_Q' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.letter_Q

/-- info: 'Register.two_letter' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.two_letter

/-- info: 'Register.two_base' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.two_base

/-- info: 'Register.two_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.two_round

/-- info: 'Register.two_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.two_count

/-- info: 'Register.Kn_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.Kn_cost

/-- info: 'Register.two_numbers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.two_numbers

/-- info: 'Register.for_b' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.for_b

-- EvenOdd: the branch on even or odd, the machine as S with one further rule (UNIV-P4-FEEDBACK §124)
#audit_clean
  EvenOdd.T
  EvenOdd.y
  EvenOdd.tower_step
  EvenOdd.y_shift
  EvenOdd.tower_run
  EvenOdd.on_snoc
  EvenOdd.y_front
  EvenOdd.y_odd
  EvenOdd.y_even
  EvenOdd.y_odd_two
  EvenOdd.y_even_two
  EvenOdd.B
  EvenOdd.branch_rule
  EvenOdd.branch_state
  EvenOdd.branch_run
  EvenOdd.on_on
  EvenOdd.branch_odd
  EvenOdd.branch_even
  EvenOdd.branch_zero
  EvenOdd.branch_even_any
  EvenOdd.side
  EvenOdd.back_odd
  EvenOdd.back_even
  EvenOdd.Pt
  EvenOdd.plain
  EvenOdd.plain_run
  EvenOdd.plain_even
  EvenOdd.plain_odd
  EvenOdd.lp
  EvenOdd.lp_endless
  EvenOdd.hdK_on
  EvenOdd.Fam
  EvenOdd.fam_odd
  EvenOdd.fam_even
  EvenOdd.parity_hits
  EvenOdd.parity_stops
  EvenOdd.pure_T
  EvenOdd.pure_lp
  EvenOdd.fam_SK
  EvenOdd.nK_pure
  EvenOdd.fam_oneK
  EvenOdd.old_parity
  EvenOdd.sz_T
  EvenOdd.sz_lp
  EvenOdd.sz_Fam
  EvenOdd.A
  EvenOdd.aon
  EvenOdd.lit
  EvenOdd.hole
  EvenOdd.Go
  EvenOdd.Gos
  EvenOdd.Gos.snoc
  EvenOdd.Go.pos
  EvenOdd.hA
  EvenOdd.args
  EvenOdd.hA_on
  EvenOdd.args_on
  EvenOdd.go_det
  EvenOdd.tr
  EvenOdd.tr_on
  EvenOdd.Go.lit
  EvenOdd.Gos.lit
  EvenOdd.run_lit
  EvenOdd.atom_lit
  EvenOdd.endless_lit
  EvenOdd.Free
  EvenOdd.Free.far
  EvenOdd.not_both
  EvenOdd.atom_iff
  EvenOdd.stuck
  EvenOdd.but_hits
  EvenOdd.Re
  EvenOdd.Re.tr
  EvenOdd.noX
  EvenOdd.Re.uniq
  EvenOdd.Rl
  EvenOdd.Re.on
  EvenOdd.Re.on_inv
  EvenOdd.Go.sim
  EvenOdd.Gos.sim
  EvenOdd.simulate
  EvenOdd.simulate_atom
  EvenOdd.aT
  EvenOdd.ay
  EvenOdd.ay_shift
  EvenOdd.abs_tower

/-- info: 'EvenOdd.tower_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.tower_run

/-- info: 'EvenOdd.y_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.y_odd

/-- info: 'EvenOdd.y_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.y_even

/-- info: 'EvenOdd.y_odd_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.y_odd_two

/-- info: 'EvenOdd.y_even_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.y_even_two

/-- info: 'EvenOdd.branch_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms EvenOdd.branch_rule

/-- info: 'EvenOdd.branch_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.branch_state

/-- info: 'EvenOdd.branch_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.branch_run

/-- info: 'EvenOdd.branch_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.branch_odd

/-- info: 'EvenOdd.branch_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.branch_even

/-- info: 'EvenOdd.branch_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.branch_zero

/-- info: 'EvenOdd.lp_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.lp_endless

/-- info: 'EvenOdd.parity_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.parity_hits

/-- info: 'EvenOdd.parity_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.parity_stops

/-- info: 'EvenOdd.fam_SK' does not depend on any axioms -/
#guard_msgs in #print axioms EvenOdd.fam_SK

/-- info: 'EvenOdd.Go.sim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.Go.sim

/-- info: 'EvenOdd.simulate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.simulate

/-- info: 'EvenOdd.simulate_atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.simulate_atom

/-- info: 'EvenOdd.abs_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.abs_tower

/-- info: 'EvenOdd.back_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.back_odd

/-- info: 'EvenOdd.back_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.back_even

/-- info: 'EvenOdd.plain_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.plain_even

/-- info: 'EvenOdd.plain_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.plain_odd

/-- info: 'EvenOdd.fam_oneK' depends on axioms: [propext] -/
#guard_msgs in #print axioms EvenOdd.fam_oneK

/-- info: 'EvenOdd.old_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.old_parity

/-- info: 'EvenOdd.go_det' depends on axioms: [propext] -/
#guard_msgs in #print axioms EvenOdd.go_det

/-- info: 'EvenOdd.run_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.run_lit

/-- info: 'EvenOdd.atom_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.atom_lit

/-- info: 'EvenOdd.endless_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.endless_lit

/-- info: 'EvenOdd.atom_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EvenOdd.atom_iff

/-- info: 'EvenOdd.stuck' depends on axioms: [propext] -/
#guard_msgs in #print axioms EvenOdd.stuck

/-- info: 'EvenOdd.but_hits' depends on axioms: [propext] -/
#guard_msgs in #print axioms EvenOdd.but_hits
/-- info: 'Register.O_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.O_rule

/-- info: 'Register.forgotten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.forgotten

/-- info: 'Register.O_is_K' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.O_is_K

/-- info: 'Register.const' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.const

/-- info: 'Register.X_use' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.X_use

/-- info: 'Register.two_words' depends on axioms: [propext] -/
#guard_msgs in #print axioms Register.two_words

/-- info: 'Register.two_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Register.two_closed

-- RegisterReads: the closed counting run with labels: all its reads, not eventually periodic (UNIV-P4-FEEDBACK §123)
#audit_clean
  RegisterReads.L
  RegisterReads.em
  RegisterReads.lvh
  RegisterReads.er
  RegisterReads.sH
  RegisterReads.dH
  RegisterReads.Run
  RegisterReads.excl
  RegisterReads.Run.trans
  RegisterReads.Run.cast
  RegisterReads.Run.det
  RegisterReads.ons
  RegisterReads.sH_app
  RegisterReads.Run.app
  RegisterReads.Run.apps
  RegisterReads.ev
  RegisterReads.ev_run
  RegisterReads.lst
  RegisterReads.lA
  RegisterReads.l0
  RegisterReads.lN
  RegisterReads.rd1
  RegisterReads.ldrop
  RegisterReads.lletter
  RegisterReads.lbase
  RegisterReads.lround
  RegisterReads.lstart
  RegisterReads.lcount
  RegisterReads.reads_only
  RegisterReads.reads_not_periodic
  RegisterReads.er_vh
  RegisterReads.er_start
  RegisterReads.er_lN
  RegisterReads.er_d
  RegisterReads.er_s
  RegisterReads.Run.er
  RegisterReads.er_ons
  RegisterReads.er_state

/-- info: 'RegisterReads.lcount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RegisterReads.lcount

/-- info: 'RegisterReads.reads_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RegisterReads.reads_only

/-- info: 'RegisterReads.reads_not_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RegisterReads.reads_not_periodic

/-- info: 'RegisterReads.Run.er' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RegisterReads.Run.er

/-- info: 'RegisterReads.er_start' does not depend on any axioms -/
#guard_msgs in #print axioms RegisterReads.er_start

/-- info: 'RegisterReads.er_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms RegisterReads.er_state

-- OneStack: nothing below a state is read; a class of operators on one stack: used up, or a loop with a fixed body (UNIV-P4-FEEDBACK §121, §122)
#audit_clean
  OneStack.nt_app
  OneStack.nt_two
  OneStack.seven
  OneStack.state_blind
  OneStack.rd_hits
  OneStack.layer_blind
  OneStack.layer_seen
  OneStack.ho
  OneStack.po
  OneStack.ho_run
  OneStack.opP
  OneStack.opL
  OneStack.opR
  OneStack.opP_rd
  OneStack.opR_rd
  OneStack.opL_head
  OneStack.opL_run
  OneStack.loop_drops
  OneStack.lay
  OneStack.ly
  OneStack.lay_grows
  OneStack.Ans
  OneStack.opL_ans
  OneStack.Ans.down
  OneStack.Ans.ly
  OneStack.Ans.half
  OneStack.Ans.full
  OneStack.recur
  OneStack.loop_at
  OneStack.loop_half
  OneStack.loop_full
  OneStack.ly_w
  OneStack.Op
  OneStack.Loops
  OneStack.Good
  OneStack.Good.comp
  OneStack.Good.word
  OneStack.Good.pre
  OneStack.Op.good
  OneStack.one_stack
  OneStack.Loops.endless
  OneStack.ho_hw
  OneStack.prog_op

/-- info: 'OneStack.state_blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.state_blind

/-- info: 'OneStack.rd_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.rd_hits

/-- info: 'OneStack.layer_blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.layer_blind

/-- info: 'OneStack.layer_seen' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneStack.layer_seen

/-- info: 'OneStack.loop_drops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.loop_drops

/-- info: 'OneStack.recur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.recur

/-- info: 'OneStack.loop_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.loop_at

/-- info: 'OneStack.lay_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.lay_grows

/-- info: 'OneStack.one_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.one_stack

/-- info: 'OneStack.Loops.endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.Loops.endless

/-- info: 'OneStack.prog_op' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStack.prog_op

/-- info: 'Travel.push_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Travel.push_round

-- ReturnBase: a word is built while a word is read, the program in the base comes back, a closed counter with 26 leaves (UNIV-P4-FEEDBACK §125, §126)
#audit_clean
  ReturnBase.let_
  ReturnBase.rb
  ReturnBase.built
  ReturnBase.pre
  ReturnBase.built_succ
  ReturnBase.letter
  ReturnBase.read_build
  ReturnBase.read_any
  ReturnBase.layer
  ReturnBase.through
  ReturnBase.go_back
  ReturnBase.sq
  ReturnBase.d
  ReturnBase.Bc
  ReturnBase.be
  ReturnBase.d_letter
  ReturnBase.base_rule
  ReturnBase.Wrap
  ReturnBase.Num
  ReturnBase.Wrap.run
  ReturnBase.Num.run
  ReturnBase.round
  ReturnBase.tm
  ReturnBase.tm_closed
  ReturnBase.count
  ReturnBase.tm_long
  ReturnBase.counter_closed
  ReturnBase.L
  ReturnBase.em
  ReturnBase.lbe
  ReturnBase.er
  ReturnBase.sH
  ReturnBase.dH
  ReturnBase.Run
  ReturnBase.excl
  ReturnBase.Run.trans
  ReturnBase.Run.cast
  ReturnBase.Run.det
  ReturnBase.ons
  ReturnBase.sH_app
  ReturnBase.Run.app
  ReturnBase.Run.apps
  ReturnBase.lD
  ReturnBase.LWrap
  ReturnBase.LNum
  ReturnBase.llayer
  ReturnBase.lletter
  ReturnBase.lbase
  ReturnBase.LWrap.run
  ReturnBase.LNum.run
  ReturnBase.lround
  ReturnBase.lw
  ReturnBase.lcount
  ReturnBase.reads_only
  ReturnBase.er_start
  ReturnBase.er_d
  ReturnBase.er_s
  ReturnBase.Run.er
  ReturnBase.qq
  ReturnBase.visit
  ReturnBase.visit_next
  ReturnBase.qn
  ReturnBase.literal
  ReturnBase.signal
  ReturnBase.nK_step
  ReturnBase.nK_head
  ReturnBase.no_K
  ReturnBase.hdK_eq
  ReturnBase.hdS_eq
  ReturnBase.tower_em
  ReturnBase.tower_waits
  ReturnBase.third_waits
  ReturnBase.layers
  ReturnBase.layers_wrap
  ReturnBase.layers_num
  ReturnBase.sz_wrap
  ReturnBase.sz_num
  ReturnBase.num_inj
  ReturnBase.go_back_num
  ReturnBase.er_wrap
  ReturnBase.er_num
  ReturnBase.kS
  ReturnBase.on_app
  ReturnBase.kS_T
  ReturnBase.kS_rb
  ReturnBase.through_two
  ReturnBase.came_state
  ReturnBase.branch_blind
  ReturnBase.literal_sees
  ReturnBase.through_blind
  ReturnBase.came
  ReturnBase.came_odd
  ReturnBase.came_even

/-- info: 'ReturnBase.read_build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.read_build

/-- info: 'ReturnBase.through' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.through

/-- info: 'ReturnBase.go_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.go_back

/-- info: 'ReturnBase.base_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReturnBase.base_rule

/-- info: 'ReturnBase.Num.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.Num.run

/-- info: 'ReturnBase.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.round

/-- info: 'ReturnBase.tm_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.tm_closed

/-- info: 'ReturnBase.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.count

/-- info: 'ReturnBase.counter_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.counter_closed

/-- info: 'ReturnBase.lcount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.lcount

/-- info: 'ReturnBase.reads_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.reads_only

/-- info: 'ReturnBase.Run.er' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.Run.er

/-- info: 'ReturnBase.visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.visit

/-- info: 'ReturnBase.literal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.literal

/-- info: 'ReturnBase.signal' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReturnBase.signal

/-- info: 'ReturnBase.third_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.third_waits

/-- info: 'ReturnBase.num_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.num_inj

/-- info: 'ReturnBase.go_back_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.go_back_num

/-- info: 'ReturnBase.er_num' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReturnBase.er_num

/-- info: 'ReturnBase.kS' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReturnBase.kS

/-- info: 'ReturnBase.kS_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.kS_T

/-- info: 'ReturnBase.kS_rb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.kS_rb

/-- info: 'ReturnBase.through_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.through_two

/-- info: 'ReturnBase.branch_blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.branch_blind

/-- info: 'ReturnBase.through_blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.through_blind

/-- info: 'ReturnBase.came_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.came_odd

/-- info: 'ReturnBase.came_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnBase.came_even

-- RightRank: the right-S rank never grows; each S put on an inert number costs the program one unit of it (UNIV-P4-FEEDBACK §128)
#audit_clean
  RightRank.rk
  RightRank.rk_S
  RightRank.rk_app
  RightRank.rk_fun
  RightRank.rk_arg
  RightRank.rk_mono
  RightRank.rk_S3
  RightRank.St
  RightRank.St.app
  RightRank.St.from_app
  RightRank.St.ne_S
  RightRank.St.ne_S'
  RightRank.rk_st
  RightRank.rk_step
  RightRank.inner_I
  RightRank.inner_K
  RightRank.St.of_step
  RightRank.rk_hd
  RightRank.Part
  RightRank.rk_sub
  RightRank.Part.on
  RightRank.Part.entry
  RightRank.rk_on
  RightRank.tw
  RightRank.Mark
  RightRank.tw_ne_S
  RightRank.rk_tw
  RightRank.tw_app
  RightRank.Cap
  RightRank.Cap.red
  RightRank.no_tw
  RightRank.Cap.st
  RightRank.Cap.hd
  RightRank.Cap.part
  RightRank.part_tw
  RightRank.Cap.free
  RightRank.Cap.on
  RightRank.tw_zero
  RightRank.cap_start
  RightRank.price
  RightRank.first_arg
  RightRank.inc_pays
  RightRank.no_inc
  RightRank.Cap.mono
  RightRank.tw_sz
  RightRank.Cap.ex
  RightRank.bounded
  RightRank.not_part_pure
  RightRank.up
  RightRank.up_one
  RightRank.tw_S
  RightRank.up_run
  RightRank.up_ne_S
  RightRank.rk_up
  RightRank.up_pure

/-- info: 'RightRank.rk_st' depends on axioms: [propext] -/
#guard_msgs in #print axioms RightRank.rk_st

/-- info: 'RightRank.rk_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms RightRank.rk_step

/-- info: 'RightRank.rk_hd' depends on axioms: [propext] -/
#guard_msgs in #print axioms RightRank.rk_hd

/-- info: 'RightRank.rk_on' depends on axioms: [propext] -/
#guard_msgs in #print axioms RightRank.rk_on

/-- info: 'RightRank.Cap.st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RightRank.Cap.st

/-- info: 'RightRank.price' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RightRank.price

/-- info: 'RightRank.first_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RightRank.first_arg

/-- info: 'RightRank.inc_pays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RightRank.inc_pays

/-- info: 'RightRank.no_inc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RightRank.no_inc

/-- info: 'RightRank.up_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RightRank.up_run

/-- info: 'RightRank.rk_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RightRank.rk_up

/-- info: 'RightRank.bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RightRank.bounded

-- BranchReturn: a loop that decides by the parity of a kept number in every round; S is the only letter that changes sides (UNIV-P4-FEEDBACK §127)
#audit_clean
  BranchReturn.A
  BranchReturn.A_rule
  BranchReturn.both_run
  BranchReturn.both_odd
  BranchReturn.both_even
  BranchReturn.keep
  BranchReturn.keep_odd
  BranchReturn.keep_even
  BranchReturn.nt_A
  BranchReturn.nt_x
  BranchReturn.nt_T
  BranchReturn.blind
  BranchReturn.second_blind
  BranchReturn.xs
  BranchReturn.x
  BranchReturn.fold
  BranchReturn.carry_down
  BranchReturn.carry
  BranchReturn.L
  BranchReturn.em
  BranchReturn.er
  BranchReturn.sH
  BranchReturn.dH
  BranchReturn.Run
  BranchReturn.dH_app
  BranchReturn.dH_inv
  BranchReturn.sH_app
  BranchReturn.sH_inv
  BranchReturn.excl
  BranchReturn.Run.trans
  BranchReturn.Run.cast
  BranchReturn.Run.det
  BranchReturn.ons
  BranchReturn.Run.app
  BranchReturn.Run.apps
  BranchReturn.er_em
  BranchReturn.er_s
  BranchReturn.er_d
  BranchReturn.Run.er
  BranchReturn.er_ons
  BranchReturn.od
  BranchReturn.od_iff
  BranchReturn.lE
  BranchReturn.lx
  BranchReturn.lO
  BranchReturn.lpick
  BranchReturn.lA_rule
  BranchReturn.lfold
  BranchReturn.even_side
  BranchReturn.cl
  BranchReturn.ct
  BranchReturn.choose
  BranchReturn.rep
  BranchReturn.down
  BranchReturn.rt
  BranchReturn.lg
  BranchReturn.rep_one
  BranchReturn.rep_nil
  BranchReturn.rt_odd
  BranchReturn.od_even
  BranchReturn.rt_even
  BranchReturn.lround
  BranchReturn.er_E
  BranchReturn.er_x
  BranchReturn.er_c
  BranchReturn.round
  BranchReturn.tt
  BranchReturn.lw
  BranchReturn.tt_long
  BranchReturn.loop
  BranchReturn.loop_closed
  BranchReturn.lloop
  BranchReturn.er_start
  BranchReturn.log_only
  BranchReturn.hasA
  BranchReturn.hasA_em
  BranchReturn.hasA_x
  BranchReturn.lx_ne
  BranchReturn.lw_odd
  BranchReturn.odd_never
  BranchReturn.even_calls
  BranchReturn.itr
  BranchReturn.nK_itr
  BranchReturn.nt_app
  BranchReturn.nt_I
  BranchReturn.nt_K
  BranchReturn.no_second
  BranchReturn.tower_Pt
  BranchReturn.tower_tail
  BranchReturn.sides_tail
  BranchReturn.pass
  BranchReturn.both_first
  BranchReturn.only_S_tower
  BranchReturn.only_S
  BranchReturn.T_itr
  BranchReturn.T_sides

/-- info: 'BranchReturn.A_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms BranchReturn.A_rule

/-- info: 'BranchReturn.both_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.both_odd

/-- info: 'BranchReturn.both_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.both_even

/-- info: 'BranchReturn.fold' depends on axioms: [propext] -/
#guard_msgs in #print axioms BranchReturn.fold

/-- info: 'BranchReturn.carry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.carry

/-- info: 'BranchReturn.lround' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.lround

/-- info: 'BranchReturn.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.round

/-- info: 'BranchReturn.rt_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.rt_odd

/-- info: 'BranchReturn.rt_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.rt_even

/-- info: 'BranchReturn.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.loop

/-- info: 'BranchReturn.loop_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.loop_closed

/-- info: 'BranchReturn.log_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.log_only

/-- info: 'BranchReturn.odd_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.odd_never

/-- info: 'BranchReturn.even_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.even_calls

/-- info: 'BranchReturn.Run.er' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.Run.er

/-- info: 'BranchReturn.no_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.no_second

/-- info: 'BranchReturn.only_S_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.only_S_tower

/-- info: 'BranchReturn.only_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.only_S

/-- info: 'BranchReturn.T_sides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.T_sides

/-- info: 'BranchReturn.keep_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.keep_odd

/-- info: 'BranchReturn.keep_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.keep_even

/-- info: 'BranchReturn.blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.blind

/-- info: 'BranchReturn.second_blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BranchReturn.second_blind

-- TwoSides: the same loop with two different programs, one for each parity (UNIV-P4-FEEDBACK §127)
#audit_clean
  TwoSides.Back
  TwoSides.Ret
  TwoSides.half_down
  TwoSides.round_any
  TwoSides.rounds
  TwoSides.endless_any
  TwoSides.not_hits
  TwoSides.pick
  TwoSides.E2
  TwoSides.open2
  TwoSides.odd_P
  TwoSides.even_Q
  TwoSides.back_odd
  TwoSides.back_even
  TwoSides.round_odd
  TwoSides.round_even
  TwoSides.P_called
  TwoSides.Q_waits
  TwoSides.Q_called
  TwoSides.P_waits
  TwoSides.ret_v
  TwoSides.ret_T
  TwoSides.sideQ
  TwoSides.two_closed

/-- info: 'TwoSides.round_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.round_any

/-- info: 'TwoSides.odd_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.odd_P

/-- info: 'TwoSides.even_Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.even_Q

/-- info: 'TwoSides.round_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.round_odd

/-- info: 'TwoSides.round_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.round_even

/-- info: 'TwoSides.P_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.P_called

/-- info: 'TwoSides.Q_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.Q_waits

/-- info: 'TwoSides.Q_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.Q_called

/-- info: 'TwoSides.P_waits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.P_waits

/-- info: 'TwoSides.two_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoSides.two_closed

-- OwnRacer: a number writes its own racer; a comparison that keeps the number; a letter with two modes (UNIV-P4-FEEDBACK §129, §130)
#audit_clean
  OwnRacer.wl
  OwnRacer.word
  OwnRacer.wrote
  OwnRacer.write1
  OwnRacer.write
  OwnRacer.Rac
  OwnRacer.Rac.wrote
  OwnRacer.tau
  OwnRacer.bs
  OwnRacer.bs_rule
  OwnRacer.first
  OwnRacer.later
  OwnRacer.later_le
  OwnRacer.later_gt
  OwnRacer.base_le
  OwnRacer.base_gt
  OwnRacer.En
  OwnRacer.compare_lt
  OwnRacer.compare_ge
  OwnRacer.keeps
  OwnRacer.compare_zero
  OwnRacer.compare_none
  OwnRacer.G
  OwnRacer.G_rule
  OwnRacer.gk
  OwnRacer.rounds
  OwnRacer.runs_out
  OwnRacer.stops_at
  OwnRacer.back
  OwnRacer.back_zero
  OwnRacer.race_round
  OwnRacer.race_exit
  OwnRacer.race_endless
  OwnRacer.Cmp
  OwnRacer.cmp_yes
  OwnRacer.cmp_no
  OwnRacer.cmp_hits
  OwnRacer.cmp_stops
  OwnRacer.pure_g
  OwnRacer.sk_ls
  OwnRacer.sk_En
  OwnRacer.cmp_SK
  OwnRacer.nK_ls
  OwnRacer.nK_En
  OwnRacer.cmp_oneK
  OwnRacer.sz_ls
  OwnRacer.sz_En
  OwnRacer.cmp_size
  OwnRacer.lam
  OwnRacer.pass
  OwnRacer.pass_self
  OwnRacer.lam_write1
  OwnRacer.lam_write
  OwnRacer.lam_rac
  OwnRacer.lam_le
  OwnRacer.lam_gt
  OwnRacer.two
  OwnRacer.two_pass
  OwnRacer.two_race
  OwnRacer.Ln
  OwnRacer.Ln_start
  OwnRacer.Ln_lt
  OwnRacer.Ln_ge
  OwnRacer.Old
  OwnRacer.old_iff

/-- info: 'OwnRacer.write1' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRacer.write1

/-- info: 'OwnRacer.write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.write

/-- info: 'OwnRacer.base_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.base_le

/-- info: 'OwnRacer.base_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.base_gt

/-- info: 'OwnRacer.compare_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.compare_lt

/-- info: 'OwnRacer.compare_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.compare_ge

/-- info: 'OwnRacer.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.keeps

/-- info: 'OwnRacer.rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.rounds

/-- info: 'OwnRacer.runs_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.runs_out

/-- info: 'OwnRacer.stops_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.stops_at

/-- info: 'OwnRacer.race_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.race_round

/-- info: 'OwnRacer.race_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.race_exit

/-- info: 'OwnRacer.cmp_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.cmp_hits

/-- info: 'OwnRacer.cmp_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.cmp_stops

/-- info: 'OwnRacer.cmp_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.cmp_size

/-- info: 'OwnRacer.pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.pass

/-- info: 'OwnRacer.lam_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.lam_write

/-- info: 'OwnRacer.lam_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.lam_le

/-- info: 'OwnRacer.lam_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.lam_gt

/-- info: 'OwnRacer.two_pass' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRacer.two_pass

/-- info: 'OwnRacer.two_race' depends on axioms: [propext] -/
#guard_msgs in #print axioms OwnRacer.two_race

/-- info: 'OwnRacer.Ln_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.Ln_lt

/-- info: 'OwnRacer.Ln_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.Ln_ge

/-- info: 'OwnRacer.old_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnRacer.old_iff

-- OneUnknown: what a program can make from one unknown: the order law (UNIV-P4-FEEDBACK §131, §132)
#audit_clean
  OneUnknown.Ord
  OneUnknown.mark_app
  OneUnknown.part_app
  OneUnknown.Ord.red
  OneUnknown.part_red
  OneUnknown.part_st
  OneUnknown.part_st'
  OneUnknown.Ord.st
  OneUnknown.Ord.hd
  OneUnknown.Ord.free
  OneUnknown.Ord.part
  OneUnknown.order
  OneUnknown.Apt
  OneUnknown.Apt.st
  OneUnknown.Apt.hd
  OneUnknown.Apt.free
  OneUnknown.Apt.on
  OneUnknown.Apt.part
  OneUnknown.no_twice
  OneUnknown.no_lam

/-- info: 'OneUnknown.Ord.st' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneUnknown.Ord.st

/-- info: 'OneUnknown.order' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneUnknown.order

/-- info: 'OneUnknown.no_twice' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneUnknown.no_twice

/-- info: 'OneUnknown.no_lam' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneUnknown.no_lam

-- SelfStop: a growing number selects the next program from a list that stays whole; a loop that counts up and leaves by itself (UNIV-P4-FEEDBACK §132)
#audit_clean
  SelfStop.TT
  SelfStop.bot
  SelfStop.Dp
  SelfStop.Cp
  SelfStop.nx
  SelfStop.start_y
  SelfStop.start
  SelfStop.later'
  SelfStop.laterP
  SelfStop.baseP
  SelfStop.ret
  SelfStop.leave
  SelfStop.hd_same
  SelfStop.hd_le
  SelfStop.Num
  SelfStop.Num.zero
  SelfStop.Rac.up
  SelfStop.write1'
  SelfStop.acts
  SelfStop.Num.next
  SelfStop.num_inj
  SelfStop.to_end
  SelfStop.round_nx
  SelfStop.round
  SelfStop.last
  SelfStop.decide_exit
  SelfStop.decide_zero
  SelfStop.leaves
  SelfStop.decides
  SelfStop.lit_not_num
  SelfStop.sq
  SelfStop.loop
  SelfStop.stops
  SelfStop.again
  SelfStop.to_base
  SelfStop.stops_zero
  SelfStop.stops_one
  SelfStop.stops_two
  SelfStop.pure_Cp
  SelfStop.size
  SelfStop.sz_ls
  SelfStop.start_size
  SelfStop.pure_ls
  SelfStop.pure_start
  SelfStop.Fam
  SelfStop.sk_ls
  SelfStop.fam_SK
  SelfStop.oneK_ls
  SelfStop.fam_oneK
  SelfStop.at'
  SelfStop.exits
  SelfStop.fam_at
  SelfStop.fam_stops
  SelfStop.unl
  SelfStop.unl_on
  SelfStop.hdK_S
  SelfStop.Run
  SelfStop.Run.snoc
  SelfStop.Run.next
  SelfStop.Run.le
  SelfStop.Run.stuck
  SelfStop.lab
  SelfStop.called_at
  SelfStop.all_calls
  SelfStop.calls_only
  SelfStop.call_times
  SelfStop.er
  SelfStop.er_unl
  SelfStop.er_hdS
  SelfStop.er_step
  SelfStop.er_hd
  SelfStop.er_pure
  SelfStop.Run.er
  SelfStop.er_ls
  SelfStop.er_lab
  SelfStop.lsL
  SelfStop.bsL
  SelfStop.lsL_rep
  SelfStop.bsL_rep
  SelfStop.laterL
  SelfStop.baseL
  SelfStop.retL
  SelfStop.to_endL
  SelfStop.roundL
  SelfStop.lastL
  SelfStop.rowL
  SelfStop.listed
  SelfStop.outL
  SelfStop.idle
  SelfStop.one
  SelfStop.one_call
  SelfStop.one_only

/-- info: 'SelfStop.start' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfStop.start

/-- info: 'SelfStop.Num.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.Num.next

/-- info: 'SelfStop.num_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.num_inj

/-- info: 'SelfStop.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.round

/-- info: 'SelfStop.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.loop

/-- info: 'SelfStop.stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.stops

/-- info: 'SelfStop.again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.again

/-- info: 'SelfStop.exits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.exits

/-- info: 'SelfStop.start_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.start_size

/-- info: 'SelfStop.pure_start' does not depend on any axioms -/
#guard_msgs in #print axioms SelfStop.pure_start

/-- info: 'SelfStop.fam_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.fam_at

/-- info: 'SelfStop.fam_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.fam_stops

/-- info: 'SelfStop.called_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.called_at

/-- info: 'SelfStop.calls_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.calls_only

/-- info: 'SelfStop.call_times' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.call_times

/-- info: 'SelfStop.Run.er' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfStop.Run.er

/-- info: 'SelfStop.er_lab' does not depend on any axioms -/
#guard_msgs in #print axioms SelfStop.er_lab

/-- info: 'SelfStop.round_nx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.round_nx

/-- info: 'SelfStop.decides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.decides

/-- info: 'SelfStop.lit_not_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.lit_not_num

/-- info: 'SelfStop.fam_oneK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.fam_oneK

/-- info: 'SelfStop.roundL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.roundL

/-- info: 'SelfStop.listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.listed

/-- info: 'SelfStop.idle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.idle

/-- info: 'SelfStop.one_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.one_call

/-- info: 'SelfStop.one_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfStop.one_only

-- NoGrowth: in the machine S + O the literal numbers S^k(O) stay bounded (UNIV-P4-FEEDBACK §128)
#audit_clean
  NoGrowth.rd
  NoGrowth.rd_on
  NoGrowth.rd_T
  NoGrowth.rd_bare
  NoGrowth.Arg
  NoGrowth.Arg.part
  NoGrowth.bare_stuck
  NoGrowth.bare_em
  NoGrowth.lit_cap
  NoGrowth.Cap.of_on
  NoGrowth.St.apps
  NoGrowth.keeps
  NoGrowth.no_growth
  NoGrowth.no_count
  NoGrowth.pure_run

/-- info: 'NoGrowth.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoGrowth.keeps

/-- info: 'NoGrowth.no_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoGrowth.no_growth

/-- info: 'NoGrowth.no_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoGrowth.no_count

/-- info: 'NoGrowth.pure_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoGrowth.pure_run

-- Halve: a walk with stride j along a list of programs that stays whole; the exit tells the input modulo j (UNIV-P4-FEEDBACK §133)
#audit_clean
  Halve.base_len
  CodedLetter.Nm.letter
  CodedLetter.Nm.word
  Halve.wrap
  CodedLetter.Nm.wrap
  Halve.Cj
  Halve.Cj_one
  Halve.Cj_succ
  Halve.C2_rule
  Halve.word_in
  Halve.start_y'
  Halve.start
  Halve.to_end
  Halve.round_wrap
  Halve.round
  Halve.Et
  Halve.Et_succ
  Halve.Et_two
  Halve.inp
  Halve.cost
  Halve.cost'
  Halve.drops
  Halve.again
  Halve.loop
  Halve.out
  Halve.divide
  Halve.one
  Halve.none
  Halve.cut
  Halve.serve
  Halve.called_letter
  Halve.half_letter
  Halve.Half
  Halve.half_even
  Halve.half_odd
  Halve.half_one
  Halve.half_zero
  Halve.size_Cj
  Halve.size_lsL
  Halve.half_size
  Halve.sk_Cj
  Halve.pure_lsL
  Halve.half_pure
  Halve.split
  Halve.exits
  Halve.lp
  Halve.hit
  Halve.endless
  Halve.verdict
  Halve.sk_lsL
  Halve.half_SK
  Halve.nK_half
  Halve.half_oneK
  Halve.even_stops
  Halve.odd_stops
  Halve.one_stops
  Halve.even_is_divide
  Halve.odd_is_evenodd
  Halve.lab
  Halve.called_at
  Halve.all_calls
  Halve.calls_only
  Halve.call_times
  Halve.half_calls
  Halve.er_lsL
  Halve.er_lab
  Halve.seg
  Halve.one_call
  Halve.blind
  Halve.sp
  Halve.sp_on
  Halve.exit_inj
  Halve.half_inj
  Halve.forced

/-- info: 'CodedLetter.Nm.word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.Nm.word
/-- info: 'Halve.C2_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms Halve.C2_rule
/-- info: 'Halve.round_wrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.round_wrap
/-- info: 'Halve.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.round
/-- info: 'Halve.divide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.divide
/-- info: 'Halve.one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.one
/-- info: 'Halve.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.none
/-- info: 'Halve.called_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.called_letter
/-- info: 'Halve.half_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_letter
/-- info: 'Halve.half_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_even
/-- info: 'Halve.half_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_odd
/-- info: 'Halve.half_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_one
/-- info: 'Halve.half_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_zero
/-- info: 'Halve.half_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_size
/-- info: 'Halve.half_pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms Halve.half_pure
/-- info: 'Halve.half_SK' depends on axioms: [propext] -/
#guard_msgs in #print axioms Halve.half_SK
/-- info: 'Halve.half_oneK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_oneK
/-- info: 'Halve.even_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.even_stops
/-- info: 'Halve.odd_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.odd_stops
/-- info: 'Halve.one_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.one_stops
/-- info: 'Halve.even_is_divide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.even_is_divide
/-- info: 'Halve.odd_is_evenodd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.odd_is_evenodd
/-- info: 'Halve.calls_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.calls_only
/-- info: 'Halve.call_times' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.call_times
/-- info: 'Halve.half_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_calls
/-- info: 'Halve.one_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.one_call
/-- info: 'Halve.blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.blind
/-- info: 'Halve.exit_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.exit_inj
/-- info: 'Halve.half_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.half_inj
/-- info: 'Halve.forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Halve.forced

-- CodedLetter: letters with a chosen code; a word that carries programs as a list for the growing number (UNIV-P4-FEEDBACK §134)
#audit_clean
  CodedLetter.th
  CodedLetter.wc
  CodedLetter.call
  CodedLetter.skip
  CodedLetter.write_c
  CodedLetter.wd
  CodedLetter.un
  CodedLetter.wd_append
  CodedLetter.rac_wd
  CodedLetter.wd_lsL
  CodedLetter.cw
  CodedLetter.codes
  CodedLetter.codes_length
  CodedLetter.codes_th
  CodedLetter.write_cs
  CodedLetter.put
  CodedLetter.put_rule
  CodedLetter.Cc
  CodedLetter.size_Cc
  CodedLetter.pure_Cc
  CodedLetter.start_c
  CodedLetter.Nm
  CodedLetter.Nm.zero
  CodedLetter.Nm.of_num
  CodedLetter.nc
  CodedLetter.next_writes
  CodedLetter.Nm.next
  CodedLetter.round_c
  CodedLetter.round_41
  CodedLetter.bw
  CodedLetter.split_at
  CodedLetter.Rac.split
  CodedLetter.wd_tail
  CodedLetter.two
  CodedLetter.laterW
  CodedLetter.baseW
  CodedLetter.word_le
  CodedLetter.word_gt
  CodedLetter.retW
  CodedLetter.roundW
  CodedLetter.called
  CodedLetter.Cc_called
  CodedLetter.drives
  CodedLetter.drives_out
  CodedLetter.written_drives

/-- info: 'CodedLetter.call' depends on axioms: [propext] -/
#guard_msgs in #print axioms CodedLetter.call

/-- info: 'CodedLetter.skip' depends on axioms: [propext] -/
#guard_msgs in #print axioms CodedLetter.skip

/-- info: 'CodedLetter.write_c' depends on axioms: [propext] -/
#guard_msgs in #print axioms CodedLetter.write_c

/-- info: 'CodedLetter.write_cs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.write_cs

/-- info: 'CodedLetter.codes_th' depends on axioms: [propext] -/
#guard_msgs in #print axioms CodedLetter.codes_th

/-- info: 'CodedLetter.put_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms CodedLetter.put_rule

/-- info: 'CodedLetter.round_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.round_c

/-- info: 'CodedLetter.round_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.round_41

/-- info: 'CodedLetter.next_writes' depends on axioms: [propext] -/
#guard_msgs in #print axioms CodedLetter.next_writes

/-- info: 'CodedLetter.word_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.word_le

/-- info: 'CodedLetter.word_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.word_gt

/-- info: 'CodedLetter.roundW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.roundW

/-- info: 'CodedLetter.called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.called

/-- info: 'CodedLetter.Cc_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.Cc_called

/-- info: 'CodedLetter.drives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.drives

/-- info: 'CodedLetter.drives_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.drives_out

/-- info: 'CodedLetter.written_drives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CodedLetter.written_drives

-- SameCopy: one written copy of a program, called in every round while the number grows (UNIV-P4-FEEDBACK §135)
#audit_clean
  SameCopy.over
  SameCopy.xl
  SameCopy.gw
  SameCopy.x_rule
  SameCopy.ba
  SameCopy.nn
  SameCopy.base_rule
  SameCopy.Falls
  SameCopy.Falls.refl
  SameCopy.Falls.trans
  SameCopy.fall_rule
  SameCopy.fall
  SameCopy.fall_wrap
  SameCopy.bt
  SameCopy.rs
  SameCopy.pk
  SameCopy.bot_rule
  SameCopy.Nx
  SameCopy.Nx.zero
  SameCopy.rest_rule
  SameCopy.Nx.next
  SameCopy.reach
  SameCopy.reach_lit
  SameCopy.index
  SameCopy.pr
  SameCopy.vs
  SameCopy.fall_vs
  SameCopy.pr_rule
  SameCopy.round
  SameCopy.round_lit
  SameCopy.first
  SameCopy.first_lit
  SameCopy.data
  SameCopy.tc
  SameCopy.tc_succ
  SameCopy.tc_ge
  SameCopy.loop
  SameCopy.st
  SameCopy.closed
  SameCopy.back
  SameCopy.front
  SameCopy.back_at
  SameCopy.back_times
  SameCopy.front_at
  SameCopy.front_once
  SameCopy.pure_pr
  SameCopy.back_er
  SameCopy.front_er

/-- info: 'SameCopy.x_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.x_rule

/-- info: 'SameCopy.base_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms SameCopy.base_rule

/-- info: 'SameCopy.fall' depends on axioms: [propext] -/
#guard_msgs in #print axioms SameCopy.fall

/-- info: 'SameCopy.bot_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.bot_rule

/-- info: 'SameCopy.Nx.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.Nx.next

/-- info: 'SameCopy.reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.reach

/-- info: 'SameCopy.index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.index

/-- info: 'SameCopy.pr_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.pr_rule

/-- info: 'SameCopy.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.round

/-- info: 'SameCopy.first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.first

/-- info: 'SameCopy.data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.data

/-- info: 'SameCopy.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.loop

/-- info: 'SameCopy.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.closed

/-- info: 'SameCopy.back_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.back_at

/-- info: 'SameCopy.back_times' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.back_times

/-- info: 'SameCopy.front_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.front_at

/-- info: 'SameCopy.front_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.front_once

/-- info: 'SameCopy.back_er' depends on axioms: [propext] -/
#guard_msgs in #print axioms SameCopy.back_er

/-- info: 'SameCopy.front_er' depends on axioms: [propext] -/
#guard_msgs in #print axioms SameCopy.front_er
-- Handover: the written word becomes the next base in one run; what stands in the place of tau; the base that comes back through the word (UNIV-P4-FEEDBACK §134, §136)
#audit_clean
  Handover.hb
  Handover.hand
  Handover.first_call
  Handover.drives_mid
  Handover.mem_front
  Handover.selects
  Handover.cw_append
  Handover.codes_append
  Handover.codes_rep
  Handover.not_last
  Handover.one_run
  Handover.drives_end
  Handover.one_exit
  Handover.serves
  Handover.to_base
  Handover.seat
  Handover.unt
  Handover.unt_on
  Handover.Log
  Handover.lb
  Handover.lb_unt
  Handover.lb_hdS
  Handover.lb_step
  Handover.lb_hd
  Handover.Log.er
  Handover.tail1
  Handover.ats
  Handover.one_tau
  Handover.mk
  Handover.Ok
  Handover.mk_red
  Handover.mk_st
  Handover.Ok.st
  Handover.Ok.hd
  Handover.ok_free
  Handover.Ok.part
  Handover.no_bare
  Handover.ff
  Handover.Wr
  Handover.Db
  Handover.write_D
  Handover.layer
  Handover.reach
  Handover.supply
  Handover.be
  Handover.be_rule
  Handover.cycle
  Handover.cycles
  Handover.closed
  Handover.bts
  Handover.one_be
  Handover.be_er
  Handover.calls_base

/-- info: 'Handover.hand' depends on axioms: [propext] -/
#guard_msgs in #print axioms Handover.hand

/-- info: 'Handover.first_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.first_call

/-- info: 'Handover.drives_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.drives_mid

/-- info: 'Handover.selects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.selects

/-- info: 'Handover.one_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.one_run

/-- info: 'Handover.one_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.one_exit

/-- info: 'Handover.serves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.serves

/-- info: 'Handover.seat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.seat

/-- info: 'Handover.Log.er' depends on axioms: [propext] -/
#guard_msgs in #print axioms Handover.Log.er

/-- info: 'Handover.one_tau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.one_tau

/-- info: 'Handover.no_bare' depends on axioms: [propext] -/
#guard_msgs in #print axioms Handover.no_bare

/-- info: 'Handover.supply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.supply

/-- info: 'Handover.cycles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.cycles

/-- info: 'Handover.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.closed

/-- info: 'Handover.one_be' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.one_be

/-- info: 'Handover.be_er' depends on axioms: [propext] -/
#guard_msgs in #print axioms Handover.be_er

/-- info: 'Handover.calls_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Handover.calls_base

/-! ## PushPop: push and read a symbol, cover it by a dummy; a program that reads the innermost symbol -/

#audit_clean
  PushPop.ly
  PushPop.ly_rule
  PushPop.fall_ly
  PushPop.xc
  PushPop.sl
  PushPop.sym_rule
  PushPop.hold
  PushPop.dl
  PushPop.dummy_rule
  PushPop.Nu
  PushPop.Ln
  PushPop.Nu.zero
  PushPop.Nu.ln
  PushPop.Nu.of_nx
  PushPop.Ln.sym
  PushPop.Ln.dummy
  PushPop.rest_ly
  PushPop.Nu.rest
  PushPop.syms
  PushPop.nu_syms
  PushPop.reach'
  PushPop.reach
  PushPop.push
  PushPop.push_rule
  PushPop.arrive
  PushPop.rd
  PushPop.rd_rule
  PushPop.second
  PushPop.read
  PushPop.read_syms
  PushPop.read_zero
  PushPop.pop
  PushPop.pop_rule
  PushPop.pop_run'
  PushPop.pop_run
  PushPop.Cr
  PushPop.Cs
  PushPop.half
  PushPop.half'
  PushPop.round
  PushPop.first
  PushPop.tp
  PushPop.ts
  PushPop.tp_succ
  PushPop.tp_ge
  PushPop.ts_succ
  PushPop.Nk
  PushPop.loop
  PushPop.loop_sym
  PushPop.st
  PushPop.closed
  PushPop.call_K
  PushPop.call_K2
  PushPop.once
  PushPop.progB
  PushPop.progF
  PushPop.popB
  PushPop.popF
  PushPop.prog_at
  PushPop.prog_times
  PushPop.pop_at
  PushPop.pop_times
  PushPop.goes_on
  PushPop.prog_first
  PushPop.prog_once
  PushPop.pop_first
  PushPop.pop_once
  PushPop.pure_Cs
  PushPop.pure_pop
  PushPop.progB_er
  PushPop.progF_er
  PushPop.popB_er
  PushPop.popF_er
  PushPop.nn_nt
  PushPop.only_top
  PushPop.hidden
  PushPop.hidden_packet
  PushPop.shown
  PushPop.shown_n
  PushPop.hold_rule
  PushPop.hold_rest
  PushPop.hold_hidden
  PushPop.reread
  PushPop.C0
  PushPop.C0_ok
  PushPop.in_start
  PushPop.in_read
  PushPop.inner
  PushPop.syms_last
  PushPop.reads_inner
  PushPop.reads_after_pop
  PushPop.kp
  PushPop.repair_write
  PushPop.repair_read

/-- info: 'PushPop.sym_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.sym_rule

/-- info: 'PushPop.Ln.sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.Ln.sym

/-- info: 'PushPop.Ln.dummy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.Ln.dummy

/-- info: 'PushPop.Nu.rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.Nu.rest

/-- info: 'PushPop.reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.reach

/-- info: 'PushPop.push_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.push_rule

/-- info: 'PushPop.arrive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.arrive

/-- info: 'PushPop.read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.read

/-- info: 'PushPop.read_syms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.read_syms

/-- info: 'PushPop.read_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.read_zero

/-- info: 'PushPop.pop_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.pop_rule

/-- info: 'PushPop.pop_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.pop_run

/-- info: 'PushPop.half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.half

/-- info: 'PushPop.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.round

/-- info: 'PushPop.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.loop

/-- info: 'PushPop.loop_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.loop_sym

/-- info: 'PushPop.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.closed

/-- info: 'PushPop.prog_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.prog_at

/-- info: 'PushPop.prog_times' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.prog_times

/-- info: 'PushPop.prog_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.prog_once

/-- info: 'PushPop.pop_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.pop_at

/-- info: 'PushPop.pop_times' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.pop_times

/-- info: 'PushPop.pop_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.pop_once

/-- info: 'PushPop.progB_er' depends on axioms: [propext] -/
#guard_msgs in #print axioms PushPop.progB_er

/-- info: 'PushPop.popB_er' depends on axioms: [propext] -/
#guard_msgs in #print axioms PushPop.popB_er

/-- info: 'PushPop.hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.hidden

/-- info: 'PushPop.hidden_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.hidden_packet

/-- info: 'PushPop.shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.shown

/-- info: 'PushPop.only_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.only_top

/-- info: 'PushPop.shown_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.shown_n

/-- info: 'PushPop.hold_hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.hold_hidden

/-- info: 'PushPop.reread' depends on axioms: [propext] -/
#guard_msgs in #print axioms PushPop.reread

/-- info: 'PushPop.inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.inner

/-- info: 'PushPop.reads_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.reads_inner

/-- info: 'PushPop.reads_after_pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.reads_after_pop

/-- info: 'PushPop.repair_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.repair_write

/-- info: 'PushPop.repair_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PushPop.repair_read


/-- info: 'SameCopy.reach_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.reach_lit

/-- info: 'SameCopy.round_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.round_lit

/-- info: 'SameCopy.first_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SameCopy.first_lit

-- OldestFirst: a program that reads the oldest letter of its number (UNIV-P4-FEEDBACK §139)
#audit_clean
  OldestFirst.jl
  OldestFirst.Sy
  OldestFirst.Sy.code
  OldestFirst.Sy.lay
  OldestFirst.Sy.fl
  OldestFirst.Sy.hd
  OldestFirst.Ly
  OldestFirst.Ly.snoc
  OldestFirst.fall_j
  OldestFirst.fall_lay
  OldestFirst.Qu
  OldestFirst.jl_rest
  OldestFirst.Qu.run
  OldestFirst.Qu.down
  OldestFirst.vr
  OldestFirst.read_layer
  OldestFirst.Pass
  OldestFirst.PassL
  OldestFirst.Ly.through
  OldestFirst.qr
  OldestFirst.Wk
  OldestFirst.size
  OldestFirst.foot
  OldestFirst.sends
  OldestFirst.turns
  OldestFirst.leaves
  OldestFirst.enter
  OldestFirst.reads
  OldestFirst.reads_end
  OldestFirst.o
  OldestFirst.pass_o
  OldestFirst.pass_x
  OldestFirst.Qu.start
  OldestFirst.start_reads
  OldestFirst.start_end
  OldestFirst.lw
  OldestFirst.lw_qu
  OldestFirst.lw_word
  OldestFirst.pass_os
  OldestFirst.go
  OldestFirst.line_reads
  OldestFirst.line_end
  OldestFirst.mk
  OldestFirst.split
  OldestFirst.not_hits
  OldestFirst.verdict
  OldestFirst.Line
  OldestFirst.line_stops
  OldestFirst.lw_SK
  OldestFirst.line_SK
  OldestFirst.second_lost

/-- info: 'OldestFirst.Qu.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.Qu.run

/-- info: 'OldestFirst.read_layer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.read_layer

/-- info: 'OldestFirst.Ly.through' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.Ly.through

/-- info: 'OldestFirst.enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.enter

/-- info: 'OldestFirst.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.reads

/-- info: 'OldestFirst.reads_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.reads_end

/-- info: 'OldestFirst.pass_o' depends on axioms: [propext] -/
#guard_msgs in #print axioms OldestFirst.pass_o

/-- info: 'OldestFirst.pass_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.pass_x

/-- info: 'OldestFirst.Qu.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.Qu.start

/-- info: 'OldestFirst.start_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.start_reads

/-- info: 'OldestFirst.start_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.start_end

/-- info: 'OldestFirst.line_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.line_reads

/-- info: 'OldestFirst.line_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.line_end

/-- info: 'OldestFirst.verdict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.verdict

/-- info: 'OldestFirst.line_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.line_stops

/-- info: 'OldestFirst.line_SK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.line_SK

/-- info: 'OldestFirst.second_lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OldestFirst.second_lost

-- ReadReturn: the oldest symbol sends its program to the whole number; a decision by the oldest symbol; letters jl cannot be put on an unknown (UNIV-P4-FEEDBACK §140)
#audit_clean
  ReadReturn.Bp
  ReadReturn.Bp_rule
  ReadReturn.bu
  ReadReturn.star_rule
  ReadReturn.Rn
  ReadReturn.Rn_rule
  ReadReturn.layer_in
  ReadReturn.layer_out
  ReadReturn.layer
  ReadReturn.trans
  ReadReturn.one
  ReadReturn.one_rest
  ReadReturn.read
  ReadReturn.rest_walk
  ReadReturn.layer_rest
  ReadReturn.read_rest
  ReadReturn.syms_old
  ReadReturn.read_syms
  ReadReturn.ret
  ReadReturn.ret_size
  ReadReturn.ms
  ReadReturn.ret_rule
  ReadReturn.turn
  ReadReturn.back
  ReadReturn.read_back
  ReadReturn.read_back_rest
  ReadReturn.back_syms
  ReadReturn.sy
  ReadReturn.Old
  ReadReturn.old_stops
  ReadReturn.sy_SK
  ReadReturn.syms_SK
  ReadReturn.old_SK
  ReadReturn.no_jl
  ReadReturn.walk_j
  ReadReturn.walk_ly
  ReadReturn.nt_app
  ReadReturn.behind_j
  ReadReturn.behind_ly

/-- info: 'ReadReturn.Bp_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.Bp_rule

/-- info: 'ReadReturn.star_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.star_rule

/-- info: 'ReadReturn.layer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.layer

/-- info: 'ReadReturn.read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.read

/-- info: 'ReadReturn.layer_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.layer_rest

/-- info: 'ReadReturn.read_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.read_rest

/-- info: 'ReadReturn.read_syms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.read_syms

/-- info: 'ReadReturn.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.back

/-- info: 'ReadReturn.read_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.read_back

/-- info: 'ReadReturn.read_back_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.read_back_rest

/-- info: 'ReadReturn.back_syms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.back_syms

/-- info: 'ReadReturn.old_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.old_stops

/-- info: 'ReadReturn.old_SK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.old_SK

/-- info: 'ReadReturn.no_jl' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReadReturn.no_jl

/-- info: 'ReadReturn.walk_j' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReadReturn.walk_j

/-- info: 'ReadReturn.behind_j' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.behind_j

/-- info: 'ReadReturn.behind_ly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReadReturn.behind_ly

-- Launch: the program starts its number on a packet from which the top symbol is read; the answer returns to the program; a decision by the top symbol; given words with a true rest (UNIV-P4-FEEDBACK §143)
#audit_clean
  Launch.T3
  Launch.F1
  Launch.F1_pure
  Launch.Z1
  Launch.L1_launch
  Launch.L1_good
  Launch.L1_free
  Launch.bt2
  Launch.pk2
  Launch.F2
  Launch.F2_pure
  Launch.start
  Launch.bottom
  Launch.launch
  Launch.visit
  Launch.read_sym
  Launch.hh
  Launch.tx
  Launch.xi
  Launch.gx
  Launch.xi_rule
  Launch.xi_fall
  Launch.xi_falls
  Launch.nu_xi
  Launch.px
  Launch.push_rule
  Launch.xi_read
  Launch.read_top
  Launch.c0
  Launch.c1
  Launch.codes_size
  Launch.a0
  Launch.a1
  Launch.ret0
  Launch.ret1
  Launch.code
  Launch.ans
  Launch.answer
  Launch.dec
  Launch.dec1
  Launch.dec0_in
  Launch.dec0_out
  Launch.decide1
  Launch.decide0
  Launch.wd
  Launch.nu_wd
  Launch.launch_wd
  Launch.decides
  Launch.Top
  Launch.top_stops
  Launch.wd_SK
  Launch.top_SK
  Launch.lq
  Launch.pi
  Launch.pi_rule
  Launch.pi_falls
  Launch.nu_pi
  Launch.er
  Launch.rest_free
  Launch.pi_call
  Launch.pi_read
  Launch.skip
  Launch.skip_size
  Launch.skip_rule
  Launch.nu_skips
  Launch.skips

/-- info: 'Launch.F1_pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms Launch.F1_pure

/-- info: 'Launch.L1_launch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.L1_launch

/-- info: 'Launch.L1_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.L1_good

/-- info: 'Launch.launch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.launch

/-- info: 'Launch.visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.visit

/-- info: 'Launch.read_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.read_sym

/-- info: 'Launch.push_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.push_rule

/-- info: 'Launch.read_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.read_top

/-- info: 'Launch.answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.answer

/-- info: 'Launch.decide0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.decide0

/-- info: 'Launch.decide1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.decide1

/-- info: 'Launch.launch_wd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.launch_wd

/-- info: 'Launch.decides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.decides

/-- info: 'Launch.top_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.top_stops

/-- info: 'Launch.top_SK' does not depend on any axioms -/
#guard_msgs in #print axioms Launch.top_SK

/-- info: 'Launch.rest_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.rest_free

/-- info: 'Launch.pi_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.pi_read

/-- info: 'Launch.skips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Launch.skips

/-! ## TruePop: a stack written, read and popped by programs (§144) -/

#audit_clean
  TruePop.ph
  TruePop.lam
  TruePop.zl
  TruePop.lam_size
  TruePop.lam_rule
  TruePop.lam_read
  TruePop.rest_rule
  TruePop.ln_lam
  TruePop.nu_lam
  TruePop.pw
  TruePop.push_rule
  TruePop.push_any
  TruePop.hq
  TruePop.pk_hq
  TruePop.Kd
  TruePop.hq_nn
  TruePop.hq_ly
  TruePop.hq_bt
  TruePop.Stk
  TruePop.Stk.visit
  TruePop.Stk.ln
  TruePop.Stk.count
  TruePop.st
  TruePop.stk_st
  TruePop.Stk.top
  TruePop.launchS
  TruePop.Rr
  TruePop.rr_rule
  TruePop.rdt
  TruePop.rdt_rule
  TruePop.read_top
  TruePop.Stk.bare
  TruePop.empty_rule
  TruePop.read_empty
  TruePop.d0
  TruePop.pop_run
  TruePop.sizes
  TruePop.round1
  TruePop.tm
  TruePop.lo
  TruePop.tm_one
  TruePop.pops
  TruePop.first1
  TruePop.t1
  TruePop.m1_reaches
  TruePop.m1_calls
  TruePop.m1_empty
  TruePop.gop
  TruePop.round2
  TruePop.tq
  TruePop.gap2
  TruePop.tq_closed
  TruePop.tq_ge
  TruePop.loop2
  TruePop.still_there
  TruePop.st2
  TruePop.closed2
  TruePop.pure_gop
  TruePop.calls2
  TruePop.times2
  TruePop.er2
  TruePop.m1_reaches.join

/-- info: 'TruePop.lam_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.lam_rule

/-- info: 'TruePop.lam_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.lam_read

/-- info: 'TruePop.rest_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms TruePop.rest_rule

/-- info: 'TruePop.push_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.push_rule

/-- info: 'TruePop.Stk.visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.Stk.visit

/-- info: 'TruePop.Stk.top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.Stk.top

/-- info: 'TruePop.launchS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.launchS

/-- info: 'TruePop.read_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.read_top

/-- info: 'TruePop.pop_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.pop_run

/-- info: 'TruePop.read_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.read_empty

/-- info: 'TruePop.pops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.pops

/-- info: 'TruePop.m1_reaches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.m1_reaches

/-- info: 'TruePop.m1_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.m1_calls

/-- info: 'TruePop.m1_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.m1_empty

/-- info: 'TruePop.round2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.round2

/-- info: 'TruePop.loop2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.loop2

/-- info: 'TruePop.still_there' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.still_there

/-- info: 'TruePop.closed2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.closed2

/-- info: 'TruePop.calls2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.calls2

/-- info: 'TruePop.times2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TruePop.times2

/-- info: 'TruePop.er2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TruePop.er2

-- StackStop: a countdown on the stack of TruePop that stops; the popped letter is gone; what Stk says; other readers (UNIV-P4-FEEDBACK §144, review)
#audit_clean
  StackStop.rx
  StackStop.rx_size
  StackStop.rx_packet
  StackStop.rx_empty
  StackStop.roundx
  StackStop.emptyx
  StackStop.tx
  StackStop.tx_closed
  StackStop.stx
  StackStop.stx_closed
  StackStop.down
  StackStop.stops
  StackStop.plain
  StackStop.exits
  StackStop.Down
  StackStop.down_stops
  StackStop.down_at
  StackStop.st_SK
  StackStop.down_SK
  StackStop.down_oneK
  StackStop.nt_app
  StackStop.nt_two
  StackStop.visit_nt
  StackStop.below
  StackStop.rest_blind
  StackStop.Stk_det
  StackStop.Stk_two
  StackStop.tl
  StackStop.n1
  StackStop.n2
  StackStop.same_codes
  StackStop.hdI
  StackStop.hdI_not
  StackStop.any_hd
  StackStop.run1
  StackStop.run2
  StackStop.told_apart
  StackStop.rp
  StackStop.replace_run
  StackStop.mo
  StackStop.mo_in
  StackStop.wk
  StackStop.mo_out
  StackStop.oldest
  StackStop.nu_st
  StackStop.oldest_st
  StackStop.eps_S
  StackStop.eps_call
  StackStop.eps_reads

/-- info: 'StackStop.rx_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.rx_empty

/-- info: 'StackStop.stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.stops

/-- info: 'StackStop.exits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.exits

/-- info: 'StackStop.down_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.down_at

/-- info: 'StackStop.down_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.down_stops

/-- info: 'StackStop.below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.below

/-- info: 'StackStop.rest_blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.rest_blind

/-- info: 'StackStop.Stk_det' does not depend on any axioms -/
#guard_msgs in #print axioms StackStop.Stk_det

/-- info: 'StackStop.Stk_two' does not depend on any axioms -/
#guard_msgs in #print axioms StackStop.Stk_two

/-- info: 'StackStop.same_codes' does not depend on any axioms -/
#guard_msgs in #print axioms StackStop.same_codes

/-- info: 'StackStop.told_apart' depends on axioms: [propext] -/
#guard_msgs in #print axioms StackStop.told_apart

/-- info: 'StackStop.replace_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.replace_run

/-- info: 'StackStop.oldest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.oldest

/-- info: 'StackStop.oldest_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.oldest_st

/-- info: 'StackStop.eps_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackStop.eps_reads

-- Nesting: of two terms that a program makes from one unknown and puts side by side, the right one contains the left one (UNIV-P4-FEEDBACK §142)
#audit_clean
  Nesting.Part.tr
  Nesting.part_or
  Nesting.Hol
  Nesting.Hol.free
  Nesting.Fit
  Nesting.Fit.of_part
  Nesting.Fit.one
  Nesting.Good
  Nesting.Good.sub
  Nesting.part_cases
  Nesting.Good.app
  Nesting.Good.free
  Nesting.Safe
  Nesting.Inv
  Nesting.decomp
  Nesting.part_on
  Nesting.part_mem
  Nesting.step_on
  Nesting.hdS_on
  Nesting.hnf
  Nesting.st_big
  Nesting.open_up
  Nesting.inv_step
  Nesting.inv_run
  Nesting.good_mark
  Nesting.nest
  Nesting.letter
  Nesting.letter_U
  Nesting.no_lam_again
  Nesting.sz_part
  Nesting.no_lamJ
  Nesting.lamJ_pass
  Nesting.lamJ_write
  Nesting.device
  Nesting.sharp
  Nesting.beside

/-- info: 'Nesting.nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Nesting.nest

/-- info: 'Nesting.letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Nesting.letter

/-- info: 'Nesting.letter_U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Nesting.letter_U

/-- info: 'Nesting.no_lam_again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Nesting.no_lam_again

/-- info: 'Nesting.no_lamJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Nesting.no_lamJ

/-- info: 'Nesting.lamJ_pass' depends on axioms: [propext] -/
#guard_msgs in #print axioms Nesting.lamJ_pass

/-- info: 'Nesting.lamJ_write' depends on axioms: [propext] -/
#guard_msgs in #print axioms Nesting.lamJ_write

/-- info: 'Nesting.sharp' depends on axioms: [propext] -/
#guard_msgs in #print axioms Nesting.sharp

/-- info: 'Nesting.beside' depends on axioms: [propext] -/
#guard_msgs in #print axioms Nesting.beside

-- StackTable: for every stack table with two symbols and one state, a program in the base that runs it; exact: the exit is called iff the table halts (UNIV-P4-FEEDBACK §145, §147)
#audit_clean
  StackTable.B1
  StackTable.FB
  StackTable.d1
  StackTable.bt1
  StackTable.kz
  StackTable.wp
  StackTable.d1_pure
  StackTable.start1
  StackTable.bottom1
  StackTable.hq_bt1
  StackTable.act
  StackTable.de
  StackTable.tb
  StackTable.tb_size
  StackTable.on_empty
  StackTable.on_one
  StackTable.qu
  StackTable.ask
  StackTable.hq_qu
  StackTable.reply
  StackTable.cd
  StackTable.pkt
  StackTable.round_trip
  StackTable.to_base
  StackTable.from_base
  StackTable.to_base_empty
  StackTable.step_at
  StackTable.St
  StackTable.St.push
  StackTable.step
  StackTable.step_empty
  StackTable.put
  StackTable.put_eq
  StackTable.Go
  StackTable.Halts
  StackTable.goes
  StackTable.Go.det
  StackTable.pr
  StackTable.pr_run
  StackTable.pg
  StackTable.simulates
  StackTable.halts
  StackTable.Mach
  StackTable.St.lit
  StackTable.mach_exits
  StackTable.mach_runs
  StackTable.table_stops
  StackTable.table_hits
  StackTable.table_endless
  StackTable.cd_pure
  StackTable.pr_pure
  StackTable.pg_pure
  StackTable.st_pure
  StackTable.mach_pure
  StackTable.sk_of_pure
  StackTable.mach_SK
  StackTable.nK_pure
  StackTable.mach_oneK
  StackTable.wt
  StackTable.cd_size
  StackTable.pr_size
  StackTable.mach_size
  StackTable.pre
  StackTable.calls
  StackTable.halts_calls
  StackTable.er_mach
  StackTable.fm
  StackTable.mu
  StackTable.hm
  StackTable.mu_size
  StackTable.mu_read
  StackTable.mu_write
  StackTable.pmu
  StackTable.mu_push
  StackTable.nu_mu
  StackTable.mu_top
  StackTable.hm_nn
  StackTable.hm_ly
  StackTable.hm_bt
  StackTable.hm_bt1

/-- info: 'StackTable.bottom1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.bottom1

/-- info: 'StackTable.on_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.on_one

/-- info: 'StackTable.reply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.reply

/-- info: 'StackTable.to_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.to_base

/-- info: 'StackTable.from_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.from_base

/-- info: 'StackTable.step_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.step_at

/-- info: 'StackTable.step_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.step_empty

/-- info: 'StackTable.simulates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.simulates

/-- info: 'StackTable.halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.halts

/-- info: 'StackTable.table_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.table_stops

/-- info: 'StackTable.table_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.table_hits

/-- info: 'StackTable.table_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.table_endless

/-- info: 'StackTable.mach_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.mach_size

/-- info: 'StackTable.calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.calls

/-- info: 'StackTable.halts_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.halts_calls

/-- info: 'StackTable.mu_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.mu_read

/-- info: 'StackTable.mu_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.mu_top

/-- info: 'StackTable.hm_ly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.hm_ly

/-- info: 'StackTable.hm_bt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.hm_bt

/-- info: 'StackTable.mach_SK' does not depend on any axioms -/
#guard_msgs in #print axioms StackTable.mach_SK

/-- info: 'StackTable.er_mach' does not depend on any axioms -/
#guard_msgs in #print axioms StackTable.er_mach

/-- info: 'StackTable.hm_bt1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StackTable.hm_bt1

-- TableStrength: how weak the stopping sets of these tables are; a binary number that is halved or lowered by one; a second exit; the calls in the machine itself (UNIV-P4-FEEDBACK §147, review)
#audit_clean
  TableStrength.put_app
  TableStrength.go_below
  TableStrength.go_trans
  TableStrength.go_split
  TableStrength.halts_app
  TableStrength.halts_all
  TableStrength.rule
  TableStrength.halts_one
  TableStrength.go_mem
  TableStrength.less
  TableStrength.no_self
  TableStrength.no_two
  TableStrength.crit
  TableStrength.decH
  TableStrength.four
  TableStrength.halts_supp
  TableStrength.pow
  TableStrength.mem_pow
  TableStrength.unary
  TableStrength.three
  TableStrength.no_parity
  TableStrength.val
  TableStrength.val_app
  TableStrength.step_val
  TableStrength.halve_table
  TableStrength.halve_run
  TableStrength.halve_stops
  TableStrength.halve_round'
  TableStrength.halve_round
  TableStrength.er_on
  TableStrength.er_unlD
  TableStrength.run_erD
  TableStrength.er_pg
  TableStrength.mach_run
  TableStrength.mach_calls
  TableStrength.er_rx
  TableStrength.er_down
  TableStrength.down_run
  TableStrength.down_calls
  TableStrength.two_exits
  TableStrength.none_left

/-- info: 'TableStrength.go_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.go_split

/-- info: 'TableStrength.halts_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.halts_all

/-- info: 'TableStrength.crit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.crit

/-- info: 'TableStrength.decH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.decH

/-- info: 'TableStrength.four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.four

/-- info: 'TableStrength.halts_supp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.halts_supp

/-- info: 'TableStrength.unary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.unary

/-- info: 'TableStrength.three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.three

/-- info: 'TableStrength.no_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.no_parity

/-- info: 'TableStrength.step_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.step_val

/-- info: 'TableStrength.halve_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.halve_table

/-- info: 'TableStrength.halve_round'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.halve_round'

/-- info: 'TableStrength.halve_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.halve_round

/-- info: 'TableStrength.halve_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.halve_run

/-- info: 'TableStrength.halve_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.halve_stops

/-- info: 'TableStrength.two_exits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.two_exits

/-- info: 'TableStrength.none_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.none_left

/-- info: 'TableStrength.run_erD' depends on axioms: [propext] -/
#guard_msgs in #print axioms TableStrength.run_erD

/-- info: 'TableStrength.mach_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms TableStrength.mach_run

/-- info: 'TableStrength.mach_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.mach_calls

/-- info: 'TableStrength.down_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms TableStrength.down_run

/-- info: 'TableStrength.down_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TableStrength.down_calls

-- StateRead: a program carried through a read, with a rest that serves every visitor; stacks of one letter; one decision by a symbol and a state, not shown to chain (UNIV-P4-FEEDBACK §148)
#audit_clean
  StateRead.vq
  StateRead.rq
  StateRead.rq_rule
  StateRead.f2
  StateRead.m2
  StateRead.e2
  StateRead.m2_size
  StateRead.pm2
  StateRead.m2_push
  StateRead.m2_write
  StateRead.m2_read
  StateRead.e2_free
  StateRead.Un
  StateRead.Un.nu
  StateRead.ms
  StateRead.un_ms
  StateRead.Un.top
  StateRead.pop
  StateRead.pop_ms
  StateRead.Each
  StateRead.chain
  StateRead.rs
  StateRead.reads
  StateRead.empty_read
  StateRead.pop_empty
  StateRead.short
  StateRead.Th
  StateRead.enough
  StateRead.fs
  StateRead.sg
  StateRead.es
  StateRead.sg_write
  StateRead.sg_read
  StateRead.L0
  StateRead.ds
  StateRead.state0
  StateRead.state1
  StateRead.sg_top
  StateRead.decide0
  StateRead.decide1
  StateRead.left_nn
  StateRead.left_ly
  StateRead.left_bt
  StateRead.old_code
  StateRead.passes
  StateRead.pures

/-- info: 'StateRead.rq_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.rq_rule

/-- info: 'StateRead.m2_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.m2_push

/-- info: 'StateRead.m2_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.m2_write

/-- info: 'StateRead.m2_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.m2_read

/-- info: 'StateRead.e2_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.e2_free

/-- info: 'StateRead.pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.pop

/-- info: 'StateRead.pop_ms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.pop_ms

/-- info: 'StateRead.chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.chain

/-- info: 'StateRead.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.reads

/-- info: 'StateRead.pop_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.pop_empty

/-- info: 'StateRead.short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.short

/-- info: 'StateRead.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.enough

/-- info: 'StateRead.state0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.state0

/-- info: 'StateRead.state1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.state1

/-- info: 'StateRead.decide0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.decide0

/-- info: 'StateRead.decide1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.decide1

/-- info: 'StateRead.left_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.left_nn

/-- info: 'StateRead.left_bt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.left_bt

/-- info: 'StateRead.old_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.old_code

/-- info: 'StateRead.passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateRead.passes

-- OneStackCollatz: a deterministic machine with finitely many states and one stack does not write, for every number, the parities of the Collatz map up to 1; binary digits in either order, and unary (UNIV-P4-FEEDBACK §151, review)
#audit_clean
  OneStackCollatz.T
  OneStackCollatz.it
  OneStackCollatz.od
  OneStackCollatz.T_add
  OneStackCollatz.it_add
  OneStackCollatz.od_add
  OneStackCollatz.affine
  OneStackCollatz.three_odd
  OneStackCollatz.affine_top
  OneStackCollatz.od_low
  OneStackCollatz.odd_mul
  OneStackCollatz.mod_two_mul
  OneStackCollatz.plt
  OneStackCollatz.par_beq
  OneStackCollatz.mod_of_par
  OneStackCollatz.par_inj
  OneStackCollatz.T_half
  OneStackCollatz.it_big
  OneStackCollatz.not_one
  OneStackCollatz.it_zero
  OneStackCollatz.od_zero
  OneStackCollatz.some_od
  OneStackCollatz.three_inj
  OneStackCollatz.pow_split
  OneStackCollatz.vl
  OneStackCollatz.bit_val
  OneStackCollatz.low
  OneStackCollatz.vl_low
  OneStackCollatz.Dig
  OneStackCollatz.dig_pos
  OneStackCollatz.digits
  OneStackCollatz.Mac
  OneStackCollatz.Mac.run
  OneStackCollatz.Mac.Tells
  OneStackCollatz.Mac.run_add
  OneStackCollatz.Mac.keeps
  OneStackCollatz.Mac.split
  OneStackCollatz.Mac.Early
  OneStackCollatz.Mac.Until
  OneStackCollatz.Mac.Until.early
  OneStackCollatz.R
  OneStackCollatz.R_val
  OneStackCollatz.dig_app
  OneStackCollatz.Mac.Does
  OneStackCollatz.Mac.At
  OneStackCollatz.falls
  OneStackCollatz.after
  OneStackCollatz.lin
  OneStackCollatz.same
  OneStackCollatz.pigeon
  OneStackCollatz.pick
  OneStackCollatz.no_early
  OneStackCollatz.no_until_one
  OneStackCollatz.no_one_stack
  OneStackCollatz.no_one_stack'
  OneStackCollatz.late
  OneStackCollatz.rep
  OneStackCollatz.no_unary
  OneStackCollatz.no_high
  OneStackCollatz.tab
  OneStackCollatz.tab_go
  OneStackCollatz.no_table

/-- info: 'OneStackCollatz.affine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.affine

/-- info: 'OneStackCollatz.par_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.par_inj

/-- info: 'OneStackCollatz.some_od' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.some_od

/-- info: 'OneStackCollatz.Mac.split' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneStackCollatz.Mac.split

/-- info: 'OneStackCollatz.falls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.falls

/-- info: 'OneStackCollatz.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.same

/-- info: 'OneStackCollatz.pigeon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.pigeon

/-- info: 'OneStackCollatz.it_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.it_big

/-- info: 'OneStackCollatz.not_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.not_one

/-- info: 'OneStackCollatz.no_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.no_early

/-- info: 'OneStackCollatz.no_until_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.no_until_one

/-- info: 'OneStackCollatz.no_one_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.no_one_stack

/-- info: 'OneStackCollatz.no_one_stack'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.no_one_stack'

/-- info: 'OneStackCollatz.late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.late

/-- info: 'OneStackCollatz.no_unary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.no_unary

/-- info: 'OneStackCollatz.no_high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.no_high

/-- info: 'OneStackCollatz.tab_go' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneStackCollatz.tab_go

/-- info: 'OneStackCollatz.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.no_table

/-- info: 'OneStackCollatz.digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStackCollatz.digits

-- MuPair: the rest of a read of mu is a pair, sorted by the kind of the visitor: the stack less one letter, and any store that the visitor brought (UNIV-P4-FEEDBACK §151, §152)
#audit_clean
  MuPair.pr
  MuPair.first
  MuPair.first_ly
  MuPair.first_bt
  MuPair.first_bt1
  MuPair.second
  MuPair.second_vq
  MuPair.brought
  MuPair.pair_top
  MuPair.pair_run
  MuPair.both
  MuPair.mus
  MuPair.nu_mus
  MuPair.two_stores
  MuPair.po
  MuPair.older

/-- info: 'MuPair.first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.first

/-- info: 'MuPair.first_ly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.first_ly

/-- info: 'MuPair.first_bt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.first_bt

/-- info: 'MuPair.first_bt1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.first_bt1

/-- info: 'MuPair.second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.second

/-- info: 'MuPair.second_vq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.second_vq

/-- info: 'MuPair.brought' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.brought

/-- info: 'MuPair.pair_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.pair_top

/-- info: 'MuPair.pair_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.pair_run

/-- info: 'MuPair.both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.both

/-- info: 'MuPair.nu_mus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.nu_mus

/-- info: 'MuPair.two_stores' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.two_stores

/-- info: 'MuPair.older' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MuPair.older

-- FirstReader: a launched reader that calls its first argument; automata with two states on a stack, with a verdict; either store of a pair is popped and the other kept (UNIV-P4-FEEDBACK §155)
#audit_clean
  FirstReader.vb
  FirstReader.v0
  FirstReader.fin
  FirstReader.l0
  FirstReader.PQ
  FirstReader.LQ
  FirstReader.LQ_size
  FirstReader.hl
  FirstReader.re
  FirstReader.launch0
  FirstReader.read0
  FirstReader.empty0
  FirstReader.rest
  FirstReader.Pk
  FirstReader.pk_nn
  FirstReader.pk_ly
  FirstReader.pk_bt
  FirstReader.pk_bt1
  FirstReader.pk_qu
  FirstReader.pk_vb
  FirstReader.picks0
  FirstReader.Pk.kd
  FirstReader.Pk.hold
  FirstReader.Ms
  FirstReader.ms_mus
  FirstReader.Ms.count
  FirstReader.Ms.visit
  FirstReader.Ms.bare
  FirstReader.Ms.trip
  FirstReader.Ms.top
  FirstReader.pop
  FirstReader.pop_empty
  FirstReader.Fs
  FirstReader.report
  FirstReader.answer
  FirstReader.cl
  FirstReader.call
  FirstReader.ta
  FirstReader.ta_act
  FirstReader.go
  FirstReader.round
  FirstReader.rounds
  FirstReader.tm
  FirstReader.runs_to
  FirstReader.g0
  FirstReader.machine
  FirstReader.machine_steps
  FirstReader.calls
  FirstReader.calls_all
  FirstReader.wr
  FirstReader.lw
  FirstReader.wr_rule
  FirstReader.lw_rule
  FirstReader.fall_lw
  FirstReader.nu_wr
  FirstReader.jp
  FirstReader.jp_size
  FirstReader.jump
  FirstReader.ends
  FirstReader.ends_run
  FirstReader.gv
  FirstReader.Aut
  FirstReader.told
  FirstReader.told_steps
  FirstReader.stops_if
  FirstReader.go_not
  FirstReader.Par
  FirstReader.par_stops
  FirstReader.par_closed
  FirstReader.wd
  FirstReader.goes
  FirstReader.wd_run
  FirstReader.word_stops
  FirstReader.vk
  FirstReader.lk
  FirstReader.v2
  FirstReader.l2
  FirstReader.pair_sizes
  FirstReader.zD
  FirstReader.launchk
  FirstReader.readk
  FirstReader.keptD
  FirstReader.readD
  FirstReader.launch2
  FirstReader.read2
  FirstReader.pair2
  FirstReader.keptY
  FirstReader.rest1
  FirstReader.at_letter
  FirstReader.pop_first
  FirstReader.pop_second

/-- info: 'FirstReader.launch0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.launch0

/-- info: 'FirstReader.picks0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.picks0

/-- info: 'FirstReader.read0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.read0

/-- info: 'FirstReader.rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.rest

/-- info: 'FirstReader.Pk.kd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.Pk.kd

/-- info: 'FirstReader.Pk.hold' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstReader.Pk.hold

/-- info: 'FirstReader.Ms.visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.Ms.visit

/-- info: 'FirstReader.pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.pop

/-- info: 'FirstReader.pop_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.pop_empty

/-- info: 'FirstReader.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.call

/-- info: 'FirstReader.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.round

/-- info: 'FirstReader.rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.rounds

/-- info: 'FirstReader.runs_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.runs_to

/-- info: 'FirstReader.machine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.machine

/-- info: 'FirstReader.machine_steps' does not depend on any axioms -/
#guard_msgs in #print axioms FirstReader.machine_steps

/-- info: 'FirstReader.calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.calls

/-- info: 'FirstReader.calls_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.calls_all

/-- info: 'FirstReader.jump' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.jump

/-- info: 'FirstReader.told' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.told

/-- info: 'FirstReader.told_steps' does not depend on any axioms -/
#guard_msgs in #print axioms FirstReader.told_steps

/-- info: 'FirstReader.par_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.par_stops

/-- info: 'FirstReader.par_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.par_closed

/-- info: 'FirstReader.word_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.word_stops

/-- info: 'FirstReader.keptD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.keptD

/-- info: 'FirstReader.readD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.readD

/-- info: 'FirstReader.keptY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.keptY

/-- info: 'FirstReader.rest1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.rest1

/-- info: 'FirstReader.pop_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.pop_first

/-- info: 'FirstReader.pop_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstReader.pop_second

-- LastingPair: a pair of stores that lasts over any number of pops of the first, for a nonempty second store (UNIV-P4-FEEDBACK §156)
#audit_clean
  LastingPair.cv
  LastingPair.wk
  LastingPair.ck
  LastingPair.pre
  LastingPair.Qr
  LastingPair.qq
  LastingPair.rebuild
  LastingPair.ck_launch
  LastingPair.ck_read
  LastingPair.cv_picks
  LastingPair.pre_launch
  LastingPair.first_all
  LastingPair.second_a
  LastingPair.second_b
  LastingPair.hl_second
  LastingPair.Pair
  LastingPair.Pair.hl
  LastingPair.Pair.qa
  LastingPair.Pair.qb
  LastingPair.r1
  LastingPair.r2
  LastingPair.rs
  LastingPair.r1_size
  LastingPair.rounds_size
  LastingPair.taken
  LastingPair.after
  LastingPair.round1
  LastingPair.round2
  LastingPair.ln_all
  LastingPair.later
  LastingPair.rounds
  LastingPair.mus_add
  LastingPair.rounds_lit
  LastingPair.packet_loses
  LastingPair.packet_gives
  LastingPair.packet_real
  LastingPair.empty_second

/-- info: 'LastingPair.rebuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.rebuild

/-- info: 'LastingPair.ck_launch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.ck_launch

/-- info: 'LastingPair.ck_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.ck_read

/-- info: 'LastingPair.pre_launch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.pre_launch

/-- info: 'LastingPair.first_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.first_all

/-- info: 'LastingPair.second_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.second_a

/-- info: 'LastingPair.second_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.second_b

/-- info: 'LastingPair.Pair.qa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.Pair.qa

/-- info: 'LastingPair.Pair.qb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.Pair.qb

/-- info: 'LastingPair.round1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.round1

/-- info: 'LastingPair.round2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.round2

/-- info: 'LastingPair.rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.rounds

/-- info: 'LastingPair.rounds_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.rounds_lit

/-- info: 'LastingPair.rounds_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.rounds_size

/-- info: 'LastingPair.packet_loses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.packet_loses

/-- info: 'LastingPair.empty_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.empty_second

/-- info: 'LastingPair.packet_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LastingPair.packet_real

-- StateCounter: one counter with two states that also writes, one program in the base, with its calls (UNIV-P4-FEEDBACK §155)
#audit_clean
  StateCounter.pus
  StateCounter.pus_run
  StateCounter.nx
  StateCounter.tw
  StateCounter.tw_act
  StateCounter.tw_zero
  StateCounter.round_w
  StateCounter.Goes
  StateCounter.runs
  StateCounter.exits
  StateCounter.calls
  StateCounter.pus_pure
  StateCounter.nx_pure
  StateCounter.er_tw
  StateCounter.er_start
  StateCounter.exit_calls
  StateCounter.goes_down
  StateCounter.machine_calls

/-- info: 'StateCounter.round_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateCounter.round_w

/-- info: 'StateCounter.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateCounter.runs

/-- info: 'StateCounter.exits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateCounter.exits

/-- info: 'StateCounter.calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateCounter.calls

/-- info: 'StateCounter.exit_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateCounter.exit_calls

/-- info: 'StateCounter.machine_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StateCounter.machine_calls

-- EndOfPass: the end of a pass when the first store is empty, the exchange of the stores, cells on the second side (UNIV-P4-FEEDBACK §158, §160)
#audit_clean
  EndOfPass.ce
  EndOfPass.ce_size
  EndOfPass.at_base
  EndOfPass.enter
  EndOfPass.back_a
  EndOfPass.back_b
  EndOfPass.end_pass
  EndOfPass.end_pair
  EndOfPass.end_pair2
  EndOfPass.end_read
  EndOfPass.end_empty
  EndOfPass.rs_last
  EndOfPass.pass
  EndOfPass.rs_add
  EndOfPass.pass_upto
  EndOfPass.swap_second
  EndOfPass.Pair.swap
  EndOfPass.ex
  EndOfPass.exchange
  EndOfPass.cell
  EndOfPass.put
  EndOfPass.cz
  EndOfPass.put_rule
  EndOfPass.cell_first
  EndOfPass.cell_second
  EndOfPass.cell_hides
  EndOfPass.cz_first
  EndOfPass.cz_second
  EndOfPass.cz_rest

/-- info: 'EndOfPass.end_pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.end_pass

/-- info: 'EndOfPass.end_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.end_pair

/-- info: 'EndOfPass.end_pair2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.end_pair2

/-- info: 'EndOfPass.end_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.end_empty

/-- info: 'EndOfPass.pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.pass

/-- info: 'EndOfPass.exchange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.exchange

/-- info: 'EndOfPass.cell_hides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.cell_hides

/-- info: 'EndOfPass.cz_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.cz_second

/-- info: 'EndOfPass.cz_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.cz_rest

/-- info: 'EndOfPass.pass_upto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EndOfPass.pass_upto

-- CarriedNumber: a visitor that carries the number of counting shells (UNIV-P4-FEEDBACK §162)
#audit_clean
  CarriedNumber.vn
  CarriedNumber.pn
  CarriedNumber.rv
  CarriedNumber.gl
  CarriedNumber.jo
  CarriedNumber.Q3
  CarriedNumber.sh1
  CarriedNumber.sh0
  CarriedNumber.uz
  CarriedNumber.ul
  CarriedNumber.ul_closed
  CarriedNumber.pn_launch
  CarriedNumber.gl_launch
  CarriedNumber.made
  CarriedNumber.vn_read
  CarriedNumber.sh1_first
  CarriedNumber.sh0_first
  CarriedNumber.sh1_rule
  CarriedNumber.sh0_rule
  CarriedNumber.hl_rv
  CarriedNumber.up
  CarriedNumber.ul_rule
  CarriedNumber.Num
  CarriedNumber.Num.is_zero
  CarriedNumber.Num.pop
  CarriedNumber.Shells
  CarriedNumber.ones
  CarriedNumber.steps
  CarriedNumber.carry
  CarriedNumber.carried
  CarriedNumber.popped
  CarriedNumber.num_size
  CarriedNumber.num_unique

/-- info: 'CarriedNumber.sh1_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CarriedNumber.sh1_rule

/-- info: 'CarriedNumber.sh0_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CarriedNumber.sh0_rule

/-- info: 'CarriedNumber.Num.pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CarriedNumber.Num.pop

/-- info: 'CarriedNumber.carried' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CarriedNumber.carried

/-- info: 'CarriedNumber.popped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CarriedNumber.popped

/-- info: 'CarriedNumber.num_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CarriedNumber.num_unique

-- ReusedLoop: one written program takes the letters off the first store and keeps the second (UNIV-P4-FEEDBACK §163)
#audit_clean
  ReusedLoop.zv
  ReusedLoop.qf
  ReusedLoop.rd
  ReusedLoop.cl
  ReusedLoop.cl_closed
  ReusedLoop.oo
  ReusedLoop.nw
  ReusedLoop.Lp
  ReusedLoop.start
  ReusedLoop.call
  ReusedLoop.go_hl
  ReusedLoop.go_nw
  ReusedLoop.holder
  ReusedLoop.back
  ReusedLoop.nw_second
  ReusedLoop.again
  ReusedLoop.leave
  ReusedLoop.gx
  ReusedLoop.fx
  ReusedLoop.Lp.go
  ReusedLoop.Lp.first
  ReusedLoop.Lp.second
  ReusedLoop.Lp.down
  ReusedLoop.round
  ReusedLoop.finish
  ReusedLoop.deliver
  ReusedLoop.cy
  ReusedLoop.tl
  ReusedLoop.tl_later
  ReusedLoop.tl_start
  ReusedLoop.sd
  ReusedLoop.in_front
  ReusedLoop.runs
  ReusedLoop.Start
  ReusedLoop.loop
  ReusedLoop.runs_lab
  ReusedLoop.loop_calls
  ReusedLoop.calls_all
  ReusedLoop.mus_size
  ReusedLoop.mus_pure
  ReusedLoop.start_closed
  ReusedLoop.called
  ReusedLoop.called_start
  ReusedLoop.called_lit
  ReusedLoop.Lp.pair
  ReusedLoop.mus_inj
  ReusedLoop.same_end
  ReusedLoop.two
  ReusedLoop.two_on
  ReusedLoop.two_K
  ReusedLoop.reads_letter
  ReusedLoop.reads_base
  ReusedLoop.pair_unique
  ReusedLoop.ms_notSX
  ReusedLoop.ms_unique2
  ReusedLoop.ms_unique
  ReusedLoop.then_table
  ReusedLoop.bare_runs
  ReusedLoop.bare_loop

/-- info: 'ReusedLoop.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.round

/-- info: 'ReusedLoop.finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.finish

/-- info: 'ReusedLoop.leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.leave

/-- info: 'ReusedLoop.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.runs

/-- info: 'ReusedLoop.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.loop

/-- info: 'ReusedLoop.loop_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.loop_calls

/-- info: 'ReusedLoop.calls_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.calls_all

/-- info: 'ReusedLoop.start_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.start_closed

/-- info: 'ReusedLoop.called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.called

/-- info: 'ReusedLoop.called_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.called_start

/-- info: 'ReusedLoop.called_lit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.called_lit

/-- info: 'ReusedLoop.pair_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.pair_unique

/-- info: 'ReusedLoop.ms_unique2' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReusedLoop.ms_unique2

/-- info: 'ReusedLoop.ms_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReusedLoop.ms_unique

/-- info: 'ReusedLoop.then_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.then_table

/-- info: 'ReusedLoop.bare_loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReusedLoop.bare_loop

-- TwoStateLoop: the loop with one written program and two states in turn (UNIV-P4-FEEDBACK §165)
#audit_clean
  TwoStateLoop.cq
  TwoStateLoop.q0
  TwoStateLoop.p1
  TwoStateLoop.prog
  TwoStateLoop.prog_closed
  TwoStateLoop.vw
  TwoStateLoop.vis
  TwoStateLoop.state0
  TwoStateLoop.state1
  TwoStateLoop.leave
  TwoStateLoop.Sh
  TwoStateLoop.Sh.hl
  TwoStateLoop.sh
  TwoStateLoop.Thru
  TwoStateLoop.thru_ck
  TwoStateLoop.thru_F1
  TwoStateLoop.Sh.sh
  TwoStateLoop.held0
  TwoStateLoop.pre_second
  TwoStateLoop.taken
  TwoStateLoop.pop0
  TwoStateLoop.sh1
  TwoStateLoop.pop1
  TwoStateLoop.empty0
  TwoStateLoop.empty1
  TwoStateLoop.run_trans
  TwoStateLoop.Lab
  TwoStateLoop.Lab.call
  TwoStateLoop.cnt
  TwoStateLoop.round
  TwoStateLoop.empty
  TwoStateLoop.front
  TwoStateLoop.nth
  TwoStateLoop.tot
  TwoStateLoop.rounds
  TwoStateLoop.finish
  TwoStateLoop.Start
  TwoStateLoop.first_call
  TwoStateLoop.whole
  TwoStateLoop.nth_mod
  TwoStateLoop.tot_zero
  TwoStateLoop.tot_eq
  TwoStateLoop.Lab.self
  TwoStateLoop.Lab.lab
  TwoStateLoop.after_rounds
  TwoStateLoop.loop
  TwoStateLoop.calls
  TwoStateLoop.calls0
  TwoStateLoop.calls1
  TwoStateLoop.calls_all
  TwoStateLoop.called
  TwoStateLoop.vis_ne
  TwoStateLoop.one_state
  TwoStateLoop.er_mus
  TwoStateLoop.er_start
  TwoStateLoop.exit_one
  TwoStateLoop.exit_all
  TwoStateLoop.start_closed

/-- info: 'TwoStateLoop.leave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.leave

/-- info: 'TwoStateLoop.thru_ck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.thru_ck

/-- info: 'TwoStateLoop.thru_F1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.thru_F1

/-- info: 'TwoStateLoop.pop0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.pop0

/-- info: 'TwoStateLoop.pop1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.pop1

/-- info: 'TwoStateLoop.empty0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.empty0

/-- info: 'TwoStateLoop.empty1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.empty1

/-- info: 'TwoStateLoop.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.round

/-- info: 'TwoStateLoop.rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.rounds

/-- info: 'TwoStateLoop.finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.finish

/-- info: 'TwoStateLoop.after_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.after_rounds

/-- info: 'TwoStateLoop.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.loop

/-- info: 'TwoStateLoop.calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.calls

/-- info: 'TwoStateLoop.calls0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.calls0

/-- info: 'TwoStateLoop.calls1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.calls1

/-- info: 'TwoStateLoop.calls_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.calls_all

/-- info: 'TwoStateLoop.called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.called

/-- info: 'TwoStateLoop.one_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.one_state

/-- info: 'TwoStateLoop.exit_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStateLoop.exit_one

/-- info: 'TwoStateLoop.exit_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.exit_all

/-- info: 'TwoStateLoop.start_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStateLoop.start_closed

-- Subtract: one number is a program that runs on the other; subtraction and comparison in one run (UNIV-P4-FEEDBACK §172)
#audit_clean
  Subtract.rho
  Subtract.nu
  Subtract.nu_size
  Subtract.nus
  Subtract.read
  Subtract.letter
  Subtract.nu_pop
  Subtract.put
  Subtract.put_rule
  Subtract.put_closed
  Subtract.nus_closed
  Subtract.put_nus
  Subtract.nu_inj
  Subtract.nus_unique
  Subtract.nus_inj
  Subtract.puts
  Subtract.puts_rule
  Subtract.subs
  Subtract.subs1
  Subtract.st
  Subtract.se
  Subtract.subs0
  Subtract.nus_add
  Subtract.compare
  Subtract.compare_ms
  Subtract.lit
  Subtract.shape
  Subtract.handed
  Subtract.apart
  Subtract.verdict
  Subtract.sb
  Subtract.sb_hdS
  Subtract.sb_step
  Subtract.sb_hd
  Subtract.sb_nus
  Subtract.sb_mus
  Subtract.first
  Subtract.both
  Subtract.st_values
  Subtract.se_values

/-- info: 'Subtract.read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.read

/-- info: 'Subtract.letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.letter

/-- info: 'Subtract.nu_pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.nu_pop

/-- info: 'Subtract.put_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.put_rule

/-- info: 'Subtract.nus_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms Subtract.nus_unique

/-- info: 'Subtract.nus_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms Subtract.nus_inj

/-- info: 'Subtract.subs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.subs

/-- info: 'Subtract.subs1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.subs1

/-- info: 'Subtract.compare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.compare

/-- info: 'Subtract.verdict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.verdict

/-- info: 'Subtract.first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.first

/-- info: 'Subtract.compare_ms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.compare_ms

/-- info: 'Subtract.handed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.handed

/-- info: 'Subtract.both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.both

/-- info: 'Subtract.puts_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Subtract.puts_rule

-- CounterTransfer: the transfer loop, with the calls in their order and the exact count (UNIV-P4-FEEDBACK §174, §175)
#audit_clean
  CounterTransfer.bt
  CounterTransfer.en
  CounterTransfer.m1
  CounterTransfer.bv
  CounterTransfer.b1
  CounterTransfer.pq
  CounterTransfer.pgm
  CounterTransfer.op
  CounterTransfer.qf
  CounterTransfer.rnd
  CounterTransfer.lu
  CounterTransfer.cb
  CounterTransfer.dt
  CounterTransfer.pt
  CounterTransfer.vw
  CounterTransfer.ut
  CounterTransfer.closed
  CounterTransfer.load0
  CounterTransfer.pk_bv
  CounterTransfer.pk_b1
  CounterTransfer.again1
  CounterTransfer.report1
  CounterTransfer.open_all
  CounterTransfer.answer
  CounterTransfer.led_hl
  CounterTransfer.led_ut
  CounterTransfer.en_rule
  CounterTransfer.put_unit
  CounterTransfer.Passes
  CounterTransfer.passes_lu
  CounterTransfer.passes_bt
  CounterTransfer.at_unit
  CounterTransfer.Side
  CounterTransfer.Pr
  CounterTransfer.ld
  CounterTransfer.pf
  CounterTransfer.side_hl
  CounterTransfer.side_ut
  CounterTransfer.Pr.side
  CounterTransfer.there
  CounterTransfer.fetch
  CounterTransfer.opens
  CounterTransfer.down
  CounterTransfer.off
  CounterTransfer.round
  CounterTransfer.finish
  CounterTransfer.Sys
  CounterTransfer.Sys.to
  CounterTransfer.Sys.pre
  CounterTransfer.Sys.unit
  CounterTransfer.Sys.walk
  CounterTransfer.A
  CounterTransfer.nu_A
  CounterTransfer.B
  CounterTransfer.Sys.walkB
  CounterTransfer.Start
  CounterTransfer.te
  CounterTransfer.te_later
  CounterTransfer.Sys.transfer
  CounterTransfer.Sys.to_call
  CounterTransfer.word
  CounterTransfer.steps
  CounterTransfer.rep_true
  CounterTransfer.Sys.run
  CounterTransfer.sys_pure
  CounterTransfer.loop
  CounterTransfer.Tr
  CounterTransfer.Tr.pre
  CounterTransfer.Tr.trans
  CounterTransfer.sys_marks
  CounterTransfer.calls
  CounterTransfer.at_call
  CounterTransfer.at_empty
  CounterTransfer.units
  CounterTransfer.hdm
  CounterTransfer.hdm_on
  CounterTransfer.hdm_S
  CounterTransfer.on_inj
  CounterTransfer.Tr.only
  CounterTransfer.before
  CounterTransfer.calls_before
  CounterTransfer.B_en
  CounterTransfer.more
  CounterTransfer.er_on
  CounterTransfer.cb_pure
  CounterTransfer.pt_pure
  CounterTransfer.erase
  CounterTransfer.er_A
  CounterTransfer.er_B
  CounterTransfer.er_start
  CounterTransfer.same_run
  CounterTransfer.count_word
  CounterTransfer.Run.then
  CounterTransfer.one
  CounterTransfer.sys_C
  CounterTransfer.sys_P
  CounterTransfer.calls_C
  CounterTransfer.calls_P
  CounterTransfer.calls_all
  CounterTransfer.pr_unique
  CounterTransfer.units_unique
  CounterTransfer.cn
  CounterTransfer.Pn
  CounterTransfer.Pn.side
  CounterTransfer.Pn.walk
  CounterTransfer.no_units
  CounterTransfer.control
  CounterTransfer.B_pure
  CounterTransfer.start_pure
  CounterTransfer.B_size
  CounterTransfer.start_size

/-- info: 'CounterTransfer.open_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms CounterTransfer.open_all

/-- info: 'CounterTransfer.opens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.opens

/-- info: 'CounterTransfer.fetch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.fetch

/-- info: 'CounterTransfer.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.round

/-- info: 'CounterTransfer.finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.finish

/-- info: 'CounterTransfer.passes_lu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.passes_lu

/-- info: 'CounterTransfer.passes_bt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.passes_bt

/-- info: 'CounterTransfer.at_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.at_unit

/-- info: 'CounterTransfer.put_unit' depends on axioms: [propext] -/
#guard_msgs in #print axioms CounterTransfer.put_unit

/-- info: 'CounterTransfer.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.loop

/-- info: 'CounterTransfer.calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.calls

/-- info: 'CounterTransfer.at_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.at_empty

/-- info: 'CounterTransfer.units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.units

/-- info: 'CounterTransfer.Tr.only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.Tr.only

/-- info: 'CounterTransfer.units_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.units_unique

/-- info: 'CounterTransfer.calls_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.calls_C

/-- info: 'CounterTransfer.calls_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.calls_P

/-- info: 'CounterTransfer.calls_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.calls_all

/-- info: 'CounterTransfer.control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.control

/-- info: 'CounterTransfer.at_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.at_call

/-- info: 'CounterTransfer.same_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms CounterTransfer.same_run

/-- info: 'CounterTransfer.calls_before' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.calls_before

/-- info: 'CounterTransfer.more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.more

/-- info: 'CounterTransfer.pr_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms CounterTransfer.pr_unique

/-- info: 'CounterTransfer.closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms CounterTransfer.closed

/-- info: 'CounterTransfer.start_pure' does not depend on any axioms -/
#guard_msgs in #print axioms CounterTransfer.start_pure

/-- info: 'CounterTransfer.start_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CounterTransfer.start_size

-- TakeUnits: units taken one by one from a given store, each time with a new visitor (UNIV-P4-FEEDBACK §175)
#audit_clean
  TakeUnits.vt
  TakeUnits.bb
  TakeUnits.tk
  TakeUnits.kc
  TakeUnits.tp
  TakeUnits.read
  TakeUnits.pop
  TakeUnits.first
  TakeUnits.take
  TakeUnits.take_once
  TakeUnits.take_call
  TakeUnits.take_kc
  TakeUnits.Un
  TakeUnits.tps
  TakeUnits.takes
  TakeUnits.un_more
  TakeUnits.put_kc
  TakeUnits.sizes
  TakeUnits.tps_size
  TakeUnits.un_unique

/-- info: 'TakeUnits.pop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.pop

/-- info: 'TakeUnits.first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.first

/-- info: 'TakeUnits.take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.take

/-- info: 'TakeUnits.take_kc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.take_kc

/-- info: 'TakeUnits.takes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.takes

/-- info: 'TakeUnits.take_once' depends on axioms: [propext] -/
#guard_msgs in #print axioms TakeUnits.take_once

/-- info: 'TakeUnits.un_more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.un_more

/-- info: 'TakeUnits.un_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.un_unique

/-- info: 'TakeUnits.put_kc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.put_kc

/-- info: 'TakeUnits.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TakeUnits.sizes

-- PausedCounter: a unit that hands its paused rest to the visitor; towers cancel; a program of layers walks a tower; take and add in any order; the walk on en with a state; the loop with the program at the bottom; the countdown (UNIV-P4-FEEDBACK §179, §180, §181, §183, §192, §208)
#audit_clean
  PausedCounter.un
  PausedCounter.tw
  PausedCounter.st
  PausedCounter.sg
  PausedCounter.fire
  PausedCounter.resume
  PausedCounter.cancel_in
  PausedCounter.cancel_step
  PausedCounter.cancel_out
  PausedCounter.walk_first
  PausedCounter.walk_next
  PausedCounter.sg_rule
  PausedCounter.cancel_run
  PausedCounter.cancel
  PausedCounter.first_at
  PausedCounter.cancel_first
  PausedCounter.er_tw
  PausedCounter.cancel_image
  PausedCounter.run_apps
  PausedCounter.Sy
  PausedCounter.Sy.to
  PausedCounter.Sy.over
  PausedCounter.Sy.start
  PausedCounter.Sy.step
  PausedCounter.Sy.run
  PausedCounter.Sy.walk
  PausedCounter.Sy.at_call
  PausedCounter.sy_marks
  PausedCounter.sy_pure
  PausedCounter.walk
  PausedCounter.walk_pure
  PausedCounter.walk_all
  PausedCounter.at_call
  PausedCounter.at_call_pure
  PausedCounter.closed
  PausedCounter.sizes
  PausedCounter.Num
  PausedCounter.fire_zero_run
  PausedCounter.fire_succ_run
  PausedCounter.fire_zero
  PausedCounter.fire_succ
  PausedCounter.Op
  PausedCounter.prog
  PausedCounter.add_rule
  PausedCounter.take_zero
  PausedCounter.take_succ
  PausedCounter.out
  PausedCounter.Ends
  PausedCounter.Ends.pre
  PausedCounter.any_order_run
  PausedCounter.any_order
  PausedCounter.any_order_first
  PausedCounter.er_prog
  PausedCounter.Num.er
  PausedCounter.any_order_image
  PausedCounter.jk
  PausedCounter.en_state_run
  PausedCounter.cv_run
  PausedCounter.en_state
  PausedCounter.cv_resumes
  PausedCounter.B_add
  PausedCounter.Sy.unit
  PausedCounter.Sy.baked
  PausedCounter.Sy.baked_at
  PausedCounter.baked
  PausedCounter.baked_pure
  PausedCounter.baked_at
  PausedCounter.Num.inv
  PausedCounter.Num.sz_le
  PausedCounter.un_hand
  PausedCounter.Num.not_sss
  PausedCounter.Num.unique
  PausedCounter.Num.two_counts
  PausedCounter.walk_all_lt
  PausedCounter.baked_all
  PausedCounter.cancel_image_pure
  PausedCounter.any_order_image_pure
  PausedCounter.wv
  PausedCounter.zt
  PausedCounter.ct
  PausedCounter.vt
  PausedCounter.ct_succ
  PausedCounter.wv_rule
  PausedCounter.wrap_rule
  PausedCounter.ct_fire_run
  PausedCounter.ct_fire
  PausedCounter.round_rule
  PausedCounter.round_run
  PausedCounter.round
  PausedCounter.lst
  PausedCounter.lst_eq
  PausedCounter.Sy.loop
  PausedCounter.loop
  PausedCounter.loop_pure
  PausedCounter.loop_endless
  PausedCounter.loop_never
  PausedCounter.wv_pure
  PausedCounter.zt_pure
  PausedCounter.loop_same
  PausedCounter.loop_closed
  PausedCounter.round_parts
  PausedCounter.loop_at
  PausedCounter.ct_size
  PausedCounter.ct_marks
  PausedCounter.uz
  PausedCounter.tz
  PausedCounter.zc
  PausedCounter.vz
  PausedCounter.uz_rule
  PausedCounter.uz_calls_gen
  PausedCounter.ssw_applies
  PausedCounter.uz_calls
  PausedCounter.zc_rule
  PausedCounter.tz_handle
  PausedCounter.cd_first
  PausedCounter.cd_step
  PausedCounter.cd_last
  PausedCounter.Sy.cd_at
  PausedCounter.Sy.cd
  PausedCounter.countdown
  PausedCounter.countdown_at
  PausedCounter.countdown_all
  PausedCounter.countdown_pure
  PausedCounter.zc_pure
  PausedCounter.er_tz
  PausedCounter.countdown_same
  PausedCounter.tz_marks
  PausedCounter.countdown_closed
  PausedCounter.countdown_at_all
  PausedCounter.countdown_all_gen
  PausedCounter.countdown_no_more
  PausedCounter.countdown_at_pure

/-- info: 'PausedCounter.fire' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.fire

/-- info: 'PausedCounter.resume' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.resume

/-- info: 'PausedCounter.cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.cancel

/-- info: 'PausedCounter.cancel_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.cancel_first

/-- info: 'PausedCounter.cancel_image' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.cancel_image

/-- info: 'PausedCounter.walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.walk

/-- info: 'PausedCounter.walk_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.walk_pure

/-- info: 'PausedCounter.walk_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.walk_all

/-- info: 'PausedCounter.at_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.at_call

/-- info: 'PausedCounter.at_call_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.at_call_pure

/-- info: 'PausedCounter.closed' does not depend on any axioms -/
#guard_msgs in #print axioms PausedCounter.closed

/-- info: 'PausedCounter.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.sizes

/-- info: 'PausedCounter.fire_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.fire_zero

/-- info: 'PausedCounter.fire_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.fire_succ

/-- info: 'PausedCounter.add_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.add_rule

/-- info: 'PausedCounter.any_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.any_order

/-- info: 'PausedCounter.any_order_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.any_order_first

/-- info: 'PausedCounter.any_order_image' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.any_order_image

/-- info: 'PausedCounter.en_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.en_state

/-- info: 'PausedCounter.cv_resumes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.cv_resumes

/-- info: 'PausedCounter.baked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.baked

/-- info: 'PausedCounter.baked_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.baked_pure

/-- info: 'PausedCounter.baked_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.baked_at

/-- info: 'PausedCounter.Num.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.Num.unique

/-- info: 'PausedCounter.walk_all_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.walk_all_lt

/-- info: 'PausedCounter.baked_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.baked_all

/-- info: 'PausedCounter.cancel_image_pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.cancel_image_pure

/-- info: 'PausedCounter.any_order_image_pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.any_order_image_pure

/-- info: 'PausedCounter.ct_fire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.ct_fire

/-- info: 'PausedCounter.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.round

/-- info: 'PausedCounter.lst_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.lst_eq

/-- info: 'PausedCounter.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.loop

/-- info: 'PausedCounter.loop_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.loop_pure

/-- info: 'PausedCounter.loop_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.loop_endless

/-- info: 'PausedCounter.loop_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.loop_never

/-- info: 'PausedCounter.loop_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.loop_same

/-- info: 'PausedCounter.loop_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.loop_closed

/-- info: 'PausedCounter.round_parts' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.round_parts

/-- info: 'PausedCounter.loop_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.loop_at

/-- info: 'PausedCounter.ct_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.ct_size

/-- info: 'PausedCounter.ct_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.ct_marks

/-- info: 'PausedCounter.uz_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.uz_rule

/-- info: 'PausedCounter.uz_calls_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.uz_calls_gen

/-- info: 'PausedCounter.uz_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.uz_calls

/-- info: 'PausedCounter.tz_handle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.tz_handle

/-- info: 'PausedCounter.countdown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown

/-- info: 'PausedCounter.countdown_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown_at

/-- info: 'PausedCounter.countdown_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown_all

/-- info: 'PausedCounter.countdown_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown_pure

/-- info: 'PausedCounter.countdown_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms PausedCounter.countdown_same

/-- info: 'PausedCounter.countdown_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown_closed

/-- info: 'PausedCounter.countdown_at_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown_at_all

/-- info: 'PausedCounter.countdown_all_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown_all_gen

/-- info: 'PausedCounter.countdown_no_more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown_no_more

/-- info: 'PausedCounter.countdown_at_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PausedCounter.countdown_at_pure

-- NoFlip: nothing that contains the second mark is applied to the first (UNIV-P4-FEEDBACK §202, §207)
#audit_clean
  NoFlip.nI
  NoFlip.Inv
  NoFlip.nK_app
  NoFlip.inv_of_nK
  NoFlip.inv_step
  NoFlip.inv_run
  NoFlip.inv_front
  NoFlip.inv_on
  NoFlip.inv_start
  NoFlip.NoKI
  NoFlip.noKI_run
  NoFlip.no_flip_inv
  NoFlip.no_flip
  NoFlip.no_flip_S
  NoFlip.no_flip_pure
  NoFlip.flips
  NoFlip.flips_x
  NoFlip.Arr
  NoFlip.arr_run
  NoFlip.arr_of_nI
  NoFlip.arrival_gen
  NoFlip.arrival
  NoFlip.Built
  NoFlip.ArrB
  NoFlip.arrB_run
  NoFlip.arrival_built
  NoFlip.not_built_nil
  NoFlip.arrival_nil

/-- info: 'NoFlip.inv_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.inv_run

/-- info: 'NoFlip.noKI_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.noKI_run

/-- info: 'NoFlip.no_flip_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.no_flip_inv

/-- info: 'NoFlip.no_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.no_flip

/-- info: 'NoFlip.no_flip_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.no_flip_S

/-- info: 'NoFlip.no_flip_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.no_flip_pure

/-- info: 'NoFlip.flips' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoFlip.flips

/-- info: 'NoFlip.flips_x' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoFlip.flips_x

/-- info: 'NoFlip.arrival_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.arrival_gen

/-- info: 'NoFlip.arrival' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.arrival

/-- info: 'NoFlip.arrival_built' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.arrival_built

/-- info: 'NoFlip.arrival_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoFlip.arrival_nil

-- MonoRank: the order of the rightmost leaves is kept by head steps; the rule would_grow (UNIV-P4-FEEDBACK §203, §207)
#audit_clean
  MonoRank.rl
  MonoRank.rk
  MonoRank.Mono
  MonoRank.step_mono
  MonoRank.hd_mono
  MonoRank.pure_mono
  MonoRank.start_mono
  MonoRank.mono_front
  MonoRank.Occ
  MonoRank.mono_occ
  MonoRank.rl_leaf
  MonoRank.rank_order
  MonoRank.no_swap
  MonoRank.no_gadget
  MonoRank.pass
  MonoRank.pc
  MonoRank.pc_pass
  MonoRank.would_grow
  MonoRank.would_grow_num

/-- info: 'MonoRank.step_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms MonoRank.step_mono

/-- info: 'MonoRank.hd_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms MonoRank.hd_mono

/-- info: 'MonoRank.start_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MonoRank.start_mono

/-- info: 'MonoRank.rank_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MonoRank.rank_order

/-- info: 'MonoRank.no_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MonoRank.no_swap

/-- info: 'MonoRank.no_gadget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MonoRank.no_gadget

/-- info: 'MonoRank.pc_pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MonoRank.pc_pass

/-- info: 'MonoRank.would_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MonoRank.would_grow

/-- info: 'MonoRank.would_grow_num' does not depend on any axioms -/
#guard_msgs in #print axioms MonoRank.would_grow_num

-- GrowthWall: term shapes that the run of X K I never has (UNIV-P4-FEEDBACK §205, §207)
#audit_clean
  GrowthWall.mono_pure
  GrowthWall.pure_noK
  GrowthWall.hd
  GrowthWall.args
  GrowthWall.hd_app
  GrowthWall.args_app
  GrowthWall.hd_on
  GrowthWall.args_on
  GrowthWall.on_hd_args
  GrowthWall.hd_pure
  GrowthWall.args_pure
  GrowthWall.args_le
  GrowthWall.hd_le
  GrowthWall.args_mono
  GrowthWall.Srt
  GrowthWall.mono_on
  GrowthWall.rk_hd_leaf
  GrowthWall.mono_srt
  GrowthWall.srt_mem
  GrowthWall.srt_append
  GrowthWall.spine_order
  GrowthWall.rank2
  GrowthWall.hdS_hd
  GrowthWall.step_on
  GrowthWall.step_S
  GrowthWall.rl_app
  GrowthWall.Ab
  GrowthWall.Bb
  GrowthWall.Ab_nil
  GrowthWall.Bb_nil
  GrowthWall.Ab_cons
  GrowthWall.Bb_cons
  GrowthWall.Ab_append
  GrowthWall.Bb_append
  GrowthWall.mem_Ab
  GrowthWall.mem_Bb
  GrowthWall.ab_nil_of
  GrowthWall.bb_nil_of
  GrowthWall.ab_pure
  GrowthWall.bb_pure
  GrowthWall.bb_aend
  GrowthWall.mem_r_I
  GrowthWall.ab_srt2
  GrowthWall.ab_args_ne
  GrowthWall.hd_ne_I
  GrowthWall.G
  GrowthWall.BG
  GrowthWall.PoB
  GrowthWall.ABlk
  GrowthWall.INVS
  GrowthWall.INV
  GrowthWall.ablk_single
  GrowthWall.ablk_pair
  GrowthWall.ablk_Krest
  GrowthWall.ablk_long
  GrowthWall.g_app
  GrowthWall.g_inv_S
  GrowthWall.bg_inv_S
  GrowthWall.bg_inv_I
  GrowthWall.bg_app
  GrowthWall.bg_pure_app
  GrowthWall.not_pob
  GrowthWall.inv_start
  GrowthWall.inv_step
  GrowthWall.inv_run
  GrowthWall.inv_of_start
  GrowthWall.occ_args
  GrowthWall.hd_start
  GrowthWall.prefix_step
  GrowthWall.prefix_by_x
  GrowthWall.single_first
  GrowthWall.every_I
  GrowthWall.buried
  GrowthWall.stays_buried
  GrowthWall.buried_for_good
  GrowthWall.prefix_buries
  GrowthWall.args_un
  GrowthWall.hd_un
  GrowthWall.num_occ
  GrowthWall.num_rl_ne_S
  GrowthWall.num_ne_K
  GrowthWall.num_hd
  GrowthWall.num_not_bg
  GrowthWall.num_not_G
  GrowthWall.no_grown_head
  GrowthWall.no_would_grow
  GrowthWall.b_args_bg
  GrowthWall.b_never_gets_counter
  GrowthWall.mono_of_run
  GrowthWall.KF
  GrowthWall.Gr
  GrowthWall.Loc
  GrowthWall.CL
  GrowthWall.occ_trans
  GrowthWall.kf_app
  GrowthWall.kf_on
  GrowthWall.occ_base
  GrowthWall.occ_mem
  GrowthWall.occ_prefix
  GrowthWall.occ_on
  GrowthWall.pure_occ
  GrowthWall.pure_not_gr
  GrowthWall.gr_app
  GrowthWall.cl_start
  GrowthWall.cl_step
  GrowthWall.cl_run
  GrowthWall.cl_of_start
  GrowthWall.left_of_growth
  GrowthWall.k_never_gets_free_growth
  GrowthWall.num_I_rl
  GrowthWall.num_I_gr
  GrowthWall.k_never_gets_free_counter

/-- info: 'GrowthWall.inv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.inv_step

/-- info: 'GrowthWall.inv_of_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.inv_of_start

/-- info: 'GrowthWall.spine_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.spine_order

/-- info: 'GrowthWall.prefix_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.prefix_step

/-- info: 'GrowthWall.prefix_by_x' depends on axioms: [propext] -/
#guard_msgs in #print axioms GrowthWall.prefix_by_x

/-- info: 'GrowthWall.single_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.single_first

/-- info: 'GrowthWall.buried' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.buried

/-- info: 'GrowthWall.stays_buried' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.stays_buried

/-- info: 'GrowthWall.buried_for_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.buried_for_good

/-- info: 'GrowthWall.prefix_buries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.prefix_buries

/-- info: 'GrowthWall.no_grown_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.no_grown_head

/-- info: 'GrowthWall.no_would_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.no_would_grow

/-- info: 'GrowthWall.b_args_bg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.b_args_bg

/-- info: 'GrowthWall.b_never_gets_counter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.b_never_gets_counter

/-- info: 'GrowthWall.cl_of_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.cl_of_start

/-- info: 'GrowthWall.left_of_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.left_of_growth

/-- info: 'GrowthWall.k_never_gets_free_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.k_never_gets_free_growth

/-- info: 'GrowthWall.k_never_gets_free_counter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GrowthWall.k_never_gets_free_counter

-- EntryCalc: a pure program in front of a list of entries; the tail is kept until a call (UNIV-P4-FEEDBACK §214, §215, §217)
#audit_clean
  EntryCalc.on_app
  EntryCalc.pure_step
  EntryCalc.step_entries
  EntryCalc.stops
  EntryCalc.tail_kept
  EntryCalc.third_needs_call
  EntryCalc.applied_at_head

/-- info: 'EntryCalc.step_entries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EntryCalc.step_entries

/-- info: 'EntryCalc.stops' depends on axioms: [propext] -/
#guard_msgs in #print axioms EntryCalc.stops

/-- info: 'EntryCalc.tail_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EntryCalc.tail_kept

/-- info: 'EntryCalc.third_needs_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EntryCalc.third_needs_call

/-- info: 'EntryCalc.applied_at_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms EntryCalc.applied_at_head

-- UnitShapes: which units that carry the way back the run of X K I can hold; the candidate N* (UNIV-P4-FEEDBACK §212, §215)
#audit_clean
  UnitShapes.rk_le_rl
  UnitShapes.rl_occ
  UnitShapes.rl_K_occ
  UnitShapes.rl_I_occ
  UnitShapes.holder_arg
  UnitShapes.no_unit
  UnitShapes.no_naive_unit
  UnitShapes.holder_arg_rev
  UnitShapes.no_unit_rev
  UnitShapes.no_naive_unit_rev
  UnitShapes.mixed_arrival
  UnitShapes.sss_hands
  UnitShapes.x1
  UnitShapes.w1
  UnitShapes.ns
  UnitShapes.x1_rule
  UnitShapes.w1_rule
  UnitShapes.ns_rule
  UnitShapes.ns_calls
  UnitShapes.w1_handle
  UnitShapes.Cnt
  UnitShapes.on_cons
  UnitShapes.cnt_tz
  UnitShapes.cnt_w1
  UnitShapes.cnt_ns
  UnitShapes.nsT
  UnitShapes.cnt_nsT
  UnitShapes.cnt_not_unique
  UnitShapes.not_bg_x1
  UnitShapes.not_bg_sx1
  UnitShapes.not_bg_t3
  UnitShapes.ns_never_head
  UnitShapes.ns_never_entry
  UnitShapes.ns_rev_never

/-- info: 'UnitShapes.rk_le_rl' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.rk_le_rl

/-- info: 'UnitShapes.holder_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.holder_arg

/-- info: 'UnitShapes.no_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.no_unit

/-- info: 'UnitShapes.no_naive_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.no_naive_unit

/-- info: 'UnitShapes.holder_arg_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.holder_arg_rev

/-- info: 'UnitShapes.no_unit_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.no_unit_rev

/-- info: 'UnitShapes.no_naive_unit_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.no_naive_unit_rev

/-- info: 'UnitShapes.mixed_arrival' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.mixed_arrival

/-- info: 'UnitShapes.sss_hands' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.sss_hands

/-- info: 'UnitShapes.x1_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.x1_rule

/-- info: 'UnitShapes.w1_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.w1_rule

/-- info: 'UnitShapes.ns_rule' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.ns_rule

/-- info: 'UnitShapes.ns_calls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.ns_calls

/-- info: 'UnitShapes.w1_handle' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.w1_handle

/-- info: 'UnitShapes.ns_never_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.ns_never_head

/-- info: 'UnitShapes.ns_never_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.ns_never_entry

/-- info: 'UnitShapes.ns_rev_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.ns_rev_never

/-- info: 'UnitShapes.cnt_tz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.cnt_tz

/-- info: 'UnitShapes.cnt_w1' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.cnt_w1

/-- info: 'UnitShapes.cnt_ns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.cnt_ns

/-- info: 'UnitShapes.cnt_nsT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitShapes.cnt_nsT

/-- info: 'UnitShapes.cnt_not_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitShapes.cnt_not_unique

-- UnitMaker: a text that builds and fires a fresh unit in every round (UNIV-P4-FEEDBACK §216, §217)
#audit_clean
  UnitMaker.q10
  UnitMaker.q9
  UnitMaker.q8
  UnitMaker.q7
  UnitMaker.q6
  UnitMaker.q5
  UnitMaker.q4
  UnitMaker.q3
  UnitMaker.q2
  UnitMaker.pb
  UnitMaker.tx
  UnitMaker.gw
  UnitMaker.nu
  UnitMaker.hw
  UnitMaker.build_run
  UnitMaker.text_run
  UnitMaker.start_run
  UnitMaker.WB
  UnitMaker.wb_base
  UnitMaker.wb_step
  UnitMaker.build
  UnitMaker.Ws
  UnitMaker.wb_ws
  UnitMaker.stp
  UnitMaker.addloop_gen
  UnitMaker.addloop
  UnitMaker.addloop_pure
  UnitMaker.stp_eq
  UnitMaker.addloop_at
  UnitMaker.nK_occ
  UnitMaker.pb_pure
  UnitMaker.tx_pure
  UnitMaker.nK_nu
  UnitMaker.nK_ws
  UnitMaker.addloop_fresh
  UnitMaker.nu_shape
  UnitMaker.sizes
  UnitMaker.build_fires
  UnitMaker.addloop_back
  UnitMaker.nK_back
  UnitMaker.addloop_never
  UnitMaker.rest_never
  UnitMaker.stp_gt
  UnitMaker.pure_endless
  UnitMaker.addloop_endless
  UnitMaker.unit_stored

/-- info: 'UnitMaker.build_fires' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitMaker.build_fires

/-- info: 'UnitMaker.build_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitMaker.build_run

/-- info: 'UnitMaker.text_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitMaker.text_run

/-- info: 'UnitMaker.start_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitMaker.start_run

/-- info: 'UnitMaker.build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.build

/-- info: 'UnitMaker.wb_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.wb_ws

/-- info: 'UnitMaker.addloop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.addloop

/-- info: 'UnitMaker.addloop_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.addloop_pure

/-- info: 'UnitMaker.stp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.stp_eq

/-- info: 'UnitMaker.addloop_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.addloop_at

/-- info: 'UnitMaker.addloop_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.addloop_fresh

/-- info: 'UnitMaker.addloop_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.addloop_back

/-- info: 'UnitMaker.nK_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms UnitMaker.nK_back

/-- info: 'UnitMaker.addloop_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.addloop_never

/-- info: 'UnitMaker.rest_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.rest_never

/-- info: 'UnitMaker.pure_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.pure_endless

/-- info: 'UnitMaker.nu_shape' does not depend on any axioms -/
#guard_msgs in #print axioms UnitMaker.nu_shape

/-- info: 'UnitMaker.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.sizes

/-- info: 'UnitMaker.addloop_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UnitMaker.addloop_endless

/-- info: 'UnitMaker.unit_stored' does not depend on any axioms -/
#guard_msgs in #print axioms UnitMaker.unit_stored

-- NoUnitSharp: the hypothesis "Q free of the way back" of UnitShapes.no_unit cannot be dropped (UNIV-P4-FEEDBACK §212, §216)
#audit_clean
  NoUnitSharp.no_unit_sharp
  NoUnitSharp.sharp_arrival
  NoUnitSharp.unit_no_I

/-- info: 'NoUnitSharp.no_unit_sharp' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoUnitSharp.no_unit_sharp

/-- info: 'NoUnitSharp.sharp_arrival' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoUnitSharp.sharp_arrival

/-- info: 'NoUnitSharp.unit_no_I' does not depend on any axioms -/
#guard_msgs in #print axioms NoUnitSharp.unit_no_I

-- UpDown: a tower that gains one layer per round and is walked down in every round (UNIV-P4-FEEDBACK §223)
#audit_clean
  UpDown.hh
  UpDown.lay
  UpDown.dd
  UpDown.ar
  UpDown.nc
  UpDown.sc
  UpDown.hh_eq
  UpDown.ar_forms
  UpDown.nc_eq
  UpDown.sc_eq
  UpDown.first_run
  UpDown.top_run
  UpDown.down_run
  UpDown.turn_run
  UpDown.first_rule
  UpDown.top_rule
  UpDown.down_rule
  UpDown.turn_rule
  UpDown.ud_down
  UpDown.ud_top
  UpDown.ud_all
  UpDown.updown
  UpDown.updown_pure
  UpDown.nc_cover
  UpDown.nc_jump
  UpDown.nc_unique
  UpDown.updown_round
  UpDown.updown_endless
  UpDown.updown_never
  UpDown.updown_at
  UpDown.updown_same
  UpDown.hh_size
  UpDown.hh_marks
  UpDown.occ_app_inv
  UpDown.hh_not_start
  UpDown.updown_closed

/-- info: 'UpDown.first_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.first_rule

/-- info: 'UpDown.top_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.top_rule

/-- info: 'UpDown.down_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.down_rule

/-- info: 'UpDown.turn_rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.turn_rule

/-- info: 'UpDown.ar_forms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.ar_forms

/-- info: 'UpDown.nc_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.nc_eq

/-- info: 'UpDown.sc_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.sc_eq

/-- info: 'UpDown.updown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.updown

/-- info: 'UpDown.updown_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.updown_pure

/-- info: 'UpDown.updown_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.updown_at

/-- info: 'UpDown.updown_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.updown_endless

/-- info: 'UpDown.updown_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.updown_never

/-- info: 'UpDown.updown_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms UpDown.updown_same

/-- info: 'UpDown.updown_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.updown_closed

/-- info: 'UpDown.nc_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.nc_unique

/-- info: 'UpDown.updown_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpDown.updown_round

-- WalkExit: a tower of walk layers over any bottom is walked down to it (UNIV-P4-FEEDBACK §230)
#audit_clean
  WalkExit.we
  WalkExit.le
  WalkExit.dw
  WalkExit.we_eq
  WalkExit.wd_down
  WalkExit.wd_at
  WalkExit.wd_exit
  WalkExit.walkdown
  WalkExit.walkdown_at
  WalkExit.walkdown_pure
  WalkExit.walkdown_all

/-- info: 'WalkExit.walkdown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkExit.walkdown

/-- info: 'WalkExit.walkdown_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkExit.walkdown_at

/-- info: 'WalkExit.walkdown_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkExit.walkdown_pure

/-- info: 'WalkExit.walkdown_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkExit.walkdown_all

-- UpThenDown: n layers made while the input is used up, then walked down to the exit (UNIV-P4-FEEDBACK §231)
#audit_clean
  UpThenDown.uu
  UpThenDown.eb
  UpThenDown.inp
  UpThenDown.mt
  UpThenDown.dv
  UpThenDown.up_run
  UpThenDown.turn_run
  UpThenDown.zero_run
  UpThenDown.walk_run
  UpThenDown.bottom_run
  UpThenDown.ud_up
  UpThenDown.ud_walk1
  UpThenDown.ud_walk
  UpThenDown.ud_exit
  UpThenDown.exit
  UpThenDown.exit_at_up
  UpThenDown.exit_at_down
  UpThenDown.exit_pure
  UpThenDown.exit_all
  UpThenDown.exit_at_all
  UpThenDown.sg_pure
  UpThenDown.mt_pure
  UpThenDown.inp_marks
  UpThenDown.inp_size
  UpThenDown.mt_size
  UpThenDown.start_marks
  UpThenDown.start_size
  UpThenDown.nI
  UpThenDown.nI_occ
  UpThenDown.nI_pure
  UpThenDown.inp_nI
  UpThenDown.mt_nI
  UpThenDown.mt_not_start

/-- info: 'UpThenDown.exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpThenDown.exit

/-- info: 'UpThenDown.exit_at_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpThenDown.exit_at_up

/-- info: 'UpThenDown.exit_at_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpThenDown.exit_at_down

/-- info: 'UpThenDown.exit_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpThenDown.exit_pure

/-- info: 'UpThenDown.exit_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpThenDown.exit_all

/-- info: 'UpThenDown.exit_at_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpThenDown.exit_at_all

/-- info: 'UpThenDown.start_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpThenDown.start_marks

/-- info: 'UpThenDown.mt_not_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UpThenDown.mt_not_start

-- ReRead: the mark-free countdown from two marks; the re-read loop (UNIV-P4-FEEDBACK §234)
#audit_clean
  ReRead.mt_add
  ReRead.cd_at
  ReRead.cd_end
  ReRead.countdown2
  ReRead.countdown2_at
  ReRead.countdown2_pure
  ReRead.countdown2_pure_at
  ReRead.countdown2_all
  ReRead.countdown2_at_all
  ReRead.mt_nK
  ReRead.countdown2_marks
  ReRead.vs
  ReRead.vs_zero
  ReRead.unwrap
  ReRead.step_run
  ReRead.reread_run
  ReRead.st
  ReRead.st_step
  ReRead.st_eq
  ReRead.rr_walk
  ReRead.rr_pass
  ReRead.rr_top
  ReRead.rr_at
  ReRead.reread
  ReRead.reread_pass
  ReRead.reread_pure
  ReRead.reread_zero
  ReRead.rr_cover
  ReRead.rr_unique
  ReRead.reread_endless
  ReRead.reread_never
  ReRead.reread_all
  ReRead.vs_nK
  ReRead.reread_marks

/-- info: 'ReRead.countdown2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.countdown2

/-- info: 'ReRead.countdown2_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.countdown2_at

/-- info: 'ReRead.countdown2_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.countdown2_pure

/-- info: 'ReRead.countdown2_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.countdown2_all

/-- info: 'ReRead.countdown2_at_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.countdown2_at_all

/-- info: 'ReRead.countdown2_marks' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReRead.countdown2_marks

/-- info: 'ReRead.reread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.reread

/-- info: 'ReRead.reread_pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.reread_pass

/-- info: 'ReRead.reread_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.reread_pure

/-- info: 'ReRead.reread_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.reread_zero

/-- info: 'ReRead.reread_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.reread_all

/-- info: 'ReRead.reread_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.reread_endless

/-- info: 'ReRead.reread_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.reread_never

/-- info: 'ReRead.reread_marks' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReRead.reread_marks

/-- info: 'ReRead.st_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead.st_eq

-- ReRead2: an increment bottom with one mark (marked added layers; not the asked mark-free design)
#audit_clean
  ReRead2.ib
  ReRead2.cc
  ReRead2.qq
  ReRead2.pp
  ReRead2.qq_eq
  ReRead2.pp_eq
  ReRead2.qq_ge
  ReRead2.vf_run
  ReRead2.ml_run
  ReRead2.ib_run
  ReRead2.desc
  ReRead2.walk_bottom
  ReRead2.i_top
  ReRead2.i_visit
  ReRead2.i_layer
  ReRead2.i_walk
  ReRead2.increment
  ReRead2.increment_visit
  ReRead2.increment_layer
  ReRead2.increment_walk
  ReRead2.increment_walk0
  ReRead2.increment_pure
  ReRead2.increment_never
  ReRead2.mt_nK1
  ReRead2.cc_nK
  ReRead2.increment_marks

/-- info: 'ReRead2.increment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.increment

/-- info: 'ReRead2.increment_visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.increment_visit

/-- info: 'ReRead2.increment_layer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.increment_layer

/-- info: 'ReRead2.increment_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.increment_walk

/-- info: 'ReRead2.increment_walk0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.increment_walk0

/-- info: 'ReRead2.increment_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.increment_pure

/-- info: 'ReRead2.increment_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.increment_never

/-- info: 'ReRead2.increment_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.increment_marks

/-- info: 'ReRead2.qq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.qq_eq

/-- info: 'ReRead2.pp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReRead2.pp_eq

-- ReReadText: the text need not be the layer head; one hypothesis Txt C; text tx = S S (S S); counts (UNIV-P4-FEEDBACK §236)
#audit_clean
  ReReadText.tx
  ReReadText.Txt
  ReReadText.txt_sg
  ReReadText.txt_tx
  ReReadText.walk_run
  ReReadText.bottom_run
  ReReadText.step_run
  ReReadText.reread_run
  ReReadText.g_walk
  ReReadText.g_cd_at
  ReReadText.g_cd_end
  ReReadText.g_rr_walk
  ReReadText.g_rr_pass
  ReReadText.g_rr_top
  ReReadText.g_rr_at
  ReReadText.countdown2_gen
  ReReadText.countdown2_at_gen
  ReReadText.countdown2_pure_gen
  ReReadText.countdown2_pure_at_gen
  ReReadText.countdown2_all_gen
  ReReadText.countdown2_at_all_gen
  ReReadText.reread_gen
  ReReadText.reread_pass_gen
  ReReadText.reread_pure_gen
  ReReadText.reread_endless_gen
  ReReadText.reread_never_gen
  ReReadText.reread_all_gen
  ReReadText.reread_zero_gen
  ReReadText.countdown2_sg
  ReReadText.reread_sg
  ReReadText.countdown2'
  ReReadText.countdown2_at'
  ReReadText.countdown2_pure'
  ReReadText.countdown2_pure_at'
  ReReadText.countdown2_all'
  ReReadText.countdown2_at_all'
  ReReadText.reread'
  ReReadText.reread_pass'
  ReReadText.reread_pure'
  ReReadText.reread_endless'
  ReReadText.reread_never'
  ReReadText.reread_all'
  ReReadText.reread_zero'
  ReReadText.nO
  ReReadText.nO_app_ne
  ReReadText.ne_l
  ReReadText.ne_r
  ReReadText.occ_pos
  ReReadText.nO_zero
  ReReadText.nO_eq_zero_iff
  ReReadText.nO_tx_mt
  ReReadText.tx_not_mt
  ReReadText.tx_not_mt_sg
  ReReadText.nO_start
  ReReadText.counts'
  ReReadText.reread_counts'
  ReReadText.nO_sg_mt
  ReReadText.old_counts
  ReReadText.old_counts_I

/-- info: 'ReReadText.countdown2'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.countdown2'

/-- info: 'ReReadText.countdown2_at_all'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.countdown2_at_all'

/-- info: 'ReReadText.countdown2_pure'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.countdown2_pure'

/-- info: 'ReReadText.reread'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.reread'

/-- info: 'ReReadText.reread_all'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.reread_all'

/-- info: 'ReReadText.reread_endless'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.reread_endless'

/-- info: 'ReReadText.reread_never'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.reread_never'

/-- info: 'ReReadText.reread_pure'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.reread_pure'

/-- info: 'ReReadText.counts'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.counts'

/-- info: 'ReReadText.reread_counts'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.reread_counts'

/-- info: 'ReReadText.tx_not_mt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.tx_not_mt

/-- info: 'ReReadText.old_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReReadText.old_counts

/-- info: 'ReReadText.txt_tx' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReReadText.txt_tx

-- WriteLaw: a made two-argument S head holds its first part in its second (UNIV-P4-FEEDBACK §236, Part 2 (i))
#audit_clean
  WriteLaw.step_app
  WriteLaw.step_not_S1
  WriteLaw.step_spine
  WriteLaw.made_spine
  WriteLaw.uu_not_made
  WriteLaw.layer_spine

/-- info: 'WriteLaw.made_spine' depends on axioms: [propext] -/
#guard_msgs in #print axioms WriteLaw.made_spine

/-- info: 'WriteLaw.uu_not_made' depends on axioms: [propext] -/
#guard_msgs in #print axioms WriteLaw.uu_not_made

-- GateLaw: a register gated in the start (first/second argument of S only) is never written (UNIV-P4-FEEDBACK §240)
#audit_clean
  GateLaw.SArg
  GateLaw.Gate
  GateLaw.Closed
  GateLaw.Gated
  GateLaw.occ_app
  GateLaw.occ_atom
  GateLaw.gate_iff
  GateLaw.sarg_no_step
  GateLaw.not_sarg3
  GateLaw.step_gate
  GateLaw.step_occ
  GateLaw.step_gated
  GateLaw.hd_gate
  GateLaw.hd_occ
  GateLaw.sarg_unl
  GateLaw.unl_gate
  GateLaw.unl_occ
  GateLaw.run_gate
  GateLaw.run_occ
  GateLaw.RSuf
  GateLaw.rsuf_closed
  GateLaw.rsuf_sz
  GateLaw.rsuf_big
  GateLaw.rsuf_cons
  GateLaw.rsuf_M
  GateLaw.rsuf_mt
  GateLaw.rsuf_mt_inv
  GateLaw.occ_sz
  GateLaw.sz_mt
  GateLaw.mt_inj
  GateLaw.gate_sg
  GateLaw.gate_tx
  GateLaw.gate_mt
  GateLaw.gate_sub
  GateLaw.gate_on
  GateLaw.gate_front
  GateLaw.args_not
  GateLaw.head_S_args
  GateLaw.gate_M
  GateLaw.start_gate
  GateLaw.occ_S
  GateLaw.occ_K
  GateLaw.rsuf_app_inv
  GateLaw.rsuf_atom
  GateLaw.mt_ne_S
  GateLaw.mt_ne_SS
  GateLaw.not_in_SS
  GateLaw.sg_nodes
  GateLaw.tx_nodes
  GateLaw.occ_layer
  GateLaw.start_nodes
  GateLaw.Bot
  GateLaw.Fit
  GateLaw.bot_I
  GateLaw.bot_sg
  GateLaw.fit_I_S
  GateLaw.fit_sg_SS
  GateLaw.cd_gate
  GateLaw.cd_occ
  GateLaw.cd_nodes
  GateLaw.cd_no_new_layer
  GateLaw.cd_no_new_visitor
  GateLaw.cd_no_suffix_entry
  GateLaw.cd_head_S
  GateLaw.pure_nodes
  GateLaw.pure_no_new_layer
  GateLaw.pure_no_suffix_entry
  GateLaw.countdown_gated
  GateLaw.reread_gated
  GateLaw.reread_nodes
  GateLaw.reread_no_new_layer
  GateLaw.reread_no_new_visitor
  GateLaw.reread_no_suffix_entry
  GateLaw.reread_fit
  GateLaw.countdown_fit
  GateLaw.not_gated_of_new
  GateLaw.upthendown_ungated
  GateLaw.upthendown_writes
  GateLaw.upthendown_no_gate
  GateLaw.mt_ib_not_sarg
  GateLaw.increment_ungated
  GateLaw.increment_writes
  GateLaw.increment_no_gate
  GateLaw.e0
  GateLaw.U0
  GateLaw.B0
  GateLaw.escape_run
  GateLaw.escape_writes
  GateLaw.escape_no_gate
  GateLaw.escape_places
  GateLaw.S1
  GateLaw.step_gated_S1
  GateLaw.reread_not_S1

/-- info: 'GateLaw.step_gate' depends on axioms: [propext] -/
#guard_msgs in #print axioms GateLaw.step_gate

/-- info: 'GateLaw.step_occ' depends on axioms: [propext] -/
#guard_msgs in #print axioms GateLaw.step_occ

/-- info: 'GateLaw.hd_occ' depends on axioms: [propext] -/
#guard_msgs in #print axioms GateLaw.hd_occ

/-- info: 'GateLaw.run_occ' depends on axioms: [propext] -/
#guard_msgs in #print axioms GateLaw.run_occ

/-- info: 'GateLaw.step_gated_S1' depends on axioms: [propext] -/
#guard_msgs in #print axioms GateLaw.step_gated_S1

/-- info: 'GateLaw.countdown_gated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.countdown_gated

/-- info: 'GateLaw.reread_gated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.reread_gated

/-- info: 'GateLaw.cd_occ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.cd_occ

/-- info: 'GateLaw.cd_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.cd_nodes

/-- info: 'GateLaw.cd_no_new_layer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.cd_no_new_layer

/-- info: 'GateLaw.cd_no_new_visitor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.cd_no_new_visitor

/-- info: 'GateLaw.cd_no_suffix_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.cd_no_suffix_entry

/-- info: 'GateLaw.cd_head_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.cd_head_S

/-- info: 'GateLaw.pure_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.pure_nodes

/-- info: 'GateLaw.pure_no_new_layer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.pure_no_new_layer

/-- info: 'GateLaw.pure_no_suffix_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.pure_no_suffix_entry

/-- info: 'GateLaw.reread_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.reread_nodes

/-- info: 'GateLaw.reread_no_new_layer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.reread_no_new_layer

/-- info: 'GateLaw.reread_no_new_visitor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.reread_no_new_visitor

/-- info: 'GateLaw.reread_no_suffix_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.reread_no_suffix_entry

/-- info: 'GateLaw.upthendown_no_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.upthendown_no_gate

/-- info: 'GateLaw.increment_no_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.increment_no_gate

/-- info: 'GateLaw.escape_no_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GateLaw.escape_no_gate

-- KeepWalk: the keeper walk (a register read while a second is handed on unchanged) and the hand-over (UNIV-P4-FEEDBACK §241, write round)
#audit_clean
  KeepWalk.cc
  KeepWalk.kt
  KeepWalk.keep_run
  KeepWalk.keep_bottom
  KeepWalk.kw_at
  KeepWalk.kw_end
  KeepWalk.keep_at
  KeepWalk.keep
  KeepWalk.keep_pure
  KeepWalk.keep_pure_at
  KeepWalk.keep_all
  KeepWalk.keep_at_all
  KeepWalk.kt_nK
  KeepWalk.kt_size
  KeepWalk.keep_marks
  KeepWalk.turn_run
  KeepWalk.first_read
  KeepWalk.two_end
  KeepWalk.two_phase
  KeepWalk.two_turn

/-- info: 'KeepWalk.two_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KeepWalk.two_phase

-- OrderLaw: the order law (a tower behind every mark-holder is never handed to the mark again); route 1 does not close (UNIV-P4-FEEDBACK §246)
#audit_clean
  OrderLaw.Ord
  OrderLaw.nK_app
  OrderLaw.ord_free
  OrderLaw.ord_mfree
  OrderLaw.step_nK0
  OrderLaw.step_ord
  OrderLaw.hd_ord
  OrderLaw.unl_free
  OrderLaw.unl_ord
  OrderLaw.run_ord
  OrderLaw.ord_occ
  OrderLaw.ord_node
  OrderLaw.ord_on
  OrderLaw.ord_on_head
  OrderLaw.on_free
  OrderLaw.Tw
  OrderLaw.rsuf_app_inv
  OrderLaw.tw_closed
  OrderLaw.rsuf_occ
  OrderLaw.occ_nK
  OrderLaw.rsuf_K
  OrderLaw.tw_K
  OrderLaw.tw_h0
  OrderLaw.tw_mt
  OrderLaw.wt
  OrderLaw.tw_wt
  OrderLaw.wt_sg
  OrderLaw.gu
  OrderLaw.gu_use
  OrderLaw.after_write
  OrderLaw.never_called
  OrderLaw.never_fed
  OrderLaw.sz_occ
  OrderLaw.sz_app
  OrderLaw.gu_fits
  OrderLaw.round_never_called
  OrderLaw.round_never_fed
  OrderLaw.escape_ahead
  OrderLaw.escape_packet
  OrderLaw.rsuf_I
  OrderLaw.mt_I_nK
  OrderLaw.mt_I_no_wrap
  OrderLaw.mt_mt
  OrderLaw.mt_round
  OrderLaw.bare_h0
  OrderLaw.bare_closed
  OrderLaw.bare_never_doubled
  OrderLaw.bare_no_KK

/-- info: 'OrderLaw.run_ord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OrderLaw.run_ord

/-- info: 'OrderLaw.after_write' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OrderLaw.after_write

/-- info: 'OrderLaw.never_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OrderLaw.never_called

/-- info: 'OrderLaw.mt_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OrderLaw.mt_round

/-- info: 'OrderLaw.round_never_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OrderLaw.round_never_called

/-- info: 'OrderLaw.bare_never_doubled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OrderLaw.bare_never_doubled


-- WalkWrite: a loop that adds one mark-free layer to a literal tower every round; the mark at the tower's bottom (after UNIV-P4-FEEDBACK §249)
#audit_clean
  WalkWrite.dz
  WalkWrite.tw
  WalkWrite.bt
  WalkWrite.write_run
  WalkWrite.layer_run
  WalkWrite.walk
  WalkWrite.st
  WalkWrite.st_eq
  WalkWrite.loop_gen
  WalkWrite.st_eq'
  WalkWrite.round
  WalkWrite.loop
  WalkWrite.loop_pure
  WalkWrite.loop_at
  WalkWrite.loop_never
  WalkWrite.loop_endless
  WalkWrite.st_gt
  WalkWrite.pure_endless
  WalkWrite.dz_pure
  WalkWrite.marks
  WalkWrite.tw_size
  WalkWrite.tw_not_start

/-- info: 'WalkWrite.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkWrite.round

/-- info: 'WalkWrite.loop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkWrite.loop

/-- info: 'WalkWrite.loop_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkWrite.loop_at

/-- info: 'WalkWrite.loop_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkWrite.loop_never

/-- info: 'WalkWrite.pure_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkWrite.pure_endless

/-- info: 'WalkWrite.tw_not_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WalkWrite.tw_not_start


-- JoinLoop: round k writes one layer and reads the tower of k layers with one call per layer (text S; the bottom holds the mark once) (UNIV-P4-FEEDBACK §252)
#audit_clean
  JoinLoop.rd
  JoinLoop.wr
  JoinLoop.bo
  JoinLoop.tw
  JoinLoop.vi
  JoinLoop.write_run
  JoinLoop.layer_run
  JoinLoop.text_run
  JoinLoop.bottom_run
  JoinLoop.nc
  JoinLoop.st
  JoinLoop.layer_gen
  JoinLoop.walk_gen
  JoinLoop.arrive_gen
  JoinLoop.round_gen
  JoinLoop.lp_gen
  JoinLoop.at_gen
  JoinLoop.nc_eq
  JoinLoop.st_eq
  JoinLoop.nc_cover
  JoinLoop.nc_jump
  JoinLoop.nc_unique
  JoinLoop.round
  JoinLoop.join_round
  JoinLoop.join
  JoinLoop.join_pure
  JoinLoop.join_round_pure
  JoinLoop.join_at
  JoinLoop.join_endless
  JoinLoop.join_never
  JoinLoop.st_gt
  JoinLoop.pure_endless
  JoinLoop.join_same
  JoinLoop.cc_pure
  JoinLoop.tw_nK
  JoinLoop.tw_size
  JoinLoop.marks
  JoinLoop.tw_not_start

/-- info: 'JoinLoop.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinLoop.round

/-- info: 'JoinLoop.join_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinLoop.join_round

/-- info: 'JoinLoop.join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinLoop.join

/-- info: 'JoinLoop.join_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinLoop.join_at

/-- info: 'JoinLoop.join_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinLoop.join_never

/-- info: 'JoinLoop.pure_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinLoop.pure_endless

/-- info: 'JoinLoop.join_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms JoinLoop.join_same

/-- info: 'JoinLoop.marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinLoop.marks

/-- info: 'JoinLoop.tw_not_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinLoop.tw_not_start

-- JoinText: the join loop for every text C with C A B Y ⇒ A Y in n steps (Txt3); JoinLoop re-derived at S; run_det; the term at every arrival; the idle mark (UNIV-P4-FEEDBACK §254, §255)
#audit_clean
  JoinText.Txt3
  JoinText.txt3_S
  JoinText.st
  JoinText.st_eq
  JoinText.st_one
  JoinText.st_gt
  JoinText.run_det
  JoinText.run_det'
  JoinText.layer_gen
  JoinText.walk_gen
  JoinText.arrive_gen
  JoinText.round_gen
  JoinText.first_round
  JoinText.lp_gen
  JoinText.lp0_gen
  JoinText.at_gen
  JoinText.round
  JoinText.join_round
  JoinText.join
  JoinText.join_pure
  JoinText.join_round_pure
  JoinText.join_at
  JoinText.join_endless
  JoinText.join_never
  JoinText.pure_endless
  JoinText.join_same
  JoinText.idle_first
  JoinText.idle_round
  JoinText.idle_join
  JoinText.idle_at
  JoinText.idle_endless
  JoinText.idle_never
  JoinText.idle_same
  JoinText.nK_pure
  JoinText.nK_wr
  JoinText.idle_marks
  JoinText.round_S
  JoinText.join_round_S
  JoinText.join_S
  JoinText.join_pure_S
  JoinText.join_round_pure_S
  JoinText.join_at_S
  JoinText.join_endless_S
  JoinText.join_never_S
  JoinText.pure_endless_S
  JoinText.join_same_S
  JoinText.join_at_form_S

/-- info: 'JoinText.run_det' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.run_det

/-- info: 'JoinText.join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.join

/-- info: 'JoinText.join_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.join_at

/-- info: 'JoinText.idle_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.idle_join

/-- info: 'JoinText.idle_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.idle_at

/-- info: 'JoinText.idle_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.idle_marks

/-- info: 'JoinText.join_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.join_never

/-- info: 'JoinText.pure_endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.pure_endless

/-- info: 'JoinText.join_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.join_S

/-- info: 'JoinText.join_at_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.join_at_S

/-- info: 'JoinText.join_at_form_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.join_at_form_S

/-- info: 'JoinText.idle_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms JoinText.idle_first

/-- info: 'JoinText.join_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms JoinText.join_same

/-- info: 'JoinText.idle_same' depends on axioms: [propext] -/
#guard_msgs in #print axioms JoinText.idle_same

-- ReaderCompare: the reader is the unbaked unit (rfl); the compare of a reader tower with a unit tower, exact handles and steps; the kept entry drifts 4 places per layer (UNIV-P4-FEEDBACK §258)
#audit_clean
  ReaderCompare.rd_eq_un
  ReaderCompare.rt
  ReaderCompare.rt_eq
  ReaderCompare.hh
  ReaderCompare.r1_take
  ReaderCompare.r1_unit
  ReaderCompare.r1_handle
  ReaderCompare.r1_bottom
  ReaderCompare.r1_bottom_handle
  ReaderCompare.walk
  ReaderCompare.compare_le
  ReaderCompare.compare_gt
  ReaderCompare.tw_num
  ReaderCompare.hh_num
  ReaderCompare.gt_num
  ReaderCompare.rd_not_made
  ReaderCompare.r1_unit_full
  ReaderCompare.r1_handle_full
  ReaderCompare.walk_keep
  ReaderCompare.compare_keep

/-- info: 'ReaderCompare.rd_eq_un' does not depend on any axioms -/
#guard_msgs in #print axioms ReaderCompare.rd_eq_un

/-- info: 'ReaderCompare.walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReaderCompare.walk

/-- info: 'ReaderCompare.compare_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReaderCompare.compare_le

/-- info: 'ReaderCompare.compare_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReaderCompare.compare_gt

/-- info: 'ReaderCompare.walk_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReaderCompare.walk_keep

/-- info: 'ReaderCompare.compare_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReaderCompare.compare_keep

/-- info: 'ReaderCompare.rd_not_made' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReaderCompare.rd_not_made

-- WriteCompare: lead (A): sg cc (S T) z writes un T and fires the old tower T on z with un T z waiting; one round of the
-- count-up compare (E after 10k + 5 steps with the waiting term at place 4k - 2; M after 10n + 10); E's first two entries hold
-- no copy of the made tower (UNIV-P4-FEEDBACK §259)
#audit_clean
  WriteCompare.jA
  WriteCompare.leadA
  WriteCompare.rs
  WriteCompare.wait_eq
  WriteCompare.round_zero
  WriteCompare.round_le
  WriteCompare.round_gt
  WriteCompare.Occ
  WriteCompare.Occ.refl
  WriteCompare.Occ.left
  WriteCompare.Occ.right
  WriteCompare.Occ.trans
  WriteCompare.Occ.sz_le
  WriteCompare.Occ.app_inv
  WriteCompare.Occ.atom_inv
  WriteCompare.noK_twI
  WriteCompare.K_twK
  WriteCompare.twK_not_twI
  WriteCompare.tw_sz
  WriteCompare.twK_lt
  WriteCompare.cc_ne_tw
  WriteCompare.not_in_hh
  WriteCompare.first_two
  WriteCompare.wait_has
  WriteCompare.first_two_wait

/-- info: 'WriteCompare.leadA' depends on axioms: [propext] -/
#guard_msgs in #print axioms WriteCompare.leadA

/-- info: 'WriteCompare.round_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms WriteCompare.round_zero

/-- info: 'WriteCompare.round_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteCompare.round_le

/-- info: 'WriteCompare.round_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteCompare.round_gt

/-- info: 'WriteCompare.not_in_hh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteCompare.not_in_hh

/-- info: 'WriteCompare.first_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteCompare.first_two

/-- info: 'WriteCompare.first_two_wait' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WriteCompare.first_two_wait

-- MoveParts: the take; the join walk with the remainder in the visitor; two failed designs of the move (UNIV-P4-FEEDBACK §262)
#audit_clean
  MoveParts.nh
  MoveParts.tj
  MoveParts.take_unit
  MoveParts.take_empty
  MoveParts.last_layer
  MoveParts.walk_rem
  MoveParts.junk_unit
  MoveParts.junk_empty
  MoveParts.ss_drain
  MoveParts.sh_visitor

/-- info: 'MoveParts.walk_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveParts.walk_rem

/-- info: 'MoveParts.junk_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveParts.junk_unit

/-- info: 'MoveParts.ss_drain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveParts.ss_drain

-- MoveLoop: the move with units that carry the writer; the un-format input NOT reached (UNIV-P4-FEEDBACK §265)
#audit_clean
  MoveLoop.wu
  MoveLoop.wu_eq_U
  MoveLoop.wt
  MoveLoop.mt
  MoveLoop.round
  MoveLoop.move_from
  MoveLoop.move
  MoveLoop.wt_add
  MoveLoop.move_at
  MoveLoop.mt_kt
  MoveLoop.uu
  MoveLoop.ut
  MoveLoop.round_un
  MoveLoop.move_un_from
  MoveLoop.move_un
  MoveLoop.relay

/-- info: 'MoveLoop.move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveLoop.move

/-- info: 'MoveLoop.move_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveLoop.move_at

/-- info: 'MoveLoop.move_un' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveLoop.move_un

-- StallLaw: the stall of the move design as a law (head runs uniform in the entries), with its escapes (UNIV-P4-FEEDBACK §268)
#audit_clean
  StallLaw.Tm
  StallLaw.cl
  StallLaw.inst
  StallLaw.tstep
  StallLaw.thdS
  StallLaw.trun
  StallLaw.ton
  StallLaw.inst_cl
  StallLaw.inst_ton
  StallLaw.hdS_inst
  StallLaw.step_inst
  StallLaw.lift
  StallLaw.xs
  StallLaw.gen
  StallLaw.ent
  StallLaw.map_xs
  StallLaw.inst_gen
  StallLaw.uniform
  StallLaw.arrive
  StallLaw.thd
  StallLaw.targs
  StallLaw.thd_ton
  StallLaw.targs_ton
  StallLaw.thdS_ton_x
  StallLaw.ton_x_inj
  StallLaw.stop_unique
  StallLaw.arrival_unique
  StallLaw.v2
  StallLaw.junk_v2
  StallLaw.w3
  StallLaw.w2
  StallLaw.w2_take
  StallLaw.w1
  StallLaw.w45
  StallLaw.ss_gen
  StallLaw.ss_between
  StallLaw.ss_drain_law

/-- info: 'StallLaw.uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StallLaw.uniform

/-- info: 'StallLaw.w3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StallLaw.w3

/-- info: 'StallLaw.w2_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StallLaw.w2_take

/-- info: 'StallLaw.ss_drain_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StallLaw.ss_drain_law

-- FirstArrival: the generic first arrival is the first or second argument; StallLaw.w45 is vacuous (UNIV-P4-FEEDBACK §271)
#audit_clean
  FirstArrival.vfree
  FirstArrival.Hk
  FirstArrival.Sm
  FirstArrival.ip
  FirstArrival.two
  FirstArrival.gd
  FirstArrival.rb
  FirstArrival.cmb
  FirstArrival.sm
  FirstArrival.invb
  FirstArrival.hc
  FirstArrival.F
  FirstArrival.qs
  FirstArrival.and_l
  FirstArrival.and_r
  FirstArrival.sm_c
  FirstArrival.sm_h
  FirstArrival.sm_closed
  FirstArrival.cmb_cl
  FirstArrival.cmb_nc
  FirstArrival.sm_ton
  FirstArrival.fold_h
  FirstArrival.fold_ps
  FirstArrival.isEmpty_snoc
  FirstArrival.fold_ok
  FirstArrival.fold_bad
  FirstArrival.invF
  FirstArrival.ip_snoc
  FirstArrival.two_snoc
  FirstArrival.ip_C0
  FirstArrival.ip_C1
  FirstArrival.ip_C2
  FirstArrival.gd_cmb
  FirstArrival.rb_cmb
  FirstArrival.gd_cmb_cl
  FirstArrival.sS
  FirstArrival.transfer
  FirstArrival.no_bad
  FirstArrival.ip1
  FirstArrival.ip12
  FirstArrival.inv_triv
  FirstArrival.core
  FirstArrival.thd_S
  FirstArrival.ton_snoc
  FirstArrival.ton_thd_targs
  FirstArrival.tstep_ton
  FirstArrival.inv_step
  FirstArrival.inv_run
  FirstArrival.lo_of_inv
  FirstArrival.fold_xs_ok
  FirstArrival.gd_x
  FirstArrival.ip_xs
  FirstArrival.inv_init
  FirstArrival.first_arrival
  FirstArrival.vfree_cl
  FirstArrival.gen_first
  FirstArrival.gen_ge4
  FirstArrival.w45_vacuous
  FirstArrival.w3_witness

-- MoveStep: the move NOT reached; the junk of a take is the next take; three failed rounds pinned (UNIV-P4-FEEDBACK §274)
#audit_clean
  MoveStep.junk_take
  MoveStep.layer_probe
  MoveStep.relay_take
  MoveStep.D
  MoveStep.d_call
  MoveStep.self_copy
  MoveStep.bottom_cc

/-- info: 'FirstArrival.inv_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstArrival.inv_run

/-- info: 'FirstArrival.first_arrival' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstArrival.first_arrival

/-- info: 'FirstArrival.gen_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstArrival.gen_first

/-- info: 'FirstArrival.w45_vacuous' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstArrival.w45_vacuous

/-- info: 'MoveStep.junk_take' depends on axioms: [propext] -/
#guard_msgs in #print axioms MoveStep.junk_take

/-- info: 'MoveStep.self_copy' depends on axioms: [propext] -/
#guard_msgs in #print axioms MoveStep.self_copy

/-- info: 'MoveStep.bottom_cc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveStep.bottom_cc

-- MoveData: program with a data entry; the move NOT reached; the late law; two failed designs pinned (UNIV-P4-FEEDBACK §277)
#audit_clean
  MoveData.mv
  MoveData.req
  MoveData.Late
  MoveData.occ
  MoveData.Lch
  MoveData.req_le
  MoveData.late_ton
  MoveData.lch_le
  MoveData.late_step
  MoveData.late_run
  MoveData.late_closed
  MoveData.lch_xs
  MoveData.late_init
  MoveData.occ_of_mv
  MoveData.late_args
  MoveData.ev
  MoveData.data_take
  MoveData.data_first
  MoveData.ct
  MoveData.cc_layer
  MoveData.cc_walk
  MoveData.relay_data

/-- info: 'MoveData.late_args' depends on axioms: [propext] -/
#guard_msgs in #print axioms MoveData.late_args

/-- info: 'MoveData.data_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveData.data_take

/-- info: 'MoveData.cc_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MoveData.cc_walk

/-- info: 'MoveData.relay_data' depends on axioms: [propext] -/
#guard_msgs in #print axioms MoveData.relay_data

-- TriDec: triangular decrement NOT reached; round 1 in full, the handle tower over the input, one failed design (UNIV-P4-FEEDBACK §280)
#audit_clean
  TriDec.lt
  TriDec.items
  TriDec.write_layer
  TriDec.unroll
  TriDec.round_one_full
  TriDec.sg_item

/-- info: 'TriDec.unroll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TriDec.unroll

/-- info: 'TriDec.round_one_full' depends on axioms: [propext] -/
#guard_msgs in #print axioms TriDec.round_one_full

/-- info: 'TriDec.sg_item' depends on axioms: [propext] -/
#guard_msgs in #print axioms TriDec.sg_item

-- FetchLoop: the E = S fetch in the library; the fetch law for every round; the loop NOT reached; two designs pinned (UNIV-P4-FEEDBACK §283)
#audit_clean
  FetchLoop.fetch_any
  FetchLoop.fetch_any_last
  FetchLoop.fetch_one
  FetchLoop.fetch_last
  FetchLoop.s_unit
  FetchLoop.s_exit
  FetchLoop.third_entry
  FetchLoop.fetch_le
  FetchLoop.fetch_eq
  FetchLoop.round_fetch
  FetchLoop.round_fetch_eq
  FetchLoop.qh
  FetchLoop.vv
  FetchLoop.x1
  FetchLoop.two_fetch
  FetchLoop.round_two
  FetchLoop.two_exit
  FetchLoop.round_two_exit
  FetchLoop.wb
  FetchLoop.d2_back
  FetchLoop.d2_next

/-- info: 'FetchLoop.fetch_any' depends on axioms: [propext] -/
#guard_msgs in #print axioms FetchLoop.fetch_any

/-- info: 'FetchLoop.fetch_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FetchLoop.fetch_one

/-- info: 'FetchLoop.fetch_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FetchLoop.fetch_le

/-- info: 'FetchLoop.round_fetch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FetchLoop.round_fetch

/-- info: 'FetchLoop.two_fetch' depends on axioms: [propext] -/
#guard_msgs in #print axioms FetchLoop.two_fetch

/-- info: 'FetchLoop.d2_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms FetchLoop.d2_back

-- Adjacency: the adjacency calculus (entry list after a step, pairs, births, drift) (UNIV-P4-FEEDBACK §289, §290)
#audit_clean
  Adjacency.step_entries
  Adjacency.step_of
  Adjacency.hd1
  Adjacency.Nb
  Adjacency.Nb.here
  Adjacency.Nb.there
  Adjacency.nb_append
  Adjacency.nb_step
  Adjacency.occ_self_on
  Adjacency.occ_prefix
  Adjacency.occ_mem
  Adjacency.occ_on
  Adjacency.Adj
  Adjacency.adj_of_on
  Adjacency.adj_sub
  Adjacency.adj_step
  Adjacency.Good
  Adjacency.adj_run
  Adjacency.AOcc
  Adjacency.aocc_of_occ
  Adjacency.aocc_mem
  Adjacency.aocc_step
  Adjacency.back
  Adjacency.born
  Adjacency.occ_step
  Adjacency.made
  Adjacency.step_spine'
  Adjacency.made_spine'
  Adjacency.args_onS
  Adjacency.step_suffix
  Adjacency.kept_run
  Adjacency.drift_run
  Adjacency.bare_step
  Adjacency.on_spine
  Adjacency.fire_drift
  Adjacency.fire_handle
  Adjacency.layer_drift
  Adjacency.layer_drift_unit
  Adjacency.join_drift0
  Adjacency.sg_pass
  Adjacency.join_layer_steps

/-- info: 'Adjacency.step_entries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.step_entries

/-- info: 'Adjacency.adj_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.adj_run

/-- info: 'Adjacency.born' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.born

/-- info: 'Adjacency.made' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.made

/-- info: 'Adjacency.made_spine'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.made_spine'

/-- info: 'Adjacency.drift_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.drift_run

/-- info: 'Adjacency.fire_drift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.fire_drift

/-- info: 'Adjacency.layer_drift_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.layer_drift_unit

/-- info: 'Adjacency.join_drift0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Adjacency.join_drift0

/-- info: 'Adjacency.join_layer_steps' depends on axioms: [propext] -/
#guard_msgs in #print axioms Adjacency.join_layer_steps


-- ReturnLaw: RETURN-N NOT reached; the shape of a return (all E, M); the inert bottom (UNIV-P4-FEEDBACK §289, §290)
#audit_clean
  ReturnLaw.occ_of_aocc
  ReturnLaw.return_shape
  ReturnLaw.tw_succ_ne_cc
  ReturnLaw.sz_S
  ReturnLaw.not_in_rs
  ReturnLaw.round_shape
  ReturnLaw.hd_prefix
  ReturnLaw.hd_pos
  ReturnLaw.hdS_on_false
  ReturnLaw.return_inert
  ReturnLaw.I_not_T3
  ReturnLaw.I_tw
  ReturnLaw.I_in_twI
  ReturnLaw.big_twI
  ReturnLaw.noN_twI
  ReturnLaw.round_shape_I

/-- info: 'ReturnLaw.return_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnLaw.return_shape

/-- info: 'ReturnLaw.round_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnLaw.round_shape

/-- info: 'ReturnLaw.round_shape_I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnLaw.round_shape_I

/-- info: 'ReturnLaw.return_inert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReturnLaw.return_inert


-- ArrNotRegular: the arrival set is not recognised by a finite bottom-up tree automaton, also over S and K only (UNIV-P4-FEEDBACK §291, §292)
#audit_clean
  ArrNotRegular.Arr
  ArrNotRegular.hdK_on
  ArrNotRegular.hdS_on
  ArrNotRegular.hdS_of_hdK
  ArrNotRegular.Hd.drop
  ArrNotRegular.not_arr_stuck
  ArrNotRegular.not_arr_of
  ArrNotRegular.Sink
  ArrNotRegular.fam
  ArrNotRegular.arr_le
  ArrNotRegular.not_arr_gt
  ArrNotRegular.arr_iff
  ArrNotRegular.FinAlg
  ArrNotRegular.FinAlg.eval
  ArrNotRegular.FinAlg.Rec
  ArrNotRegular.scan
  ArrNotRegular.php
  ArrNotRegular.same_state
  ArrNotRegular.not_rec_of_sink
  ArrNotRegular.sink_I
  ArrNotRegular.arr_not_regular
  ArrNotRegular.NoI
  ArrNotRegular.pure_noI
  ArrNotRegular.pure_hdS
  ArrNotRegular.om
  ArrNotRegular.om_pure
  ArrNotRegular.om_no_hnf
  ArrNotRegular.endless
  ArrNotRegular.sink_of_no_hnf
  ArrNotRegular.sink_om
  ArrNotRegular.tw_noI
  ArrNotRegular.fam_noI
  ArrNotRegular.arr_not_regular_SK
  ArrNotRegular.arr_not_regular'
  ArrNotRegular.F
  ArrNotRegular.om_eq

/-- info: 'ArrNotRegular.arr_not_regular' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrNotRegular.arr_not_regular

/-- info: 'ArrNotRegular.arr_not_regular_SK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrNotRegular.arr_not_regular_SK

/-- info: 'ArrNotRegular.arr_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrNotRegular.arr_iff

/-- info: 'ArrNotRegular.sink_om' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrNotRegular.sink_om


-- Rebase: a made counter over the input is "if k < n then e else M" for every e; the natural lead is a dead end (UNIV-P4-FEEDBACK §297)
#audit_clean
  Rebase.al
  Rebase.at_
  Rebase.pw
  Rebase.jl
  Rebase.al_step
  Rebase.iter
  Rebase.write_al
  Rebase.self_al
  Rebase.lead_mu
  Rebase.ul
  Rebase.ut
  Rebase.uj
  Rebase.ul_step
  Rebase.tw_un
  Rebase.rebase
  Rebase.cmp_gt'
  Rebase.cmp_le'
  Rebase.ct
  Rebase.cond_lt
  Rebase.cond_ge
  Rebase.cond_zero
  Rebase.hd_
  Rebase.write_test
  Rebase.dead_end

/-- info: 'Rebase.iter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rebase.iter

/-- info: 'Rebase.rebase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rebase.rebase

/-- info: 'Rebase.cond_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rebase.cond_lt

/-- info: 'Rebase.cond_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rebase.cond_ge

/-- info: 'Rebase.cond_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rebase.cond_zero

/-- info: 'Rebase.dead_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rebase.dead_end


-- SlotLaw: the input as a handle S U a; the compare's junk unwinds to the free slot a (k < n), exit to M (n ≤ k) (UNIV-P4-FEEDBACK §298)
#audit_clean
  SlotLaw.xv
  SlotLaw.hc
  SlotLaw.vs
  SlotLaw.hc_eq
  SlotLaw.lay
  SlotLaw.bot
  SlotLaw.bot_exit
  SlotLaw.lay_exit
  SlotLaw.up24
  SlotLaw.up21
  SlotLaw.walk
  SlotLaw.up24x
  SlotLaw.up21x
  SlotLaw.chain
  SlotLaw.unwind_one
  SlotLaw.unwind_succ
  SlotLaw.exit_eq
  SlotLaw.exit_lt
  SlotLaw.slot_law
  SlotLaw.exit_law
  SlotLaw.start
  SlotLaw.push

/-- info: 'SlotLaw.slot_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotLaw.slot_law

/-- info: 'SlotLaw.exit_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotLaw.exit_law

/-- info: 'SlotLaw.start' depends on axioms: [propext] -/
#guard_msgs in #print axioms SlotLaw.start


-- SlotRound: a round with a free continuation (every k, n), the exit, a PREPAID loop (not a loop by a fixed program) (UNIV-P4-FEEDBACK §299)
#audit_clean
  SlotRound.T3
  SlotRound.Yw
  SlotRound.Zl
  SlotRound.Vis
  SlotRound.lead_start
  SlotRound.fire_vis
  SlotRound.fall
  SlotRound.round
  SlotRound.exit
  SlotRound.Zn
  SlotRound.st
  SlotRound.rounds
  SlotRound.search
  SlotRound.search_r
  SlotRound.peel
  SlotRound.peel_on
  SlotRound.view
  SlotRound.round1
  SlotRound.round2
  SlotRound.round3
  SlotRound.exit1_eq
  SlotRound.exit1_lt
  SlotRound.exit2_eq
  SlotRound.exit2_lt
  SlotRound.three_rounds
  SlotRound.exit3_eq_aux

/-- info: 'SlotRound.round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotRound.round

/-- info: 'SlotRound.exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotRound.exit

/-- info: 'SlotRound.rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotRound.rounds

/-- info: 'SlotRound.search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotRound.search

/-- info: 'SlotRound.three_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotRound.three_rounds


-- SlotParts: parts and pinned dead ends (UNIV-P4-FEEDBACK §296)
#audit_clean
  SlotParts.pile_resume
  SlotParts.kt_refire
  SlotParts.α
  SlotParts.finish
  SlotParts.finish5

/-- info: 'SlotParts.finish5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SlotParts.finish5


-- Predecessor: the backward calculus of head steps, the self-order law, two regress lemmas (UNIV-P4-FEEDBACK §305, §309)
#audit_clean
  Predecessor.on_append
  Predecessor.pred_iff
  Predecessor.zl_pred
  Predecessor.Lsp
  Predecessor.Bad
  Predecessor.lsp_occ
  Predecessor.lsp_on
  Predecessor.lsp_on_of_mem
  Predecessor.lsp_of_occ_head
  Predecessor.bad_step
  Predecessor.bad_run
  Predecessor.self_app_needs_reassembly
  Predecessor.reassembly_example
  Predecessor.reassemble
  Predecessor.gadget
  Predecessor.skel
  Predecessor.fn_not_entry
  Predecessor.prefix_was_arg
  Predecessor.alpha_open
  Predecessor.alpha_birth

/-- info: 'Predecessor.pred_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Predecessor.pred_iff

/-- info: 'Predecessor.bad_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Predecessor.bad_run

/-- info: 'Predecessor.self_app_needs_reassembly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Predecessor.self_app_needs_reassembly

/-- info: 'Predecessor.reassembly_example' depends on axioms: [propext] -/
#guard_msgs in #print axioms Predecessor.reassembly_example

/-- info: 'Predecessor.fn_not_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Predecessor.fn_not_entry

/-- info: 'Predecessor.prefix_was_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Predecessor.prefix_was_arg


-- Taint: a taint-order invariant of head runs; no writer of ul over an opaque right-nested atom (UNIV-P4-FEEDBACK §304)
#audit_clean
  Taint.Good
  Taint.Has
  Taint.good_head
  Taint.good_swap
  Taint.good_step
  Taint.good_hd
  Taint.good_sub
  Taint.no_inverted
  Taint.no_al
  Taint.no_ul
  Taint.good_on
  Taint.tb
  Taint.tb_app
  Taint.good_clean
  Taint.good_code_data
  Taint.no_writer
  Taint.no_writer_FX
  Taint.no_writer_FGX
  Taint.zl_not_good
  Taint.vis_good
  Taint.spine_birth
  Taint.chain
  Taint.chain_ul
  Taint.two_behind
  Taint.sb
  Taint.sb_on
  Taint.sb_hd
  Taint.front_copy_fired

/-- info: 'Taint.good_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Taint.good_step

/-- info: 'Taint.no_inverted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Taint.no_inverted

/-- info: 'Taint.no_ul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Taint.no_ul

/-- info: 'Taint.no_writer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Taint.no_writer

/-- info: 'Taint.sb_hd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Taint.sb_hd


-- NoWriter: the made count as a unit tower over a fixed e; where its pieces stand after the test; NOT a loop (UNIV-P4-FEEDBACK §304, §307, §308)
#audit_clean
  NoWriter.incr
  NoWriter.incr_lt
  NoWriter.incr_ge
  NoWriter.chain_bottom
  NoWriter.chain_link
  NoWriter.take
  NoWriter.keep_lt
  NoWriter.CR
  NoWriter.build
  NoWriter.e_first
  NoWriter.e_second
  NoWriter.fired_new
  NoWriter.rests_meet
  NoWriter.g_fires
  NoWriter.g_fires_T3
  NoWriter.peel
  NoWriter.hh_unwind
  NoWriter.inner_fires
  NoWriter.top_calls_e
  NoWriter.hh_top

/-- info: 'NoWriter.incr_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoWriter.incr_lt

/-- info: 'NoWriter.incr_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoWriter.incr_ge

/-- info: 'NoWriter.keep_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoWriter.keep_lt

/-- info: 'NoWriter.build' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoWriter.build

/-- info: 'NoWriter.rests_meet' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoWriter.rests_meet

/-- info: 'NoWriter.hh_unwind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoWriter.hh_unwind


-- FreeRound: the round for any slot; CONDITIONAL loop theorems (hypotheses not constructed); marked-copy model; cc-nest; SelfWrite rows (UNIV-P4-FEEDBACK §306, §310, §311)
#audit_clean
  FreeRound.hasK
  FreeRound.hasK_app
  FreeRound.NoMeet
  FreeRound.Has
  FreeRound.nm_head
  FreeRound.not_true_false
  FreeRound.nm_swap
  FreeRound.nm_step
  FreeRound.nm_hd
  FreeRound.nm_sub
  FreeRound.never_meets
  FreeRound.never_KK
  FreeRound.nm_clean
  FreeRound.nm_on
  FreeRound.clean_ne_K
  FreeRound.dd_never
  FreeRound.wrapped_start
  FreeRound.front_step
  FreeRound.front_two
  FreeRound.free_round
  FreeRound.free_exit
  FreeRound.loop_of_piece
  FreeRound.g5
  FreeRound.gv1
  FreeRound.gH
  FreeRound.gH1
  FreeRound.gH2
  FreeRound.reassemble
  FreeRound.reassemble3
  FreeRound.skeleton
  FreeRound.loop_of_L
  FreeRound.fire_any
  FreeRound.skeleton_gen
  FreeRound.call3
  FreeRound.dead_wrapper
  FreeRound.dead_dd
  FreeRound.nest
  FreeRound.pass2
  FreeRound.nest_pass
  FreeRound.front_fired
  FreeRound.bottomA
  FreeRound.test_of_nest
  FreeRound.top_open
  FreeRound.inc_junk
  FreeRound.mode1
  FreeRound.B4
  FreeRound.B3
  FreeRound.B2
  FreeRound.c_eq
  FreeRound.G
  FreeRound.H
  FreeRound.A2
  FreeRound.D
  FreeRound.E
  FreeRound.F
  FreeRound.Z
  FreeRound.new_eq
  FreeRound.r1
  FreeRound.r3
  FreeRound.r9
  FreeRound.r12
  FreeRound.r15
  FreeRound.r19
  FreeRound.r22
  FreeRound.r23
  FreeRound.w6
  FreeRound.w7
  FreeRound.test_then_walk

/-- info: 'FreeRound.free_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FreeRound.free_round

/-- info: 'FreeRound.free_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FreeRound.free_exit

/-- info: 'FreeRound.loop_of_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FreeRound.loop_of_piece

/-- info: 'FreeRound.loop_of_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FreeRound.loop_of_L

/-- info: 'FreeRound.dd_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FreeRound.dd_never

/-- info: 'FreeRound.nest_pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FreeRound.nest_pass

/-- info: 'FreeRound.test_of_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FreeRound.test_of_nest

/-- info: 'FreeRound.inc_junk' depends on axioms: [propext] -/
#guard_msgs in #print axioms FreeRound.inc_junk

/-- info: 'FreeRound.test_then_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FreeRound.test_then_walk

-- NoQuine: a pure-S program run on opaque arguments is never re-born as an argument (UNIV-P4-FEEDBACK §313)
#audit_clean
  NoQuine.lift
  NoQuine.occ_sub
  NoQuine.wstep_on
  NoQuine.plus
  NoQuine.tb_or
  NoQuine.tb_on
  NoQuine.tb_occ
  NoQuine.pure_of_tb
  NoQuine.tb_of_pure
  NoQuine.Der
  NoQuine.redex_clean
  NoQuine.one
  NoQuine.run
  NoQuine.never_arg
  NoQuine.occ_S
  NoQuine.not_occ_app
  NoQuine.no_open_piece
  NoQuine.hW_const
  NoQuine.no_pure_birth
  NoQuine.no_step7
  NoQuine.good_occ
  NoQuine.opaqueArgs
  NoQuine.opaque_needed
  NoQuine.pure_parts_needed
  NoQuine.prefix_needed

/-- info: 'NoQuine.never_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoQuine.never_arg

/-- info: 'NoQuine.no_open_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoQuine.no_open_piece

/-- info: 'NoQuine.hW_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoQuine.hW_const

/-- info: 'NoQuine.no_step7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoQuine.no_step7

/-- info: 'NoQuine.opaqueArgs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoQuine.opaqueArgs

-- FirstTouch: the first touch of an untouched entry (fusion / carry); the holder left of the counter; ASCENT for ranks of leaf occurrences (UNIV-P4-FEEDBACK §319, §320)
#audit_clean
  FirstTouch.rsuf_app
  FirstTouch.FT
  FirstTouch.Fusion
  FirstTouch.Carry
  FirstTouch.ft_start
  FirstTouch.fusion_ft
  FirstTouch.carry_ft
  FirstTouch.fusion_next
  FirstTouch.carry_next
  FirstTouch.ft_cases
  FirstTouch.ft_step
  FirstTouch.hd_succ_inv
  FirstTouch.until_run
  FirstTouch.first_touch
  FirstTouch.rsuf_tn
  FirstTouch.tn_on_head
  FirstTouch.tn_on_mem
  FirstTouch.tn_on_elim
  FirstTouch.FTp
  FirstTouch.FT0
  FirstTouch.FusionT
  FirstTouch.ftp_step
  FirstTouch.ft0_step
  FirstTouch.ft_of_left
  FirstTouch.run_left
  FirstTouch.touch_left
  FirstTouch.LT
  FirstTouch.er
  FirstTouch.lrm
  FirstTouch.LMono
  FirstTouch.lon
  FirstTouch.LStep
  FirstTouch.LHd
  FirstTouch.LOcc
  FirstTouch.er_lon
  FirstTouch.lt_inv
  FirstTouch.lmono_head
  FirstTouch.lmono_swap
  FirstTouch.lift_step
  FirstTouch.ascent
  FirstTouch.lmono_occ
  FirstTouch.lmono_spine
  FirstTouch.ascent_args
  FirstTouch.cst
  FirstTouch.er_cst
  FirstTouch.lrm_cst
  FirstTouch.lmono_cst
  FirstTouch.start3
  FirstTouch.er_start3
  FirstTouch.lmono_tail3
  FirstTouch.lmono_start3
  FirstTouch.ascent3
  FirstTouch.no_descent
  FirstTouch.HasR
  FirstTouch.hasr_lon_head
  FirstTouch.hasr_lon_mem
  FirstTouch.hasr_lon_elim
  FirstTouch.lstep_ranks
  FirstTouch.lhd_ranks
  FirstTouch.lstep_er
  FirstTouch.lhd_er
  FirstTouch.round_no_descent
  FirstTouch.touch_carry
  FirstTouch.touch_fusion
  FirstTouch.touch_tainted
  FirstTouch.wrap_called
  FirstTouch.HasGe
  FirstTouch.hasge_lrm
  FirstTouch.no_descent_strong
  FirstTouch.lead_after_fusion
  FirstTouch.q_gets_both
  FirstTouch.post_fusion

/-- info: 'FirstTouch.first_touch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstTouch.first_touch

/-- info: 'FirstTouch.touch_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstTouch.touch_left

/-- info: 'FirstTouch.ascent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstTouch.ascent

/-- info: 'FirstTouch.no_descent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstTouch.no_descent

/-- info: 'FirstTouch.round_no_descent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstTouch.round_no_descent

/-- info: 'FirstTouch.no_descent_strong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstTouch.no_descent_strong

-- PassiveNoGo: with the holder an inert atom K, nothing containing K is applied to a unit S τ (both orders); the test state with slot f σ⁺ is not reached (UNIV-P4-FEEDBACK §323)
#audit_clean
  PassiveNoGo.Inv
  PassiveNoGo.inv_head
  PassiveNoGo.inv_swap
  PassiveNoGo.inv_step
  PassiveNoGo.inv_hd
  PassiveNoGo.inv_sub
  PassiveNoGo.no_node
  PassiveNoGo.inv_clean
  PassiveNoGo.inv_on
  PassiveNoGo.has_on_head
  PassiveNoGo.has_on_mem
  PassiveNoGo.good_of_clean
  PassiveNoGo.Pre
  PassiveNoGo.pre_inv
  PassiveNoGo.not_pre_unit
  PassiveNoGo.Cl
  PassiveNoGo.cl_left
  PassiveNoGo.sz
  PassiveNoGo.ne_unit
  PassiveNoGo.passive_entries
  PassiveNoGo.passive_left
  PassiveNoGo.passive_right
  PassiveNoGo.tK
  PassiveNoGo.tK_app
  PassiveNoGo.not_tK
  PassiveNoGo.no_unit_arg
  PassiveNoGo.passive_no_go
  PassiveNoGo.no_test_state
  PassiveNoGo.no_spine_state
  PassiveNoGo.unit_front_clean
  PassiveNoGo.counter_built
  PassiveNoGo.t3_born
  PassiveNoGo.sharp_S
  PassiveNoGo.clean_entry_behind
  PassiveNoGo.fire_keeps
  PassiveNoGo.FR
  PassiveNoGo.fr_inv
  PassiveNoGo.left_with_firing
  PassiveNoGo.cc_unfold
  PassiveNoGo.carry_lazy
  PassiveNoGo.sg_fires
  PassiveNoGo.self_release
  PassiveNoGo.fusion_node

/-- info: 'PassiveNoGo.no_node' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PassiveNoGo.no_node

/-- info: 'PassiveNoGo.passive_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PassiveNoGo.passive_left

/-- info: 'PassiveNoGo.passive_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PassiveNoGo.passive_right

/-- info: 'PassiveNoGo.no_unit_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PassiveNoGo.no_unit_arg

/-- info: 'PassiveNoGo.passive_no_go' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PassiveNoGo.passive_no_go

/-- info: 'PassiveNoGo.no_test_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PassiveNoGo.no_test_state

/-- info: 'PassiveNoGo.no_spine_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PassiveNoGo.no_spine_state

/-- info: 'PassiveNoGo.left_with_firing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PassiveNoGo.left_with_firing
-- CopyRegress: stored copies (the atom K) as arguments across firings: argument birth, never_meets, the class law, packages, descent and no rebirth of the text in the right order; the general regress slogan is false (dup) (UNIV-P4-FEEDBACK §327)
#audit_clean
  CopyRegress.thas_refl
  CopyRegress.thas_of_occ
  CopyRegress.fhas_refl
  CopyRegress.fhas_of_occ
  CopyRegress.hasK_occ
  CopyRegress.hasK_on
  CopyRegress.clean_of_not
  CopyRegress.hasK_of_tb
  CopyRegress.aocc_app
  CopyRegress.aocc_S
  CopyRegress.aocc_K
  CopyRegress.aocc_I
  CopyRegress.aocc_on
  CopyRegress.occ_entry
  CopyRegress.pre_dec
  CopyRegress.hd_arg
  CopyRegress.fire_arg
  CopyRegress.arg_birth
  CopyRegress.no_K_arg
  CopyRegress.no_slot
  CopyRegress.callback
  CopyRegress.callback_no_arg
  CopyRegress.slot_regress
  CopyRegress.after_callback
  CopyRegress.fire_nm
  CopyRegress.fr_nm
  CopyRegress.never_meets_fr
  CopyRegress.never_KK_fr
  CopyRegress.no_bare_entry
  CopyRegress.no_self_release
  CopyRegress.left_nomeet
  CopyRegress.right_nomeet
  CopyRegress.class_law
  CopyRegress.start_inv
  CopyRegress.left_start
  CopyRegress.class_left
  CopyRegress.entries_law
  CopyRegress.no_slot_shape
  CopyRegress.fr_good
  CopyRegress.class_right
  CopyRegress.right_start
  CopyRegress.entries_right
  CopyRegress.dup
  CopyRegress.isK
  CopyRegress.nArg
  CopyRegress.dup_count
  CopyRegress.package_law
  CopyRegress.clean_birth
  CopyRegress.left_descent_fails
  CopyRegress.rebirth_false
  CopyRegress.left_descent_bare
  CopyRegress.FW
  CopyRegress.fw_fr
  CopyRegress.hd_never_arg
  CopyRegress.fw_inv
  CopyRegress.descent
  CopyRegress.text_never_arg
  CopyRegress.program_never_arg
  CopyRegress.class_nonempty

/-- info: 'CopyRegress.arg_birth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.arg_birth

/-- info: 'CopyRegress.slot_regress' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.slot_regress

/-- info: 'CopyRegress.never_meets_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.never_meets_fr

/-- info: 'CopyRegress.no_bare_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.no_bare_entry

/-- info: 'CopyRegress.class_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.class_law

/-- info: 'CopyRegress.entries_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.entries_law

/-- info: 'CopyRegress.class_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.class_right

/-- info: 'CopyRegress.package_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.package_law

/-- info: 'CopyRegress.clean_birth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.clean_birth

/-- info: 'CopyRegress.descent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.descent

/-- info: 'CopyRegress.text_never_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.text_never_arg

/-- info: 'CopyRegress.program_never_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.program_never_arg

/-- info: 'CopyRegress.dup_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CopyRegress.dup_count

-- Koopman: one-step predecessors preserve recognisability (pre1_recognisable: any position; pre1_recognisable_head: head step of an S-headed term); the backward chain (pre_stable, pre_limit, stage_rec); the normal-form chain and the head chain to Arr are strictly increasing and stage n needs more than n states of a deterministic FinAlg (nf_chain, stages_and_arr) (UNIV-P4-FEEDBACK §330, §332). Reviewed
#audit_clean
  Koopman.Enc
  Koopman.Enc.fin
  Koopman.Enc.bool
  Koopman.prod_lt
  Koopman.pos_of_lt_mul
  Koopman.Enc.prod
  Koopman.Enc.option
  Koopman.Enc.map
  Koopman.Enc.set
  Koopman.Alg
  Koopman.Alg.eval
  Koopman.Alg.toFin
  Koopman.Alg.eval_toFin
  Koopman.Alg.acc_toFin
  Koopman.anyFin
  Koopman.anyFin_iff
  Koopman.Shape
  Koopman.shApp
  Koopman.shapeOf
  Koopman.shApp2_ne
  Koopman.shape_s2_inv
  Koopman.shape_k1_inv
  Koopman.shape_i_inv
  Koopman.Shape.code
  Koopman.Shape.uncode
  Koopman.Enc.shape
  Koopman.StW
  Koopman.imgL
  Koopman.imgR
  Koopman.rootW
  Koopman.imgL_iff
  Koopman.imgR_iff
  Koopman.preW
  Koopman.preW_eval
  Koopman.preW_acc
  Koopman.encW
  Koopman.pre1_recognisable
  Koopman.set_M
  Koopman.encW_M
  Koopman.HStep
  Koopman.StH
  Koopman.rootH
  Koopman.preH
  Koopman.hr
  Koopman.hr_app
  Koopman.preH_eval
  Koopman.hr_acc
  Koopman.preH_acc
  Koopman.encH
  Koopman.pre1_recognisable_head
  Koopman.encH_M
  Koopman.Pre
  Koopman.Path
  Koopman.pre_base
  Koopman.pre_mono
  Koopman.pre_add
  Koopman.pre_le
  Koopman.pre_succ_iff
  Koopman.pre_iff
  Koopman.pre_stable
  Koopman.pre_limit
  Koopman.pre_congr
  Koopman.stage_rec
  Koopman.path_wsteps
  Koopman.wsteps_path
  Koopman.path_hd
  Koopman.hd_path
  Koopman.collide
  Koopman.isS0
  Koopman.isS1
  Koopman.isS2
  Koopman.rc
  Koopman.isS1_step
  Koopman.isS2_step
  Koopman.isS2_inv
  Koopman.rc_app_ge
  Koopman.rc_step
  Koopman.rc_path
  Koopman.rc_normal
  Koopman.rc_le_of_stage
  Koopman.normal_S
  Koopman.normal_S1
  Koopman.normal_S2
  Koopman.tn
  Koopman.nn
  Koopman.tn_pure
  Koopman.nn_normal
  Koopman.rc_tn
  Koopman.path_right
  Koopman.tn_path
  Koopman.tn_stage
  Koopman.tn_stage_iff
  Koopman.nf_chain_strict
  Koopman.tn_shift
  Koopman.nf_stage_index
  Koopman.HK
  Koopman.pre_head_iff
  Koopman.arr_iff_stage
  Koopman.arrival_exact
  Koopman.kAlg
  Koopman.kAlg_eval
  Koopman.kFin
  Koopman.kFin_rec
  Koopman.head_stage_rec
  Koopman.dl
  Koopman.dl_run
  Koopman.dl_stage_iff
  Koopman.head_chain_strict
  Koopman.dl_shift
  Koopman.head_stage_index
  Koopman.fam_stage_iff
  Koopman.fam_never
  Koopman.s36_stage_index
  Koopman.stages_and_arr
  Koopman.dl_noI
  Koopman.Q4
  Koopman.Q4.ok
  Koopman.app4
  Koopman.nfAlg
  Koopman.Inv
  Koopman.inv_ok
  Koopman.nf_inv
  Koopman.encQ4
  Koopman.nfFin
  Koopman.nfFin_N
  Koopman.nfFin_rec
  Koopman.nf_stage_rec
  Koopman.nf_chain
  Koopman.head_stage_index_SK

/-- info: 'Koopman.pre1_recognisable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koopman.pre1_recognisable

/-- info: 'Koopman.pre1_recognisable_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms Koopman.pre1_recognisable_head

/-- info: 'Koopman.pre_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koopman.pre_limit

/-- info: 'Koopman.nf_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koopman.nf_chain

/-- info: 'Koopman.head_stage_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koopman.head_stage_index

/-- info: 'Koopman.stages_and_arr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Koopman.stages_and_arr

-- Eden: backward head steps (predecessors, Garden of Eden terms, chain_bound: a head S-run into t has fewer than |t|^|t| steps); births (born_or, freeze, two_front, lead_assembly, possibly vacuous); the round start (target_eden, lead_two_front; target_in_FR: the class law of CopyRegress does not exclude it); the anchor (anchor_opens, anchor_two). Reviewed
#audit_clean
  Eden.HasPred
  Eden.hasPred_iff
  Eden.pred_at
  Eden.pred_first
  Eden.pred_unique
  Eden.two_preds
  Eden.EdenL
  Eden.eden_onS
  Eden.eden_atoms
  Eden.eden_SSSS
  Eden.pred_front
  Eden.sz_on_shift
  Eden.sz_step
  Eden.sz_step_le
  Eden.sz_hd
  Eden.key
  Eden.key_lt
  Eden.key_on
  Eden.len_le_sz
  Eden.key_step
  Eden.key_run
  Eden.chain_bound
  Eden.no_cycle
  Eden.pure_back
  Eden.ancestors
  Eden.first_entry_arg
  Eden.born_or
  Eden.hd_last
  Eden.freeze
  Eden.born_app
  Eden.aocc_in
  Eden.pred2
  Eden.two_front
  Eden.lazy_birth
  Eden.Aw
  Eden.zl_eq
  Eden.tw_ne_T3
  Eden.lead_front
  Eden.lead_eden
  Eden.target_eden
  Eden.target_pred
  Eden.lead_depth2
  Eden.lead_from_tower
  Eden.lead_assembly
  Eden.lead_two_front
  Eden.target_in_FR
  Eden.Zs
  Eden.anchor7
  Eden.anchor6
  Eden.anchor5
  Eden.anchor4
  Eden.anchor3
  Eden.anchor2
  Eden.anchor1
  Eden.anchor_chain
  Eden.anchor_opens
  Eden.anchor_two

/-- info: 'Eden.hasPred_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.hasPred_iff

/-- info: 'Eden.pred_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms Eden.pred_unique

/-- info: 'Eden.chain_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.chain_bound

/-- info: 'Eden.no_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.no_cycle

/-- info: 'Eden.target_eden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.target_eden

/-- info: 'Eden.freeze' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.freeze

/-- info: 'Eden.two_front' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.two_front

/-- info: 'Eden.lead_assembly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.lead_assembly

/-- info: 'Eden.lead_two_front' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.lead_two_front

/-- info: 'Eden.anchor_opens' depends on axioms: [propext] -/
#guard_msgs in #print axioms Eden.anchor_opens

/-- info: 'Eden.anchor_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Eden.anchor_two

/-- info: 'Eden.target_in_FR' depends on axioms: [propext] -/
#guard_msgs in #print axioms Eden.target_in_FR

-- PackageBody: the term in front of a bare stored copy (a body) is a Desc-descendant of the program text B alone (bodies_from_program, package_der; σ and fired text contribute no subterm, selection not excluded); FK strictly inside FR tK (fk_strict); loose_false (clean-part form) and arg_side (K-containing-part form); normal_program_bodies; chain3; last-entry wrapper laws (no_unit_handoff, no_two_units, ntu_instance). Reviewed
#audit_clean
  PackageBody.BStep
  PackageBody.Desc
  PackageBody.Desc.trans
  PackageBody.body_step
  PackageBody.body_hd
  PackageBody.body_fire
  PackageBody.FK
  PackageBody.fk_fr
  PackageBody.fw_fk
  PackageBody.body_law
  PackageBody.body_clean
  PackageBody.start_bodies
  PackageBody.bodies_from_start
  PackageBody.bodies_from_program
  PackageBody.desc_der
  PackageBody.package_der
  PackageBody.content_der
  PackageBody.package_content
  PackageBody.sub_lt
  PackageBody.no_self_desc
  PackageBody.no_self_package
  PackageBody.clean_ac
  PackageBody.hasK_on_false
  PackageBody.clean_spine
  PackageBody.Normal
  PackageBody.normal_occ
  PackageBody.normal_steps
  PackageBody.nB
  PackageBody.nσ
  PackageBody.der_normal
  PackageBody.normal_program_bodies
  PackageBody.loose_run
  PackageBody.loose_run_sym
  PackageBody.loose_false
  PackageBody.arg_side
  PackageBody.open_dup
  PackageBody.open_fuse
  PackageBody.open_fire
  PackageBody.t3_open
  PackageBody.f0
  PackageBody.f1
  PackageBody.f2
  PackageBody.f3
  PackageBody.j0
  PackageBody.j1
  PackageBody.j2
  PackageBody.chain_a
  PackageBody.chain_b
  PackageBody.chain_c
  PackageBody.chain3
  PackageBody.chain3_direct
  PackageBody.t3_desc
  PackageBody.chain_desc
  PackageBody.chain_grows
  PackageBody.chain_not_contained
  PackageBody.incr_stop
  PackageBody.desc_S
  PackageBody.fr_liberal_breaks
  PackageBody.fk_strict
  PackageBody.step_on
  PackageBody.step_of_step?
  PackageBody.hd_steps
  PackageBody.steps_pure
  PackageBody.own_run_wrap
  PackageBody.wrap_inv
  PackageBody.wrap_linear
  PackageBody.wrap_small
  PackageBody.no_unit_wrap
  PackageBody.no_unit_handoff
  PackageBody.no_unit_package
  PackageBody.dup_after_run
  PackageBody.wrap_trans
  PackageBody.first_wrapper
  PackageBody.second_wrapper
  PackageBody.no_two_units
  PackageBody.no_two_units_size
  PackageBody.pS
  PackageBody.ntu_instance

/-- info: 'PackageBody.body_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.body_law

/-- info: 'PackageBody.bodies_from_program' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.bodies_from_program

/-- info: 'PackageBody.package_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.package_der

/-- info: 'PackageBody.normal_program_bodies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.normal_program_bodies

/-- info: 'PackageBody.fk_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.fk_strict

/-- info: 'PackageBody.arg_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.arg_side

/-- info: 'PackageBody.loose_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms PackageBody.loose_false

/-- info: 'PackageBody.no_self_package' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.no_self_package

/-- info: 'PackageBody.chain3' depends on axioms: [propext] -/
#guard_msgs in #print axioms PackageBody.chain3

/-- info: 'PackageBody.no_unit_handoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.no_unit_handoff

/-- info: 'PackageBody.no_two_units' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PackageBody.no_two_units

-- SpineQueue: positions of entries along head runs (position map nx/step_get/trk, queue among original entries, far_trk), the potential ex and its exact balance (ex_run, far_exact; far_cost with the - ex a' term, coord_counter), potential 0 = right comb, right spine (rl_hd), marked model (tainted_gains, bound attained: tainted_tight). Reviewed
#audit_clean
  SpineQueue.tot
  SpineQueue.zeros
  SpineQueue.Run
  SpineQueue.Run.hd
  SpineQueue.step_inv
  SpineQueue.run_of_hd
  SpineQueue.nx
  SpineQueue.trk
  SpineQueue.get_app
  SpineQueue.step_get
  SpineQueue.step_new
  SpineQueue.trk_entry
  SpineQueue.nx_lt
  SpineQueue.nx_front
  SpineQueue.nx_gap
  SpineQueue.trk_order
  SpineQueue.trk_behind
  SpineQueue.queue
  SpineQueue.Far
  SpineQueue.far_trk
  SpineQueue.no_free_return
  SpineQueue.len_run
  SpineQueue.next_wide
  SpineQueue.next_call
  SpineQueue.ex
  SpineQueue.args_ne
  SpineQueue.ex_atom
  SpineQueue.ex_first
  SpineQueue.sumex
  SpineQueue.gains
  SpineQueue.gains_le
  SpineQueue.ex_run
  SpineQueue.return_cost
  SpineQueue.far_cost
  SpineQueue.far_exact
  SpineQueue.Comb
  SpineQueue.comb_of_ex
  SpineQueue.ex_of_comb
  SpineQueue.rc
  SpineQueue.ex_rc
  SpineQueue.pure_gain
  SpineQueue.ex_table
  SpineQueue.Run.apps
  SpineQueue.hd_step
  SpineQueue.call_is_S
  SpineQueue.stack_return
  SpineQueue.coord_counter
  SpineQueue.gl
  SpineQueue.last_step
  SpineQueue.rl
  SpineQueue.rl_on
  SpineQueue.rl_last
  SpineQueue.rl_step
  SpineQueue.rl_hd
  SpineQueue.last_index
  SpineQueue.hasK_rc
  SpineQueue.rc_not_pre
  SpineQueue.clean_third
  SpineQueue.run_inv
  SpineQueue.tainted_calls
  SpineQueue.comb_call_clean
  SpineQueue.run_hdS
  SpineQueue.kcomb_no_call
  SpineQueue.pre_ex
  SpineQueue.tainted_gains
  SpineQueue.tainted_far
  SpineQueue.tainted_tight
  SpineQueue.clockB
  SpineQueue.clockW
  SpineQueue.clock_law

/-- info: 'SpineQueue.ex_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineQueue.ex_run

/-- info: 'SpineQueue.far_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineQueue.far_cost

/-- info: 'SpineQueue.far_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineQueue.far_exact

/-- info: 'SpineQueue.queue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineQueue.queue

/-- info: 'SpineQueue.rl_hd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineQueue.rl_hd

/-- info: 'SpineQueue.tainted_gains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineQueue.tainted_gains

/-- info: 'SpineQueue.tainted_tight' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineQueue.tainted_tight

-- ForLoop: counted loop over W-numerals with any body (forloop, exact n (k+2)); bodies and counts; the passenger law at the inert bottom Z := K (passenger_law, no_W_body, no_reentry; uniform in the bottom, nothing about a fixed pure bottom); pure_to_marked. Reviewed
#audit_clean
  ForLoop.b
  ForLoop.W
  ForLoop.P
  ForLoop.Nm
  ForLoop.b_run_s
  ForLoop.w_run_s
  ForLoop.u_rule
  ForLoop.level_S
  ForLoop.b_level_S
  ForLoop.hdS_on
  ForLoop.forloopQ
  ForLoop.forloop
  ForLoop.body_SS
  ForLoop.body_clock
  ForLoop.body_wrap
  ForLoop.body_num
  ForLoop.inner
  ForLoop.inner_walk
  ForLoop.inner_bottom
  ForLoop.body_rounds
  ForLoop.count_SS
  ForLoop.count_clock
  ForLoop.rounds
  ForLoop.count_wrap
  ForLoop.exit_stops
  ForLoop.num_zero_exit
  ForLoop.num_not_persist
  ForLoop.no_step_to_S
  ForLoop.no_step_to_SA
  ForLoop.stop_shape
  ForLoop.stop_shape_run
  ForLoop.stop_SZ
  ForLoop.zplus_run
  ForLoop.no_reentry
  ForLoop.swap
  ForLoop.node
  ForLoop.clean
  ForLoop.cl_app
  ForLoop.Nm_clean
  ForLoop.start_inv
  ForLoop.not_pre_inc
  ForLoop.no_inc
  ForLoop.no_inc_call
  ForLoop.start_not_inv
  ForLoop.hdS_pure
  ForLoop.hasK_pure
  ForLoop.er_step_none
  ForLoop.hdK_on
  ForLoop.spineK
  ForLoop.er_on
  ForLoop.head_cases
  ForLoop.pure_to_marked
  ForLoop.passenger_law
  ForLoop.body_passenger
  ForLoop.no_const_inc
  ForLoop.no_W_inc
  ForLoop.no_W_body

/-- info: 'ForLoop.forloop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ForLoop.forloop

/-- info: 'ForLoop.num_not_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ForLoop.num_not_persist

/-- info: 'ForLoop.no_reentry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ForLoop.no_reentry

/-- info: 'ForLoop.pure_to_marked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ForLoop.pure_to_marked

/-- info: 'ForLoop.passenger_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ForLoop.passenger_law

/-- info: 'ForLoop.body_passenger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ForLoop.body_passenger

/-- info: 'ForLoop.no_W_body' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ForLoop.no_W_body

-- WordReader: a fixed encoding of words over three letters read to the bottom by the visitor S S with a state bit (run); decides/decides_iff/decides_any (K iff no c, I iff some c); excl; flip question open (S_kind0, S_one_first, one_T). Reviewed
#audit_clean
  WordReader.v
  WordReader.jl
  WordReader.fire
  WordReader.Sym
  WordReader.code
  WordReader.wd
  WordReader.one
  WordReader.step_b
  WordReader.step_c
  WordReader.step_a
  WordReader.step_a0
  WordReader.step_a1
  WordReader.Bot
  WordReader.exit0
  WordReader.exit1
  WordReader.St
  WordReader.fin
  WordReader.cost
  WordReader.run
  WordReader.hasC
  WordReader.fin_false
  WordReader.fin_spec
  WordReader.decides
  WordReader.excl
  WordReader.decides_iff
  WordReader.decides_any
  WordReader.code_pure
  WordReader.become
  WordReader.push_thunk
  WordReader.push_end
  WordReader.push_state
  WordReader.fresh0
  WordReader.fresh_J
  WordReader.fresh_S
  WordReader.fresh_rot
  WordReader.S_kind0
  WordReader.S_one_first
  WordReader.a_S_one
  WordReader.bot_S_one
  WordReader.one_T

/-- info: 'WordReader.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordReader.run

/-- info: 'WordReader.decides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordReader.decides

/-- info: 'WordReader.decides_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordReader.decides_iff

/-- info: 'WordReader.decides_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordReader.decides_any

/-- info: 'WordReader.excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordReader.excl

-- SelectorReader: words as nests of one-hole contexts (keep, reset, set, the flip S (S □) S with one copy of the rest, tests that continue); probe law for all depths; run with exact cost; every two-state automaton with a mark exit (dfa_reads, dfa_iff), with outcome sinks via tests (dfa4_reads); the applicative flip's 2^m ends (ends_flips). Reviewed
#audit_clean
  SelectorReader.flp
  SelectorReader.flp_step
  SelectorReader.flp_marked
  SelectorReader.Sel
  SelectorReader.sel
  SelectorReader.odd
  SelectorReader.sel_Sel
  SelectorReader.Sel_sel
  SelectorReader.Sel_iff
  SelectorReader.sel_inj
  SelectorReader.Sel_fun
  SelectorReader.jk
  SelectorReader.pk
  SelectorReader.pa
  SelectorReader.wrap_step
  SelectorReader.base_step
  SelectorReader.probe
  SelectorReader.probe_Sel
  SelectorReader.odd_mod
  SelectorReader.jk_len
  SelectorReader.R0
  SelectorReader.G1
  SelectorReader.Tx
  SelectorReader.Kp
  SelectorReader.kp_step
  SelectorReader.rst_step
  SelectorReader.set_step
  SelectorReader.ite_call
  SelectorReader.ite_sel
  SelectorReader.Prog
  SelectorReader.enc
  SelectorReader.fin
  SelectorReader.cost
  SelectorReader.run
  SelectorReader.run_Sel
  SelectorReader.run_rst
  SelectorReader.run_set
  SelectorReader.fin_par
  SelectorReader.PureP
  SelectorReader.enc_pure
  SelectorReader.lv
  SelectorReader.ends
  SelectorReader.mk
  SelectorReader.Mp
  SelectorReader.Mp.ap
  SelectorReader.Mp.of
  SelectorReader.Mp.of_ap
  SelectorReader.Act
  SelectorReader.cact
  SelectorReader.comp
  SelectorReader.fnl
  SelectorReader.sem
  SelectorReader.fin_comp
  SelectorReader.reads
  SelectorReader.reads0
  SelectorReader.reads1
  SelectorReader.asz
  SelectorReader.csz
  SelectorReader.lv_mk
  SelectorReader.lv_Kp
  SelectorReader.lv_R0
  SelectorReader.lv_G1
  SelectorReader.lv_cact
  SelectorReader.size_word
  SelectorReader.asz_le
  SelectorReader.csz_le
  SelectorReader.size_le
  SelectorReader.ends_maps
  SelectorReader.cost_fnl
  SelectorReader.cost_maps
  SelectorReader.arith
  SelectorReader.cost_le
  SelectorReader.fin_flips
  SelectorReader.cost_flips
  SelectorReader.sem_flips
  SelectorReader.parity_flips
  SelectorReader.csz_flips
  SelectorReader.parity_size
  SelectorReader.FT
  SelectorReader.ftA
  SelectorReader.hit
  SelectorReader.sem_ft
  SelectorReader.ft_reads
  SelectorReader.hit_flips
  SelectorReader.hit_first
  SelectorReader.runD
  SelectorReader.dW
  SelectorReader.dfa
  SelectorReader.sem_dfa
  SelectorReader.dfa_reads
  SelectorReader.dfa_iff
  SelectorReader.dW_maps
  SelectorReader.dfa_size
  SelectorReader.dfa_cost
  SelectorReader.sk
  SelectorReader.wordE
  SelectorReader.runE
  SelectorReader.sem_tst
  SelectorReader.sem_mp
  SelectorReader.sk_sem
  SelectorReader.sem_wordE
  SelectorReader.dfa4_reads
  SelectorReader.flp_not_inv
  SelectorReader.set_keeps_old
  SelectorReader.flip2
  SelectorReader.flips2
  SelectorReader.fin_flip2
  SelectorReader.ends_flips
  SelectorReader.one_le_lv
  SelectorReader.ends_le_lv
  SelectorReader.flips_size
  SelectorReader.cse
  SelectorReader.relay_set
  SelectorReader.applied_one
  SelectorReader.applied_zero
  SelectorReader.lazy_sel
  SelectorReader.sel_second

/-- info: 'SelectorReader.flp_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelectorReader.flp_step

/-- info: 'SelectorReader.probe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelectorReader.probe

/-- info: 'SelectorReader.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelectorReader.run

/-- info: 'SelectorReader.reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelectorReader.reads

/-- info: 'SelectorReader.cost_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelectorReader.cost_le

/-- info: 'SelectorReader.dfa_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelectorReader.dfa_reads

/-- info: 'SelectorReader.dfa_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelectorReader.dfa_iff

/-- info: 'SelectorReader.dfa4_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelectorReader.dfa4_reads

/-- info: 'SelectorReader.flp_not_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelectorReader.flp_not_inv

/-- info: 'SelectorReader.ends_flips' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelectorReader.ends_flips

-- WordLoop: a fixed 8-leaf restart M over words (blank, mark with its writer, stop): search for the first non-blank letter, write, restart, one format for all words and generations (gen, gens, halt_run, grow_gens, tc_closed, no_exit); the dynamics settle along last letters (look_nx, lst_lt, settles); end terms with seal_law (covers rests independent of the passenger only); pre-fired units and a two-generation machine (grun, twogen, twogen_iff). Reviewed
#audit_clean
  WordLoop.ub
  WordLoop.ql
  WordLoop.M
  WordLoop.blank_step
  WordLoop.mark_step
  WordLoop.ql_push
  WordLoop.M_step
  WordLoop.W
  WordLoop.prog
  WordLoop.tw
  WordLoop.push
  WordLoop.len
  WordLoop.rapp
  WordLoop.push_tw
  WordLoop.write
  WordLoop.Look
  WordLoop.look
  WordLoop.depth
  WordLoop.search_fire
  WordLoop.search_stop
  WordLoop.search_bot
  WordLoop.nx
  WordLoop.gen
  WordLoop.Gens
  WordLoop.Gens.cast
  WordLoop.gens
  WordLoop.halt_run
  WordLoop.bottom_run
  WordLoop.look_rapp
  WordLoop.never_bottom
  WordLoop.bl
  WordLoop.bl_blank
  WordLoop.bl_add
  WordLoop.look_bl
  WordLoop.len_bl
  WordLoop.rapp_bl
  WordLoop.nx_bl
  WordLoop.tc
  WordLoop.grow_gens
  WordLoop.tc_closed
  WordLoop.ub_pure
  WordLoop.M_pure
  WordLoop.M_size
  WordLoop.NoStop
  WordLoop.prog_pure
  WordLoop.tw_pure
  WordLoop.pure_on_head
  WordLoop.pure_hd
  WordLoop.pure_no_exit
  WordLoop.no_exit
  WordLoop.sel
  WordLoop.lst
  WordLoop.sel_bot
  WordLoop.look_rapp_eq
  WordLoop.look_nx
  WordLoop.ht
  WordLoop.lst_lt
  WordLoop.lst_bottom_blanks
  WordLoop.settles
  WordLoop.next_halts
  WordLoop.next_same
  WordLoop.chain
  WordLoop.ht_chain
  WordLoop.last_not_first
  WordLoop.seal_end
  WordLoop.restart_ptr
  WordLoop.report_end
  WordLoop.keep2_end
  WordLoop.half_layer_end
  WordLoop.seal_law
  WordLoop.gu
  WordLoop.twT
  WordLoop.gw
  WordLoop.gb_step
  WordLoop.gc_step
  WordLoop.ga0_step
  WordLoop.ga1_step
  WordLoop.gcost
  WordLoop.grun
  WordLoop.progT
  WordLoop.pushT
  WordLoop.writeT
  WordLoop.twT_snoc
  WordLoop.pushT_tw
  WordLoop.G1
  WordLoop.set_step
  WordLoop.End3
  WordLoop.end3_step
  WordLoop.g1prog
  WordLoop.g1_writes
  WordLoop.g1_len
  WordLoop.twogen
  WordLoop.twogen_iff
  WordLoop.twT_wd
  WordLoop.writes_G2_word
  WordLoop.g2_handover_end
  WordLoop.g2_code_S

/-- info: 'WordLoop.gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.gen

/-- info: 'WordLoop.gens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.gens

/-- info: 'WordLoop.halt_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.halt_run

/-- info: 'WordLoop.bottom_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.bottom_run

/-- info: 'WordLoop.grow_gens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.grow_gens

/-- info: 'WordLoop.tc_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.tc_closed

/-- info: 'WordLoop.no_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.no_exit

/-- info: 'WordLoop.settles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.settles

/-- info: 'WordLoop.look_nx' depends on axioms: [propext] -/
#guard_msgs in #print axioms WordLoop.look_nx

/-- info: 'WordLoop.lst_lt' depends on axioms: [propext] -/
#guard_msgs in #print axioms WordLoop.lst_lt

/-- info: 'WordLoop.seal_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.seal_law

/-- info: 'WordLoop.twogen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.twogen

/-- info: 'WordLoop.twogen_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordLoop.twogen_iff

/-- info: 'WordLoop.M_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms WordLoop.M_size

-- Token: a token machine for S-terms with K, I inert (the lambda-IAM rules with the S leaf compiled into one label-checking table): it halts at the origin of the head occurrence of the end of the head run with the argument count on its tape (simulation, arrival, stuck, halt_shape, halts_iff, halts_iff_end), or runs for ever exactly when the head run does (divergence); sound for every reduct; orig_leaf; the label-blind table takes the same steps and runs (blind_agrees, blind_runs); hand-derived pins T1-T3. Reviewed
#audit_clean
  Token.Pos
  Token.Ad
  Token.Sym
  Token.St
  Token.child
  Token.node
  Token.sLeaf
  Token.sLeafB
  Token.stepG
  Token.step
  Token.stepB
  Token.stepN
  Token.init
  Token.sl1
  Token.sl4
  Token.sl2
  Token.sl7
  Token.sl3
  Token.sl6
  Token.sl5
  Token.sl8
  Token.mapA
  Token.mapS
  Token.sLeaf_map
  Token.sLeaf_sub
  Token.map_rep
  Token.stepG_D
  Token.stepG_S
  Token.stepG_Sn
  Token.stepG_K
  Token.stepG_I
  Token.stepG_none
  Token.step_D
  Token.step_S
  Token.step_Sn
  Token.step_K
  Token.step_I
  Token.step_none
  Token.up_p
  Token.up_in
  Token.up_out
  Token.stepN_cons
  Token.stepN_add
  Token.none_ne
  Token.halt_max
  Token.halt_det
  Token.run_or_halt
  Token.base
  Token.node_append
  Token.node_on_base
  Token.node_on_spine
  Token.node_on_rest
  Token.desc
  Token.origF
  Token.orig
  Token.origF_base
  Token.origF_rest
  Token.rev_base
  Token.Rx
  Token.rx_on
  Token.boxes
  Token.sO
  Token.fA
  Token.fT
  Token.fL
  Token.Reg
  Token.R
  Token.orig_reg
  Token.rx_n2
  Token.rx_n1
  Token.rx_nS
  Token.rx_k1
  Token.rx_k2
  Token.reg_node
  Token.sim1
  Token.simN
  Token.Leaf
  Token.R_leaf
  Token.HdO
  Token.HdO.hd
  Token.HdO.of_hd
  Token.args_leaf
  Token.hd_leaf
  Token.sLeaf_short
  Token.leaf_final
  Token.desc_on
  Token.sound
  Token.complete_aux
  Token.complete
  Token.simulation
  Token.arrival
  Token.stuck
  Token.halt_shape
  Token.hd_stop
  Token.leaf_stop
  Token.divergence
  Token.subAt
  Token.subAt_snoc
  Token.node_eq_sub
  Token.Red
  Token.red_on
  Token.orig_sub
  Token.orig_leaf
  Token.step_sub
  Token.sLeafB_short
  Token.blind_agrees
  Token.stepNB
  Token.blind_runs_from
  Token.blind_runs
  Token.halts_iff
  Token.halts_iff_end
  Token.run
  Token.run_stepN
  Token.Pins.at'
  Token.Pins.f
  Token.Pins.r
  Token.Pins.ps
  Token.Pins.T1
  Token.Pins.T1a
  Token.Pins.T1b
  Token.Pins.U1
  Token.Pins.hd1
  Token.Pins.tok1
  Token.Pins.T2
  Token.Pins.T2a
  Token.Pins.U2
  Token.Pins.hd2
  Token.Pins.tok2
  Token.Pins.T3
  Token.Pins.T3a
  Token.Pins.T3b
  Token.Pins.T3c
  Token.Pins.U3
  Token.Pins.hd3
  Token.Pins.tok3
  Token.Pins.tok3_not_other
  Token.Pins.isZ2
  Token.Pins.z2_in_log
  Token.Pins.z2_not_in_log_T1
  Token.Pins.Loop.tm
  Token.Pins.Loop.S1
  Token.Pins.Loop.S2
  Token.Pins.Loop.S1'
  Token.Pins.Loop.S2'
  Token.Pins.Loop.S3
  Token.Pins.Loop.S4
  Token.Pins.Loop.body
  Token.Pins.Loop.arrive
  Token.Pins.Loop.head
  Token.Pins.Flip.t1
  Token.Pins.Flip.flip1
  Token.Pins.Sel.Tx
  Token.Pins.Sel.k1
  Token.Pins.Sel.tt
  Token.Pins.Sel.S1
  Token.Pins.Sel.S2
  Token.Pins.Sel.S3
  Token.Pins.Sel.S4
  Token.Pins.Sel.S5
  Token.Pins.Sel.S6
  Token.Pins.Sel.ite1

/-- info: 'Token.simulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.simulation

/-- info: 'Token.arrival' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.arrival

/-- info: 'Token.stuck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.stuck

/-- info: 'Token.halt_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.halt_shape

/-- info: 'Token.divergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.divergence

/-- info: 'Token.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.sound

/-- info: 'Token.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.complete

/-- info: 'Token.orig_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.orig_leaf

/-- info: 'Token.blind_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.blind_agrees

/-- info: 'Token.blind_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.blind_runs

/-- info: 'Token.halts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.halts_iff

/-- info: 'Token.halts_iff_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.halts_iff_end

-- ArrivalTime: arrival time is not bounded by a constant times the size. Head arrival at the K-headed terms of hT n (4n+11 leaves, one K) is exactly n times the size (head_tau); every reduction of the pure term nT n m (2n+2m+3 leaves) to normal form, at any positions, has at least n(m+1) steps (nf_tau, nf_tau_diag; right-depth law rd_step, pure terms only; unique normal form nf_is), and a path of exactly 2n(m+1) steps exists (nT_path, nf_stage, nf_bounds); the n = m = 1 path of 4 steps (nT_one_one). Reviewed
#audit_clean
  ArrivalTime.hT
  ArrivalTime.sz_NmK
  ArrivalTime.sz_P
  ArrivalTime.sz_hT
  ArrivalTime.head_tau
  ArrivalTime.rdepth
  ArrivalTime.pure_step
  ArrivalTime.rd_step
  ArrivalTime.rd_path
  ArrivalTime.nm_law
  ArrivalTime.Phi
  ArrivalTime.inner
  ArrivalTime.iter_steps
  ArrivalTime.nT
  ArrivalTime.nV
  ArrivalTime.nT_steps
  ArrivalTime.normal_Nm
  ArrivalTime.normal_wrap
  ArrivalTime.normal_Phi
  ArrivalTime.normal_nV
  ArrivalTime.rd_wrap
  ArrivalTime.rd_Phi
  ArrivalTime.rd_nV
  ArrivalTime.pure_Nm
  ArrivalTime.pure_nT
  ArrivalTime.sz_NmS
  ArrivalTime.sz_nT
  ArrivalTime.normal_stuck
  ArrivalTime.nf_is
  ArrivalTime.nf_tau
  ArrivalTime.nf_tau_diag
  ArrivalTime.path_trans
  ArrivalTime.path_cast
  ArrivalTime.nm_path
  ArrivalTime.iter_path
  ArrivalTime.nT_path
  ArrivalTime.nf_stage
  ArrivalTime.nf_bounds
  ArrivalTime.nT_one_one

/-- info: 'ArrivalTime.head_tau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrivalTime.head_tau

/-- info: 'ArrivalTime.rd_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms ArrivalTime.rd_step

/-- info: 'ArrivalTime.nf_tau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrivalTime.nf_tau

/-- info: 'ArrivalTime.nf_tau_diag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrivalTime.nf_tau_diag

/-- info: 'ArrivalTime.nT_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrivalTime.nT_path

/-- info: 'ArrivalTime.nf_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ArrivalTime.nf_bounds

/-- info: 'ArrivalTime.nT_one_one' does not depend on any axioms -/
#guard_msgs in #print axioms ArrivalTime.nT_one_one

-- SweepTypes: a write-and-continue unit on a run-time rest (sw = S (S S) S, sw_step: the rest called on the written passenger T (S T) a, one junk entry behind); one full pass over all words of writes and blanks on any bottom with the junk explicit (pass_junk, pass); uniqueness of the sweep unit for the inert atom rest alone with nothing behind (sweep_unique; scope: behind_trivial, behind_sw, pure_rest_other, written_not_ctx, no_clean_return, kappa_wall); returns over the bottom S S (sw_A_B, kappa_A), the restart-plus-blank loop W2_round (nothing tested: W2_uniform, W2_round_len), three writes endless (W3_endless, W3_no_return); an eight-state automaton for the return behaviour of words over S S (automaton, ty_F_iff, returns, falls, excl, tn_le), tests of the type alone settle by round 3 (exit_round, sharp), the junk count of top blanks carried untested (blank_tower). Reviewed
#audit_clean
  SweepTypes.sw
  SweepTypes.sw_pure
  SweepTypes.sweep3
  SweepTypes.sw_ctx
  SweepTypes.sw_step
  SweepTypes.rc
  SweepTypes.fib
  SweepTypes.fib_shift
  SweepTypes.comb_step
  SweepTypes.comb_run
  SweepTypes.fam
  SweepTypes.Lt
  SweepTypes.unit
  SweepTypes.tw
  SweepTypes.wr
  SweepTypes.cost
  SweepTypes.junk
  SweepTypes.junk_len
  SweepTypes.pass_junk
  SweepTypes.pass
  SweepTypes.junk_wb
  SweepTypes.tw_snoc
  SweepTypes.wr_snoc_w
  SweepTypes.append_step
  SweepTypes.spl
  SweepTypes.spine_step
  SweepTypes.progA
  SweepTypes.spine
  SweepTypes.spine_write
  SweepTypes.spine_headed
  SweepTypes.tower_is_ctx
  SweepTypes.hd0
  SweepTypes.hd_last
  SweepTypes.KE
  SweepTypes.ke_step
  SweepTypes.head_law
  SweepTypes.nf_head
  SweepTypes.split2
  SweepTypes.split3
  SweepTypes.tail_split
  SweepTypes.fam_unreach
  SweepTypes.sweep_unique
  SweepTypes.no_spine_unit
  SweepTypes.behind_trivial
  SweepTypes.behind_sw
  SweepTypes.pure_rest_other
  SweepTypes.pure_rest_other_ne
  SweepTypes.written_not_ctx
  SweepTypes.two_entries
  SweepTypes.no_clean_return
  SweepTypes.kappa_wall
  SweepTypes.kappa_wall_c
  SweepTypes.u
  SweepTypes.u_pure
  SweepTypes.u_step
  SweepTypes.u_written
  SweepTypes.W1
  SweepTypes.W2
  SweepTypes.W3
  SweepTypes.T1
  SweepTypes.W2_pure
  SweepTypes.bot_E
  SweepTypes.ret1
  SweepTypes.ret_b
  SweepTypes.ret2
  SweepTypes.wr_W2
  SweepTypes.RetA
  SweepTypes.RetB
  SweepTypes.W1_A
  SweepTypes.sw_A_B
  SweepTypes.blank_A_B
  SweepTypes.kappa_A
  SweepTypes.Restart
  SweepTypes.Blank
  SweepTypes.Tr
  SweepTypes.Tr.self
  SweepTypes.RetB.restart
  SweepTypes.blank_u
  SweepTypes.pw
  SweepTypes.walk
  SweepTypes.round
  SweepTypes.tcost
  SweepTypes.rounds
  SweepTypes.tcost_ge
  SweepTypes.W2_B
  SweepTypes.W2_restart
  SweepTypes.W2_round
  SweepTypes.W2_uniform
  SweepTypes.walk_len
  SweepTypes.W2_round_len
  SweepTypes.Q
  SweepTypes.Q_step
  SweepTypes.Q_restart
  SweepTypes.kappa2_falls
  SweepTypes.W3_falls
  SweepTypes.W3_rounds
  SweepTypes.W3_endless
  SweepTypes.W3_no_return
  SweepTypes.above_W3_no_return
  SweepTypes.S1
  SweepTypes.bot2
  SweepTypes.cD
  SweepTypes.R2
  SweepTypes.R2.blank
  SweepTypes.TyBw
  SweepTypes.TyBb
  SweepTypes.TyWW
  SweepTypes.TyD
  SweepTypes.bw_Bw
  SweepTypes.bb_Bb
  SweepTypes.ww_WW
  SweepTypes.wb_D
  SweepTypes.Rch
  SweepTypes.Rch1
  SweepTypes.Rch.refl
  SweepTypes.Rch.trans
  SweepTypes.Rch.step
  SweepTypes.Rch1.mk
  SweepTypes.E_step
  SweepTypes.E_step1
  SweepTypes.endless_of_unbounded
  SweepTypes.endless_of_inv
  SweepTypes.Thru
  SweepTypes.Thru.refl
  SweepTypes.Thru.pre
  SweepTypes.restart_fall
  SweepTypes.thru_u
  SweepTypes.Fall
  SweepTypes.Fall.blank
  SweepTypes.Fall.write
  SweepTypes.Fall.no_return
  SweepTypes.jBw_thru
  SweepTypes.sw_Bw_fall
  SweepTypes.QT
  SweepTypes.QT_step
  SweepTypes.jWW_falls
  SweepTypes.sw_WW_fall
  SweepTypes.sw_Bb_fall
  SweepTypes.sw_D_fall
  SweepTypes.Ty
  SweepTypes.δ
  SweepTypes.ty
  SweepTypes.δn
  SweepTypes.tn
  SweepTypes.Has
  SweepTypes.has_step
  SweepTypes.automaton
  SweepTypes.lvl
  SweepTypes.δ_F
  SweepTypes.w_deep
  SweepTypes.δ_absorb
  SweepTypes.two_deep
  SweepTypes.len_deep
  SweepTypes.deep_len
  SweepTypes.ty_absorb
  SweepTypes.ty_F_iff
  SweepTypes.δ_ne_E
  SweepTypes.returns
  SweepTypes.falls
  SweepTypes.no_return
  SweepTypes.excl
  SweepTypes.tn_le
  SweepTypes.run
  SweepTypes.run_append
  SweepTypes.ty_run
  SweepTypes.δ_mono
  SweepTypes.run_mono
  SweepTypes.lvl_le
  SweepTypes.fix3
  SweepTypes.pwr
  SweepTypes.run_pwr3
  SweepTypes.run_pwr_stable
  SweepTypes.ty_stable
  SweepTypes.exit_round
  SweepTypes.loop_type
  SweepTypes.w_rounds
  SweepTypes.sharp
  SweepTypes.www_falls
  SweepTypes.wbw_falls
  SweepTypes.wwb_falls
  SweepTypes.wbb_falls
  SweepTypes.bww_WW
  SweepTypes.bbw_Bw
  SweepTypes.bwb_D
  SweepTypes.bbb_Bb
  SweepTypes.bt
  SweepTypes.bj
  SweepTypes.bj_len
  SweepTypes.blank_tower
  SweepTypes.bj_call

/-- info: 'SweepTypes.pass_junk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SweepTypes.pass_junk

/-- info: 'SweepTypes.sweep_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SweepTypes.sweep_unique

/-- info: 'SweepTypes.W2_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SweepTypes.W2_round

/-- info: 'SweepTypes.W3_no_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SweepTypes.W3_no_return

/-- info: 'SweepTypes.automaton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SweepTypes.automaton

/-- info: 'SweepTypes.returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SweepTypes.returns

/-- info: 'SweepTypes.excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SweepTypes.excl

/-- info: 'SweepTypes.exit_round' depends on axioms: [propext] -/
#guard_msgs in #print axioms SweepTypes.exit_round

/-- info: 'SweepTypes.blank_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SweepTypes.blank_tower

/-- info: 'SweepTypes.ty_F_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SweepTypes.ty_F_iff

-- TokenLaws: conservation laws of the token machine. Weight law: Phi = w(tape) + w(log) - depth is preserved by every transition on every state, no reachability or label condition (weight_step; w(p) = w(X) = 1, w(Y[l]) = w(l), w(Z1[l]) = w(l) - 1, w(Z2[l,l']) = w(l) + w(l') - 1); log law (log_step, log_init); count law: |tape| - lefts - #Z1(tape) - #Z1(log) preserved on every state (count_step), hence |tape| = lefts(o) + #Z1(tape) + #Z1(log) from the start (count_law), lefts = function edges on the path from the root; at every reached (o, d, p^k, L): k = lefts o + #Z1(L) (arrival_count, arrival_weight), at the head visits of sound (head_count); any two of the three laws give the third; the exits of an S leaf on p p ? (exit_p, exit_Z1, exit_Z2, exit_none); the count law on pins T1-T3 (law1-law3). Reviewed
#audit_clean
  Token.Tr
  Token.step_tr
  Token.wA
  Token.wS
  Token.wT
  Token.wL
  Token.Phi
  Token.sLeaf_w
  Token.weight_step
  Token.weight_run
  Token.weight_init
  Token.lefts
  Token.lefts_boxes
  Token.log_step
  Token.log_run
  Token.log_init
  Token.z1
  Token.z2
  Token.xs
  Token.xs_z2
  Token.wA_z1
  Token.wA_counts
  Token.zS
  Token.zT
  Token.zL
  Token.wT_z
  Token.wL_z
  Token.zT_rep
  Token.count_step
  Token.count_law
  Token.arrival_count
  Token.arrival_weight
  Token.head_count
  Token.exit_p
  Token.exit_Z1
  Token.exit_Z2
  Token.exit_none
  Token.Pins.law1
  Token.Pins.law2
  Token.Pins.law3

/-- info: 'Token.weight_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.weight_step

/-- info: 'Token.weight_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.weight_init

/-- info: 'Token.log_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.log_init

/-- info: 'Token.count_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.count_step

/-- info: 'Token.count_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.count_law

/-- info: 'Token.arrival_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.arrival_count

/-- info: 'Token.arrival_weight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.arrival_weight

/-- info: 'Token.head_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Token.head_count

/-- info: 'Token.exit_Z2' depends on axioms: [propext] -/
#guard_msgs in #print axioms Token.exit_Z2

-- BorrowCounter: a self-decrementing count under the fixed pure-S caller Y = S (S (S (S S S))) S with Q = S Y (S (S Y)): borrow rounds Y (Q (pd j W)) => Y (Q (full j W)) in 14 + 2j steps (borrow, borrow_cnt, val_borrow on any place list), the zero dispatch Y (Q W) => W in 11 steps (call), any list in val ds rounds (chain_any, machine), a per-round hook over any bottom (round_calls, borrow_g, countdown_g), the endless reload from the 9-leaf term S S S (S (S (S S S))) S (orbit_time, endless, up_round), the non-periodic reloading base (again_*), nested loops, and the unread unary passenger (ticks_unread). Reviewed
#audit_clean
  BorrowCounter.C
  BorrowCounter.B
  BorrowCounter.A
  BorrowCounter.T0
  BorrowCounter.Y
  BorrowCounter.P
  BorrowCounter.Q
  BorrowCounter.R
  BorrowCounter.a1
  BorrowCounter.a2
  BorrowCounter.a3
  BorrowCounter.T0_leaves
  BorrowCounter.S_step
  BorrowCounter.A_rule
  BorrowCounter.Y_rule
  BorrowCounter.Q_rule
  BorrowCounter.R_rule
  BorrowCounter.call
  BorrowCounter.two
  BorrowCounter.To
  BorrowCounter.To.refl
  BorrowCounter.To.trans
  BorrowCounter.To.cast
  BorrowCounter.To.under
  BorrowCounter.zero_calls
  BorrowCounter.round_of
  BorrowCounter.Eg
  BorrowCounter.pdg
  BorrowCounter.fullg
  BorrowCounter.descend_g
  BorrowCounter.round_calls
  BorrowCounter.borrow_g
  BorrowCounter.ruler
  BorrowCounter.ChainG
  BorrowCounter.ChainG.append
  BorrowCounter.chain_ruler_g
  BorrowCounter.costg
  BorrowCounter.junkg
  BorrowCounter.chain_run_g
  BorrowCounter.countdown_g
  BorrowCounter.costg_append
  BorrowCounter.ruler_costg
  BorrowCounter.E
  BorrowCounter.pd
  BorrowCounter.full
  BorrowCounter.O
  BorrowCounter.E_zero
  BorrowCounter.E_succ
  BorrowCounter.pd_eq
  BorrowCounter.full_succ
  BorrowCounter.a2_E
  BorrowCounter.a1_O
  BorrowCounter.descend
  BorrowCounter.borrow
  BorrowCounter.reloadE
  BorrowCounter.O_step
  BorrowCounter.reloadO
  BorrowCounter.Cnt
  BorrowCounter.below
  BorrowCounter.Cnt_append
  BorrowCounter.full_eq
  BorrowCounter.borrow_cnt
  BorrowCounter.val
  BorrowCounter.val_append
  BorrowCounter.val_below
  BorrowCounter.val_borrow
  BorrowCounter.val_zero
  BorrowCounter.Chain
  BorrowCounter.Chain.append
  BorrowCounter.chain_ruler
  BorrowCounter.cost
  BorrowCounter.junk
  BorrowCounter.chain_run
  BorrowCounter.countdown
  BorrowCounter.cost_append
  BorrowCounter.junk_append
  BorrowCounter.ruler_length
  BorrowCounter.ruler_cost
  BorrowCounter.ruler_junk
  BorrowCounter.ruler_mem
  BorrowCounter.chain_any
  BorrowCounter.count_any
  BorrowCounter.unary_count
  BorrowCounter.exit_full
  BorrowCounter.exit_full_steps
  BorrowCounter.exit_K
  BorrowCounter.machine
  BorrowCounter.machine_at0
  BorrowCounter.seq
  BorrowCounter.b4_rule
  BorrowCounter.b5_rule
  BorrowCounter.place_E
  BorrowCounter.wrap_layer
  BorrowCounter.reload_g
  BorrowCounter.again
  BorrowCounter.again0_rule
  BorrowCounter.again_head
  BorrowCounter.again_reload
  BorrowCounter.again_round
  BorrowCounter.again_runs
  BorrowCounter.again_leaves
  BorrowCounter.cycleE
  BorrowCounter.cycleO
  BorrowCounter.up_round
  BorrowCounter.start
  BorrowCounter.orbit_time
  BorrowCounter.endless
  BorrowCounter.strip
  BorrowCounter.at_
  BorrowCounter.runH_of_Hd
  BorrowCounter.strip_add
  BorrowCounter.strip_on
  BorrowCounter.at_of_To
  BorrowCounter.bnd46
  BorrowCounter.bnd61
  BorrowCounter.bnd75
  BorrowCounter.bnd152
  BorrowCounter.bnd184
  BorrowCounter.pin32
  BorrowCounter.pin46
  BorrowCounter.pin47_off
  BorrowCounter.machine_pin
  BorrowCounter.machine_pin_26
  BorrowCounter.machine_pin_16
  BorrowCounter.E_leaves
  BorrowCounter.leaves_fixed
  BorrowCounter.pd0_leaves
  BorrowCounter.E_ne_layer
  BorrowCounter.O_ne_layer
  BorrowCounter.body_inner
  BorrowCounter.nested
  BorrowCounter.nested_steps
  BorrowCounter.lay
  BorrowCounter.tick
  BorrowCounter.layN
  BorrowCounter.ticks
  BorrowCounter.ticks_unread
  BorrowCounter.finish
  BorrowCounter.unary_out

/-- info: 'BorrowCounter.borrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.borrow

/-- info: 'BorrowCounter.borrow_cnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.borrow_cnt

/-- info: 'BorrowCounter.val_borrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.val_borrow

/-- info: 'BorrowCounter.chain_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.chain_any

/-- info: 'BorrowCounter.machine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.machine

/-- info: 'BorrowCounter.orbit_time' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.orbit_time

/-- info: 'BorrowCounter.endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.endless

/-- info: 'BorrowCounter.up_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.up_round

/-- info: 'BorrowCounter.call' depends on axioms: [propext] -/
#guard_msgs in #print axioms BorrowCounter.call

/-- info: 'BorrowCounter.countdown_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BorrowCounter.countdown_g

/-- info: 'BorrowCounter.pin32' depends on axioms: [propext] -/
#guard_msgs in #print axioms BorrowCounter.pin32

/-- info: 'BorrowCounter.machine_pin' depends on axioms: [propext] -/
#guard_msgs in #print axioms BorrowCounter.machine_pin

-- CompactCounter: places of linear size for the borrow counter under the caller Y (Q X) of BorrowCounter: the doubling part M = V V with V = S (S S) (M_rule, dbl_rule), places Kc (j+1) = S (M (Kc j)) of 27 + 7j leaves with borrow rounds in 14 + 7j steps (borrow_c, chain_c, machine_c on any place list), the full count of value 2^j - 1 in leaves W + 7j^2 + 50j leaves (headline_full), and a closed 65-leaf pure-S start Y (Q (M X0)) whose endless head run loads one more place at every reload with bases Xo i of 35 + 7i leaves (reload_x, orbit_x, endless_x, pure_start). Reviewed
#audit_clean
  CompactCounter.V
  CompactCounter.M
  CompactCounter.V_rule
  CompactCounter.M_rule
  CompactCounter.dbl_rule
  CompactCounter.Kd
  CompactCounter.pl
  CompactCounter.fulld
  CompactCounter.descend_d
  CompactCounter.Cd
  CompactCounter.Cd_append
  CompactCounter.fulld_eq
  CompactCounter.ChainD
  CompactCounter.ChainD.append
  CompactCounter.chain_ruler_d
  CompactCounter.rds
  CompactCounter.chain_rds
  CompactCounter.rds_length
  CompactCounter.costd
  CompactCounter.junkd
  CompactCounter.costd_append
  CompactCounter.junkd_append
  CompactCounter.ruler_costd
  CompactCounter.ruler_junkd
  CompactCounter.rds_cost
  CompactCounter.rds_junk
  CompactCounter.chain_run_d
  CompactCounter.Kc
  CompactCounter.pc
  CompactCounter.fullc
  CompactCounter.Cc
  CompactCounter.Kc_zero
  CompactCounter.Kc_succ
  CompactCounter.pc_eq
  CompactCounter.pc_zero_ne
  CompactCounter.land
  CompactCounter.descend_c
  CompactCounter.borrow_c
  CompactCounter.place_c
  CompactCounter.fullc_eq
  CompactCounter.borrow_cc
  CompactCounter.chain_c
  CompactCounter.machine_c
  CompactCounter.round_calls_c
  CompactCounter.zero_x
  CompactCounter.reload_c
  CompactCounter.Kd_leaves
  CompactCounter.Kc_leaves
  CompactCounter.pc_leaves
  CompactCounter.pd_leaves
  CompactCounter.size
  CompactCounter.Cc_leaves
  CompactCounter.tri
  CompactCounter.tri_sq
  CompactCounter.fullc_leaves
  CompactCounter.X0
  CompactCounter.Xo
  CompactCounter.px
  CompactCounter.fullx
  CompactCounter.Cx
  CompactCounter.Xo_succ
  CompactCounter.land_x
  CompactCounter.descend_x
  CompactCounter.borrow_x
  CompactCounter.reload_x
  CompactCounter.chain_x
  CompactCounter.machine_x
  CompactCounter.cycle_x
  CompactCounter.orbit_x
  CompactCounter.endless_x
  CompactCounter.Xo_leaves
  CompactCounter.start_leaves
  CompactCounter.headline_full
  CompactCounter.headline_single
  CompactCounter.pure_start
  CompactCounter.pure_Xo
  CompactCounter.pure_Kc
  CompactCounter.Xo_ne_layer
  CompactCounter.pin_borrow_c1
  CompactCounter.pin_borrow_c1_off
  CompactCounter.pin_reload_x0
  CompactCounter.pin_reload_x0_off
  CompactCounter.pin_reload_x0_early
  CompactCounter.redirect
  CompactCounter.calls_first
  CompactCounter.calls_second
  CompactCounter.ChainD.nil
  CompactCounter.ChainD.borrow

/-- info: 'CompactCounter.borrow_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.borrow_c

/-- info: 'CompactCounter.chain_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.chain_c

/-- info: 'CompactCounter.machine_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.machine_c

/-- info: 'CompactCounter.headline_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.headline_full

/-- info: 'CompactCounter.headline_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.headline_single

/-- info: 'CompactCounter.reload_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.reload_x

/-- info: 'CompactCounter.orbit_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.orbit_x

/-- info: 'CompactCounter.endless_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.endless_x

/-- info: 'CompactCounter.machine_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CompactCounter.machine_x

/-- info: 'CompactCounter.pure_start' does not depend on any axioms -/
#guard_msgs in #print axioms CompactCounter.pure_start

/-- info: 'CompactCounter.pin_reload_x0' depends on axioms: [propext] -/
#guard_msgs in #print axioms CompactCounter.pin_reload_x0

-- FirstCall: what a token receives when it first comes to the head: any head run from the image σ_t m (σ_t = SelfStop.er t I, K ↦ t) is the image of the marked run until K is at the head (lockstep, lockstep_excl); at the first call the argument's pre-image contains the mark or is e-headed, for the start u t e with u, e K-free and ANY token t (first_call_law, no_bare_first_call, first_call_total_u); with nothing behind, it contains the token (first_call_last); the same at every arrival of a never-fired copy (every_call_law); where it stops: pre_S, occ_S, bare_when_e_headed, refuted_tainted_unit, refuted_entry_behind_S (unit S), part_call; compound units with a second entry open (compound_1..4). Reviewed
#audit_clean
  FirstCall.or_false_split
  FirstCall.sg_clean
  FirstCall.occ_sg
  FirstCall.pre_sg
  FirstCall.hdK_clean
  FirstCall.hdS_sg
  FirstCall.hd_det
  FirstCall.lockstep
  FirstCall.hd_mid
  FirstCall.lockstep_excl
  FirstCall.on_cons_app
  FirstCall.hd_app_of_pos
  FirstCall.arrive
  FirstCall.sg_arrive
  FirstCall.arrival_class
  FirstCall.first_call_inv
  FirstCall.first_call_total
  FirstCall.start_inv
  FirstCall.sg_start
  FirstCall.first_call_law
  FirstCall.first_call_clean
  FirstCall.no_bare_first_call
  FirstCall.first_call_total_u
  FirstCall.pre_hasK
  FirstCall.first_call_last
  FirstCall.first_call_last_real
  FirstCall.MR
  FirstCall.MR.refl
  FirstCall.MR.hd
  FirstCall.MR.fire
  FirstCall.mr_fr
  FirstCall.sg_fire
  FirstCall.mr_image
  FirstCall.mr_complete
  FirstCall.every_call_inv
  FirstCall.every_call_law
  FirstCall.branch_first
  FirstCall.branch_first_only
  FirstCall.branch_second
  FirstCall.real_first
  FirstCall.real_second
  FirstCall.pre_S
  FirstCall.occ_S
  FirstCall.bare_when_e_headed_marked
  FirstCall.bare_when_e_headed
  FirstCall.unit_holds_token
  FirstCall.refuted_tainted_unit
  FirstCall.behind_two_S
  FirstCall.refuted_entry_behind_S
  FirstCall.part_call
  FirstCall.part_call_marked
  FirstCall.compound_1
  FirstCall.compound_2
  FirstCall.compound_3
  FirstCall.compound_4

/-- info: 'FirstCall.lockstep' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstCall.lockstep

/-- info: 'FirstCall.lockstep_excl' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstCall.lockstep_excl

/-- info: 'FirstCall.first_call_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstCall.first_call_law

/-- info: 'FirstCall.no_bare_first_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstCall.no_bare_first_call

/-- info: 'FirstCall.first_call_total_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstCall.first_call_total_u

/-- info: 'FirstCall.first_call_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstCall.first_call_last

/-- info: 'FirstCall.first_call_last_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstCall.first_call_last_real

/-- info: 'FirstCall.mr_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstCall.mr_complete

/-- info: 'FirstCall.every_call_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FirstCall.every_call_law

/-- info: 'FirstCall.bare_when_e_headed' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstCall.bare_when_e_headed

/-- info: 'FirstCall.refuted_tainted_unit' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstCall.refuted_tainted_unit

/-- info: 'FirstCall.refuted_entry_behind_S' depends on axioms: [propext] -/
#guard_msgs in #print axioms FirstCall.refuted_entry_behind_S

-- Routes: a ladder for an applied stack (n units S S x on a bare rest hand the base n arguments in 2n steps, exact residues; ladder, resume, ladder_call), a two-count zip under the idle caller Y (PausedCounter.cancel in a closed state: a destructive subtraction with a sign exit; zip), the slot pins inside the first-call law (slot_token is the second branch of FirstCall.first_call_inv; slot_in_law), and where handles and sealed pairs are born (born_atomic, handle_born, seal_born; scope pins handle_delivered, seal_sigma; the originals law originals_never_sealed_run; the live invariant live_inv, seal_unit_clean). Reviewed; the slot laws and the fourth section come from the review and have had no second reading
#audit_clean
  Routes.Lad
  Routes.rungs
  Routes.rungs_length
  Routes.ladder
  Routes.ladder_to
  Routes.resume
  Routes.ladder_call
  Routes.rung_skip
  Routes.cu
  Routes.Zs
  Routes.cu_rule
  Routes.zip_round
  Routes.zip_exit
  Routes.two_rounds
  Routes.zip_le
  Routes.zip_gt
  Routes.zip
  Routes.cu_leaves
  Routes.Zs_leaves
  Routes.slot_token
  Routes.both_bare
  Routes.peel
  Routes.hasK_YQ
  Routes.slot_inv
  Routes.slot_token_marked
  Routes.slot_in_law
  Routes.occ_inv
  Routes.occ_on
  Routes.on_app_is_app
  Routes.Atom
  Routes.atom_S
  Routes.atom_K
  Routes.born_atomic_step
  Routes.born_atomic
  Routes.handle_born
  Routes.seal_born
  Routes.handle_at_head
  Routes.handle_behind
  Routes.handle_delivered
  Routes.handle_delivered_marked
  Routes.seal_sigma
  Routes.seal_adjacent
  Routes.seal_called
  Routes.refresh
  Routes.trace
  Routes.wrap_V
  Routes.wrap_VS
  Routes.wrap_T3
  Routes.two_calls_2
  Routes.a2_handle
  Routes.originals_apart
  Routes.originals_never_sealed
  Routes.originals_never_sealed_run
  Routes.hasI
  Routes.tI
  Routes.tI_app
  Routes.Free
  Routes.live_inv
  Routes.seal_unit_clean

/-- info: 'Routes.ladder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.ladder

/-- info: 'Routes.zip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.zip

/-- info: 'Routes.peel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.peel

/-- info: 'Routes.slot_in_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.slot_in_law

/-- info: 'Routes.born_atomic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.born_atomic

/-- info: 'Routes.handle_born' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.handle_born

/-- info: 'Routes.seal_born' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.seal_born

/-- info: 'Routes.handle_delivered' depends on axioms: [propext] -/
#guard_msgs in #print axioms Routes.handle_delivered

/-- info: 'Routes.originals_never_sealed_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.originals_never_sealed_run

/-- info: 'Routes.live_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.live_inv

/-- info: 'Routes.seal_unit_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Routes.seal_unit_clean

-- Seal: when a rest can be sealed with a live entry across one entry (marks K and I; unit and middle entry free of both): a reduction to the head run of the unit (clear_of_not_danger: no K ⬝ I when F K σ is not dangerous; danger_iff, danger_iff_desc), families settled (family_one, family_reach, delivered_gate_clear), the refuting class (refute_of_dangerA), the gate and a bridge to the zip (zip_round_gives_seal; no_zip_one), and an applied stack under Y (self_count, a cheaper variant of BorrowCounter.unary_count). Open: the shape S a b. Reviewed; the descent form, the family corollaries and the bridge corollaries come from the review and have had no second reading
#audit_clean
  Seal.Danger
  Seal.Clear
  Seal.occ_on'
  Seal.occ_in
  Seal.clear_step
  Seal.clear_hd
  Seal.no_I_node
  Seal.clear_of_not_danger
  Seal.danger_step
  Seal.danger_hd
  Seal.danger_hdS
  Seal.danger_aocc
  Seal.safe_of_reach
  Seal.step_on
  Seal.danger_iff
  Seal.Desc
  Seal.danger_of_desc
  Seal.desc_back
  Seal.desc_of_danger
  Seal.danger_iff_desc
  Seal.family_one
  Seal.not_danger_one
  Seal.no_I_three
  Seal.family_reach
  Seal.delivered_gate_clear
  Seal.DangerA
  Seal.dangerA_danger
  Seal.refute_of_dangerA
  Seal.atomS_dangerous
  Seal.atomS_dangerA
  Seal.near_miss_danger
  Seal.near_miss_dangerA
  Seal.near_miss_run
  Seal.Gt
  Seal.gate
  Seal.gate_K
  Seal.gap_zip
  Seal.delivered_gate_K
  Seal.delivered_cu
  Seal.sacrifice
  Seal.occ_on_head
  Seal.zip_round_gives_seal
  Seal.zip_inst_needs_danger
  Seal.no_zip_one
  Seal.no_zip_one_uniform
  Seal.header_needs_I_free
  Seal.Uc
  Seal.Uc_leaves
  Seal.Ap
  Seal.Jt
  Seal.Ys
  Seal.self_round
  Seal.self_round_to
  Seal.self_count
  Seal.self_exit
  Seal.self_machine

/-- info: 'Seal.clear_of_not_danger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.clear_of_not_danger

/-- info: 'Seal.danger_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.danger_iff

/-- info: 'Seal.danger_iff_desc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.danger_iff_desc

/-- info: 'Seal.family_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.family_reach

/-- info: 'Seal.delivered_gate_clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.delivered_gate_clear

/-- info: 'Seal.refute_of_dangerA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.refute_of_dangerA

/-- info: 'Seal.zip_round_gives_seal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Seal.zip_round_gives_seal

/-- info: 'Seal.no_zip_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.no_zip_one

/-- info: 'Seal.no_zip_one_uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.no_zip_one_uniform

/-- info: 'Seal.header_needs_I_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms Seal.header_needs_I_free

/-- info: 'Seal.self_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Seal.self_count

-- SealClosed: the copies question answered no (copies_no, copies_no_pure: for F, σ pure S-terms, F not the atom S, no term of the head run from F K σ I contains K ⬝ I), via two counts on the entry list and the invariant Q (q_step, q_hd, q_end, q_start; no_danger_open, no_danger_unit with the lift lift_or_short); the atom S is needed (hF_needed); consequence with Seal.zip_round_gives_seal: no pure term performs the zip round uniformly in h, J, v (no_zip_round, no_zip_inst, atomS_no_zip_inst). Reviewed; pure_iff, copies_no_pure, hF_needed, near_not_Q and the zip corollaries come from the review and have had no second reading
#audit_clean
  SealClosed.bn
  SealClosed.cK
  SealClosed.cH
  SealClosed.cK_append
  SealClosed.cH_append
  SealClosed.cK_pos
  SealClosed.cH_pos
  SealClosed.hasK_of_hdK
  SealClosed.hdS_false_of_hdK
  SealClosed.hdK_false_of_noK
  SealClosed.cK_zero
  SealClosed.cH_zero
  SealClosed.hasK_on_iff
  SealClosed.hdS_on
  SealClosed.argK_of_hdS
  SealClosed.args_noK
  SealClosed.last_append
  SealClosed.last_snoc
  SealClosed.Doom
  SealClosed.Norm
  SealClosed.R
  SealClosed.Q
  SealClosed.on_ne_K
  SealClosed.q_step
  SealClosed.q_hd
  SealClosed.q_end
  SealClosed.q_start
  SealClosed.no_danger_open
  SealClosed.no_dangerA_open
  SealClosed.open_shape_no
  SealClosed.family_reach2
  SealClosed.tI_on_iff
  SealClosed.pure_hdS
  SealClosed.pure_step
  SealClosed.pure_hd
  SealClosed.len_after
  SealClosed.never_S
  SealClosed.lift_or_short
  SealClosed.no_danger_unit
  SealClosed.copies_no
  SealClosed.pure_iff
  SealClosed.copies_no_pure
  SealClosed.hF_needed
  SealClosed.near_not_Q
  SealClosed.atomS_no_zip_inst
  SealClosed.no_zip_round
  SealClosed.no_zip_inst

/-- info: 'SealClosed.copies_no' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealClosed.copies_no

/-- info: 'SealClosed.copies_no_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealClosed.copies_no_pure

/-- info: 'SealClosed.no_danger_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealClosed.no_danger_unit

/-- info: 'SealClosed.no_danger_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealClosed.no_danger_open

/-- info: 'SealClosed.hF_needed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SealClosed.hF_needed

/-- info: 'SealClosed.no_zip_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealClosed.no_zip_round

/-- info: 'SealClosed.no_zip_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealClosed.no_zip_inst

/-- info: 'SealClosed.atomS_no_zip_inst' depends on axioms: [propext] -/
#guard_msgs in #print axioms SealClosed.atomS_no_zip_inst

-- SealLayouts: the rest is not sealed with the live entry in the other pure layouts (layout_between: k ≥ 1 entries free of K and I between, F ≠ S or k ≥ 2; layout_behind: entries free of I behind the live entry; layout_prefix: entries free of K and I between the unit and the rest; layout_pure; layout_ext: for F ≠ S, entries free of K after the rest that may contain or be I, then entries free of I), via SealClosed.Q at the start a K (b K) σ₁ … σ_k (q_start_gen, no_danger_layout) and Seal.clear_step at any place of the live entry (clear_start, clear_behind); the hypotheses are necessary (Between, between_holds, ctrl_a, ctrl_b, ctrl_c_trivial, k0_fails, atom_k1_fails, atom_k2_run, ext_first_needed). Reviewed; danger_hasK, clear_of_noK, clear_seg, layout_ext and ext_first_needed come from the review and have had no second reading
#audit_clean
  SealLayouts.mem_of_last
  SealLayouts.noA_of_noK
  SealLayouts.noA_app
  SealLayouts.noA_on
  SealLayouts.noA_Kapp
  SealLayouts.cK_list_zero
  SealLayouts.cH_list_zero
  SealLayouts.q_start_gen
  SealLayouts.no_danger_open_gen
  SealLayouts.not_danger_one_gen
  SealLayouts.not_danger_atom2
  SealLayouts.no_danger_layout
  SealLayouts.tI_layout
  SealLayouts.layout_between
  SealLayouts.clear_app
  SealLayouts.clear_on
  SealLayouts.clear_of_noI
  SealLayouts.clear_start
  SealLayouts.clear_behind
  SealLayouts.layout_behind
  SealLayouts.copies_behind
  SealLayouts.layout_prefix
  SealLayouts.layout_pure
  SealLayouts.k0_fails
  SealLayouts.atom_k1_fails
  SealLayouts.atom_k2_run
  SealLayouts.Between
  SealLayouts.between_holds
  SealLayouts.ctrl_a
  SealLayouts.ctrl_b
  SealLayouts.ctrl_c_trivial
  SealLayouts.danger_hasK
  SealLayouts.clear_of_noK
  SealLayouts.clear_seg
  SealLayouts.layout_ext
  SealLayouts.ext_first_needed

/-- info: 'SealLayouts.layout_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealLayouts.layout_between

/-- info: 'SealLayouts.layout_behind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealLayouts.layout_behind

/-- info: 'SealLayouts.layout_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealLayouts.layout_prefix

/-- info: 'SealLayouts.layout_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealLayouts.layout_pure

/-- info: 'SealLayouts.layout_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealLayouts.layout_ext

/-- info: 'SealLayouts.no_danger_layout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealLayouts.no_danger_layout

/-- info: 'SealLayouts.ctrl_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SealLayouts.ctrl_a

/-- info: 'SealLayouts.ctrl_b' depends on axioms: [propext] -/
#guard_msgs in #print axioms SealLayouts.ctrl_b

/-- info: 'SealLayouts.ext_first_needed' depends on axioms: [propext] -/
#guard_msgs in #print axioms SealLayouts.ext_first_needed

-- TwoStones: two unary counts firing on each other with the bottom S S (fire7, two_firings, two_firings', three_firings, third_bottom; orbit: the second count is fired from its original value every round, a for-loop over the first count); the two-stone law in the head run with K and I inert (stones: K-headed entries in front of the first I-carrier; stones_mono: with two stones the count never falls; two_stones: I is not called before a stone is called; no_skip; no_skip_bottom: no pure bottom reaches the fresh partner uniformly for all terms U, s, f, which does not cover a bottom built for the actual counts; one_stone_sharp, one_not_enough: one stone is not enough); relation to SealClosed (two_stones_still_seal). Reviewed; stones_mono, one_not_enough and two_stones_still_seal come from the review and have had no second reading
#audit_clean
  TwoStones.ρ
  TwoStones.p
  TwoStones.H
  TwoStones.J
  TwoStones.p_eq
  TwoStones.fire7
  TwoStones.two_firings
  TwoStones.two_firings'
  TwoStones.three_firings
  TwoStones.third_bottom
  TwoStones.pw
  TwoStones.orbit
  TwoStones.stones
  TwoStones.stones_append_free
  TwoStones.hasI_app
  TwoStones.args_noI
  TwoStones.hdK_of_free
  TwoStones.Stn
  TwoStones.stn_step
  TwoStones.stones_mono
  TwoStones.stn_hd
  TwoStones.stn_not_I
  TwoStones.two_stones
  TwoStones.no_skip
  TwoStones.no_skip_bottom
  TwoStones.one_stone_sharp
  TwoStones.one_not_enough
  TwoStones.two_stones_still_seal

/-- info: 'TwoStones.two_stones' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStones.two_stones

/-- info: 'TwoStones.stones_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStones.stones_mono

/-- info: 'TwoStones.no_skip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStones.no_skip

/-- info: 'TwoStones.no_skip_bottom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStones.no_skip_bottom

/-- info: 'TwoStones.one_not_enough' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStones.one_not_enough

/-- info: 'TwoStones.orbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoStones.orbit

/-- info: 'TwoStones.two_stones_still_seal' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStones.two_stones_still_seal

-- TwoMark: a two-mark simulation of the real run by the marked run (Img: S kept, each K position filled by a P-term, each I position by a Q-term, independently); lockstep2: the real run stays related until the marked run first has a non-S head, and nothing is called before; real_two_stones; positionally, from ρ U H s f r with ρ S-headed and ρ, H I-free in marked form, for ANY U, s, f and tail: no fresh or tail position reaches the head before a position filled by U or s does (fresh_after_call, count_fresh_after_call, handle_fresh_after_call); positional, not spelling (positional_f_S); fresh_after_call_real keeps the marked side and its second disjunct is trivial at U = S (real_right_trivial); at the third firing of two unary counts the first call is the stale partner at time 7 (third_firing_fresh, third_firing_calls_stale, marked7, third_B_is_stale). Nothing after the first call. Reviewed; marked7, imgL_len, on_inj, args_onK, third_B_is_stale, positional_f_S and real_right_trivial come from the review and have had no second reading
#audit_clean
  TwoMark.Img
  TwoMark.img_step
  TwoMark.img_step_none
  TwoMark.lockstep2
  TwoMark.on_snoc
  TwoMark.img_hdK
  TwoMark.img_pure
  TwoMark.img_on_I
  TwoMark.stn_cases
  TwoMark.ImgL
  TwoMark.img_spine
  TwoMark.real_two_stones
  TwoMark.mstart
  TwoMark.mstart_stones
  TwoMark.PU
  TwoMark.QF
  TwoMark.img_start
  TwoMark.fresh_after_call
  TwoMark.img_hdS_on
  TwoMark.fresh_after_call_real
  TwoMark.cstart
  TwoMark.cstart_stones
  TwoMark.pure_pdg
  TwoMark.count_fresh_after_call
  TwoMark.handle_fresh_after_call
  TwoMark.positional_f_S
  TwoMark.real_right_trivial
  TwoMark.round_start
  TwoMark.X3
  TwoMark.R3
  TwoMark.pure_ρ
  TwoMark.third_firing_fresh
  TwoMark.third_firing_calls_stale
  TwoMark.called_count_fires
  TwoMark.marked7
  TwoMark.imgL_len
  TwoMark.on_inj
  TwoMark.args_onK
  TwoMark.third_B_is_stale

/-- info: 'TwoMark.lockstep2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoMark.lockstep2

/-- info: 'TwoMark.real_two_stones' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoMark.real_two_stones

/-- info: 'TwoMark.fresh_after_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoMark.fresh_after_call

/-- info: 'TwoMark.fresh_after_call_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoMark.fresh_after_call_real

/-- info: 'TwoMark.count_fresh_after_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoMark.count_fresh_after_call

/-- info: 'TwoMark.handle_fresh_after_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoMark.handle_fresh_after_call

/-- info: 'TwoMark.third_firing_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwoMark.third_firing_fresh

/-- info: 'TwoMark.third_B_is_stale' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoMark.third_B_is_stale

-- OneStone: places that fire on the partner first (Fires: L K I hands the partner I a hand-over o before the rest is called); the baked-state law for every pure place (baked_law, positional; no_return_marked; rest_first); what the hand-over head decides (handover_has_partner, no_bare_rest, head_cases; K I: reflector, the stale-replay law; I: replay; S: handle_escape, zip_handover outside the class); a conditional comparison of towers, vacuous if no pure place fires with the hand-over S K I (half, cmp_le, cmp_gt); a prepaid ping-pong, the protocol of PausedCounter.cancel with a one-argument unit (Prepaid.ping, 8 steps a pair); last-mile states, sufficient not necessary (LastMile); the wrap hand-over law conditional on no Armed state before the hand-over (no_bad_handover_of_unarmed, no_wrap_handover_of_unarmed, not_fires_SKI_of_unarmed), the exception real (LastMile.armed_gives, armed_example_inv), reachability of an Armed state open (zE pins). Reviewed; the narrowing of Armed, not_fires_SKI_of_unarmed, not_armed_Ihead, not_armed_Khead, gamma_not_armed, xiFront and the beta_front/gamma_front pins come from the integration of the reviews and have had no second reading
#audit_clean
  OneStone.fill
  OneStone.img_fill
  OneStone.img_fill_eq
  OneStone.img_hd
  OneStone.fill_hd
  OneStone.fill_pure
  OneStone.fill_on
  OneStone.on_append
  OneStone.on_on_cons
  OneStone.hasK_fill_IK
  OneStone.bstart
  OneStone.stones_rep
  OneStone.bstart_stones
  OneStone.PW
  OneStone.img_on
  OneStone.imgL_append
  OneStone.imgL_rep
  OneStone.imgL_tail
  OneStone.img_bstart
  OneStone.baked_law
  OneStone.no_return_marked
  OneStone.rest_first
  OneStone.Fires
  OneStone.fires_real
  OneStone.handover_has_partner
  OneStone.no_bare_rest
  OneStone.two_firings
  OneStone.third_call
  OneStone.tower
  OneStone.reflector
  OneStone.replay
  OneStone.head_cases
  OneStone.p_fires
  OneStone.pure_p
  OneStone.orbit_again
  OneStone.handle_escape
  OneStone.zip_handover
  OneStone.half
  OneStone.cmp_le
  OneStone.cmp_gt
  OneStone.Prepaid.unit
  OneStone.Prepaid.ptower
  OneStone.Prepaid.unit_leaves
  OneStone.Prepaid.fire3
  OneStone.Prepaid.round
  OneStone.Prepaid.round_to
  OneStone.Prepaid.two_rounds
  OneStone.Prepaid.ping_le
  OneStone.Prepaid.ping_gt
  OneStone.Prepaid.ping
  OneStone.Prepaid.marked_no_stone
  OneStone.Prepaid.marked_round
  OneStone.LastMile.wrap
  OneStone.LastMile.stateA
  OneStone.LastMile.stateB
  OneStone.LastMile.stateC
  OneStone.LastMile.lastmile_marked
  OneStone.LastMile.delivered_wrap
  OneStone.LastMile.birth_gives
  OneStone.LastMile.armed_gives
  OneStone.Bad
  OneStone.St
  OneStone.rk
  OneStone.addB
  OneStone.stpI
  OneStone.stp
  OneStone.run
  OneStone.Xi
  OneStone.Inv
  OneStone.Armed
  OneStone.addB_mono
  OneStone.stpI_mono
  OneStone.stp_mono
  OneStone.run_mono
  OneStone.run_cons
  OneStone.run_append
  OneStone.run_fail
  OneStone.ne_fail_of_rk
  OneStone.rk_of_ne_fail
  OneStone.stp_I
  OneStone.stp_ne
  OneStone.hasK_app'
  OneStone.hdK_app'
  OneStone.args_run
  OneStone.bad_args
  OneStone.abs_step
  OneStone.stp_gen
  OneStone.bits_I
  OneStone.hk_hs
  OneStone.inv_step
  OneStone.inv_hd
  OneStone.not_bad_of_noK
  OneStone.run_clean
  OneStone.inv_start
  OneStone.bad_SKI
  OneStone.not_inv_bad
  OneStone.no_bad_handover_of_unarmed
  OneStone.no_wrap_handover_of_unarmed
  OneStone.not_fires_SKI_of_unarmed
  OneStone.sk_born_step
  OneStone.sk_born
  OneStone.birth_not_inv
  OneStone.armed_example
  OneStone.armed_example_inv
  OneStone.not_armed_Ihead
  OneStone.not_armed_Khead
  OneStone.xiFront
  OneStone.beta_step
  OneStone.beta_front_before
  OneStone.beta_front_after
  OneStone.beta_bad
  OneStone.beta_not_inv
  OneStone.gamma_step
  OneStone.gamma_front_before
  OneStone.gamma_front_after
  OneStone.gamma_xi_before
  OneStone.gamma_xi_after
  OneStone.gamma_not_armed
  OneStone.okL
  OneStone.spineOK
  OneStone.Z
  OneStone.z_armed_example
  OneStone.zE
  OneStone.zE_Z
  OneStone.zE_armed
  OneStone.zE_inv
  OneStone.zE_run
  OneStone.z_step_before
  OneStone.z_step
  OneStone.z_step_after

/-- info: 'OneStone.baked_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStone.baked_law

/-- info: 'OneStone.reflector' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStone.reflector

/-- info: 'OneStone.cmp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStone.cmp_le

/-- info: 'OneStone.cmp_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStone.cmp_gt

/-- info: 'OneStone.Prepaid.ping' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStone.Prepaid.ping

/-- info: 'OneStone.inv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStone.inv_step

/-- info: 'OneStone.no_wrap_handover_of_unarmed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStone.no_wrap_handover_of_unarmed

/-- info: 'OneStone.not_fires_SKI_of_unarmed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OneStone.not_fires_SKI_of_unarmed

/-- info: 'OneStone.LastMile.armed_gives' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneStone.LastMile.armed_gives

/-- info: 'OneStone.armed_example_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneStone.armed_example_inv

/-- info: 'OneStone.zE_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms OneStone.zE_inv

-- CcHalve: no fixed pure-S caller reads the parity of a compact count (format 1, Cc ds W) whose base W it does not control (T0 or K is enough; the quotient plays no part): the law (sealed: under NoReturn every I-headed outcome is reached before the count first comes to the head; blind: the same marked term at the same time for any other count; NoReturn necessary, sealed_needs_noReturn), NoReturn for the bases K and T0 (noReturn_K, noReturn_T0; the base I breaks it), the refutation (core, no_parity_branch, no_halve_branch, no_branch_rep). Not covered: a base chosen by the design, pure-S-only continuations (weak_target_S), format 2, doubling. Reviewed; state_is_fill, pure_Y, pure_Q, no_branch_any_lists, no_branch_rep, noReturn_ne_S, sealed_needs_noReturn, not_noReturn_SI, not_noReturn_base_I and weak_target_S come from the review and have had no second reading
#audit_clean
  CcHalve.Ctx
  CcHalve.fill
  CcHalve.er_fill
  CcHalve.emb
  CcHalve.fill_emb
  CcHalve.state_is_fill
  CcHalve.isPure
  CcHalve.pure_of
  CcHalve.pure_Y
  CcHalve.pure_Q
  CcHalve.hd
  CcHalve.hd_on
  CcHalve.hdS_on
  CcHalve.hdS_of_hd
  CcHalve.hdK_on
  CcHalve.hdS_er
  CcHalve.hd_split
  CcHalve.hd_cmp
  CcHalve.fired_to_base
  CcHalve.NoReturn
  CcHalve.noReturn_K
  CcHalve.T0_endless
  CcHalve.noReturn_T0
  CcHalve.noReturn_ne_S
  CcHalve.not_noReturn_base_I
  CcHalve.not_noReturn_SI
  CcHalve.sealed
  CcHalve.sealed_needs_noReturn
  CcHalve.blind
  CcHalve.fa
  CcHalve.fa_on
  CcHalve.fa_er
  CcHalve.F0
  CcHalve.F1
  CcHalve.core
  CcHalve.Cc_hdS
  CcHalve.no_branch_K
  CcHalve.no_branch_pure
  CcHalve.no_parity_branch
  CcHalve.no_halve_branch
  CcHalve.no_branch_any_lists
  CcHalve.no_branch_rep
  CcHalve.weak_target_S

/-- info: 'CcHalve.sealed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CcHalve.sealed

/-- info: 'CcHalve.blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CcHalve.blind

/-- info: 'CcHalve.core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CcHalve.core

/-- info: 'CcHalve.no_parity_branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CcHalve.no_parity_branch

/-- info: 'CcHalve.no_halve_branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CcHalve.no_halve_branch

/-- info: 'CcHalve.no_branch_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CcHalve.no_branch_rep

-- ValueLaw: time is conserved for the compact counter (format 1, Cc ds W, base K marking the copies): the law (conserve: time at which a state Y (Q (Cc ds' K)) is reached plus its exact remaining time work ds' + 11 equals the time of the first firing plus the count's exact time work ds; exact times state_to_base, fired_to_base_exact, closed runH pins), the value bound (bound), the refutations for a fixed one-hole pure-S caller and a base it does not control (no_growth, no_double, no_triple and variants; no_growth_rep for a design's own lists, 2 f n - 3 n unbounded), sharpness (shift_uniform, growth_one). Not covered: a base chosen by the design, pure bases, starting terms with run-time trailing arguments, nested targets, format 2. Reviewed; shift_uniform, growth_one, state_is_fill1, on_fill and the closed pins come from the review and have had no second reading
#audit_clean
  ValueLaw.hdS_of_hdK
  ValueLaw.hdS_of_hdK'
  ValueLaw.hd_er
  ValueLaw.work
  ValueLaw.work_eq
  ValueLaw.length_le_val
  ValueLaw.work_ge
  ValueLaw.below_length
  ValueLaw.state_to_base
  ValueLaw.fired_to_base_exact
  ValueLaw.pin_fired0
  ValueLaw.pin_fired0_stop
  ValueLaw.pin_state0
  ValueLaw.pin_state0_stop
  ValueLaw.pin_fired1
  ValueLaw.pin_fired1_stop
  ValueLaw.pin_state1
  ValueLaw.pin_state1_stop
  ValueLaw.pin_fired00
  ValueLaw.conserve
  ValueLaw.marked_time_unique
  ValueLaw.bound
  ValueLaw.Ctx1
  ValueLaw.fill
  ValueLaw.er_fill
  ValueLaw.val_rep
  ValueLaw.no_growth
  ValueLaw.no_double
  ValueLaw.no_double1
  ValueLaw.no_triple
  ValueLaw.no_triple1
  ValueLaw.no_triple2
  ValueLaw.no_growth_rep
  ValueLaw.no_double_rep
  ValueLaw.no_triple_rep
  ValueLaw.emb
  ValueLaw.fill_emb
  ValueLaw.pure_pc
  ValueLaw.top
  ValueLaw.fill_top
  ValueLaw.shift_uniform
  ValueLaw.shift_reached
  ValueLaw.growth_one
  ValueLaw.on_fill
  ValueLaw.state_is_fill1

/-- info: 'ValueLaw.conserve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueLaw.conserve

/-- info: 'ValueLaw.no_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueLaw.no_growth

/-- info: 'ValueLaw.no_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueLaw.no_double

/-- info: 'ValueLaw.no_triple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueLaw.no_triple

/-- info: 'ValueLaw.no_growth_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueLaw.no_growth_rep

/-- info: 'ValueLaw.shift_uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueLaw.shift_uniform

/-- info: 'ValueLaw.growth_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ValueLaw.growth_one

-- Firing: one law behind several no-go results (head run Hd, K marking the copies of a datum t, σ_t = er t I): a run of σ_t m is the image of the marked run until the mark is first called, then t's own run on the image of the residue (firing, an equivalence, no hypothesis; the branches overlap only at d = 0: branches_overlap, excl_pos); the call is unique (call_unique); the two phases as equivalences (before_call, after_call); readings of phase 2 (same_call, stop_law); no_return and blind for any outcome class the datum never reaches; positional form with two marks, one direction (firing_img; not an iff: img_converse_fails); the six corollaries sealed, core, no_parity_branch, conserve, first_call_law, fresh_after_call stand beside the library ones with the same types. Scope: Hd fires S-redexes only; the real context is built from S and I. Reviewed; branches_overlap, excl_pos, er_K_id, img_converse_fails, I_datum_stops come from the review and have had no second reading
#audit_clean
  Firing.sg_call
  Firing.hdS_onK
  Firing.call_unique
  Firing.not_past_call
  Firing.firing
  Firing.after_call
  Firing.before_call
  Firing.no_return
  Firing.blind
  Firing.sealed
  Firing.core
  Firing.no_parity_branch
  Firing.conserve
  Firing.first_call_law
  Firing.spine_mark
  Firing.firing_img
  Firing.fresh_after_call
  Firing.same_call
  Firing.stop_law
  Firing.before_call_needs_hyp
  Firing.branches_overlap
  Firing.excl_pos
  Firing.er_K_id
  Firing.img_converse_fails
  Firing.I_datum_stops

/-- info: 'Firing.firing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Firing.firing

/-- info: 'Firing.call_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms Firing.call_unique

/-- info: 'Firing.after_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Firing.after_call

/-- info: 'Firing.before_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Firing.before_call

/-- info: 'Firing.no_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Firing.no_return

/-- info: 'Firing.firing_img' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Firing.firing_img

/-- info: 'Firing.stop_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Firing.stop_law

-- Univwild: universality forces uncertifiable terms, at fixed conventions (head run Hd, rational observer = TreeAut,
-- computability and r.e. = SKI-definable on quoteT codes, H = halting to whnf).  No hypotheses beyond the definitions;
-- Fire_ω ∈ Σ⁰₁ is not used here (it is proved in FireSemidec).  Both directions of the universality question remain open.
#audit_clean
  Univwild.whnf_wsteps
  Univwild.halts_iff
  Univwild.diag
  Univwild.halts_semidec
  Univwild.co_halts_not_semidec
  Univwild.compose_wsteps
  Univwild.semidec_comp
  Univwild.fire_hard
  Univwild.uncertifiable
  Univwild.eternal_not_semidec
  Univwild.pure_eternal_not_semidec
  Univwild.not_universal_of_certifiable
-- FireSemidec: the upper bound for Univwild.  Fire_ω is SemiDec for every tree automaton (decidable alphabet) and
-- letter, on all terms; Halts is SemiDec-complete by requoting; hence, for a witnessing package, Fire_ω is
-- Σ⁰₁-complete and eternity Π⁰₁-complete in this model.  The soundness direction (the search halts → `Fire`) is constructive (bounded descent).
#audit_clean
  FireSemidec.orb_of_hd
  FireSemidec.hd_of_orb
  FireSemidec.fire_iff
  FireSemidec.kpow_spec
  FireSemidec.kn_spec
  FireSemidec.sel_split
  FireSemidec.sel_spec
  FireSemidec.sel_ofFn
  FireSemidec.lamR_spec
  FireSemidec.lamT_spec
  FireSemidec.fanR_spec
  FireSemidec.fanT_spec
  FireSemidec.appTC_spec
  FireSemidec.evA_unroll
  FireSemidec.evA_case
  FireSemidec.evA_spec
  FireSemidec.obsC_spec
  FireSemidec.hdC_unroll
  FireSemidec.hdC_case
  FireSemidec.hdC_spec
  FireSemidec.nxtC_spec
  FireSemidec.srT_unroll
  FireSemidec.srT_case
  FireSemidec.srT_fire
  FireSemidec.srT_pass
  FireSemidec.srT_complete
  FireSemidec.sr_sound
  FireSemidec.fire_semidec
  FireSemidec.manyOne_trans
  FireSemidec.halts_complete
  FireSemidec.fire_complete
  FireSemidec.eternal_co_semidec
  FireSemidec.eternal_complete
-- SpineLift: an endless head run at a node below weak head normal forms means the whole term has no normal form
#audit_clean
  SpineLift.wstep_S1
  SpineLift.wstep_K1
  SpineLift.wstep_S2
  SpineLift.wsteps_S1
  SpineLift.wsteps_K1
  SpineLift.wsteps_S2
  SpineLift.normal_left
  SpineLift.normal_right
  SpineLift.Child
  SpineLift.Below
  SpineLift.Child.normalizing
  SpineLift.normalizing_steps
  SpineLift.normalizing_below
  SpineLift.endless_step
  SpineLift.endless_not_whnf
  SpineLift.endless_not_steps
  SpineLift.normal_whnf
  SpineLift.not_normalizing_endless
  SpineLift.lift
  SpineLift.no_normal_reduct
  SpineLift.child?
  SpineLift.child?_sound
  SpineLift.follow
  SpineLift.follow_sound
  SpineLift.checkPath
  SpineLift.checkPath_sound
  SpineLift.botB
  SpineLift.botB_endless
  SpineLift.census
  SpineLift.census_check
  SpineLift.census_no_nf
-- RoundCert: a certificate checker for counter-pumped rounds (a counter of ctx-layers over a base, pumped down by a fixed open block, a fixed open frame between rounds); four decidable checks (block and frame open runs by trun, frame length positive, the transient by runH and peel); generic block, loop, frame, round (the old rest never read), run and endless proved once; the instance S(S(S(S(SS)S))S)SS (check_ex by decide +kernel; round r in 32 + 6r steps, round_ex; steps_ex = 83 + r(3r + 29); endless_ex)
#audit_clean
  RoundCert.subst
  RoundCert.inst_subst
  RoundCert.fill
  RoundCert.inst_fill
  RoundCert.inst_x
  RoundCert.env3
  RoundCert.sub3
  RoundCert.env_sub3
  RoundCert.env3_hi
  RoundCert.Cert
  RoundCert.Cert.topI
  RoundCert.Cert.itr
  RoundCert.Cert.X
  RoundCert.Cert.R
  RoundCert.Cert.blockStart
  RoundCert.Cert.blockEnd
  RoundCert.Cert.frameStart
  RoundCert.Cert.frameEnd
  RoundCert.peel
  RoundCert.peel_atom
  RoundCert.peel_sound
  RoundCert.check
  RoundCert.Cert.on_append
  RoundCert.Cert.block
  RoundCert.Cert.lo
  RoundCert.Cert.loop
  RoundCert.Cert.frame
  RoundCert.Cert.roundOut
  RoundCert.Cert.round
  RoundCert.Cert.rs0
  RoundCert.Cert.stateAt
  RoundCert.Cert.steps
  RoundCert.Cert.transient
  RoundCert.run
  RoundCert.steps_ge
  RoundCert.endless
  RoundCert.Ex.s
  RoundCert.Ex.D
  RoundCert.Ex.T1
  RoundCert.Ex.A
  RoundCert.Ex.ex
  RoundCert.Ex.ap
  RoundCert.Ex.vg
  RoundCert.Ex.vY
  RoundCert.Ex.vZ
  RoundCert.Ex.cex
  RoundCert.Ex.check_ex
  RoundCert.Ex.X_ex
  RoundCert.Ex.R_ex
  RoundCert.Ex.round_ex
  RoundCert.Ex.run_ex
  RoundCert.Ex.steps_succ_ex
  RoundCert.Ex.steps_ex
  RoundCert.Ex.endless_ex
-- SpineLift: an endless head run at a node below weak head normal forms means the whole term has no normal form
#audit_clean
  SpineLift.wstep_S1
  SpineLift.wstep_K1
  SpineLift.wstep_S2
  SpineLift.wsteps_S1
  SpineLift.wsteps_K1
  SpineLift.wsteps_S2
  SpineLift.normal_left
  SpineLift.normal_right
  SpineLift.Child
  SpineLift.Below
  SpineLift.Child.normalizing
  SpineLift.normalizing_steps
  SpineLift.normalizing_below
  SpineLift.endless_step
  SpineLift.endless_not_whnf
  SpineLift.endless_not_steps
  SpineLift.normal_whnf
  SpineLift.not_normalizing_endless
  SpineLift.lift
  SpineLift.no_normal_reduct
  SpineLift.child?
  SpineLift.child?_sound
  SpineLift.follow
  SpineLift.follow_sound
  SpineLift.checkPath
  SpineLift.checkPath_sound
  SpineLift.botB
  SpineLift.botB_endless
  SpineLift.census
  SpineLift.census_check
  SpineLift.census_no_nf
-- PeriodicCerts: a combined soundness lemma (path into the term + round certificate at the node: no normal form, round law at the node) and per-term certificates, each checked by decide +kernel
#audit_clean
  PeriodicCerts.RoundLaw
  PeriodicCerts.sound
  PeriodicCerts.ap
  PeriodicCerts.t00
  PeriodicCerts.c00
  PeriodicCerts.check00
  PeriodicCerts.spine00
  PeriodicCerts.t01
  PeriodicCerts.c01
  PeriodicCerts.check01
  PeriodicCerts.spine01
  PeriodicCerts.t02
  PeriodicCerts.c02
  PeriodicCerts.check02
  PeriodicCerts.spine02
  PeriodicCerts.t03
  PeriodicCerts.c03
  PeriodicCerts.check03
  PeriodicCerts.spine03
  PeriodicCerts.t04
  PeriodicCerts.c04
  PeriodicCerts.check04
  PeriodicCerts.spine04
  PeriodicCerts.t05
  PeriodicCerts.c05
  PeriodicCerts.check05
  PeriodicCerts.spine05
  PeriodicCerts.t06
  PeriodicCerts.c06
  PeriodicCerts.check06
  PeriodicCerts.spine06
  PeriodicCerts.t07
  PeriodicCerts.c07
  PeriodicCerts.check07
  PeriodicCerts.spine07
  PeriodicCerts.t08
  PeriodicCerts.c08
  PeriodicCerts.check08
  PeriodicCerts.spine08
  PeriodicCerts.t09
  PeriodicCerts.c09
  PeriodicCerts.check09
  PeriodicCerts.spine09
  PeriodicCerts.t10
  PeriodicCerts.c10
  PeriodicCerts.check10
  PeriodicCerts.spine10
  PeriodicCerts.t11
  PeriodicCerts.c11
  PeriodicCerts.check11
  PeriodicCerts.spine11
  PeriodicCerts.t12
  PeriodicCerts.c12
  PeriodicCerts.check12
  PeriodicCerts.spine12
  PeriodicCerts.t13
  PeriodicCerts.c13
  PeriodicCerts.check13
  PeriodicCerts.spine13
  PeriodicCerts.t14
  PeriodicCerts.c14
  PeriodicCerts.check14
  PeriodicCerts.spine14
  PeriodicCerts.t15
  PeriodicCerts.c15
  PeriodicCerts.check15
  PeriodicCerts.spine15
  PeriodicCerts.t16
  PeriodicCerts.c16
  PeriodicCerts.check16
  PeriodicCerts.spine16
  PeriodicCerts.t17
  PeriodicCerts.c17
  PeriodicCerts.check17
  PeriodicCerts.spine17
  PeriodicCerts.t18
  PeriodicCerts.c18
  PeriodicCerts.check18
  PeriodicCerts.spine18
  PeriodicCerts.t19
  PeriodicCerts.c19
  PeriodicCerts.check19
  PeriodicCerts.spine19
  PeriodicCerts.t20
  PeriodicCerts.c20
  PeriodicCerts.check20
  PeriodicCerts.spine20
  PeriodicCerts.t22
  PeriodicCerts.c22
  PeriodicCerts.check22
  PeriodicCerts.spine22
  PeriodicCerts.t23
  PeriodicCerts.c23
  PeriodicCerts.check23
  PeriodicCerts.spine23
  PeriodicCerts.t24
  PeriodicCerts.c24
  PeriodicCerts.check24
  PeriodicCerts.spine24
  PeriodicCerts.t25
  PeriodicCerts.c25
  PeriodicCerts.check25
  PeriodicCerts.spine25
  PeriodicCerts.t26
  PeriodicCerts.c26
  PeriodicCerts.check26
  PeriodicCerts.spine26
  PeriodicCerts.t27
  PeriodicCerts.c27
  PeriodicCerts.check27
  PeriodicCerts.spine27
  PeriodicCerts.t28
  PeriodicCerts.c28
  PeriodicCerts.check28
  PeriodicCerts.spine28
  PeriodicCerts.t29
  PeriodicCerts.c29
  PeriodicCerts.check29
  PeriodicCerts.spine29
  PeriodicCerts.t30
  PeriodicCerts.c30
  PeriodicCerts.check30
  PeriodicCerts.spine30
  PeriodicCerts.t31
  PeriodicCerts.c31
  PeriodicCerts.check31
  PeriodicCerts.spine31
  PeriodicCerts.t33
  PeriodicCerts.c33
  PeriodicCerts.check33
  PeriodicCerts.spine33
  PeriodicCerts.t34
  PeriodicCerts.c34
  PeriodicCerts.check34
  PeriodicCerts.spine34
  PeriodicCerts.t35
  PeriodicCerts.c35
  PeriodicCerts.check35
  PeriodicCerts.spine35
  PeriodicCerts.t37
  PeriodicCerts.c37
  PeriodicCerts.check37
  PeriodicCerts.spine37
  PeriodicCerts.t38
  PeriodicCerts.c38
  PeriodicCerts.check38
  PeriodicCerts.spine38
  PeriodicCerts.t39
  PeriodicCerts.c39
  PeriodicCerts.check39
  PeriodicCerts.spine39
  PeriodicCerts.t40
  PeriodicCerts.c40
  PeriodicCerts.check40
  PeriodicCerts.spine40
  PeriodicCerts.t41
  PeriodicCerts.c41
  PeriodicCerts.check41
  PeriodicCerts.spine41
  PeriodicCerts.t42
  PeriodicCerts.c42
  PeriodicCerts.check42
  PeriodicCerts.spine42
  PeriodicCerts.t43
  PeriodicCerts.c43
  PeriodicCerts.check43
  PeriodicCerts.spine43
  PeriodicCerts.t44
  PeriodicCerts.c44
  PeriodicCerts.check44
  PeriodicCerts.spine44
  PeriodicCerts.t45
  PeriodicCerts.c45
  PeriodicCerts.check45
  PeriodicCerts.spine45
  PeriodicCerts.t46
  PeriodicCerts.c46
  PeriodicCerts.check46
  PeriodicCerts.spine46
  PeriodicCerts.t47
  PeriodicCerts.c47
  PeriodicCerts.check47
  PeriodicCerts.spine47
  PeriodicCerts.t48
  PeriodicCerts.c48
  PeriodicCerts.check48
  PeriodicCerts.spine48

-- SpineStream: the argument stream of an endless head run (teeth = outer spine arguments eventually frozen; IsStream unique), truncation to depth k (trunc, s_sweep.py without relabelling), EvPeriodic/PeriodicAt; generic: a checked round certificate with nonempty fpush has stream tooth c t (outer_prefix: the rest of round r is frozen from steps r on), eventual constancy from layers; instance S(S(S(S(SS)S))S)SS: truncated stream eventually constant at depth <= 4, not eventually periodic at depth >= 5 (periodicAt_iff)
#audit_clean
  SpineStream.outer
  SpineStream.outer_on
  SpineStream.Tooth
  SpineStream.IsStream
  SpineStream.Tooth.unique
  SpineStream.IsStream.unique
  SpineStream.Shape
  SpineStream.trunc
  SpineStream.Shape.cutAt
  SpineStream.trunc_cutAt
  SpineStream.trunc_le
  SpineStream.trunc_inst
  SpineStream.EvPeriodic
  SpineStream.PeriodicAt
  SpineStream.evPeriodic_of_const
  SpineStream.PeriodicAt.mono
  SpineStream.not_evPeriodic
  SpineStream.iter_on
  SpineStream.iter_le
  SpineStream.Cert.rest
  SpineStream.Cert.layer
  SpineStream.Cert.roundOut_snd
  SpineStream.Cert.rest_succ
  SpineStream.Cert.fpush_le_layer
  SpineStream.Cert.rest_length
  SpineStream.Cert.rest_add
  SpineStream.Cert.tooth
  SpineStream.Cert.getElem?_rest
  SpineStream.Cert.tooth_eq
  SpineStream.Cert.tooth_layer
  SpineStream.Cert.live
  SpineStream.Cert.outer_prefix
  SpineStream.Cert.stream
  SpineStream.Cert.evConst_of_layers
  SpineStream.Cert.periodicAt_of_layers
  SpineStream.Ex.hp
  SpineStream.Ex.stream_ex
  SpineStream.Ex.X
  SpineStream.Ex.X_cut
  SpineStream.Ex.X_min
  SpineStream.Ex.cut3
  SpineStream.Ex.E1
  SpineStream.Ex.E2
  SpineStream.Ex.G
  SpineStream.Ex.F1
  SpineStream.Ex.F2
  SpineStream.Ex.va
  SpineStream.Ex.vb
  SpineStream.Ex.vd
  SpineStream.Ex.ss
  SpineStream.Ex.tE1
  SpineStream.Ex.tE2
  SpineStream.Ex.tZ0
  SpineStream.Ex.tG
  SpineStream.Ex.tF1
  SpineStream.Ex.tF2
  SpineStream.Ex.E1_inst
  SpineStream.Ex.E2_inst
  SpineStream.Ex.G_inst
  SpineStream.Ex.F1_inst
  SpineStream.Ex.F2_inst
  SpineStream.Ex.σ
  SpineStream.Ex.τ
  SpineStream.Ex.f4E1
  SpineStream.Ex.f4E2
  SpineStream.Ex.f4G
  SpineStream.Ex.f4F
  SpineStream.Ex.f5Z
  SpineStream.Ex.f5E1
  SpineStream.Ex.f5E2
  SpineStream.Ex.t4E1
  SpineStream.Ex.t4E2
  SpineStream.Ex.t4G
  SpineStream.Ex.t4F
  SpineStream.Ex.t5Z
  SpineStream.Ex.t5E1
  SpineStream.Ex.t5E2
  SpineStream.Ex.lo_succ
  SpineStream.Ex.lo_fst
  SpineStream.Ex.lo_len
  SpineStream.Ex.lo_mem
  SpineStream.Ex.z_ex
  SpineStream.Ex.layer_ex
  SpineStream.Ex.layer_rev
  SpineStream.Ex.layer_len
  SpineStream.Ex.layer4
  SpineStream.Ex.const4
  SpineStream.Ex.periodic_le4
  SpineStream.Ex.tooth_ex
  SpineStream.Ex.tau_often
  SpineStream.Ex.tau_gaps
  SpineStream.Ex.not_periodic5
  SpineStream.Ex.periodicAt_iff

-- MultiCert: round certificates with a cyclic list of phases (per-phase template, block, frame); generic phase law, k-phase and cycle law, run, endless; one-phase case consistent with RoundCert (check_ofRound, steps_ofRound); two-phase certificates for listed PERIODIC spines 21, 32, 36
#audit_clean
  MultiCert.itrT
  MultiCert.Phase
  MultiCert.Phase.topI
  MultiCert.MCert
  MultiCert.MCert.len
  MultiCert.MCert.ph
  MultiCert.MCert.rc
  MultiCert.MCert.itr
  MultiCert.MCert.X
  MultiCert.MCert.R
  MultiCert.MCert.frameStart
  MultiCert.MCert.frameEnd
  MultiCert.MCert.phaseOk
  MultiCert.check
  MultiCert.MCert.ph_mod
  MultiCert.MCert.ph_succ_mod
  MultiCert.MCert.ph_add_len
  MultiCert.MCert.phaseOk_mod
  MultiCert.MCert.phaseOk_all
  MultiCert.MCert.inst_itrT
  MultiCert.MCert.itr_add
  MultiCert.MCert.rc_itr
  MultiCert.MCert.on_append
  MultiCert.MCert.frame
  MultiCert.MCert.nxt
  MultiCert.MCert.phaseLen
  MultiCert.MCert.phaseOut
  MultiCert.MCert.phase
  MultiCert.MCert.cnt
  MultiCert.MCert.lenK
  MultiCert.MCert.outK
  MultiCert.MCert.multi
  MultiCert.MCert.R_period
  MultiCert.MCert.drift
  MultiCert.MCert.cnt_add
  MultiCert.MCert.cycle
  MultiCert.MCert.rs0
  MultiCert.MCert.nAt
  MultiCert.MCert.stateAt
  MultiCert.MCert.steps
  MultiCert.MCert.transient
  MultiCert.run
  MultiCert.steps_ge
  MultiCert.endless
  MultiCert.ofRound
  MultiCert.ofRound_ph
  MultiCert.ofRound_itr
  MultiCert.check_ofRound
  MultiCert.steps_ofRound
  MultiCert.RoundLaw
  MultiCert.sound
  MultiCert.ap
  MultiCert.t21
  MultiCert.c21
  MultiCert.check21
  MultiCert.spine21
  MultiCert.t32
  MultiCert.c32
  MultiCert.check32
  MultiCert.spine32
  MultiCert.t36
  MultiCert.c36
  MultiCert.check36
  MultiCert.spine36
  MultiCert.drift_21_32_36
  MultiCert.cycleLen_21_32_36

-- LinearCerts: MultiCert certificates for 36 of 54 sampled LINEAR census findings (deterministic stratified sample, notes/checks/p1/phase/linear_sample.json), each checked by decide +kernel at its census node
#audit_clean
  LinearCerts.ap
  LinearCerts.t00
  LinearCerts.c00
  LinearCerts.check00
  LinearCerts.spine00
  LinearCerts.t01
  LinearCerts.c01
  LinearCerts.check01
  LinearCerts.spine01
  LinearCerts.t02
  LinearCerts.c02
  LinearCerts.check02
  LinearCerts.spine02
  LinearCerts.t03
  LinearCerts.c03
  LinearCerts.check03
  LinearCerts.spine03
  LinearCerts.t04
  LinearCerts.c04
  LinearCerts.check04
  LinearCerts.spine04
  LinearCerts.t05
  LinearCerts.c05
  LinearCerts.check05
  LinearCerts.spine05
  LinearCerts.t06
  LinearCerts.c06
  LinearCerts.check06
  LinearCerts.spine06
  LinearCerts.t09
  LinearCerts.c09
  LinearCerts.check09
  LinearCerts.spine09
  LinearCerts.t10
  LinearCerts.c10
  LinearCerts.check10
  LinearCerts.spine10
  LinearCerts.t12
  LinearCerts.c12
  LinearCerts.check12
  LinearCerts.spine12
  LinearCerts.t13
  LinearCerts.c13
  LinearCerts.check13
  LinearCerts.spine13
  LinearCerts.t14
  LinearCerts.c14
  LinearCerts.check14
  LinearCerts.spine14
  LinearCerts.t16
  LinearCerts.c16
  LinearCerts.check16
  LinearCerts.spine16
  LinearCerts.t17
  LinearCerts.c17
  LinearCerts.check17
  LinearCerts.spine17
  LinearCerts.t18
  LinearCerts.c18
  LinearCerts.check18
  LinearCerts.spine18
  LinearCerts.t20
  LinearCerts.c20
  LinearCerts.check20
  LinearCerts.spine20
  LinearCerts.t24
  LinearCerts.c24
  LinearCerts.check24
  LinearCerts.spine24
  LinearCerts.t25
  LinearCerts.c25
  LinearCerts.check25
  LinearCerts.spine25
  LinearCerts.t26
  LinearCerts.c26
  LinearCerts.check26
  LinearCerts.spine26
  LinearCerts.t27
  LinearCerts.c27
  LinearCerts.check27
  LinearCerts.spine27
  LinearCerts.t28
  LinearCerts.c28
  LinearCerts.check28
  LinearCerts.spine28
  LinearCerts.t29
  LinearCerts.c29
  LinearCerts.check29
  LinearCerts.spine29
  LinearCerts.t30
  LinearCerts.c30
  LinearCerts.check30
  LinearCerts.spine30
  LinearCerts.t31
  LinearCerts.c31
  LinearCerts.check31
  LinearCerts.spine31
  LinearCerts.t32
  LinearCerts.c32
  LinearCerts.check32
  LinearCerts.spine32
  LinearCerts.t33
  LinearCerts.c33
  LinearCerts.check33
  LinearCerts.spine33
  LinearCerts.t34
  LinearCerts.c34
  LinearCerts.check34
  LinearCerts.spine34
  LinearCerts.t35
  LinearCerts.c35
  LinearCerts.check35
  LinearCerts.spine35
  LinearCerts.t40
  LinearCerts.c40
  LinearCerts.check40
  LinearCerts.spine40
  LinearCerts.t41
  LinearCerts.c41
  LinearCerts.check41
  LinearCerts.spine41
  LinearCerts.t43
  LinearCerts.c43
  LinearCerts.check43
  LinearCerts.spine43
  LinearCerts.t45
  LinearCerts.c45
  LinearCerts.check45
  LinearCerts.spine45
  LinearCerts.t46
  LinearCerts.c46
  LinearCerts.check46
  LinearCerts.spine46
  LinearCerts.t47
  LinearCerts.c47
  LinearCerts.check47
  LinearCerts.spine47
  LinearCerts.t49
  LinearCerts.c49
  LinearCerts.check49
  LinearCerts.spine49
  LinearCerts.t51
  LinearCerts.c51
  LinearCerts.check51
  LinearCerts.spine51
-- PeriodicLabel: a decidable criterion (periodicCheck) for an eventually periodic depth-k truncation of a certified stream, its soundness, and that check alone is not sufficient
#audit_clean
  PeriodicLabel.shI
  PeriodicLabel.senv
  PeriodicLabel.pw
  PeriodicLabel.isPow
  PeriodicLabel.Abs.sX
  PeriodicLabel.Abs.alo
  PeriodicLabel.Abs.aRound
  PeriodicLabel.Abs.aZ
  PeriodicLabel.Abs.phi
  PeriodicLabel.Abs.ef
  PeriodicLabel.Abs.zf
  PeriodicLabel.Abs.zeta
  PeriodicLabel.Abs.wP
  PeriodicLabel.Abs.wQ
  PeriodicLabel.Abs.wT
  PeriodicLabel.shI_trunc
  PeriodicLabel.shI_eq
  PeriodicLabel.senv_eq
  PeriodicLabel.shI_env
  PeriodicLabel.shI_env_fun
  PeriodicLabel.pw_comm
  PeriodicLabel.pw_add
  PeriodicLabel.pw_mul
  PeriodicLabel.pw_reverse
  PeriodicLabel.pw_length
  PeriodicLabel.pw_get
  PeriodicLabel.isPow_sound
  PeriodicLabel.Abs.sX_eq
  PeriodicLabel.Abs.alo_eq
  PeriodicLabel.Abs.aRound_eq
  PeriodicLabel.Abs.roundOut_fst
  PeriodicLabel.Abs.aZ_eq
  PeriodicLabel.Abs.layer_eq
  PeriodicLabel.Abs.sX_freeze
  PeriodicLabel.Abs.alo_mid
  PeriodicLabel.Abs.aRound_mid
  PeriodicLabel.Abs.words
  PeriodicLabel.Stream.tooth_eq
  PeriodicLabel.Stream.tooth_layer
  PeriodicLabel.Stream.stream
  PeriodicLabel.Stream.lo_len
  PeriodicLabel.Stream.layer_len
  PeriodicLabel.Stream.lenOK
  PeriodicLabel.Stream.rest_length
  PeriodicLabel.evPeriodic_of_blocks
  PeriodicLabel.periodicCheck
  PeriodicLabel.periodic_of_check
  PeriodicLabel.check_not_sufficient
-- PeriodicLabels: the census label PERIODIC at its tested depths k0..k0+2 for the 46 certified spines (stream of the node), each by decide +kernel
#audit_clean
  PeriodicLabels.node_check
  PeriodicLabels.label
  PeriodicLabels.v00
  PeriodicLabels.label00
  PeriodicLabels.v01
  PeriodicLabels.label01
  PeriodicLabels.v02
  PeriodicLabels.label02
  PeriodicLabels.v03
  PeriodicLabels.label03
  PeriodicLabels.v04
  PeriodicLabels.label04
  PeriodicLabels.v05
  PeriodicLabels.label05
  PeriodicLabels.v06
  PeriodicLabels.label06
  PeriodicLabels.v07
  PeriodicLabels.label07
  PeriodicLabels.v08
  PeriodicLabels.label08
  PeriodicLabels.v09
  PeriodicLabels.label09
  PeriodicLabels.v10
  PeriodicLabels.label10
  PeriodicLabels.v11
  PeriodicLabels.label11
  PeriodicLabels.v12
  PeriodicLabels.label12
  PeriodicLabels.v13
  PeriodicLabels.label13
  PeriodicLabels.v14
  PeriodicLabels.label14
  PeriodicLabels.v15
  PeriodicLabels.label15
  PeriodicLabels.v16
  PeriodicLabels.label16
  PeriodicLabels.v17
  PeriodicLabels.label17
  PeriodicLabels.v18
  PeriodicLabels.label18
  PeriodicLabels.v19
  PeriodicLabels.label19
  PeriodicLabels.v20
  PeriodicLabels.label20
  PeriodicLabels.v22
  PeriodicLabels.label22
  PeriodicLabels.v23
  PeriodicLabels.label23
  PeriodicLabels.v24
  PeriodicLabels.label24
  PeriodicLabels.v25
  PeriodicLabels.label25
  PeriodicLabels.v26
  PeriodicLabels.label26
  PeriodicLabels.v27
  PeriodicLabels.label27
  PeriodicLabels.v28
  PeriodicLabels.label28
  PeriodicLabels.v29
  PeriodicLabels.label29
  PeriodicLabels.v30
  PeriodicLabels.label30
  PeriodicLabels.v31
  PeriodicLabels.label31
  PeriodicLabels.v33
  PeriodicLabels.label33
  PeriodicLabels.v34
  PeriodicLabels.label34
  PeriodicLabels.v35
  PeriodicLabels.label35
  PeriodicLabels.v37
  PeriodicLabels.label37
  PeriodicLabels.v38
  PeriodicLabels.label38
  PeriodicLabels.v39
  PeriodicLabels.label39
  PeriodicLabels.v40
  PeriodicLabels.label40
  PeriodicLabels.v41
  PeriodicLabels.label41
  PeriodicLabels.v42
  PeriodicLabels.label42
  PeriodicLabels.v43
  PeriodicLabels.label43
  PeriodicLabels.v44
  PeriodicLabels.label44
  PeriodicLabels.v45
  PeriodicLabels.label45
  PeriodicLabels.v46
  PeriodicLabels.label46
  PeriodicLabels.v47
  PeriodicLabels.label47
  PeriodicLabels.v48
  PeriodicLabels.label48

-- TwinLaw: count lemma, neighbour laws, twin and nested twin laws, order law, frozen-node theorem (head runs of pure-S open terms read as item lists); exact runs for D'(Z) and the sigma loop body
#audit_clean
  TwinLaw.Z
  TwinLaw.cc
  TwinLaw.N
  TwinLaw.Jt
  TwinLaw.Lt
  TwinLaw.e
  TwinLaw.A
  TwinLaw.D'
  TwinLaw.dprime_run
  TwinLaw.D1
  TwinLaw.DEC
  TwinLaw.ton_append
  TwinLaw.eq_ton
  TwinLaw.step_items
  TwinLaw.step_three
  TwinLaw.Trk
  TwinLaw.get_step
  TwinLaw.get_step_left
  TwinLaw.trk_get
  TwinLaw.trk_deep
  TwinLaw.trk_right
  TwinLaw.RB
  TwinLaw.RB.trans
  TwinLaw.rl
  TwinLaw.RB.rl_eq
  TwinLaw.trk_left
  TwinLaw.birth
  TwinLaw.twin
  TwinLaw.Nest
  TwinLaw.Nest.rb
  TwinLaw.RB.of_S
  TwinLaw.Nest.S_app
  TwinLaw.NInv
  TwinLaw.get_step2
  TwinLaw.trk_nest
  TwinLaw.trk_small
  TwinLaw.twin_nest
  TwinLaw.no_wrap
  TwinLaw.born_SZ_unwrapped
  TwinLaw.frozen
  TwinLaw.trun_last
  TwinLaw.vfree_items
  TwinLaw.start_not
  TwinLaw.frozen_run
  TwinLaw.dec_frozen
  TwinLaw.P'
  TwinLaw.dprime_frozen
  TwinLaw.Xw
  TwinLaw.w_shape
  TwinLaw.inc_frozen
  TwinLaw.occ
  TwinLaw.ordOK
  TwinLaw.occ_step
  TwinLaw.ord_step
  TwinLaw.ord_run
  TwinLaw.occ_vfree
  TwinLaw.ord_vfree
  TwinLaw.isZ
  TwinLaw.isP
  TwinLaw.ord_init
  TwinLaw.occ_ton
  TwinLaw.ord_ton_left
  TwinLaw.ord_items
  TwinLaw.order_law
  TwinLaw.call_mixed
  TwinLaw.Xb
  TwinLaw.Zs
  TwinLaw.ep
  TwinLaw.Z'
  TwinLaw.e'
  TwinLaw.sigma_stroke1
  TwinLaw.sigma_stroke2
  TwinLaw.sigma_call

-- PassengerTouch: the first-touch law for the passenger (an item after a Z-headed item is first consumed in a Z-headed node); the original passenger never stands in the DEC Z e, D'(Z) e or L* test configurations
#audit_clean
  PassengerTouch.T
  PassengerTouch.Zh
  PassengerTouch.Zh_app
  PassengerTouch.RB_T
  PassengerTouch.thdS_of
  PassengerTouch.thd_of_thdS
  PassengerTouch.Inv
  PassengerTouch.inv_start
  PassengerTouch.gm
  PassengerTouch.gm1
  PassengerTouch.gmR
  PassengerTouch.inv_step
  PassengerTouch.inv_trk
  PassengerTouch.first_touch
  PassengerTouch.first_touch_next
  PassengerTouch.passenger_first_touch
  PassengerTouch.lstar_config_unreached
  PassengerTouch.sz_config_unreached
  PassengerTouch.dec_unreached
  PassengerTouch.dprime_unreached

-- MultiCounter: round certificates with several counter slots, blocks that read and write back layers of every slot, affine per-phase counter updates (n -> A n + b over Nat); check_ofMulti embeds MultiCert; instances: P1 LINEAR samples 15, 39 (blocks reading one layer of Y) and 21 (two-phase one-counter MultiCert)
#audit_clean
  MultiCounter.subst_subst
  MultiCounter.subst_cl
  MultiCounter.subst_ton
  MultiCounter.subst_fill
  MultiCounter.subst_itrT
  MultiCounter.thdS_subst
  MultiCounter.tstep_app
  MultiCounter.tstep_subst
  MultiCounter.trun_subst
  MultiCounter.itr
  MultiCounter.itr_add
  MultiCounter.inst_itrT
  MultiCounter.envK
  MultiCounter.subK
  MultiCounter.envK_congr
  MultiCounter.inst_subK
  MultiCounter.inst_envK_k
  MultiCounter.subK_eq_x
  MultiCounter.Phase
  MultiCounter.Phase.rdAt
  MultiCounter.Phase.wrAt
  MultiCounter.Phase.crAt
  MultiCounter.Phase.srcAt
  MultiCounter.Phase.exAt
  MultiCounter.Phase.topI
  MultiCounter.Phase.topI_congr
  MultiCounter.KCert
  MultiCounter.KCert.k
  MultiCounter.KCert.len
  MultiCounter.KCert.ph
  MultiCounter.KCert.cx
  MultiCounter.KCert.bs
  MultiCounter.KCert.X
  MultiCounter.KCert.hat
  MultiCounter.KCert.nv0
  MultiCounter.KCert.R
  MultiCounter.KCert.blockStart
  MultiCounter.KCert.blockEnd
  MultiCounter.KCert.frameStart
  MultiCounter.KCert.frameEnd
  MultiCounter.KCert.PhaseOk
  MultiCounter.check
  MultiCounter.KCert.ph_mod
  MultiCounter.KCert.ph_succ_mod
  MultiCounter.KCert.phaseOk_mod
  MultiCounter.KCert.phaseOk_all
  MultiCounter.KCert.on_append
  MultiCounter.KCert.block
  MultiCounter.KCert.aft
  MultiCounter.KCert.lg
  MultiCounter.KCert.la
  MultiCounter.KCert.loopOut
  MultiCounter.KCert.X_succ
  MultiCounter.KCert.loop
  MultiCounter.KCert.fenv
  MultiCounter.KCert.frame
  MultiCounter.KCert.slotIn
  MultiCounter.KCert.nxt
  MultiCounter.KCert.phaseLen
  MultiCounter.KCert.phaseOut
  MultiCounter.KCert.slotIn_ge
  MultiCounter.KCert.phase
  MultiCounter.KCert.nAt
  MultiCounter.KCert.rs0
  MultiCounter.KCert.stateAt
  MultiCounter.KCert.steps
  MultiCounter.KCert.transient
  MultiCounter.KCert.sumTo
  MultiCounter.KCert.sumTo_single
  MultiCounter.KCert.sumTo_zero
  MultiCounter.KCert.sumTo_add
  MultiCounter.KCert.sumTo_congr
  MultiCounter.KCert.amat
  MultiCounter.KCert.bvec
  MultiCounter.KCert.hat_sum
  MultiCounter.KCert.affine
  MultiCounter.KCert.nxt_uncoupled
  MultiCounter.KCert.nxt_le
  MultiCounter.KCert.bnd
  MultiCounter.KCert.nAt_le
  MultiCounter.KCert.bnd_zero
  MultiCounter.KCert.nAt_le_linear
  MultiCounter.run
  MultiCounter.steps_ge
  MultiCounter.endless
  MultiCounter.RoundLaw
  MultiCounter.sound
  MultiCounter.swap01
  MultiCounter.toPh
  MultiCounter.ofMulti
  MultiCounter.getD_map_lt
  MultiCounter.ofMulti_len
  MultiCounter.ofMulti_ph
  MultiCounter.itr_ofMulti
  MultiCounter.subK_hi
  MultiCounter.check_ofMulti
  MultiCounter.Ex15.ap
  MultiCounter.Ex15.B
  MultiCounter.Ex15.W
  MultiCounter.Ex15.D
  MultiCounter.Ex15.t15
  MultiCounter.Ex15.Q
  MultiCounter.Ex15.P1
  MultiCounter.Ex15.push15
  MultiCounter.Ex15.c15
  MultiCounter.Ex15.check15
  MultiCounter.Ex15.spine15
  MultiCounter.Ex15.nxt15
  MultiCounter.Ex15.c15m
  MultiCounter.Ex15.check15m
  MultiCounter.Ex15.spine15m
  MultiCounter.Ex39.ap
  MultiCounter.Ex39.A
  MultiCounter.Ex39.T0
  MultiCounter.Ex39.t39
  MultiCounter.Ex39.Q
  MultiCounter.Ex39.P1
  MultiCounter.Ex39.push39
  MultiCounter.Ex39.fpush39
  MultiCounter.Ex39.c39
  MultiCounter.Ex39.check39
  MultiCounter.Ex39.spine39
  MultiCounter.Ex39.nxt39
  MultiCounter.Ex21.ap
  MultiCounter.Ex21.E
  MultiCounter.Ex21.t21
  MultiCounter.Ex21.Wt
  MultiCounter.Ex21.Vt
  MultiCounter.Ex21.Yb
  MultiCounter.Ex21.c21
  MultiCounter.Ex21.check21
  MultiCounter.Ex21.spine21
  MultiCounter.Ex21.drift21
  MultiCounter.Ex21.check21K
  MultiCounter.KCert.instDecidablePhaseOk

-- OrbitAlg: the syntax of certified orbits (generators = a phase with its exit entry; closed words = cyclic compositions) and its compositional soundness: factorization of every MCert (check_factor) and RoundCert (roundGen_ok), composition (check_comp), sequencing (check_seq, drift_seq, cycLen_seq, cycle_seq), renormalisation (check_pow, drift_pow, cycles), conjugation (check_conj, drift_conj), spine composition (checkPath_append, sound_append); sanity instances on spine 21, RoundCert.Ex.cex, LinearCerts sample 0
#audit_clean
  OrbitAlg.getD_app_lt
  OrbitAlg.getD_app_add
  OrbitAlg.rep
  OrbitAlg.length_rep
  OrbitAlg.getD_rep
  OrbitAlg.Entry
  OrbitAlg.entry
  OrbitAlg.Entry.stub
  OrbitAlg.Ctr
  OrbitAlg.Ctr.bare
  OrbitAlg.ctrOf
  OrbitAlg.gOk
  OrbitAlg.phaseOk_eq
  OrbitAlg.Gen
  OrbitAlg.Gen.ok
  OrbitAlg.entryOr
  OrbitAlg.entryOr_append
  OrbitAlg.linked
  OrbitAlg.closed
  OrbitAlg.comp
  OrbitAlg.gens
  OrbitAlg.chainOk
  OrbitAlg.chainOk_append
  OrbitAlg.map_gens
  OrbitAlg.length_gens
  OrbitAlg.linked_gens
  OrbitAlg.chainOk_gens
  OrbitAlg.chainOk_of_linked
  OrbitAlg.chainOk_iff
  OrbitAlg.entryOr_drop_lt
  OrbitAlg.entryOr_drop_ge
  OrbitAlg.ph_lt
  OrbitAlg.ph_len
  OrbitAlg.tr
  OrbitAlg.allOk_iff
  OrbitAlg.check_iff
  OrbitAlg.gensOf
  OrbitAlg.factor
  OrbitAlg.closed_gensOf
  OrbitAlg.check_factor
  OrbitAlg.check_comp
  OrbitAlg.endless_comp
  OrbitAlg.roundPhase
  OrbitAlg.roundGen
  OrbitAlg.ofRound_comp
  OrbitAlg.roundGen_ok
  OrbitAlg.itr_eq
  OrbitAlg.X_eq
  OrbitAlg.R0_eq
  OrbitAlg.nxt_congr
  OrbitAlg.phaseLen_congr
  OrbitAlg.Window
  OrbitAlg.Window.head
  OrbitAlg.Window.tail
  OrbitAlg.cnt_congr
  OrbitAlg.lenK_congr
  OrbitAlg.cnt_split
  OrbitAlg.lenK_split
  OrbitAlg.nAt_eq
  OrbitAlg.steps_eq
  OrbitAlg.ph_shift
  OrbitAlg.window_shift
  OrbitAlg.cnt_shift
  OrbitAlg.lenK_shift
  OrbitAlg.R_shift
  OrbitAlg.cnt_cycles
  OrbitAlg.lenK_cycles
  OrbitAlg.cycles
  OrbitAlg.nAt_cycles
  OrbitAlg.steps_cycles
  OrbitAlg.seq
  OrbitAlg.len_seq
  OrbitAlg.ph_seq_lt
  OrbitAlg.ph_seq_add
  OrbitAlg.ph_seq_len
  OrbitAlg.R0_seq
  OrbitAlg.check_seq
  OrbitAlg.window_seq_c
  OrbitAlg.window_seq_d
  OrbitAlg.drift_seq
  OrbitAlg.cycLen_seq
  OrbitAlg.cycle_seq
  OrbitAlg.pow
  OrbitAlg.len_pow
  OrbitAlg.rep_nil
  OrbitAlg.ph_pow
  OrbitAlg.X_pow
  OrbitAlg.R_pow
  OrbitAlg.phaseOk_pow
  OrbitAlg.nxt_pow
  OrbitAlg.phaseLen_pow
  OrbitAlg.phaseOut_pow
  OrbitAlg.cnt_pow
  OrbitAlg.lenK_pow
  OrbitAlg.nAt_pow
  OrbitAlg.steps_pow
  OrbitAlg.stateAt_pow
  OrbitAlg.check_pow
  OrbitAlg.drift_pow
  OrbitAlg.cycLen_pow
  OrbitAlg.nAt_pow_cycles
  OrbitAlg.steps_pow_cycles
  OrbitAlg.sz
  OrbitAlg.peel_self
  OrbitAlg.peel_app_of
  OrbitAlg.peel_on_gen
  OrbitAlg.peel_on
  OrbitAlg.runH_of_Hd
  OrbitAlg.getD_map_range
  OrbitAlg.zAt
  OrbitAlg.stateAt_fst
  OrbitAlg.conj
  OrbitAlg.len_conj
  OrbitAlg.ph_conj
  OrbitAlg.phaseOk_conj
  OrbitAlg.R_conj
  OrbitAlg.nxt_conj
  OrbitAlg.phaseLen_conj
  OrbitAlg.nAt_conj
  OrbitAlg.steps_conj
  OrbitAlg.R_on
  OrbitAlg.check_conj
  OrbitAlg.window_conj
  OrbitAlg.cnt_conj
  OrbitAlg.lenK_conj
  OrbitAlg.cnt_cycle_from
  OrbitAlg.drift_conj
  OrbitAlg.follow_append
  OrbitAlg.checkPath_append
  OrbitAlg.sound_append
  OrbitAlg.check_c21
  OrbitAlg.gens21
  OrbitAlg.check_pow21
  OrbitAlg.check_pow21'
  OrbitAlg.drift_pow21
  OrbitAlg.check_seq21
  OrbitAlg.check_seq21'
  OrbitAlg.check_conj21
  OrbitAlg.check_conj21'
  OrbitAlg.roundGen_ex
  OrbitAlg.split00

-- OrbitNest: parametric pumps (pump_iter, pumpLen_closed); nested certificates NCert (outer counter, each outer block one inner round; open-template inner loop law generic in the outer counter under lift); round, run, endless; roundLen_closed, roundLen_cubic (round length at least cubic in rounds); clock transfer (inner counter grows by the outer block count: pAt_succ, pAt_eq_blocks); MultiCert has constant increments (mcert_const_increment, mcert_no_transfer)
#audit_clean
  OrbitNest.on_append
  OrbitNest.pumpLen
  OrbitNest.pumpOut
  OrbitNest.pump_iter
  OrbitNest.pumpLen_ge
  OrbitNest.tri
  OrbitNest.two_tri
  OrbitNest.pumpLen_closed
  OrbitNest.env4
  OrbitNest.sub4
  OrbitNest.env_sub4
  OrbitNest.env4_hi
  OrbitNest.itr
  OrbitNest.NCert
  OrbitNest.check
  OrbitNest.run
  OrbitNest.steps_ge
  OrbitNest.endless
  OrbitNest.mcert_const_increment
  OrbitNest.mcert_no_transfer
  OrbitNest.NCert.T
  OrbitNest.NCert.Xo
  OrbitNest.NCert.Xi
  OrbitNest.NCert.R
  OrbitNest.NCert.ibStart
  OrbitNest.NCert.ibEnd
  OrbitNest.NCert.ifStart
  OrbitNest.NCert.ifEnd
  OrbitNest.NCert.ofStart
  OrbitNest.NCert.ofEnd
  OrbitNest.NCert.iblock
  OrbitNest.NCert.ilo
  OrbitNest.NCert.iloop
  OrbitNest.NCert.oPush
  OrbitNest.NCert.oblock
  OrbitNest.NCert.roundOut
  OrbitNest.NCert.roundLen
  OrbitNest.NCert.round
  OrbitNest.NCert.mAt
  OrbitNest.NCert.pAt
  OrbitNest.NCert.rs0
  OrbitNest.NCert.rsAt
  OrbitNest.NCert.steps
  OrbitNest.NCert.transient
  OrbitNest.NCert.roundLen_closed
  OrbitNest.NCert.pAt_closed
  OrbitNest.NCert.roundLen_cubic
  OrbitNest.NCert.pAt_succ
  OrbitNest.NCert.blocks
  OrbitNest.NCert.pAt_eq_blocks

-- OrbitImage: Degree1; semantic coupling for KCert (CopyConst, Coupled, CoupledAt, not_copyConst_iff, coupled_iff), uncoupled certificates of degree one, coupled-with-feed and self-feeding not degree one; non-degenerate nesting (itr_inj, nested_not_degree1); a kernel-checked coupled pure-S block (CBlock.block_ok, loop_coupled); frame law (VarLaw.src_ne_drv, coupledAt_iff)
#audit_clean
  OrbitImage.Degree1
  OrbitImage.sq_le_of_incr
  OrbitImage.not_degree1_of_sq
  OrbitImage.not_degree1_of_incr
  OrbitImage.not_degree1_of_double
  OrbitImage.getD_le_sum
  OrbitImage.getD_map_le_sum
  OrbitImage.mcert_cycles_affine
  OrbitImage.mcert_degree1
  MultiCounter.KCert.CopyConst
  MultiCounter.KCert.wgt
  MultiCounter.KCert.CoupledAt
  MultiCounter.KCert.Coupled
  MultiCounter.KCert.kst
  MultiCounter.KCert.nxt_form
  MultiCounter.KCert.nxt_ge
  MultiCounter.KCert.hat_zero
  MultiCounter.KCert.ev
  MultiCounter.KCert.hat_ev
  MultiCounter.KCert.not_copyConst_iff
  MultiCounter.KCert.copyConst_of_not_coupledAt
  MultiCounter.KCert.coupled_iff
  MultiCounter.KCert.exB
  MultiCounter.KCert.wrB
  MultiCounter.KCert.n0B
  MultiCounter.KCert.exAt_le
  MultiCounter.KCert.wgt_le
  MultiCounter.KCert.degree1_of_uncoupled
  MultiCounter.KCert.not_degree1_of_feed
  MultiCounter.KCert.not_degree1_of_self
  OrbitImage.hasVar
  OrbitImage.NonDeg
  OrbitImage.tsz
  OrbitImage.tsz_pos
  OrbitImage.tsz_inst_ge
  OrbitImage.tsz_inst_gt
  OrbitImage.itr_size_step
  OrbitImage.itr_size_lt
  OrbitImage.itr_size_ge
  OrbitImage.itr_inj
  OrbitImage.Nested
  OrbitImage.Xi_inj
  OrbitImage.Xo_inj
  OrbitImage.pAt_not_degree1
  OrbitImage.nested_not_degree1
  OrbitImage.CBlock.ap
  OrbitImage.CBlock.phA
  OrbitImage.CBlock.cb
  OrbitImage.CBlock.block_ok
  OrbitImage.CBlock.coupled_weight
  OrbitImage.CBlock.loop_coupled
  OrbitImage.VarLaw.occ
  OrbitImage.VarLaw.occ_app
  OrbitImage.VarLaw.occ_tstep
  OrbitImage.VarLaw.occ_trun
  OrbitImage.VarLaw.occ_subst
  OrbitImage.VarLaw.occ_subst_of
  OrbitImage.VarLaw.occ_cl
  OrbitImage.VarLaw.occ_ton
  OrbitImage.VarLaw.occ_fill
  OrbitImage.VarLaw.occ_itrT
  OrbitImage.VarLaw.occ_itrT_inv
  OrbitImage.VarLaw.not_occ_frameStart
  OrbitImage.VarLaw.src_ne_drv
  OrbitImage.VarLaw.coupledAt_iff
  OrbitImage.Genuine.GenuineCoupledAt
  OrbitImage.Genuine.GenuineCoupled
  OrbitImage.Genuine.genuine_coupled
  OrbitImage.Genuine.genuineCoupledAt_iff
  OrbitImage.Genuine.p15
  OrbitImage.Genuine.c15p
  OrbitImage.Genuine.check15p
  OrbitImage.Genuine.c15p_ph
  OrbitImage.Genuine.phantom15
  OrbitImage.Genuine.phantom15_not_genuine
  OrbitImage.Genuine.Sub
  OrbitImage.Genuine.sub_inst
  OrbitImage.Genuine.sub_on
  OrbitImage.Genuine.GenuineNested
  OrbitImage.Genuine.genuine_nested
  MultiCounter.KCert.instDecCoupledAt

-- OrbitLaw: the driver always has a twin (src_live, carried_const, twin); outcome (i) for lone-driver and two-slot certificates (loneDriver_not_genuine, two_slot_not_genuine, cblock_ctxs_not_genuine)
#audit_clean
  OrbitImage.OrbitLaw.occ_frameStart_inv
  OrbitImage.OrbitLaw.Live
  OrbitImage.OrbitLaw.src_live
  OrbitImage.OrbitLaw.live_back
  OrbitImage.OrbitLaw.ph_period
  OrbitImage.OrbitLaw.live_period
  OrbitImage.OrbitLaw.len_pos
  OrbitImage.OrbitLaw.twin
  OrbitImage.OrbitLaw.Carried
  OrbitImage.OrbitLaw.carried_back
  OrbitImage.OrbitLaw.carried_const
  OrbitImage.OrbitLaw.genuine_twin
  OrbitImage.OrbitLaw.genuine_third_slot
  OrbitImage.OrbitLaw.LoneDriver
  OrbitImage.OrbitLaw.loneDriver_not_live
  OrbitImage.OrbitLaw.loneDriver_not_genuine
  OrbitImage.OrbitLaw.two_slot_genuine
  OrbitImage.OrbitLaw.two_slot_not_genuine
  OrbitImage.OrbitLaw.cblock_ctxs_not_genuine

-- OrbitArith: arithmetic of certified orbits (per MCert): counter value affine in the cycle number with period-len offsets (nAt_closed), head steps quadratic on each residue class (steps_closed, two_stepsAt), degree one / no superlinear counter growth in rounds, graph and range by linear arithmetic with residues, step times not affine (steps_second_diff, steps_not_affine); polarization (ret_add, mul_def, sq_def: multiplication from return times and addition, observer-level); step-time set has no infinite arithmetic progression and is not ultimately periodic (no_progression, not_ultimately_periodic); instances c21, c32, c36, LinearCerts.c09
#audit_clean
  OrbitArith.sum
  OrbitArith.tri
  OrbitArith.two_tri
  OrbitArith.sum_congr
  OrbitArith.sum_shift
  OrbitArith.sum_add
  OrbitArith.sum_mul
  OrbitArith.sum_mono
  OrbitArith.term_le_sum
  OrbitArith.periodic_mul
  OrbitArith.sum_periodic
  OrbitArith.sum_rotate
  OrbitArith.inc
  OrbitArith.off
  OrbitArith.blk
  OrbitArith.cost
  OrbitArith.base
  OrbitArith.stepsAt
  OrbitArith.ph_succ_add_len
  OrbitArith.ph_mul_add
  OrbitArith.inc_add_len
  OrbitArith.R_mod
  OrbitArith.R_mul_add
  OrbitArith.off_closed
  OrbitArith.off_add_len
  OrbitArith.off_mono
  OrbitArith.blk_len
  OrbitArith.cY_le
  OrbitArith.len_pos_of_ok
  OrbitArith.nxt_eq
  OrbitArith.nAt_eq
  OrbitArith.cnt_snoc
  OrbitArith.cnt_eq
  OrbitArith.drift_eq
  OrbitArith.nAt_closed
  OrbitArith.nAt_cycle
  OrbitArith.nAt_divmod
  OrbitArith.steps_sum
  OrbitArith.steps_cost
  OrbitArith.cost_add
  OrbitArith.cost_shift
  OrbitArith.sum_cost
  OrbitArith.sum_cost_cut
  OrbitArith.sum_cost_cycles
  OrbitArith.steps_closed
  OrbitArith.steps_divmod
  OrbitArith.two_stepsAt
  OrbitArith.lenK_snoc
  OrbitArith.lenK_closed
  OrbitArith.degree_one
  OrbitArith.nAt_succ
  OrbitArith.nAt_le_linear
  OrbitArith.ybTot
  OrbitArith.yb_le
  OrbitArith.nAt_le_ybTot
  OrbitArith.no_superlinear
  OrbitArith.nAt_graph_qf
  OrbitArith.nAt_graph
  OrbitArith.nAt_range
  OrbitArith.phase_rounds
  OrbitArith.steps_graph
  OrbitArith.steps_image
  OrbitArith.stepsAt_second_diff
  OrbitArith.steps_second_diff
  OrbitArith.steps_not_affine
  OrbitArith.ret
  OrbitArith.tri_add
  OrbitArith.ret_eq
  OrbitArith.ret_add
  OrbitArith.mul_def
  OrbitArith.mul_def_ex
  OrbitArith.sq_def
  OrbitArith.steps_lt_succ
  OrbitArith.steps_mono
  OrbitArith.lt_of_steps_lt
  OrbitArith.stepsAt_succ
  OrbitArith.cycle_gap
  OrbitArith.progression_rounds
  OrbitArith.no_progression
  OrbitArith.periodic_progression
  OrbitArith.not_ultimately_periodic
  OrbitArith.ok_of_check
  OrbitArith.ok_of_checkPath
  OrbitArith.orbit_closed
  OrbitArith.ofRound_arith
  OrbitArith.coeff21
  OrbitArith.arith21
  OrbitArith.coeff32
  OrbitArith.arith32
  OrbitArith.coeff36
  OrbitArith.arith36
  OrbitArith.coeff09
  OrbitArith.arith09
  OrbitArith.not_affine_instances
  OrbitArith.no_progression_instances
-- OrbitPrim: unique primitive factorization of certified cycles: words (primitive root by a computable least-period search, existence root_factor/root_primitive, uniqueness eq_of_rep_eq via cyclic periods closed under gcd), rotations (primitive_rotateLeft, root_rotateLeft), certificates (pow_prim, check_prim, pow_inj, prim_unique, drift_prim, cycLen_prim, conj_phases, prim_conj, prim_conj_comm); instances on c21
#audit_clean
  OrbitPrim.IsPower
  OrbitPrim.Primitive
  OrbitPrim.rep_one
  OrbitPrim.rep_add
  OrbitPrim.rep_rep
  OrbitPrim.getElem?_rep
  OrbitPrim.take_rep
  OrbitPrim.take_rep_self
  OrbitPrim.Per
  OrbitPrim.per_zero
  OrbitPrim.per_add
  OrbitPrim.per_sub
  OrbitPrim.per_mul
  OrbitPrim.per_mod
  OrbitPrim.per_gcd
  OrbitPrim.per_of_rep
  OrbitPrim.rep_of_per
  OrbitPrim.len_eq_of_prim
  OrbitPrim.eq_of_rep_eq
  OrbitPrim.firstP
  OrbitPrim.firstP_spec
  OrbitPrim.firstP_min
  OrbitPrim.firstP_ge
  OrbitPrim.firstP_le
  OrbitPrim.isPer
  OrbitPrim.isPer_iff
  OrbitPrim.per
  OrbitPrim.root
  OrbitPrim.wexpo
  OrbitPrim.per_pos
  OrbitPrim.per_le
  OrbitPrim.isPer_len
  OrbitPrim.per_spec
  OrbitPrim.per_min
  OrbitPrim.root_nil
  OrbitPrim.root_factor
  OrbitPrim.length_root
  OrbitPrim.wexpo_pos
  OrbitPrim.root_primitive
  OrbitPrim.exists_primitive
  OrbitPrim.rep_ne_nil
  OrbitPrim.root_rep
  OrbitPrim.primitive_iff
  OrbitPrim.IsRot
  OrbitPrim.length_rotateLeft
  OrbitPrim.getElem?_rotateLeft
  OrbitPrim.rotateLeft_add
  OrbitPrim.rotateLeft_mul
  OrbitPrim.rotateLeft_inv
  OrbitPrim.isRot_symm
  OrbitPrim.rotateLeft_rep
  OrbitPrim.primitive_rotateLeft
  OrbitPrim.root_rotateLeft
  OrbitPrim.root_isRot
  OrbitPrim.mcert_ext
  OrbitPrim.prim
  OrbitPrim.expo
  OrbitPrim.prim_data
  OrbitPrim.phases_prim
  OrbitPrim.pow_prim
  OrbitPrim.len_prim
  OrbitPrim.prim_primitive
  OrbitPrim.expo_pos
  OrbitPrim.prim_of_nil
  OrbitPrim.nil_or_pos
  OrbitPrim.ph_prim
  OrbitPrim.phaseOk_prim
  OrbitPrim.check_prim
  OrbitPrim.nxt_prim
  OrbitPrim.phaseLen_prim
  OrbitPrim.phaseOut_prim
  OrbitPrim.cnt_prim
  OrbitPrim.lenK_prim
  OrbitPrim.nAt_prim
  OrbitPrim.steps_prim
  OrbitPrim.zAt_prim
  OrbitPrim.drift_prim
  OrbitPrim.cycLen_prim
  OrbitPrim.pow_inj
  OrbitPrim.prim_unique
  OrbitPrim.prim_pow_eq
  OrbitPrim.conj_phases
  OrbitPrim.isRot_conj
  OrbitPrim.prim_conj
  OrbitPrim.prim_conj_comm
  OrbitPrim.primitive21
  OrbitPrim.prim_pow21
  OrbitPrim.prim_pow21'
  OrbitPrim.prim_conj21
  OrbitPrim.instDecidablePrimitive
  OrbitPrim.instDecidableEqPhase
  OrbitPrim.cycSum
  OrbitPrim.lenK_cycSum
  OrbitPrim.cycLen_sum
  OrbitPrim.passing_factor
  OrbitPrim.cycLen_pow21
  OrbitPrim.not_times21

-- OrbitHeis: sequencing of certified cycles as multiplication in the Heisenberg monoid of Nat triples (mul_assoc, pow_formula, len_mul, mul_comm_iff, pow_add_z); Phi on generator words (wPhi_append, gensOf_seq, gensOf_pow, Phi_seq, Phi_pow); meaning for passing certificates (drift_phi, cycLen_phi, cycSum_phi, ret_closed, run_invariants); determinism (run_det, frame_det, det_common, det_prim; gauge21, split21 show the freedom left); instances on c21
#audit_clean
  OrbitHeis.Heis
  OrbitHeis.Heis.mul
  OrbitHeis.Heis.npow
  OrbitHeis.Heis.ext'
  OrbitHeis.Heis.mul_x
  OrbitHeis.Heis.mul_y
  OrbitHeis.Heis.mul_z
  OrbitHeis.Heis.mul_assoc
  OrbitHeis.Heis.one_mul
  OrbitHeis.Heis.mul_one
  OrbitHeis.Heis.pow_zero
  OrbitHeis.Heis.pow_succ
  OrbitHeis.Heis.pow_one
  OrbitHeis.Heis.pow_add
  OrbitHeis.Heis.pow_formula
  OrbitHeis.Heis.pow_x
  OrbitHeis.Heis.pow_y
  OrbitHeis.Heis.pow_z
  OrbitHeis.Heis.pow_two_z
  OrbitHeis.Heis.pow_add_z
  OrbitHeis.Heis.len
  OrbitHeis.Heis.len_one
  OrbitHeis.Heis.len_mul
  OrbitHeis.Heis.eq_of_len
  OrbitHeis.Heis.mul_comm_iff
  OrbitHeis.Heis.pow_len
  OrbitHeis.gPhi
  OrbitHeis.phi
  OrbitHeis.wPhi
  OrbitHeis.wPhi_append
  OrbitHeis.wPhi_rep
  OrbitHeis.Phi
  OrbitHeis.segPhi
  OrbitHeis.nxt_phi
  OrbitHeis.phaseLen_phi
  OrbitHeis.cnt_seg
  OrbitHeis.lenK_seg
  OrbitHeis.drop_getD
  OrbitHeis.wPhi_drop
  OrbitHeis.Phi_seg
  OrbitHeis.drift_phi
  OrbitHeis.cnt_phi
  OrbitHeis.cycLen_phi
  OrbitHeis.gens_append
  OrbitHeis.entryOr_self
  OrbitHeis.gensOf_seq
  OrbitHeis.Phi_seq
  OrbitHeis.entryOr_rep
  OrbitHeis.gens_rep
  OrbitHeis.gensOf_pow
  OrbitHeis.Phi_pow
  OrbitHeis.cycSum_phi
  OrbitHeis.cycSum_closed
  OrbitHeis.ret_closed
  OrbitHeis.run_invariants
  OrbitHeis.hd_det
  OrbitHeis.run_det
  OrbitHeis.frame_det
  OrbitHeis.Walk
  OrbitHeis.walk_of_linked
  OrbitHeis.walk_gensOf
  OrbitHeis.Det
  OrbitHeis.walk_prefix
  OrbitHeis.det_common
  OrbitHeis.map_rep
  OrbitHeis.root_common
  OrbitHeis.det_prim
  OrbitHeis.det_prim_eq
  OrbitHeis.up
  OrbitHeis.cutA
  OrbitHeis.cutMid
  OrbitHeis.entry_cutA
  OrbitHeis.phi_cut
  OrbitHeis.ok21
  OrbitHeis.phi_c21
  OrbitHeis.phi_gens21
  OrbitHeis.phi_pow21
  OrbitHeis.phi_pow21'
  OrbitHeis.cycLen_pow21_heis
  OrbitHeis.noncomm21
  OrbitHeis.phi_conj21
  OrbitHeis.p0g
  OrbitHeis.gauge21
  OrbitHeis.c21s
  OrbitHeis.split21
  OrbitHeis.phi_split21
  OrbitHeis.split21_len
  OrbitHeis.split21_ret
  OrbitHeis.det21
  OrbitHeis.cyclic21
  OrbitHeis.instDecidableEqHeis
  OrbitHeis.Heis.instMul
  OrbitHeis.Heis.instOne
  OrbitHeis.Heis.instPowNat
  OrbitHeis.instDecidableEqGen

-- DupCert: certified orbits whose counter context duplicates its hole (LINEAR samples 11, 22, 23, 52, 53): size law for every MCert (leaves_fill, leaves_X_succ, leaves_X_one linear for one hole, pow_le_leaves_X exponential for several, leaves_X_three closed form), arith4; instances c11, c23, c53 (4 phases, ctx with 3 holes, drift 1, cycles 36/40/52 + 12 n)
#audit_clean
  DupCert.leaves
  DupCert.holes
  DupCert.consts
  DupCert.leaves_pos
  DupCert.leaves_fill
  DupCert.leaves_X_succ
  DupCert.leaves_X_one
  DupCert.pow_le_leaves_X
  DupCert.leaves_on_ge
  DupCert.leaves_X_three
  DupCert.arith4
  DupCert.t11
  DupCert.Q11
  DupCert.c11
  DupCert.check11
  DupCert.spine11
  DupCert.holes11
  DupCert.size11
  DupCert.R11_X
  DupCert.R11_size
  DupCert.coeff11
  DupCert.arith11
  DupCert.t23
  DupCert.Q23
  DupCert.c23
  DupCert.check23
  DupCert.spine23
  DupCert.holes23
  DupCert.size23
  DupCert.R23_X
  DupCert.R23_size
  DupCert.coeff23
  DupCert.arith23
  DupCert.t53
  DupCert.Q53
  DupCert.c53
  DupCert.check53
  DupCert.spine53
  DupCert.holes53
  DupCert.size53
  DupCert.R53_X
  DupCert.R53_size
  DupCert.coeff53
  DupCert.arith53
  DupCert.t22
  DupCert.t52
  DupCert.check22
  DupCert.check52
  DupCert.spine22
  DupCert.spine52

-- NoDec: Z-absorption; a decrement needs a Z-wrap; no Z-wrap is reachable from t Z e (t closed); no_dec (atom model, no trailing argument, up to the first non-S head)
#audit_clean
  NoDec.gB
  NoDec.thd_app
  NoDec.gB_app_nonZ
  NoDec.gB_app_Zh
  NoDec.gB_ton_nonZ
  NoDec.gB_ton_Zh
  NoDec.gB_first
  NoDec.step_eq
  NoDec.eq_tonS
  NoDec.gB_items
  NoDec.gB_step
  NoDec.gB_run
  NoDec.absorbed_no_dec
  NoDec.occ_item
  NoDec.occ_x2
  NoDec.occ_x0
  NoDec.gB_noZ
  NoDec.Inv2
  NoDec.J
  NoDec.Wrap
  NoDec.mem_idx
  NoDec.whole_good
  NoDec.J_step
  NoDec.J_final
  NoDec.main
  NoDec.start_J
  NoDec.thd_vfree
  NoDec.dec_needs_wrap
  NoDec.gB_Zh_free
  NoDec.orig_touch_no_wrap
  NoDec.ChS
  NoDec.Q
  NoDec.Rr
  NoDec.occ_app_l
  NoDec.occ_app_r
  NoDec.occ_app_of_r
  NoDec.rr_noZ
  NoDec.rr_Zh
  NoDec.rr_ch
  NoDec.rr_SS
  NoDec.Inv'
  NoDec.inv_step'
  NoDec.NZ
  NoDec.ZN
  NoDec.Sp
  NoDec.Prot
  NoDec.St
  NoDec.Full
  NoDec.WrapN
  NoDec.gB_of_items
  NoDec.noWrapN
  NoDec.wrap_wrapN
  NoDec.prot_fresh
  NoDec.full_step
  NoDec.reach
  NoDec.start_full
  NoDec.no_wrap_reach
  NoDec.no_dec
  NoDec.main'
  NoDec.dec_needs_wrapN
  NoDec.wrap_to_dec

-- NoDec2: trailing arguments (Z-free, non-N-headed); an N-head before Z from closed tW (atom model) and the marker with real numbers (c = S, l = 0, 1, 2); V-push law
#audit_clean
  NoDec2.Adm
  NoDec2.ord_noZ
  NoDec2.ord_ton_noZ
  NoDec2.ord_init_r
  NoDec2.start_J_r
  NoDec2.start_full_r
  NoDec2.no_dec_trail
  NoDec2.adm_closed
  NoDec2.adm_atom
  NoDec2.no_dec_closed_trail
  NoDec2.no_dec_atom_trail
  NoDec2.trun_mid
  NoDec2.tW
  NoDec2.A0
  NoDec2.nhead_witness
  NoDec2.nhead_before_Z
  NoDec2.Pb
  NoDec2.numT
  NoDec2.marker_l0
  NoDec2.marker_l1
  NoDec2.marker_l2
  NoDec2.vpush
  NoDec2.vpush_step
  NoDec2.vpush_run
  NoDec2.vpush_vfree
  NoDec2.allV
  NoDec2.vpush_init
  NoDec2.vpush_reach
  NoDec2.vpush_trail_fails

-- NoDec3: real model (code S, numbers on the marker atom P): no closed t brings Z to the head of t Z e_{l+1} with first argument e_l or e_l A, any l, through c-heads and letter calls, up to the first non-S head
#audit_clean
  NoDec3.gBp
  NoDec3.gBp_app_nonZ
  NoDec3.gBp_app_Zh
  NoDec3.gBp_ton_nonZ
  NoDec3.gBp_ton_Zh
  NoDec3.gBp_first
  NoDec3.gBp_items
  NoDec3.gBp_step
  NoDec3.gBp_noZ
  NoDec3.sub
  NoDec3.thdS_sub
  NoDec3.tstep_sub
  NoDec3.sub_ton
  NoDec3.sub_vfree
  NoDec3.thd_sub
  NoDec3.thd_not_app
  NoDec3.thdS_iff
  NoDec3.occ_numT
  NoDec3.numT_inj
  NoDec3.numT_app
  NoDec3.sub_eq_app
  NoDec3.sub_jt
  NoDec3.sub_ne_lt
  NoDec3.sub_ne_num
  NoDec3.bad
  NoDec3.bad_false
  NoDec3.notbad
  NoDec3.sub_ne_x0
  NoDec3.thd_sub_x0
  NoDec3.thd_sub_ne
  NoDec3.gB_sub
  NoDec3.Good
  NoDec3.Sim
  NoDec3.occ_thd
  NoDec3.sub_Zh
  NoDec3.stop_of_thd
  NoDec3.sim_step
  NoDec3.sim_run
  NoDec3.sim_good
  NoDec3.thd_vfree'
  NoDec3.sim_start
  NoDec3.sub_start
  NoDec3.real_no_dec_trail
  NoDec3.real_no_dec
  NoDec3.real_no_dec_closed_trail
  NoDec3.real_no_dec_atom_trail
  NoDec3.real_wrap_l1
  NoDec3.real_wrap_l2

-- NoDec4: concrete continuation Zc (closed, or without the marker): at the first hand-over to Zc (the generic run's stop at Z) its first argument is neither e_l nor e_l A, any closed t, any l
#audit_clean
  NoDec4.rho
  NoDec4.thdS_rho
  NoDec4.tstep_rho
  NoDec4.trun_rho
  NoDec4.rho_ton
  NoDec4.rho_noZ
  NoDec4.rho_vfree
  NoDec4.rho_numT
  NoDec4.isM
  NoDec4.occ_numT_M
  NoDec4.ne_numT
  NoDec4.ne_jt
  NoDec4.occ_vfree_M
  NoDec4.rs_eq_app
  NoDec4.rs_jt
  NoDec4.rs_ne_lt
  NoDec4.rs_ne_num
  NoDec4.notbadZ
  NoDec4.HNB
  NoDec4.badZ
  NoDec4.hnb_Z
  NoDec4.gB_subP
  NoDec4.GoodP
  NoDec4.SimP
  NoDec4.simP_step
  NoDec4.simP_run
  NoDec4.simP_good
  NoDec4.simP_start
  NoDec4.tstep_app
  NoDec4.trun_ne_x0
  NoDec4.generic_badZ_trail
  NoDec4.generic_args
  NoDec4.concrete_no_dec_trail
  NoDec4.concrete_no_dec_noP
  NoDec4.concrete_no_dec
  NoDec4.concrete_no_dec_closed_trail
  NoDec4.concrete_before
  NoDec4.event_unique
  NoDec4.generic_hit_l1
  NoDec4.concrete_goes_on_l1
-- OrbitCouple (Goal C): frozen arguments (Good, frozen_arg1 for any driver context S y [·], frozen_args for SS[·]); outcome (i), per phase and per class, for HeadSy (members c15, c39, c21: headSy_census), HeadSS and Breed3 (member c3); count law and spectator tail (nvs_tstep, nvs_trun, trun_inside, spectator, deep_slot_inert, two_items, breed_third_slot, cblock_third_slot)
#audit_clean
  OrbitImage.OrbitCouple.ton_append
  OrbitImage.OrbitCouple.thdS_ton
  OrbitImage.OrbitCouple.tstep_ton
  OrbitImage.OrbitCouple.trun_ton
  OrbitImage.OrbitCouple.trun_add
  OrbitImage.OrbitCouple.nargs
  OrbitImage.OrbitCouple.Good
  OrbitImage.OrbitCouple.good_app_inv
  OrbitImage.OrbitCouple.good_var
  OrbitImage.OrbitCouple.good_ton
  OrbitImage.OrbitCouple.good_tstep
  OrbitImage.OrbitCouple.good_trun
  OrbitImage.OrbitCouple.good_strip
  OrbitImage.OrbitCouple.good_head2
  OrbitImage.OrbitCouple.frozen_args
  OrbitImage.OrbitCouple.sz
  OrbitImage.OrbitCouple.sz_pos
  OrbitImage.OrbitCouple.sz_fill_ge
  OrbitImage.OrbitCouple.sz_fill_gt
  OrbitImage.OrbitCouple.itrT_sz_lt
  OrbitImage.OrbitCouple.itrT_inj
  OrbitImage.OrbitCouple.sr
  OrbitImage.OrbitCouple.sw
  OrbitImage.OrbitCouple.subst_eq_occ
  OrbitImage.OrbitCouple.occ_subK_free
  OrbitImage.OrbitCouple.occ_xk
  OrbitImage.OrbitCouple.occ_ton_inv
  OrbitImage.OrbitCouple.frozen_arg1
  OrbitImage.OrbitCouple.frozen_block1
  OrbitImage.OrbitCouple.frozen_block
  OrbitImage.OrbitCouple.no_gain
  OrbitImage.OrbitCouple.headSyAt
  OrbitImage.OrbitCouple.headSyAt_wr_eq_rd
  OrbitImage.OrbitCouple.not_genuineAt_of_headSyAt
  OrbitImage.OrbitCouple.HeadSy
  OrbitImage.OrbitCouple.headSy_not_genuine
  OrbitImage.OrbitCouple.headSSAt
  OrbitImage.OrbitCouple.headSSAt_wr_eq_rd
  OrbitImage.OrbitCouple.not_genuineAt_of_headSSAt
  OrbitImage.OrbitCouple.HeadSS
  OrbitImage.OrbitCouple.headSS_wr_eq_rd
  OrbitImage.OrbitCouple.headSS_not_genuine
  OrbitImage.OrbitCouple.ph_one
  OrbitImage.OrbitCouple.ph_two
  OrbitImage.OrbitCouple.headSS_c15
  OrbitImage.OrbitCouple.c15_checked
  OrbitImage.OrbitCouple.live_c15
  OrbitImage.OrbitCouple.c15_class
  OrbitImage.OrbitCouple.headSS_c39
  OrbitImage.OrbitCouple.live_c39
  OrbitImage.OrbitCouple.c39_checked
  OrbitImage.OrbitCouple.headSy_c15
  OrbitImage.OrbitCouple.headSy_c39
  OrbitImage.OrbitCouple.headSy_c21
  OrbitImage.OrbitCouple.c21_checked
  OrbitImage.OrbitCouple.live_c21
  OrbitImage.OrbitCouple.headSy_census
  OrbitImage.OrbitCouple.b1
  OrbitImage.OrbitCouple.nvs
  OrbitImage.OrbitCouple.b1_le
  OrbitImage.OrbitCouple.nvs_le_nargs
  OrbitImage.OrbitCouple.nvs_pos
  OrbitImage.OrbitCouple.nvs_tstep
  OrbitImage.OrbitCouple.nvs_trun
  OrbitImage.OrbitCouple.tstep_of_nargs
  OrbitImage.OrbitCouple.trun_inside
  OrbitImage.OrbitCouple.spectator
  OrbitImage.OrbitCouple.cnt
  OrbitImage.OrbitCouple.cnt_snoc
  OrbitImage.OrbitCouple.nvs_targs
  OrbitImage.OrbitCouple.targs_free
  OrbitImage.OrbitCouple.split_marker
  OrbitImage.OrbitCouple.deep_slot_inert
  OrbitImage.OrbitCouple.tvh
  OrbitImage.OrbitCouple.thdS_of_tvh
  OrbitImage.OrbitCouple.hasVar_of_tvh
  OrbitImage.OrbitCouple.occ_of_closed
  OrbitImage.OrbitCouple.hasVar_cl
  OrbitImage.OrbitCouple.closed_tstep
  OrbitImage.OrbitCouple.shape_of_stuck
  OrbitImage.OrbitCouple.two_items
  OrbitImage.OrbitCouple.marker_end
  OrbitImage.OrbitCouple.breed_prefix
  OrbitImage.OrbitCouple.breed_prefix4
  OrbitImage.OrbitCouple.breed_third_slot
  OrbitImage.OrbitCouple.breed3At
  OrbitImage.OrbitCouple.not_genuineAt_of_breed3At
  OrbitImage.OrbitCouple.Breed3
  OrbitImage.OrbitCouple.breed3_not_genuine
  OrbitImage.OrbitCouple.c3
  OrbitImage.OrbitCouple.t3
  OrbitImage.OrbitCouple.check3
  OrbitImage.OrbitCouple.breed3_c3
  OrbitImage.OrbitCouple.live_c3
  OrbitImage.OrbitCouple.c3_slot2
  OrbitImage.OrbitCouple.c3_class
  OrbitImage.OrbitCouple.hasVar_of_occ
  OrbitImage.OrbitCouple.cblock_third_slot
-- OrbitNestS (Goal D, outcome (iii)): peel-order obstruction for nested certificates in pure S. unit_law / ga_law (every g in a unit whose fired form never returns P to the head), baton_law (context S y [·], unit g a with a variable-headed: plan step 2 for every closed y), reentryM_law, reentryE_law (contexts M [·] and c21's: plan steps 3 and 1), bare_law (context S y [·], unit g w closed: the peeled unit is an argument of closed functions only), lastOcc_trun (idea 6), exhibits try_block, noPeel_frame, restart_block, restart_frame
#audit_clean
  OrbitImage.OrbitNestS.thd_of_thdS
  OrbitImage.OrbitNestS.occ_of_thd
  OrbitImage.OrbitNestS.thd_subst
  OrbitImage.OrbitNestS.fn0
  OrbitImage.OrbitNestS.fn0_app
  OrbitImage.OrbitNestS.occ_of_fn0
  OrbitImage.OrbitNestS.fn0_false_of_occ
  OrbitImage.OrbitNestS.fn0_app_false
  OrbitImage.OrbitNestS.fn0_app_left
  OrbitImage.OrbitNestS.fn0_app_right
  OrbitImage.OrbitNestS.fn0_ton
  OrbitImage.OrbitNestS.fn0_of_good
  OrbitImage.OrbitNestS.occ0_subst
  OrbitImage.OrbitNestS.good_subst
  OrbitImage.OrbitNestS.fn0_subst_of_good
  OrbitImage.OrbitNestS.good_or_fire
  OrbitImage.OrbitNestS.run_good_or_fire
  OrbitImage.OrbitNestS.NoReturn
  OrbitImage.OrbitNestS.frameSub
  OrbitImage.OrbitNestS.endSub
  OrbitImage.OrbitNestS.frameSub_free
  OrbitImage.OrbitNestS.unit_law
  OrbitImage.OrbitNestS.ga_law
  OrbitImage.OrbitNestS.not_checked_of_no_frame
  OrbitImage.OrbitNestS.not_genuine_of_no_frame
  OrbitImage.OrbitNestS.noReturn_baton
  OrbitImage.OrbitNestS.tvh_subst_frame
  OrbitImage.OrbitNestS.occ3_subst_frame
  OrbitImage.OrbitNestS.baton_law
  OrbitImage.OrbitNestS.stuck_prefix
  OrbitImage.OrbitNestS.noReturn_reentry
  OrbitImage.OrbitNestS.Mt
  OrbitImage.OrbitNestS.Et
  OrbitImage.OrbitNestS.x0_ne_x3
  OrbitImage.OrbitNestS.noReturn_M
  OrbitImage.OrbitNestS.runE
  OrbitImage.OrbitNestS.noReturn_E
  OrbitImage.OrbitNestS.reentryM_law
  OrbitImage.OrbitNestS.reentryE_law
  OrbitImage.OrbitNestS.mc21_ctx
  OrbitImage.OrbitNestS.Inv
  OrbitImage.OrbitNestS.inv_app_inv
  OrbitImage.OrbitNestS.closed_app_inv
  OrbitImage.OrbitNestS.inv_tstep
  OrbitImage.OrbitNestS.inv_trun
  OrbitImage.OrbitNestS.inv_of_good
  OrbitImage.OrbitNestS.not_inv_K
  OrbitImage.OrbitNestS.bad
  OrbitImage.OrbitNestS.bad_app
  OrbitImage.OrbitNestS.occ_of_bad
  OrbitImage.OrbitNestS.bad_closed
  OrbitImage.OrbitNestS.ne_K_of_closed
  OrbitImage.OrbitNestS.bad_K
  OrbitImage.OrbitNestS.bad_of_inv
  OrbitImage.OrbitNestS.bad_app_left
  OrbitImage.OrbitNestS.bad_app_right
  OrbitImage.OrbitNestS.bad_ton
  OrbitImage.OrbitNestS.subst_closed
  OrbitImage.OrbitNestS.bare_law
  OrbitImage.OrbitNestS.hasVar_endSub
  OrbitImage.OrbitNestS.bad_endSub
  OrbitImage.OrbitNestS.bare_law_top
  OrbitImage.OrbitNestS.leaves
  OrbitImage.OrbitNestS.keepLast
  OrbitImage.OrbitNestS.lastOcc
  OrbitImage.OrbitNestS.keepLast_drop
  OrbitImage.OrbitNestS.keepLast_congr
  OrbitImage.OrbitNestS.keepLast_tstep
  OrbitImage.OrbitNestS.lastOcc_tstep
  OrbitImage.OrbitNestS.lastOcc_trun
  OrbitImage.OrbitNestS.lastOcc_check
  OrbitImage.OrbitNestS.cTry
  OrbitImage.OrbitNestS.cTry'
  OrbitImage.OrbitNestS.try_block
  OrbitImage.OrbitNestS.try_block'
  OrbitImage.OrbitNestS.noPeel_frame
  OrbitImage.OrbitNestS.try_no_frame
  OrbitImage.OrbitNestS.try_no_frame'
  OrbitImage.OrbitNestS.ex21_ctx
  OrbitImage.OrbitNestS.step1_no_frame
  OrbitImage.OrbitNestS.W1t
  OrbitImage.OrbitNestS.cRestart
  OrbitImage.OrbitNestS.restart_block
  OrbitImage.OrbitNestS.restart_frame
  OrbitImage.OrbitNestS.step1E_no_frame
  OrbitImage.OrbitNestS.step3_no_frame
  OrbitImage.OrbitNestS.ibSub_var
  OrbitImage.OrbitNestS.thdS_subst_false
  OrbitImage.OrbitNestS.nargs_subst
  OrbitImage.OrbitNestS.nargs_ton
  OrbitImage.OrbitNestS.sz_subst_ge
  OrbitImage.OrbitNestS.sz_subst_gt
  OrbitImage.OrbitNestS.head_of_block
  OrbitImage.OrbitNestS.genuine_head
  OrbitImage.OrbitNestS.arg0
  OrbitImage.OrbitNestS.arg0_app
  OrbitImage.OrbitNestS.arg0_inv
  OrbitImage.OrbitNestS.arg0_mk
  OrbitImage.OrbitNestS.occ_of_arg0
  OrbitImage.OrbitNestS.arg0_false_of_occ
  OrbitImage.OrbitNestS.arg0_tstep
  OrbitImage.OrbitNestS.arg0_trun
  OrbitImage.OrbitNestS.subst_ne_x0
  OrbitImage.OrbitNestS.arg0_subst
  OrbitImage.OrbitNestS.arg0_app_left
  OrbitImage.OrbitNestS.arg0_ton
  OrbitImage.OrbitNestS.bareg_law
  OrbitImage.OrbitNestS.bareg_no_frame
  OrbitImage.OrbitNestS.bareg_no_frame'
  OrbitImage.OrbitNestS.restart_no_frame

-- OrbitClosed (Goal E): closed-head templates. Outcome (i), route (a): frozen_unit (any head), class UnitSy (any head) and the closed-head class Prog (prog_not_genuine) with checked member KProg (sample 9 re-templated, live at every phase); disclosure cHd / headSy_Hd (same node, driver-headed, in HeadSy). Route (b): purity, stall_no_block, sentinel_law, arg_law, armed_no_block, step2_empty, delayed_no_frame, armed_head_no_block, no_outer_frame; exhibits poet_frame, peel_block, peel_frame, coupled_block, cb_block; coupled_no_cert
#audit_clean
  OrbitImage.OrbitClosed.cPoet
  OrbitImage.OrbitClosed.poet_frame
  OrbitImage.OrbitClosed.Gt
  OrbitImage.OrbitClosed.cPeel
  OrbitImage.OrbitClosed.peel_block
  OrbitImage.OrbitClosed.peel_frame
  OrbitImage.OrbitClosed.Ot
  OrbitImage.OrbitClosed.coupled_block
  OrbitImage.OrbitClosed.tw
  OrbitImage.OrbitClosed.GoodT
  OrbitImage.OrbitClosed.goodT_app_inv
  OrbitImage.OrbitClosed.tw_ne_S
  OrbitImage.OrbitClosed.tw_ne_Sy
  OrbitImage.OrbitClosed.occ_tw
  OrbitImage.OrbitClosed.tw_inj
  OrbitImage.OrbitClosed.goodT_tstep
  OrbitImage.OrbitClosed.goodT_trun
  OrbitImage.OrbitClosed.not_goodT_tw
  OrbitImage.OrbitClosed.frz
  OrbitImage.OrbitClosed.frz_free
  OrbitImage.OrbitClosed.frz_tw
  OrbitImage.OrbitClosed.goodT_frz
  OrbitImage.OrbitClosed.frz_ton
  OrbitImage.OrbitClosed.frz_extract
  OrbitImage.OrbitClosed.subst_tw_fire
  OrbitImage.OrbitClosed.subst_tw_keep
  OrbitImage.OrbitClosed.goodT_subst
  OrbitImage.OrbitClosed.frozen_unit
  OrbitImage.OrbitClosed.purity
  OrbitImage.OrbitClosed.subst_id
  OrbitImage.OrbitClosed.purity_P
  OrbitImage.OrbitClosed.purity_h
  OrbitImage.OrbitClosed.thdS_false_of_thd
  OrbitImage.OrbitClosed.len_zero
  OrbitImage.OrbitClosed.blockSub
  OrbitImage.OrbitClosed.ib0_absurd
  OrbitImage.OrbitClosed.stall_no_block
  OrbitImage.OrbitClosed.not_checked_of_no_block
  OrbitImage.OrbitClosed.poet_no_block
  OrbitImage.OrbitClosed.sent
  OrbitImage.OrbitClosed.sent_app
  OrbitImage.OrbitClosed.sent_inv
  OrbitImage.OrbitClosed.sent_mk
  OrbitImage.OrbitClosed.sent_tstep
  OrbitImage.OrbitClosed.sent_trun
  OrbitImage.OrbitClosed.sent_ton
  OrbitImage.OrbitClosed.occ_of_sent
  OrbitImage.OrbitClosed.sent_false_of_occ
  OrbitImage.OrbitClosed.sentinel_law
  OrbitImage.OrbitClosed.poetH_no_frame
  OrbitImage.OrbitClosed.step2_empty
  OrbitImage.OrbitClosed.arg_law
  OrbitImage.OrbitClosed.ne_x_of_closed
  OrbitImage.OrbitClosed.delayed_no_frame
  OrbitImage.OrbitClosed.arg0_subst_keep
  OrbitImage.OrbitClosed.occ0_fill2
  OrbitImage.OrbitClosed.armed_no_block
  OrbitImage.OrbitClosed.ne_app_self
  OrbitImage.OrbitClosed.armed_head_no_block
  OrbitImage.OrbitClosed.frozen_unit_block
  OrbitImage.OrbitClosed.unitSyAt
  OrbitImage.OrbitClosed.unitSyAt_wr_eq_rd
  OrbitImage.OrbitClosed.not_genuineAt_of_unitSyAt
  OrbitImage.OrbitClosed.UnitSy
  OrbitImage.OrbitClosed.unitSy_not_genuine
  OrbitImage.OrbitClosed.K09
  OrbitImage.OrbitClosed.yT
  OrbitImage.OrbitClosed.ph_three
  OrbitImage.OrbitClosed.slot09
  OrbitImage.OrbitClosed.unitSy_K09
  OrbitImage.OrbitClosed.closed_head_K09
  OrbitImage.OrbitClosed.K09_checked
  OrbitImage.OrbitClosed.live_K09
  OrbitImage.OrbitClosed.unitSy_closed_head
  OrbitImage.OrbitClosed.progAt
  OrbitImage.OrbitClosed.prog_unit
  OrbitImage.OrbitClosed.not_genuineAt_of_progAt
  OrbitImage.OrbitClosed.Prog
  OrbitImage.OrbitClosed.prog_not_genuine
  OrbitImage.OrbitClosed.prog1
  OrbitImage.OrbitClosed.A0
  OrbitImage.OrbitClosed.B0
  OrbitImage.OrbitClosed.cProg
  OrbitImage.OrbitClosed.checkProg
  OrbitImage.OrbitClosed.KProg
  OrbitImage.OrbitClosed.prog_all
  OrbitImage.OrbitClosed.KProg_checked
  OrbitImage.OrbitClosed.live_KProg
  OrbitImage.OrbitClosed.prog_closed_head
  OrbitImage.OrbitClosed.Cc
  OrbitImage.OrbitClosed.push2
  OrbitImage.OrbitClosed.Ax
  OrbitImage.OrbitClosed.cHd
  OrbitImage.OrbitClosed.checkHd
  OrbitImage.OrbitClosed.headSy_Hd
  OrbitImage.OrbitClosed.open_head_Hd
  OrbitImage.OrbitClosed.no_outer_frame
  OrbitImage.OrbitClosed.peel_no_outer_frame
  OrbitImage.OrbitClosed.cCb
  OrbitImage.OrbitClosed.cb_block
  OrbitImage.OrbitClosed.coupled_no_cert

-- Goal E (endless search), step 0: KControl, the obstruction laws restated for head reduction with the rules of K and I (survives / fails with a witness)
#audit_clean
  OrbitImage.KControl.kstep
  OrbitImage.KControl.krun
  OrbitImage.KControl.kstep_app
  OrbitImage.KControl.kstep_cases
  OrbitImage.KControl.kstep_Sy
  OrbitImage.KControl.tvh_kstep
  OrbitImage.KControl.kstep_none_of_tvh
  OrbitImage.KControl.tvh_ton
  OrbitImage.KControl.tvh_of_thd
  OrbitImage.KControl.kstep_of_tstep
  OrbitImage.KControl.krun_of_trun
  OrbitImage.KControl.trun_ne_of_krun_ne
  OrbitImage.KControl.krun_zero
  OrbitImage.KControl.krun_succ_inv
  OrbitImage.KControl.krun_ind
  OrbitImage.KControl.kstep_ton
  OrbitImage.KControl.krun_ton
  OrbitImage.KControl.q_kstep
  OrbitImage.KControl.occ_kstep
  OrbitImage.KControl.occ_krun
  OrbitImage.KControl.good_or_fire_K
  OrbitImage.KControl.good_kstep
  OrbitImage.KControl.good_krun
  OrbitImage.KControl.frozen_arg1_K
  OrbitImage.KControl.frozen_arg1_of_K
  OrbitImage.KControl.tDec
  OrbitImage.KControl.kZe
  OrbitImage.KControl.dec_run_K
  OrbitImage.KControl.no_dec_fails_K
  OrbitImage.KControl.W
  OrbitImage.KControl.w_app_inv
  OrbitImage.KControl.not_w_x0
  OrbitImage.KControl.w_kstep
  OrbitImage.KControl.badq
  OrbitImage.KControl.badq_app
  OrbitImage.KControl.occ_of_badq
  OrbitImage.KControl.badq_false_of_occ
  OrbitImage.KControl.ne_unit_of_occ
  OrbitImage.KControl.badq_app_left
  OrbitImage.KControl.badq_ton
  OrbitImage.KControl.badq_of_w
  OrbitImage.KControl.not_good_unit
  OrbitImage.KControl.w_of_good
  OrbitImage.KControl.w_frame
  OrbitImage.KControl.bad_eq_badq
  OrbitImage.KControl.bare_law_K
  OrbitImage.KControl.bare_law_top_K
  OrbitImage.KControl.bare_law_of_K
  OrbitImage.KControl.subst_id
  OrbitImage.KControl.subst_frame_id
  OrbitImage.KControl.flip_law_K
  OrbitImage.KControl.try_no_frame_K
  OrbitImage.KControl.try_no_frame'_K
  OrbitImage.KControl.cBatonK
  OrbitImage.KControl.batonK_frame
  OrbitImage.KControl.baton_law_fails_K
  OrbitImage.KControl.run_good_or_fire_K
  OrbitImage.KControl.NoReturnK
  OrbitImage.KControl.noReturn_of_K
  OrbitImage.KControl.unit_law_K
  OrbitImage.KControl.ga_law_K
  OrbitImage.KControl.stuck_prefix_K
  OrbitImage.KControl.noReturn_reentry_K
  OrbitImage.KControl.noReturn_M_K
  OrbitImage.KControl.noReturn_E_K
  OrbitImage.KControl.reentryM_law_K
  OrbitImage.KControl.reentryE_law_K
  OrbitImage.KControl.reentryM_law_of_K
  OrbitImage.KControl.noReturn_baton_fails_K
  OrbitImage.KControl.arg0_kstep
  OrbitImage.KControl.arg0_krun
  OrbitImage.KControl.bareg_law_K
  OrbitImage.KControl.bareg_law_of_K
  OrbitImage.KControl.ord_app_inv
  OrbitImage.KControl.ord_app_mk
  OrbitImage.KControl.tocc_kstep
  OrbitImage.KControl.ord_kstep
  OrbitImage.KControl.ord_krun
  OrbitImage.KControl.order_law_K
  OrbitImage.KControl.order_law_of_K
  OrbitImage.KControl.lastOcc_fails_K
  OrbitImage.KControl.lastOcc_drop_K
  OrbitImage.KControl.lastOcc_krun_fails
  OrbitImage.KControl.leaves_ton_congr
  OrbitImage.KControl.lastOcc_I

-- Goal E, step 1: EndlessBridge (SlotRound.rounds as a pump with (37,34,1); exported junk; the outer frames FrameM / FrameW as hypotheses)
#audit_clean
  EndlessBridge.st_eq_pumpLen
  EndlessBridge.args
  EndlessBridge.args_on
  EndlessBridge.endT
  EndlessBridge.endT_eq
  EndlessBridge.drop_len_append
  EndlessBridge.rEnd
  EndlessBridge.rX
  EndlessBridge.rL
  EndlessBridge.round_x
  EndlessBridge.sL
  EndlessBridge.search_x
  EndlessBridge.pump_iter_on
  EndlessBridge.pump_iter_of_on
  EndlessBridge.RS
  EndlessBridge.rF
  EndlessBridge.stroke
  EndlessBridge.rounds_pump
  EndlessBridge.RS'
  EndlessBridge.rF'
  EndlessBridge.stroke'
  EndlessBridge.rounds_pump_lit
  EndlessBridge.SM
  EndlessBridge.FrameM
  EndlessBridge.cycM
  EndlessBridge.cycM_closed
  EndlessBridge.cycleM
  EndlessBridge.tM
  EndlessBridge.runM
  EndlessBridge.FrameW
  EndlessBridge.cycW
  EndlessBridge.cycleW
  EndlessBridge.tW
  EndlessBridge.runW

-- Goal E, Design A law: ProtectedTower (an input held under handles is never extended; no_frameW for every K-free restart program; holds for the head step with the rules of S, K, I)
#audit_clean
  ProtectedTower.T3
  ProtectedTower.wr
  ProtectedTower.jok
  ProtectedTower.sub
  ProtectedTower.wr_app
  ProtectedTower.jok_app
  ProtectedTower.jok_mk
  ProtectedTower.sub_app
  ProtectedTower.sub_left
  ProtectedTower.sub_right
  ProtectedTower.wr_app_false
  ProtectedTower.step4
  ProtectedTower.step_inv
  ProtectedTower.iter_inv
  ProtectedTower.hd_inv
  ProtectedTower.no_taller
  ProtectedTower.noK
  ProtectedTower.noK_app
  ProtectedTower.wr_noK
  ProtectedTower.jok_noK
  ProtectedTower.sub_noK
  ProtectedTower.wr_tw
  ProtectedTower.jok_tw
  ProtectedTower.sz
  ProtectedTower.sub_sz
  ProtectedTower.sz_tw_lt
  ProtectedTower.sub_tw_self
  ProtectedTower.sub_app_false
  ProtectedTower.Ok
  ProtectedTower.ok_noK
  ProtectedTower.ok_app
  ProtectedTower.ok_S
  ProtectedTower.ok_lead_core
  ProtectedTower.ok_T3
  ProtectedTower.ok_Zl
  ProtectedTower.ok_Zn
  ProtectedTower.noK_twS
  ProtectedTower.ok_on
  ProtectedTower.rs_ok
  ProtectedTower.no_restart
  ProtectedTower.sub_refl
  ProtectedTower.sub_on
  ProtectedTower.sub_Zl
  ProtectedTower.sub_RS
  ProtectedTower.no_frameW_at
  ProtectedTower.no_frameW
  ProtectedTower.no_restart_iter

-- Goal E, Design B law: RaceForget (after the last race the run is uniform in the list; designB_parallel for every restart program; fails with the rule of K: exit_K)
#audit_clean
  RaceForget.forget_gen_x
  RaceForget.map_er_lab
  RaceForget.free_map_lab
  RaceForget.tm_pst_app
  RaceForget.exit_parallel
  RaceForget.hd_rest
  RaceForget.designB_parallel
  RaceForget.step_app
  RaceForget.iter_app
  RaceForget.iter_on
  RaceForget.exit_K
  RaceForget.exit_parallel_fails_K

-- Goal E, Design A, the opening: FreeInput (a comparison round with the input as a free item: free_round, free_exit, grow; the near miss swapped; no loop)
#audit_clean
  FreeInput.start3
  FreeInput.swapped
  FreeInput.free_round
  FreeInput.free_exit
  FreeInput.grow
  FreeInput.free_not_jok

-- Goal E, the unit: UnitLaw (UnitSpec; unit_K: the unit exists with the rules of K and I; slot_rb; neighbour_fails_K; the law for S is OPEN)
#audit_clean
  UnitLaw.xr
  UnitLaw.sg
  UnitLaw.su
  UnitLaw.X
  UnitLaw.T3
  UnitLaw.only0
  UnitLaw.UnitSpec
  UnitLaw.E1
  UnitLaw.E2
  UnitLaw.tK
  UnitLaw.aK
  UnitLaw.tK_run
  UnitLaw.aK_run
  UnitLaw.unit_K
  UnitLaw.slot_rb
  UnitLaw.neighbour_fails_K
  UnitLaw.three_items
  UnitLaw.twin_pair
  UnitLaw.Tg
  UnitLaw.tg_no_step
  UnitLaw.tg_step_K
  UnitLaw.tg_no_run

-- Goal E, the unit reduced to a routing spec: UnitProtocol (entry1, fire1, entry2, Spec, round_of_spec: conditional; no b satisfying Spec is given)
#audit_clean
  UnitProtocol.entry1
  UnitProtocol.fire1
  UnitProtocol.entry2
  UnitProtocol.Spec
  UnitProtocol.round_of_spec

-- Goal E: SpecBound (partial bound on UnitProtocol.Spec: A B … needs a copy of B; the case after the copy is open)
#audit_clean
  SpecBound.A
  SpecBound.B
  SpecBound.occ_targs
  SpecBound.free_targs
  SpecBound.P0
  SpecBound.P1
  SpecBound.P2
  SpecBound.thd_ne_A
  SpecBound.step_inv
  SpecBound.run_inv
  SpecBound.needs_copy
  SpecBound.start_P0
  SpecBound.Q
  SpecBound.q_step
  SpecBound.q_run
  SpecBound.start_Q
  SpecBound.no_SSLAB

-- Goal F, step 0: RoutingQ (counterexamples ce_SS, ce_closed; linear invariants c0, c1, c2 of the dual-number model; prefix_not_SSM)
#audit_clean
  RoutingQ.sg
  RoutingQ.su
  RoutingQ.A
  RoutingQ.B
  RoutingQ.ce_SS
  RoutingQ.ce_closed
  RoutingQ.c0
  RoutingQ.dl
  RoutingQ.c1
  RoutingQ.c2
  RoutingQ.inv_step
  RoutingQ.inv_run
  RoutingQ.dl_nonneg
  RoutingQ.c1_nonneg
  RoutingQ.prefix_not_SSM

-- Goal F, target (L): RoutingLaw (the routing law in the open form, from Horizon.horizon_ne; routing_law, routing_law_trun; fails with K: routing_fails_K)
#audit_clean
  RoutingLaw.only0
  RoutingLaw.sub0
  RoutingLaw.vc_sub0
  RoutingLaw.hstep_sub
  RoutingLaw.hsteps_sub
  RoutingLaw.hv_sub
  RoutingLaw.sub0_apps
  RoutingLaw.routing_law
  RoutingLaw.emb
  RoutingLaw.emb_S
  RoutingLaw.tstep_emb
  RoutingLaw.trun_emb
  RoutingLaw.thd_emb
  RoutingLaw.routing_law_trun
  RoutingLaw.routing_fails_K
  RoutingLaw.A_head_open

-- Goal F, target (L): FifthArg (the last argument is never used unless the prefix, the input or the fourth argument is a chain S, S S, S (S S), ...; last_kept, first_ne, no_route, law_L; ce_leaf, ce_a; closed form: trun_cl, closed_first_ne, no_spec, no_round_spec; arguments behind: run_rest, first_ne_rest, no_spec_at)
#audit_clean
  FifthArg.chain
  FifthArg.chain_arg
  FifthArg.chain_closed
  FifthArg.lf
  FifthArg.lf_targs
  FifthArg.Front
  FifthArg.Inv
  FifthArg.front_of
  FifthArg.not_chain_app
  FifthArg.step_inv
  FifthArg.run_inv
  FifthArg.Start
  FifthArg.start_inv
  FifthArg.last_kept
  FifthArg.first_ne
  FifthArg.no_route
  FifthArg.law_L
  FifthArg.ce_leaf
  FifthArg.ce_a
  FifthArg.thdS_cl
  FifthArg.tstep_cl
  FifthArg.trun_cl
  FifthArg.cl_on
  FifthArg.closed_first_ne
  FifthArg.no_spec
  FifthArg.lf_tw
  FifthArg.no_round_spec
  FifthArg.thdS_ton'
  FifthArg.inv_step
  FifthArg.run_rest
  FifthArg.first_ne_rest
  FifthArg.closed_first_ne_rest
  FifthArg.no_spec_at

-- Goal F in its own words: FifthGoal (order_law: B at none of the indices 0, 1, 2 of an S-headed reached term; goal_L; control_K)
#audit_clean
  FifthArg.order_law
  FifthArg.goal_L
  FifthArg.order_needs_S
  FifthArg.control_K

-- After Goal F: InputBlind (a unit b = g y with g, y, sigma not chains never uses its input: input_unused, run_app; front_blind, no_rebuild; closed form no_unit, no_first_pair)
#audit_clean
  InputBlind.lf_app_false
  InputBlind.start_app
  InputBlind.lf_ton
  InputBlind.lf_parts
  InputBlind.lf_step
  InputBlind.lf_run
  InputBlind.three_before
  InputBlind.run_last
  InputBlind.input_unused
  InputBlind.front_blind
  InputBlind.no_rebuild
  InputBlind.no_unit
  InputBlind.run_app
  InputBlind.lfK_tw
  InputBlind.lfK_tw_true
  InputBlind.no_first_pair

-- Goal G: OneLoop (twin_of: the certificate twin law from no-new-variable and the src side condition; twin_S, twin_K (survives K, I); read depth <= 3 on c15, c21, c15p; passive_of_start; instance twin facts end15, rb15, end21a, born21a, rb21)
#audit_clean
  OneLoop.passive
  OneLoop.readDepthLE
  OneLoop.fs15
  OneLoop.fs21a
  OneLoop.fs21b
  OneLoop.fs15p
  OneLoop.depth15
  OneLoop.depth21a
  OneLoop.depth21b
  OneLoop.depth15p
  OneLoop.depth21a_not2
  OneLoop.start21a
  OneLoop.start21b
  OneLoop.fs21a_eq
  OneLoop.fs21b_eq
  OneLoop.fs15_not_start
  OneLoop.fs15_eq_fs15p
  OneLoop.w_read_later
  OneLoop.fs15_eq
  OneLoop.not_start15
  OneLoop.passive21a
  OneLoop.passive21b
  OneLoop.last21a
  OneLoop.not_rb21
  OneLoop.passive_of_start
  OneLoop.Wt
  OneLoop.end15
  OneLoop.rb15
  OneLoop.end21a
  OneLoop.born21a
  OneLoop.rb21
  OneLoop.NoNewVar
  OneLoop.SrcOk
  OneLoop.src_live_of
  OneLoop.live_back_of
  OneLoop.twin_of
  OneLoop.noNewVar_of_check
  OneLoop.srcOk_of_check
  OneLoop.twin_S
  OneLoop.FrameOkK
  OneLoop.twin_K
  OneLoop.frameOkK_of_check

-- Step 1 of the program: SelfCall (self_call: Spec at the first pair forces the body alone to produce its own call as an item; item_origin, self_item, self_as_item, unit_quine)
#audit_clean
  SelfCall.tsz
  SelfCall.ne_app_self
  SelfCall.self_call
  SelfCall.ArgSub
  SelfCall.sz
  SelfCall.ArgSub.sz_lt
  SelfCall.ArgSub.trans
  SelfCall.argSub_of_targs
  SelfCall.Origin
  SelfCall.origin_mono
  SelfCall.Desc
  SelfCall.desc_argSub
  SelfCall.argSub_app_inv
  SelfCall.item_origin
  SelfCall.self_item
  SelfCall.self_as_item
  SelfCall.unit_quine

-- Goal H, steps 0-2: Dilemma (one-way flow: move, forward_atom, atom_step, nonatom_step, TrkA, trkA_forward, head_of_step, first_consumed; a written layer not present at the block start is a wrap of two items of one earlier reduct: wrap_origin, birth; CBlock.cb: cb_birth, cb_residue; the refill window: window, refill_window; fs15_src, fs21_src)
#audit_clean
  Dilemma.argSub_desc
  Dilemma.wrap_origin
  Dilemma.subB
  Dilemma.subB_of_argSub
  Dilemma.not_argSub_of_subB
  Dilemma.occArg
  Dilemma.argSub_subst
  Dilemma.argSub_ton
  Dilemma.wrTerm
  Dilemma.birth
  Dilemma.cb_occArg
  Dilemma.cb_not_sub
  Dilemma.cb_wr
  Dilemma.cb_birth
  Dilemma.cb_residue
  Dilemma.cb_start_one
  Dilemma.occ_ton_inv
  Dilemma.window
  Dilemma.src_occ_frameEnd
  Dilemma.refill_window
  Dilemma.fs15_src
  Dilemma.fs21_src
  Dilemma.move
  Dilemma.targs_nil_iff
  Dilemma.forward_atom
  Dilemma.TrkA
  Dilemma.trkA_forward
  Dilemma.head_of_step
  Dilemma.atom_step
  Dilemma.nonatom_step
  Dilemma.first_consumed
  Dilemma.of21_items

-- Gluing (the jump glues: from a start whose x j-items all stand ahead of its x h-items, a run ending with x h at
-- the head has every x j-item holding x h, the pieces of the last consumed item included; the node-level order law
-- ordOK is the invariant; jump_glues: the atom step c :: (b ⋆ c) :: R and the next step's items)
#audit_clean
  Gluing.isv
  Gluing.occ_isv
  Gluing.ord_of_noP
  Gluing.ord_of_noQ
  Gluing.ord_ton_noQ
  Gluing.ord_ton_split
  Gluing.ord_head
  Gluing.glue_ord
  Gluing.glue
  Gluing.glue_idx
  Gluing.thd_of_atom
  Gluing.jump_glues
  Gluing.jump_glues_next
  Gluing.jump_glues_idx
  Gluing.ex4
  Gluing.ex5
  Gluing.ex4_run
  Gluing.ex5_run
  Gluing.ex4_hyp
  Gluing.ex5_hyp
  Gluing.ex4_glue
  Gluing.ex5_glue
  Gluing.ex4_check
  Gluing.ex5_check

-- Goal H, horns 2 and 3 at the certificate level: Horn (horn2_excluded and its krun form; horn3_excluded, horn3_wr_eq_rd (conditional, no checked instance); cblock_block, cblock_two_bare (the CBlock driver admits no second bare slot in its window, both orders); itrT_inj; flow_fails_K)
#audit_clean
  Dilemma.thd_subst_var
  Dilemma.mem_targs_subst
  Dilemma.mem_targs_ton
  Dilemma.horn2_same_source
  Dilemma.occ_tonS
  Dilemma.occ_of_thd_var
  Dilemma.horn2_excluded
  Dilemma.horn2_same_source_K
  Dilemma.horn2_excluded_K
  Dilemma.atom_is_S
  Dilemma.horn3_atoms
  Dilemma.occ_ton_cases
  Dilemma.occ_of_mem_targs
  Dilemma.horn3_excluded
  Dilemma.sz_fill_gt
  Dilemma.sz_itrT_lt
  Dilemma.sz_itrT_mono
  Dilemma.itrT_inj
  Dilemma.horn3_wr_eq_rd
  Dilemma.flow_fails_K
  Dilemma.cblock_block
  Dilemma.cblock_two_bare

-- Goal H, step 5 (control): GluingK, the gluing law restated for head reduction with the rules of K and I (SURVIVES: glue_ord_K, glue_K, glue_of_K; instances exK with a K step before the jump, exI with an I step)
#audit_clean
  GluingK.glue_ord_K
  GluingK.glue_K
  GluingK.glue_of_K
  GluingK.exK
  GluingK.exI
  GluingK.exK_run2
  GluingK.exK_run3
  GluingK.exK_run
  GluingK.exK_trun
  GluingK.exI_run
  GluingK.exI_trun
  GluingK.exK_hyp
  GluingK.exI_hyp
  GluingK.exK_glue
  GluingK.exI_glue
  GluingK.exK_check
  GluingK.exI_check

-- Goal H, the CBlock shape closes into no checked cycle: CBlockLaw (cblock_no_cycle: no checked KCert has a phase x0 (x a) t1 post… with driver slot 0 of context S (S [·]) S; cblock_shift, cblock_only_a (variable tracing along the shift), the twin step; cb_no_cycle: the block-level instance CBlock.cb satisfies the hypotheses)
#audit_clean
  Dilemma.cblock_shift
  Dilemma.subst_of_hasVar_false
  Dilemma.hasVar_of_cblock
  Dilemma.occ_of_sr
  Dilemma.occ_sw_of
  Dilemma.cblock_trace
  Dilemma.cblock_only_a
  Dilemma.cblock_no_cycle
  Dilemma.cb_top
  Dilemma.cb_a
  Dilemma.cb_drv
  Dilemma.cb_cx
  Dilemma.cb_no_cycle

-- Goal H, the CBlock shape with ANY first argument closes into no checked cycle: CBlockLaw2 (cblock_no_cycle_general: no checked KCert has a phase x0 t0 t1 post… with driver slot 0 of context S (S [·]) S and all slot contexts NonDeg; cblock_first_arg: the block equation forces t0 = S^n (x b), b ≤ k; cblock_only_b: variable tracing along the shift; cb_no_cycle': CBlock.cb satisfies the hypotheses)
#audit_clean
  Dilemma.chainS
  Dilemma.subst_chainS
  Dilemma.chainS_peel
  Dilemma.occ_chainS
  Dilemma.sw_cases
  Dilemma.sr_k
  Dilemma.itrT_succ_app
  Dilemma.sw_eq_S
  Dilemma.sw_ne_xk
  Dilemma.sw_no_xk_head
  Dilemma.cblock_first_arg
  Dilemma.cblock_only_b
  Dilemma.k_pos_of_cblock
  Dilemma.cblock_no_cycle_general
  Dilemma.cblock_no_cycle_bare
  Dilemma.cb_nd
  Dilemma.cb_no_cycle'
  Dilemma.phB
  Dilemma.cb2
  Dilemma.block_ok2
  Dilemma.top2
  Dilemma.nd2
  Dilemma.cb2_no_cycle

-- Goal H, seed for a general driver context: DriverPiece (heads, head_from_start, driver_piece: the head of a reduct is the head of an argument subterm of the start)
#audit_clean
  Dilemma.heads
  Dilemma.head_from_start
  Dilemma.driver_piece
  Dilemma.argSub_ton_cases
  Dilemma.occ_of_argSub
  Dilemma.driver_piece_of

-- Goal I (a), the block shape from the driver context alone: BlockShape (gen, blockShape: the driver context run once on fresh items; gen_subst, run_of_shape: the generic run reads to any run by trun_subst; blockStart_eq, block_of_shape: the block end of a phase is the read shape; blockLen_eq: the block length is the generic stopping time; arrival_invalid, bare_item_invalid: a generic arrival at a fresh item whose read form has a variable head ≠ the driver kills the block test; shape_extend; cblock_block_via_shape: Dilemma.cblock_block re-derived from shape_cB; instances cB, c1, c2, c3, c5 by rfl with stats (writes, crossItems); GenericSingleVar, the term-level stand-in for the briefed conjecture, is refuted by c5 (not_genericSingleVar; its failure does not touch Goal I's update-level statement, c5 with bare items fails the block, CrossItem.c5_bare_fails); DegreeConjBare is the statement left to module c)
#audit_clean
  BlockShape.ys
  BlockShape.gen
  BlockShape.blockShape
  BlockShape.itemSub
  BlockShape.getD_map
  BlockShape.map_xs_getD
  BlockShape.ys_subst
  BlockShape.gen_subst
  BlockShape.run_of_shape
  BlockShape.thdS_thd
  BlockShape.xs_add
  BlockShape.shape_extend
  BlockShape.readSub
  BlockShape.readSub_item
  BlockShape.sr_drv
  BlockShape.sw_drv
  BlockShape.blockStart_eq
  BlockShape.block_of_shape
  BlockShape.thd_blockEnd
  BlockShape.thdS_blockEnd
  BlockShape.blockLen_eq
  BlockShape.arrival_invalid
  BlockShape.bare_item_invalid
  BlockShape.cB
  BlockShape.c1
  BlockShape.c2
  BlockShape.c3
  BlockShape.c5
  BlockShape.shape_cB
  BlockShape.shape_cB_stop
  BlockShape.shape_c2
  BlockShape.shape_c3
  BlockShape.shape_c5
  BlockShape.shape_c1
  BlockShape.c1_bare_invalid
  BlockShape.cblock_block_via_shape
  BlockShape.yCount
  BlockShape.writtenAt
  BlockShape.writes
  BlockShape.crossItems
  BlockShape.stats
  BlockShape.stats_cB
  BlockShape.stats_c2
  BlockShape.stats_c3
  BlockShape.stats_c5
  BlockShape.stats_c1
  BlockShape.SingleVar
  BlockShape.GenericSingleVar
  BlockShape.c5_nonDeg
  BlockShape.not_genericSingleVar
  BlockShape.DegreeConjBare

-- Goal I, route A1: FrontHeight (the block as a one-way reader of the template: reader St/rstep simulates trun (sim, rrun_tm, run_tm); front height L: height_step, height_read, read_iff_low, jump, template_index, cross_birth; one-way reader: front_known, cross_two_reads; persistence of a pair: pair_step, pair_run, unfold_wrap; instances Cs, C2, C3, C5 by decide)
#audit_clean
  FrontHeight.St
  FrontHeight.St.tm
  FrontHeight.St.L
  FrontHeight.mk
  FrontHeight.readStep
  FrontHeight.rstep
  FrontHeight.rrun
  FrontHeight.heights
  FrontHeight.reads
  FrontHeight.start
  FrontHeight.targs_thd
  FrontHeight.thdS_ton
  FrontHeight.thdS_atom
  FrontHeight.step_S
  FrontHeight.step_short
  FrontHeight.drop_succ_of_drop
  FrontHeight.trun_one
  FrontHeight.trun_succ'
  FrontHeight.sim
  FrontHeight.rstep_hd
  FrontHeight.rrun_tm
  FrontHeight.start_tm
  FrontHeight.run_tm
  FrontHeight.targs_tm
  FrontHeight.template_index
  FrontHeight.list_three
  FrontHeight.list_two
  FrontHeight.list_one
  FrontHeight.list_zero
  FrontHeight.rstep_S
  FrontHeight.step_high
  FrontHeight.step_two
  FrontHeight.step_one
  FrontHeight.step_zero
  FrontHeight.mk_L
  FrontHeight.height_step
  FrontHeight.height_read
  FrontHeight.height_floor
  FrontHeight.read_iff_low
  FrontHeight.jump
  FrontHeight.cross_birth
  FrontHeight.occ_thd
  FrontHeight.Known
  FrontHeight.Src
  FrontHeight.rstep_sources
  FrontHeight.known_start
  FrontHeight.known_step
  FrontHeight.known_run
  FrontHeight.front_known
  FrontHeight.cross_two_reads
  FrontHeight.Pair
  FrontHeight.pair_step
  FrontHeight.pair_run
  FrontHeight.unfold_wrap
  FrontHeight.y1
  FrontHeight.y2
  FrontHeight.y3
  FrontHeight.ys
  FrontHeight.Cs
  FrontHeight.C2
  FrontHeight.C3
  FrontHeight.C5
  FrontHeight.C_heights
  FrontHeight.C_end
  FrontHeight.C_run
  FrontHeight.C2_heights
  FrontHeight.C2_end
  FrontHeight.C3_heights
  FrontHeight.C3_end
  FrontHeight.C5_heights
  FrontHeight.C5_before
  FrontHeight.C5_end
  FrontHeight.C5_cross
  FrontHeight.C5_stop

-- Goal I, route A3: CrossItem (the KCert write format holds one variable: occ_sw_iff, blockEnd_at_bare, computed_at_bare; the cross-item obstruction no_cross_at_slot, no_shift_at_slot, no_foreign_at_slot, block_fails_at; SingleVar/SingleVarBlock, WriteFormat, TwinObstructed as the shape HYPOTHESIS, no_genuine_of_twinObstructed; C5 driver: c5_run, c5_block, c5_bare_fails; instances cb, cb2, c5)
#audit_clean
  CrossItem.sw_lt
  CrossItem.sw_k
  CrossItem.sr_lt
  CrossItem.occ_sw_inv
  CrossItem.occ_sr_inv
  CrossItem.occ_sw_self
  CrossItem.occ_sw_iff
  CrossItem.mem_targs_subst
  CrossItem.targs_subst
  CrossItem.targs_blockEnd
  CrossItem.targs_blockEnd_head
  CrossItem.blockEnd_items_single_var
  CrossItem.getElem?_map_append
  CrossItem.blockEnd_at_bare
  CrossItem.computed_at_bare
  CrossItem.occ_wrap
  CrossItem.no_cross_at_slot
  CrossItem.no_cross_over_wrap
  CrossItem.no_shift_at_slot
  CrossItem.no_foreign_at_slot
  CrossItem.block_fails_at
  CrossItem.SingleVar
  CrossItem.singleVar_sw
  CrossItem.checked_block_single_var
  CrossItem.SingleVarBlock
  CrossItem.singleVarBlock_of_bare
  CrossItem.singleVarBlock_items
  CrossItem.WriteFormat
  CrossItem.sw_writeFormat
  CrossItem.writeFormat_occ
  CrossItem.not_writeFormat_of_cross
  CrossItem.not_writeFormat_of_foreign
  CrossItem.not_writeFormat_of_shift
  CrossItem.TwinObstructed
  CrossItem.not_live_driver_of_twinObstructed
  CrossItem.no_genuine_of_twinObstructed
  CrossItem.cb_singleVar
  CrossItem.cb2_singleVar
  CrossItem.c5_run
  CrossItem.c5_block
  CrossItem.c5_bare_fails
  CrossItem.phC5
  CrossItem.c5
  CrossItem.c5_run4
  CrossItem.c5_block_false
  CrossItem.c5_top
  CrossItem.c5_cx
  CrossItem.c5_check_false
  CrossItem.c5_cross_not_sw
  CrossItem.c5_singleVar

-- Goal I (route B1), OrbitJordan: copy maps (0/1 matrices with at most one 1 per row) and their eventual periodicity by pigeonhole; KCert under Uncoupled: update_affine / nxt_ap (the update is the copy map pm), nAt_seg / nAt_cycle (nAt (q len) = cyc^q nv0), nAt_per / nAt_per_res (counters eventually affine on residue classes with integer drifts), degree_one_K, phaseLen_eq (phase length affine in the counters), timed copy maps TAff with len_mul (sequential composition), PhiK (Heisenberg-type image of a cycle), cycLen_phiK, steps_cycles (power formula), steps_second_diff_K / steps_second_diff_res (second difference ℓ·Dk), steps_le_K / time_quadratic_K, degree_eq_jordan; phantom: NoGenuine alone does not bound counters (phantom_quadratic); instances c15, c39, ofMulti c21 (cycle maps, PhiK, closed forms, Dk)
#audit_clean
  OrbitJordan.rd
  OrbitJordan.rd_none
  OrbitJordan.rd_some
  OrbitJordan.rd_add
  OrbitJordan.rd_congr
  OrbitJordan.Cp
  OrbitJordan.Cp.ap
  OrbitJordan.Cp.id
  OrbitJordan.Cp.comp
  OrbitJordan.Cp.ext
  OrbitJordan.Cp.ap_id
  OrbitJordan.Cp.rd_ap
  OrbitJordan.Cp.ap_comp
  OrbitJordan.Cp.comp_id
  OrbitJordan.Cp.id_comp
  OrbitJordan.Cp.comp_assoc
  OrbitJordan.Cp.pow
  OrbitJordan.Cp.pow_succ'
  OrbitJordan.Cp.ap_pow_succ
  OrbitJordan.Cp.iter
  OrbitJordan.Cp.pow_src
  OrbitJordan.Cp.pow_cst
  OrbitJordan.Cp.ap_pow
  OrbitJordan.Cp.Bdd
  OrbitJordan.Cp.bdd_id
  OrbitJordan.Cp.bdd_comp
  OrbitJordan.Cp.bdd_pow
  OrbitJordan.Cp.iter_bdd
  OrbitJordan.Cp.ap_congr
  OrbitJordan.Per
  OrbitJordan.per_mono
  OrbitJordan.per_mul
  OrbitJordan.per_map
  OrbitJordan.skip
  OrbitJordan.cap
  OrbitJordan.cap_le
  OrbitJordan.cap_eq
  OrbitJordan.pigeon
  OrbitJordan.enc
  OrbitJordan.enc_inj
  OrbitJordan.iter_per_of_eq
  OrbitJordan.iter_per
  OrbitJordan.iter_per_all
  OrbitJordan.sumTo_add_window
  OrbitJordan.sumTo_const
  OrbitJordan.sumTo_succ_shift
  OrbitJordan.le_sumTo
  OrbitJordan.window_shift
  OrbitJordan.window_per
  OrbitJordan.second_diff_of_per_affine
  OrbitJordan.per_affine_pow
  OrbitJordan.Cp.dr
  OrbitJordan.pow_per
  OrbitJordan.ap_pow_per
  OrbitJordan.ap_pow_per_exists
  OrbitJordan.ap_pow_fixed
  OrbitJordan.ap_pow_reset
  OrbitJordan.jordan2_not_degree1
  OrbitJordan.lin
  OrbitJordan.lin_append
  OrbitJordan.lin_add
  OrbitJordan.pull
  OrbitJordan.lin_pull
  OrbitJordan.YB
  OrbitJordan.yb_append
  OrbitJordan.yb_pull
  OrbitJordan.lin_congr
  OrbitJordan.TAff
  OrbitJordan.TAff.len
  OrbitJordan.TAff.one
  OrbitJordan.TAff.mul
  OrbitJordan.TAff.len_mul
  OrbitJordan.TAff.len_one
  OrbitJordan.TAff.pow
  OrbitJordan.TAff.pow_A
  OrbitJordan.TAff.Bdd
  OrbitJordan.TAff.bdd_one
  OrbitJordan.TAff.bdd_mul
  OrbitJordan.TAff.bdd_pow
  OrbitJordan.TAff.len_congr
  OrbitJordan.TAff.len_add
  MultiCounter.KCert.Uncoupled
  MultiCounter.KCert.NoGenuine
  MultiCounter.KCert.Visible
  MultiCounter.KCert.uncoupled_iff
  MultiCounter.KCert.noGenuine_of_uncoupled
  MultiCounter.KCert.uncoupled_of_noGenuine
  MultiCounter.KCert.coupledAt_mod
  MultiCounter.KCert.uncoupled_of_lt
  MultiCounter.KCert.sgOf
  MultiCounter.KCert.bgOf
  MultiCounter.KCert.pmOf
  MultiCounter.KCert.sg
  MultiCounter.KCert.bg
  MultiCounter.KCert.pm
  MultiCounter.KCert.bg_eq
  MultiCounter.KCert.update_affine
  MultiCounter.KCert.hat_eq_rd
  MultiCounter.KCert.nxt_ap
  MultiCounter.KCert.pm_bdd
  MultiCounter.KCert.ph_add_len
  MultiCounter.KCert.pm_add_len
  MultiCounter.KCert.pm_mod
  MultiCounter.KCert.nxt_mod
  MultiCounter.KCert.phaseLen_mod
  MultiCounter.KCert.seg
  MultiCounter.KCert.seg_bdd
  MultiCounter.KCert.nAt_seg
  MultiCounter.KCert.seg_add_len
  MultiCounter.KCert.seg_mul_len
  MultiCounter.KCert.cyc
  MultiCounter.KCert.cyc_bdd
  MultiCounter.KCert.nAt_cycle
  MultiCounter.KCert.IsPeriod
  MultiCounter.KCert.period_exists
  MultiCounter.KCert.drift
  MultiCounter.KCert.nAt_per
  MultiCounter.KCert.driftAt
  MultiCounter.KCert.nAt_per_res
  MultiCounter.KCert.nAt_res_pow
  MultiCounter.KCert.degree_one_K
  MultiCounter.KCert.ysrcOf
  MultiCounter.KCert.tphOf
  MultiCounter.KCert.ysrc
  MultiCounter.KCert.yc
  MultiCounter.KCert.zc
  MultiCounter.KCert.tph
  MultiCounter.KCert.tph_eq
  MultiCounter.KCert.phaseLen_eq
  MultiCounter.KCert.ysrc_bdd
  MultiCounter.KCert.phaseLen_tph
  MultiCounter.KCert.tph_bdd
  MultiCounter.KCert.tph_add_len
  MultiCounter.KCert.tseg
  MultiCounter.KCert.tseg_A
  MultiCounter.KCert.tseg_bdd
  MultiCounter.KCert.tseg_add_len
  MultiCounter.KCert.tseg_mul_len
  MultiCounter.KCert.steps_add
  MultiCounter.KCert.tseg_len
  MultiCounter.KCert.steps_seg
  MultiCounter.KCert.PhiK
  MultiCounter.KCert.phiK_A
  MultiCounter.KCert.phiK_bdd
  MultiCounter.KCert.cycLen_phiK
  MultiCounter.KCert.steps_cycles
  MultiCounter.KCert.steps_cycles_sum
  MultiCounter.KCert.Dseg
  MultiCounter.KCert.Dk
  MultiCounter.KCert.tseg_len_per
  MultiCounter.KCert.cycLen_per
  MultiCounter.KCert.steps_second_diff_K
  MultiCounter.KCert.steps_second_diff_res
  MultiCounter.KCert.bgB
  MultiCounter.KCert.bg_le
  MultiCounter.KCert.nAt_le_K
  MultiCounter.KCert.zB
  MultiCounter.KCert.yB
  MultiCounter.KCert.zc_mod
  MultiCounter.KCert.yc_mod
  MultiCounter.KCert.zc_le
  MultiCounter.KCert.yc_le
  MultiCounter.KCert.phaseLen_le
  MultiCounter.KCert.steps_le_K
  MultiCounter.KCert.time_quadratic_K
  OrbitJordan.iter_fixed
  OrbitJordan.iter_reset
  OrbitJordan.per_of_fixed
  OrbitJordan.per_of_reset
  MultiCounter.KCert.degree_eq_jordan
  OrbitJordan.Phantom.phantom_noGenuine
  OrbitJordan.Phantom.phantom_nxt1
  OrbitJordan.Phantom.phantom_nAt1
  OrbitJordan.Phantom.phantom_quadratic
  OrbitJordan.Phantom.phantom_not_uncoupled
  OrbitJordan.Inst.phaseOk_of_checkPath
  OrbitJordan.Inst.sq_succ
  OrbitJordan.Inst.ok15
  OrbitJordan.Inst.uncoupled15
  OrbitJordan.Inst.cyc15
  OrbitJordan.Inst.phiK15
  OrbitJordan.Inst.cycLen15
  OrbitJordan.Inst.nAt15
  OrbitJordan.Inst.steps15
  OrbitJordan.Inst.isPeriod15
  OrbitJordan.Inst.Dk15
  OrbitJordan.Inst.second_diff15
  OrbitJordan.Inst.ok39
  OrbitJordan.Inst.uncoupled39
  OrbitJordan.Inst.cyc39
  OrbitJordan.Inst.phiK39
  OrbitJordan.Inst.nAt39
  OrbitJordan.Inst.steps39
  OrbitJordan.Inst.Dk39
  OrbitJordan.Inst.ok21
  OrbitJordan.Inst.uncoupled21
  OrbitJordan.Inst.cyc21
  OrbitJordan.Inst.phiK21
  OrbitJordan.Inst.cycLen21
  OrbitJordan.Inst.nAt21
  OrbitJordan.Inst.steps21
  OrbitJordan.Inst.Dk21

-- Goal I, number theory of step times: OrbitTimes (steps as L quadratic progressions, residue obstruction with period 2 M L, density A count^2 <= L^2 (4 X + 8 A), common times as a binary quadratic equation, Phi table and the Levy-area reading of z)
#audit_clean
  OrbitTimes.A
  OrbitTimes.B
  OrbitTimes.C
  OrbitTimes.quad
  OrbitTimes.qpoly
  OrbitTimes.qpoly_eq_stepsAt
  OrbitTimes.steps_qpoly
  OrbitTimes.times_quadratic_union
  OrbitTimes.mul_pred_add
  OrbitTimes.two_quad
  OrbitTimes.two_qpoly
  OrbitTimes.A_pos_iff
  OrbitTimes.tri_two_mul
  OrbitTimes.quad_shift
  OrbitTimes.quad_mod_periodic
  OrbitTimes.quad_mod_periodic_mul
  OrbitTimes.quadMisses
  OrbitTimes.quad_misses_sound
  OrbitTimes.steps_mod_periodic
  OrbitTimes.steps_mod_periodic_mul
  OrbitTimes.stepsMisses
  OrbitTimes.steps_misses_sound
  OrbitTimes.countBelow
  OrbitTimes.count
  OrbitTimes.countBelow_le
  OrbitTimes.countBelow_full
  OrbitTimes.countBelow_iff
  OrbitTimes.steps_le_iff
  OrbitTimes.steps_ge_tri
  OrbitTimes.sq_succ_le
  OrbitTimes.density
  OrbitTimes.common_time_iff
  OrbitTimes.pow_same_times
  OrbitTimes.times
  OrbitTimes.commonTimes
  OrbitTimes.mem_times
  OrbitTimes.mem_times_of_le
  OrbitTimes.commonTimes_spec
  OrbitTimes.prodH
  OrbitTimes.levy
  OrbitTimes.prodH_x
  OrbitTimes.prodH_y
  OrbitTimes.prodH_z
  OrbitTimes.wPhi_prodH
  OrbitTimes.sum_map_add
  OrbitTimes.Phi_z
  OrbitTimes.Phi_xyz
  OrbitTimes.ok09
  OrbitTimes.ok21
  OrbitTimes.ok32
  OrbitTimes.ok36
  OrbitTimes.ok15m
  OrbitTimes.coeffs
  OrbitTimes.missed21
  OrbitTimes.missed32
  OrbitTimes.missed36
  OrbitTimes.missed09
  OrbitTimes.missed15m
  OrbitTimes.pass2000
  OrbitTimes.common_lists
  OrbitTimes.common21_32
  OrbitTimes.common21_36
  OrbitTimes.common21_09
  OrbitTimes.allCerts
  OrbitTimes.phi_table
  OrbitTimes.phi_powers
  OrbitTimes.slopes
  OrbitTimes.levy_pow21

-- Goal I side module f: DriverValid (bare front jumps with counterexamples; compound rescue by arrival transfer; two-slot-variable junk on the instances; krun = trun up to a variable stop, cblock_block_K; K-drivers CK1, CK2, CK4 against C3)
#audit_clean
  DriverValid.ess
  DriverValid.absorb_S
  DriverValid.jump_two
  DriverValid.bare_front_jumps
  DriverValid.c1_bare
  DriverValid.c4_bare
  DriverValid.front_S_hole_third
  DriverValid.front_S_compound_third
  DriverValid.C1
  DriverValid.W
  DriverValid.leading_prefix
  DriverValid.consume_t0
  DriverValid.arrival_transfer
  DriverValid.rescue_of_arrival
  DriverValid.arrival_SS
  DriverValid.rescue_SS
  DriverValid.arrival_Sx1
  DriverValid.fail_Sx1
  DriverValid.fail_bare
  DriverValid.fail_atom
  DriverValid.arrival_B
  DriverValid.rescue_B
  DriverValid.twoSlotVars
  DriverValid.twoSlotVars_iff
  DriverValid.blockEnd_targs
  DriverValid.bare_slot_single_var
  DriverValid.bare_slot_no_cross
  DriverValid.c15_cross
  DriverValid.c39_cross
  DriverValid.c21_cross
  DriverValid.cb_cross
  DriverValid.kstep_eq_tstep_of_thdS
  DriverValid.krun_eq_trun_of_var_end
  DriverValid.cblock_two_steps
  DriverValid.cblock_block_K
  DriverValid.CK1
  DriverValid.CK2
  DriverValid.CK4
  DriverValid.C3
  DriverValid.ck1_block
  DriverValid.ck1_trun
  DriverValid.ck2_block
  DriverValid.ck4_block
  DriverValid.c3_block

-- Goal J, lemma 1: GainDup.  Part JunkUnread (reader of FrontHeight): the run composes (rrun_snoc, rrun_add, rrun_prefix); the read counter r (r_step_eq: r' = r + (3 - L); r_mono); reads in order (ReadAt; read_exists, read_unique, read_order, read_low, read_iff, read_item); the front is built from the items read (Built, BuiltSt, front_built; built_occ, known_of_built recover Known; unread_absent); the stack law (head_source, deep_untouched, buried_step, buried_run, item_source); the wrap is never first (wrap_index, cross_birth_index); instances C5, C3, C6 by decide.  Part GainDup (open run trun): cnt j t counts x j; cnt_step: one step gains exactly cnt j c; gain, cnt_run: cnt j u = cnt j t + gain j n t; cnt_mono, gain_zero; dup_adjacent: the bare copy c at index |targs a|, the wrap b c right after it; instance CBlock (cbT, cbM, cbU: counts 1, 2, 3, gain 2) and two_in_c (a c with two occurrences gains two: the plain step-count bound is false).
#audit_clean
  JunkUnread.rrun_snoc
  JunkUnread.rrun_add
  JunkUnread.rrun_prefix
  JunkUnread.r_step_eq
  JunkUnread.r_step_le
  JunkUnread.r_step_le_one
  JunkUnread.r_second_step
  JunkUnread.r_mono
  JunkUnread.r_mono_between
  JunkUnread.ReadAt
  JunkUnread.read_exists
  JunkUnread.read_unique
  JunkUnread.read_order
  JunkUnread.read_low
  JunkUnread.read_iff
  JunkUnread.read_item
  JunkUnread.Built
  JunkUnread.BuiltSt
  JunkUnread.built_mono
  JunkUnread.built_start
  JunkUnread.built_step
  JunkUnread.built_run
  JunkUnread.front_built
  JunkUnread.built_occ
  JunkUnread.known_of_built
  JunkUnread.unread_absent
  JunkUnread.head_source
  JunkUnread.drop_length_add
  JunkUnread.deep_untouched
  JunkUnread.buried_step
  JunkUnread.buried_run
  JunkUnread.item_source
  JunkUnread.mk_front
  JunkUnread.wrap_index
  JunkUnread.cross_birth_index
  JunkUnread.C6
  JunkUnread.C5_y3_unread
  JunkUnread.C5_read0
  JunkUnread.C5_read1
  JunkUnread.C5_reads_ordered
  JunkUnread.C5_y3_never
  JunkUnread.C3_buried
  JunkUnread.C6_heights
  JunkUnread.C6_exposed
  JunkUnread.C6_junk
  GainDup.cnt
  GainDup.csum
  GainDup.csum_append
  GainDup.cnt_ton
  GainDup.cnt_eq
  GainDup.thd_of_thdS
  GainDup.cnt_step
  GainDup.gain
  GainDup.cnt_run
  GainDup.cnt_mono
  GainDup.occ_iff_cnt
  GainDup.gain_zero
  GainDup.dup_adjacent
  GainDup.dup_carries
  GainDup.cbT
  GainDup.cbM
  GainDup.cbU
  GainDup.cb_run
  GainDup.cb_cnt
  GainDup.cb_adjacent
  GainDup.two_in_c

-- Goal J bridge: Conserve (layer conservation wr = rd off the driver; Uncoupled ↔ Conserve for checked Visible certificates; the driver's twin at every phase and at every gain; the degree theorem under Conserve; HeadSy/HeadSS/Breed3 conserve; instances c15, c39, ofMulti c21 Visible and Conserve; the phantom neither)
#audit_clean
  Conserve.ConserveAt
  Conserve.instDecConserveAt
  Conserve.Conserve
  Conserve.conserveAt_mod
  Conserve.conserve_of_lt
  Conserve.conserve_succ_iff
  Conserve.uncoupled_of_conserve
  Conserve.conserve_of_uncoupled
  Conserve.conserve_iff
  Conserve.conserve_of_noGenuine
  Conserve.conserve_of_not_genuine
  Conserve.driver_twin
  Conserve.twin_at_gain
  Conserve.degree_one_of_conserve
  Conserve.nAt_per_of_conserve
  Conserve.time_quadratic_of_conserve
  Conserve.steps_second_diff_of_conserve
  Conserve.degree_of_conserve
  Conserve.conserve_of_headSy
  Conserve.conserve_of_headSS
  Conserve.conserve_of_breed3
  Conserve.isApp
  Conserve.nonDeg_iff
  Conserve.instDecNonDeg
  Conserve.visible_of_lt
  Conserve.conserve15
  Conserve.conserve39
  Conserve.conserve21
  Conserve.visible15
  Conserve.visible39
  Conserve.visible21
  Conserve.instances_conserve
  Conserve.phantom_not_visible
  Conserve.phantom_not_conserve
  Conserve.phantom_witness

-- Goal J failure mode: CoupledDesign (hole-in-function-position designs d1-d3 and the self case d4; each block stops at the residue wrapped around the written slot; check = false; no block length passes)
#audit_clean
  CoupledDesign.trun_none_succ
  CoupledDesign.trun_none_of_le
  CoupledDesign.no_block_of_stop
  CoupledDesign.item
  CoupledDesign.ap
  CoupledDesign.c0
  CoupledDesign.CY
  CoupledDesign.CYd
  CoupledDesign.Cg
  CoupledDesign.Cg2
  CoupledDesign.g
  CoupledDesign.Y
  CoupledDesign.H
  CoupledDesign.Z
  CoupledDesign.d1
  CoupledDesign.d2
  CoupledDesign.d3
  CoupledDesign.d4
  CoupledDesign.p1
  CoupledDesign.p2
  CoupledDesign.p3
  CoupledDesign.p4
  CoupledDesign.Yp
  CoupledDesign.Ypd
  CoupledDesign.check_d1
  CoupledDesign.check_d2
  CoupledDesign.check_d3
  CoupledDesign.check_d4
  CoupledDesign.d1_write
  CoupledDesign.d1_stop
  CoupledDesign.d1_item1
  CoupledDesign.d1_item2
  CoupledDesign.d1_end_item2
  CoupledDesign.d1_no_block
  CoupledDesign.d2_write
  CoupledDesign.d2_stop
  CoupledDesign.d2_item0
  CoupledDesign.d2_item1
  CoupledDesign.d2_item2
  CoupledDesign.d2_end_item2
  CoupledDesign.d2_no_block
  CoupledDesign.d3_write
  CoupledDesign.d3_stop
  CoupledDesign.d3_item1
  CoupledDesign.d3_item2
  CoupledDesign.d3_end_item2
  CoupledDesign.d3_no_block
  CoupledDesign.d4_item1
  CoupledDesign.d4_end_item1
  CoupledDesign.d4_stop
  CoupledDesign.d4_no_block
  CoupledDesign.d1_visible
  CoupledDesign.d1_visible'
  CoupledDesign.d2_visible'
  CoupledDesign.d3_visible'
  CoupledDesign.d4_visible'

-- Goal J, the lemma between Conserve and the theorem: GainTwin (nv j t = items carrying x j; nv_step/nv_run/nv_run_gain: a step with a new head free of x j never lowers nv and raises it when c carries x j and b does not; wrap_birth: item_origin with the birth step recorded; lay, nv_layers: d + 1 layers born along the run add d + 1 to nv; not_argSub_lay: under BareOnly no extra layer is in the block start; gain_born: the written form of a gaining bare slot of context L [.] is born as the wrap L c with the residue c right before it; gain_le_sink: wr - rd <= sink positions of Z plus push items carrying x j; wr_eq_rd_of_no_sink, conserveAt_of_bare_arg(_visible): conservation with no sink; instances cb (gain 1 = sink 1; born at step 0) and the census sinks c15/c39/c21/c3 by decide)
#audit_clean
  GainTwin.nvl
  GainTwin.nv
  GainTwin.b1_true
  GainTwin.b1_false
  GainTwin.b1_or_le
  GainTwin.nvl_append
  GainTwin.nvl_pos_of_mem
  GainTwin.exists_of_nvl_pos
  GainTwin.nvl_map_eq
  GainTwin.nvl_zero
  GainTwin.b1_le_nvl_targs
  GainTwin.nv_step
  GainTwin.thd_free_of_run
  GainTwin.nv_run
  GainTwin.trun_step_succ
  GainTwin.nv_run_gain
  GainTwin.BornAt
  GainTwin.wrap_birth
  GainTwin.lay
  GainTwin.occ_lay
  GainTwin.sz_lay_le
  GainTwin.nv_layers
  GainTwin.argSub_ton_inv
  GainTwin.argSub_is_app
  GainTwin.thd_ne_app
  GainTwin.argSub_inv
  GainTwin.thd_subst
  GainTwin.hasVar_of_action
  GainTwin.itrT_lay
  GainTwin.occ_x_self
  GainTwin.occ_sr_eq
  GainTwin.occ_sw_of
  GainTwin.sinkl
  GainTwin.nvl_map_sw_le
  GainTwin.targs_blockStart_head
  GainTwin.nv_blockStart
  GainTwin.nv_blockEnd_le
  GainTwin.thd_blockEnd
  GainTwin.not_argSub_lay
  GainTwin.gain_born
  GainTwin.gain_le_sink
  GainTwin.wr_eq_rd_of_no_sink
  GainTwin.mem_of_bare
  GainTwin.conserveAt_of_bare_arg
  GainTwin.conserveAt_of_bare_arg_visible
  GainTwin.cb_sink
  GainTwin.cb_gain_le_sink
  GainTwin.cb_born
  GainTwin.cb_birth_concrete
  GainTwin.c15_sink
  GainTwin.c39_sink
  GainTwin.c21_sink
  GainTwin.c3_sink
-- Goal J, class two for a single uncoupled KCert orbit: ClassTwoK (generalized Heisenberg monoid HeisK on k counters, class two; the eventual l-fold cycle map acts on the orbit tail as heisK; area term = l * Dk; power formula; no cubic term on residue classes; instances c15/c39/ofMulti c21 with N^2 != 0)
#audit_clean
  ClassTwoK.dot
  ClassTwoK.dot_comm
  ClassTwoK.dot_add
  ClassTwoK.dot_add_left
  ClassTwoK.dot_smul
  ClassTwoK.dot_smul_left
  ClassTwoK.dot_congr
  ClassTwoK.dot_zero
  ClassTwoK.dot_zero_left
  ClassTwoK.delta
  ClassTwoK.coef
  ClassTwoK.dot_single
  ClassTwoK.lin_eq_dot
  ClassTwoK.HeisK
  ClassTwoK.HeisK.mul
  ClassTwoK.HeisK.instMul
  ClassTwoK.HeisK.one
  ClassTwoK.HeisK.instOne
  ClassTwoK.HeisK.npow
  ClassTwoK.HeisK.instPowNat
  ClassTwoK.HeisK.ext'
  ClassTwoK.HeisK.mul_x
  ClassTwoK.HeisK.mul_y
  ClassTwoK.HeisK.mul_z
  ClassTwoK.HeisK.mul_assoc
  ClassTwoK.HeisK.one_mul
  ClassTwoK.HeisK.mul_one
  ClassTwoK.HeisK.pow_zero
  ClassTwoK.HeisK.pow_succ
  ClassTwoK.HeisK.pow_formula
  ClassTwoK.HeisK.central
  ClassTwoK.HeisK.central_mul
  ClassTwoK.HeisK.comm_central
  ClassTwoK.HeisK.mul_comm_iff
  ClassTwoK.HeisK.act
  ClassTwoK.HeisK.act_one
  ClassTwoK.HeisK.act_mul
  ClassTwoK.HeisK.act_pow
  ClassTwoK.HeisK.N
  ClassTwoK.HeisK.zeroV
  ClassTwoK.HeisK.N_sq
  ClassTwoK.HeisK.N_cube
  ClassTwoK.HeisK.N_sq_eq_zero_iff
  ClassTwoK.quad_of_second_diff
  MultiCounter.KCert.tcyc
  MultiCounter.KCert.heisK
  MultiCounter.KCert.st
  MultiCounter.KCert.steps_tcyc
  MultiCounter.KCert.tcyc_len
  MultiCounter.KCert.eventual_heis
  MultiCounter.KCert.area_eq
  MultiCounter.KCert.eventual_heis_pow
  MultiCounter.KCert.steps_heis_pow
  MultiCounter.KCert.steps_res_pow
  MultiCounter.KCert.no_cubic_K
  MultiCounter.KCert.eventual_heis_of_conserve
  MultiCounter.KCert.no_cubic_of_conserve
  ClassTwoK.Inst.heis15
  ClassTwoK.Inst.area15
  ClassTwoK.Inst.nsq15
  ClassTwoK.Inst.steps15_heis
  ClassTwoK.Inst.heis39
  ClassTwoK.Inst.area39
  ClassTwoK.Inst.nsq39
  ClassTwoK.Inst.heis21
  ClassTwoK.Inst.area21
  ClassTwoK.Inst.nsq21

-- Goal J, driver signature (kernel facts on the named certificates): in every conserving instance (c15, c39, both phases of ofMulti c21, c3) every push item carrying a non-driver slot variable carries the driver's variable, and so does zn when Z is in the template; the gaining block cb is not signed (zn = Y (S Y) carries Y, not the driver). Observation, not a consequence of Conserve.
#audit_clean
  DriverSig.Signed
  DriverSig.SignedAll
  DriverSig.signed15
  DriverSig.signed39
  DriverSig.signed21A
  DriverSig.signed21B
  DriverSig.signed3
  DriverSig.unsigned_cb
  DriverSig.cb_witness

-- Goal J, Z-absorber (the Poet's design g H Y Z with driver context S y [·], Y-context S S [·]). THEOREM no_gain_swapped_all: the swapped template g Y H Z never gains for ANY closed y, any reads, any run length (frozen_arg1: Y' is the driver's first argument). Bounded search for the unswapped template: y of size <= 9 (2056 values), rd in {0,1}^2, fuel 60: no y gains; item 1 at every head-x0 stall of the list is either the exact read form (conserving: y = S S, S, S (S S)) or free of the slot variable (frozen-or-absent CONJECTURE, unproved). no_end_form/no_end_form0 (a stopped run never reaches an unmet end form), the conserving block tests, the two misses, and the all-y negative kernel-checked on sizes <= 5 only (sizes 6..9 by #eval). The search kills nothing.
#audit_clean
  ZAbsorber.ap
  ZAbsorber.cxD
  ZAbsorber.cy
  ZAbsorber.topHY
  ZAbsorber.topYH
  ZAbsorber.mkPhase
  ZAbsorber.mkCert
  ZAbsorber.start
  ZAbsorber.gainY
  ZAbsorber.readY
  ZAbsorber.twinH
  ZAbsorber.no_end_form
  ZAbsorber.no_end_form0
  ZAbsorber.pSS
  ZAbsorber.cSS
  ZAbsorber.conserve_SS
  ZAbsorber.no_gain_SS
  ZAbsorber.pS
  ZAbsorber.cS
  ZAbsorber.conserve_S
  ZAbsorber.no_gain_S
  ZAbsorber.pSSSsw
  ZAbsorber.cSSSsw
  ZAbsorber.conserve_SSS_swapped
  ZAbsorber.no_gain_SSS_swapped
  ZAbsorber.occ_readY
  ZAbsorber.occ_twinH
  ZAbsorber.start_sw
  ZAbsorber.ss_ne
  ZAbsorber.gain_ne
  ZAbsorber.no_gain_swapped_all
  ZAbsorber.y1
  ZAbsorber.y2
  ZAbsorber.miss1_stop
  ZAbsorber.miss1_item1
  ZAbsorber.miss1_item1_free
  ZAbsorber.miss1_item2
  ZAbsorber.no_gain_miss1
  ZAbsorber.miss2_stop
  ZAbsorber.miss2_item1
  ZAbsorber.miss2_item1_free
  ZAbsorber.miss2_item4
  ZAbsorber.no_gain_miss2
  ZAbsorber.sizes
  ZAbsorber.allUpTo
  ZAbsorber.stall
  ZAbsorber.gainAt
  ZAbsorber.negative
  ZAbsorber.count_le5
  ZAbsorber.search_negative_le5

-- Goal J, arrival split (templates headed by the driver): a passing block has no step (class F) or ends with S (x d A1..Am) b c R -> x d A1..Am c (b c) R; class F mentions no visible slot, so in a checked Visible certificate every driver-headed phase has a step and head-position driver holes are dead; class H (block fixed by the driver context, generic run arrives at x 0): position map, identity positions conserve, survivors, bare positions read as wr-rd layers; class W (arity >= 1): Good carried through substitution, frozen prefix, slots in the prefix conserve per slot; instances c15/c39 (W, arity 2), c21 (W, arity 1), cb (H, layered), SSS[.] and S[.]S (H, identity), CY/CYd (F).
#audit_clean
  Arrival.getD_append_left
  Arrival.getD_mem
  Arrival.xs_getD
  Arrival.mem_xs
  Arrival.map_append_eq_map
  Arrival.occ_of_mem_targs
  Arrival.occ_ton_of_mem
  Arrival.occ_fill_x
  Arrival.occ_gen_le
  Arrival.blockEnd_eq
  Arrival.blockStart_eq'
  Arrival.arity
  Arrival.arityAt
  Arrival.arrival_split
  Arrival.arityAt_eq
  Arrival.shift_trace
  Arrival.targs_fill_ne_nil
  Arrival.F_no_slot
  Arrival.blockLen_pos_of_check
  Arrival.F_of_head_hole
  Arrival.head_hole_dead
  Arrival.xs_length
  Arrival.itrT_add
  Arrival.end_items_eq
  Arrival.items_le_u
  Arrival.position_eq
  Arrival.identity_conserves
  Arrival.survivor
  Arrival.bare_position_layers
  Arrival.good_subst
  Arrival.good_prefix_eq
  Arrival.good_head_prefix
  Arrival.le_of_trun_some
  Arrival.good_end
  Arrival.prefix_frozen
  Arrival.prefix_conserves
  Arrival.goodB
  Arrival.good_of_goodB
  Arrival.goodAt
  Arrival.prefix_conserves_of_goodAt
  Arrival.conserveAt_of_prefix
  Arrival.c15_arity
  Arrival.c15_goodAt
  Arrival.c15_prefix_conserves
  Arrival.c39_arity
  Arrival.c21A_arity
  Arrival.c21B_arity
  Arrival.c21_goodAt
  Arrival.cb_arity
  Arrival.cb_layered
  Arrival.cb_gains
  Arrival.SSS
  Arrival.phSSS
  Arrival.cSSS
  Arrival.shape_SSS
  Arrival.block_SSS
  Arrival.sss_arity
  Arrival.sss_identity_conserves
  Arrival.SxS
  Arrival.phSxS
  Arrival.cSxS
  Arrival.shape_SxS
  Arrival.block_SxS
  Arrival.sxs_arity
  Arrival.sxs_identity_conserves
  Arrival.unsigned_cSxS
  Arrival.cy_head
  Arrival.cyd_head
-- Second-argument law (SecondArg): the naive "frozen or absent" law for the second argument of a driver-headed arrival is FALSE with a closed first argument (y = S (S S), A1 = S: cex_run, cex_naive_fails; B2 carries the driver, cex_B2_signed; the twin x 1 stalls instead, cex_twin_stall).  Corrected law Law2 ("frozen, absent, or signed") as a hypothesis; law2_of_stop makes it a finite check on a stopped run (ok2_arrival); instances cex_law2, hitSS_law2.  KCert consequence, conditional on Law2 at the block start: law2_block, headSy2_wr_eq_rd (a slot in the second template argument of an S y [·]-driven phase, free of driver and Z, has wr = rd).
#audit_clean
  SecondArg.ap
  SecondArg.startT
  SecondArg.Law2
  SecondArg.yc
  SecondArg.Nc
  SecondArg.B2c
  SecondArg.cex_run
  SecondArg.cex_B2_occ
  SecondArg.cex_B2_ne
  SecondArg.cex_B2_signed
  SecondArg.cex_naive_fails
  SecondArg.cex_twin_stall
  SecondArg.ok2
  SecondArg.ok2_arrival
  SecondArg.law2_of_stop
  SecondArg.cex_law2
  SecondArg.hitSS_run
  SecondArg.hitSS_law2
  SecondArg.law2_block
  SecondArg.headSy2_wr_eq_rd
-- Gap B search (GapB): the authorized bounded search for the class-H Gap B shape (a self-loop, general self-only sense, at one non-Z position and an identity at another) over one-hole driver contexts with ≤ 9 leaves, templates x0 y1..yr with r ∈ {3,4}, fuel 40: 0 hits (bounded negative; 23 contexts undecided at fuel 40).  In the kernel: the search program (ST, allD, run; allD_count = 17577), the criteria on real terms (SelfLoop, Identity, GapBEnd, GapBShape), the kernel slices with the REAL trun (no_hit_le5/no_hit_le7, agree_le5/agree_le7: 99 and 1275 contexts), five instructive contexts with their generic ends by trun and ¬ GapBShape (cB the control, D_oL, D_Go, D_II, D_ooI).
#audit_clean
  GapB.ST
  GapB.sz
  GapB.mk
  GapB.toTm
  GapB.spineAux
  GapB.tbl
  GapB.htbl
  GapB.allD
  GapB.allD_count
  GapB.Res
  GapB.sizeBound
  GapB.go
  GapB.ys
  GapB.run
  GapB.vars
  GapB.Cls
  GapB.cls
  GapB.isSelf
  GapB.hitST
  GapB.onlyVar
  GapB.SelfLoop
  GapB.Identity
  GapB.GapBEnd
  GapB.GapBShape
  GapB.stopTm
  GapB.hitTm
  GapB.agree
  GapB.allD5_count
  GapB.no_hit_le5
  GapB.agree_le5
  GapB.allD7_count
  GapB.no_hit_le7
  GapB.agree_le7
  GapB.arrival_unique
  GapB.not_gapB_of_shape
  GapB.cB
  GapB.D_oL
  GapB.D_Go
  GapB.D_II
  GapB.D_ooI
  GapB.shape_cB3
  GapB.shape_oL
  GapB.shape_Go
  GapB.shape_II
  GapB.shape_ooI
  GapB.cB_cls
  GapB.oL_cls
  GapB.Go_not_Ly
  GapB.Go_cls
  GapB.II_cls
  GapB.ooI_cls
  GapB.cB_not_gapB
  GapB.oL_not_gapB
  GapB.Go_not_gapB
  GapB.II_not_gapB
  GapB.ooI_not_gapB
  GapB.cB_hitST
  GapB.cB_hitTm
-- Inverse problem for the quadratic progressions (InverseTable): over the NAMED certificates only (the 44 of allCerts, c21s, cProg, cHd, four powers).  Generic theorems for every passing MCert: steps_coeff (c.steps (q L + r) = C_r + B_r q + A tri q), C_eq / C_zero / C_lt (C_r = steps r, C_0 = trLen, increasing), B_eq (B_r = first cycle length from round r), A_eq (second cycle longer by A), B_shift / B_range (B_0 ≤ B_r ≤ B_0 + A), phi_coeffs (A = x y, B_0 = z + y n0, C_0 = trLen), powers pow_A / pow_B / pow_C / pow_B0 (A ↦ k² A, B_{jL+i} ↦ k B_i + A (tri k + k j), C ↦ q_i(j)), factorizations c29_factor (steps n = (n+1)(3n+4)) and c21_odd_factor (steps (2m+1) = (m+1)(8m+29)), realized_table / realized_necessary.  Kernel tables: allOk, table, table_omitted, table_pow, invariants, avals_complete, grouped, law_a_fails, squares, law_c, law_d_rows, d_witness, law_e_rows, phi_rows.
#audit_clean
  InverseTable.tri0
  InverseTable.tri1
  InverseTable.tri2
  InverseTable.steps_coeff
  InverseTable.C_eq
  InverseTable.C_zero
  InverseTable.C_lt
  InverseTable.B_eq
  InverseTable.A_eq
  InverseTable.B_shift
  InverseTable.B_range
  InverseTable.phi_coeffs
  InverseTable.ok_pow
  InverseTable.pow_quad
  InverseTable.pow_C
  InverseTable.pow_C_steps
  InverseTable.pow_B
  InverseTable.pow_A
  InverseTable.pow_B0
  InverseTable.ok29
  InverseTable.coeff29
  InverseTable.poly29
  InverseTable.c29_factor
  InverseTable.poly21
  InverseTable.c21_odd_factor
  InverseTable.row
  InverseTable.allOk
  InverseTable.ok_of_all
  InverseTable.ok_table
  InverseTable.table
  InverseTable.table_omitted
  InverseTable.table_pow
  InverseTable.disc
  InverseTable.ndisc
  InverseTable.inv
  InverseTable.invRow
  InverseTable.invExpected
  InverseTable.invariants
  InverseTable.pairsOf
  InverseTable.avals
  InverseTable.avals_complete
  InverseTable.grouping
  InverseTable.grouped
  InverseTable.rows
  InverseTable.law_a_fails
  InverseTable.sqrtFrom
  InverseTable.isSq
  InverseTable.squares
  InverseTable.law_c
  InverseTable.law_d_rows
  InverseTable.d_witness
  InverseTable.law_e_rows
  InverseTable.phi_rows
  InverseTable.Realized
  InverseTable.realized_table
  InverseTable.realized_necessary
-- Occurrence ledger for the SKI head run (Ledger): dupl/disc per step, kcnt_step (cnt t' + disc = cnt t + dupl), kcnt_run, the three rules (kcnt_S, kcnt_I, kcnt_K, kcnt_K_le), S-only and K-free runs (kcnt_trun, kgain_eq_gain, kstep_noK, kcnt_noK); kill test 1 (twin pair fails under I: tg_step_I, twin_pair_fails_I, tg_I_ledger); kill test 2 (lastOcc_noK survives S+I; dec_run_I, exit_I_head, exit_I_parallel, batonI_run do not break laws 1, 4, 5 at the witnesses); kill test 3 (occ15, occ39, occ21, phi_counters: counters are layers, not occurrence counts).
#audit_clean
  Ledger.dupl
  Ledger.disc
  Ledger.dupl_app_some
  Ledger.disc_app_some
  Ledger.kstep_Sabc
  Ledger.kstep_Kab
  Ledger.kstep_Ia
  Ledger.dupl_S
  Ledger.disc_S
  Ledger.dupl_K
  Ledger.disc_K
  Ledger.dupl_I
  Ledger.disc_I
  Ledger.kcnt_step
  Ledger.kgain
  Ledger.kloss
  Ledger.kgain_succ
  Ledger.kloss_succ
  Ledger.krun_succ
  Ledger.kcnt_run
  Ledger.dupl_ton
  Ledger.disc_ton
  Ledger.dupl_items
  Ledger.disc_items
  Ledger.dupl_of_thd
  Ledger.disc_of_thd
  Ledger.kcnt_S
  Ledger.kcnt_I
  Ledger.kcnt_K
  Ledger.kcnt_K_le
  Ledger.disc_of_thdS
  Ledger.kloss_trun
  Ledger.kcnt_trun
  Ledger.kgain_eq_gain
  Ledger.inst_S
  Ledger.inst_K
  Ledger.inst_I
  Ledger.inst_run
  Ledger.inst_SI
  Ledger.noK
  Ledger.noK_app
  Ledger.kstep_noK
  Ledger.noK_kstep
  Ledger.noK_krun
  Ledger.thdS_of_tstep
  Ledger.kloss_noK
  Ledger.kcnt_noK
  Ledger.hasTwin
  Ledger.hasTwin_cons
  Ledger.hasTwin_of_pair
  Ledger.twin_pair_S
  Ledger.TwinPairK
  Ledger.tg_no_twin
  Ledger.tg_step_I
  Ledger.twin_pair_fails_I
  Ledger.tg_I_ledger
  Ledger.tg_K_ledger
  Ledger.lastOcc_noK
  Ledger.lastOcc_I_witness
  Ledger.tDecI
  Ledger.dec_run_I
  Ledger.uI
  Ledger.exit_I_aux
  Ledger.exit_I
  Ledger.exit_I_head
  Ledger.exit_I_parallel
  Ledger.cBatonI
  Ledger.batonI_run
  Ledger.occ15
  Ledger.occ39
  Ledger.occ21
  Ledger.phi_counters
-- Untouched-suffix law for class W (UntouchedSuffix): along the run from y A1 N A2 R… the arguments split as a front of ≥ 2 items followed by the untouched rest items; the LAST front item carries x d (split_step, front_trun); a rest item is first touched only as the third argument, by the fusion S a b c → a c (b c) with b the previous last front item, signed (first_touch; every touched item, by the history clause of front_trun).  arrival_cases: at an arrival B2 is free of v (before any touch) or A2 was touched by a signed fusion.  rest_touched_block: in a passing class-W block a visible slot in the second item is touched before the block end.  Instances (kernel): cex_touch (SecondArg counterexample, B2 is the wrap), hit_touch (fusion = arrival), yy_run (two-argument y, arrival before the touch), c15_touch, c21_front/c21_arrival; unsigned_item/unsigned_stalls: "signed or bare" fails for items (x0-free wrap S x2), that run stalls.
#audit_clean
  UntouchedSuffix.Free
  UntouchedSuffix.free_nil
  UntouchedSuffix.free_cons
  UntouchedSuffix.free_append
  UntouchedSuffix.free_cons_head
  UntouchedSuffix.free_cons_tail
  UntouchedSuffix.free_append_left
  UntouchedSuffix.free_append_right
  UntouchedSuffix.free_targs
  UntouchedSuffix.occ_app_false
  UntouchedSuffix.drop_succ_eq
  UntouchedSuffix.append_cons_ne_nil
  UntouchedSuffix.Split
  UntouchedSuffix.TouchAt
  UntouchedSuffix.trun_one
  UntouchedSuffix.split_step
  UntouchedSuffix.first_touch
  UntouchedSuffix.getD_of_drop
  UntouchedSuffix.front_trun
  UntouchedSuffix.split_start
  UntouchedSuffix.free_start
  UntouchedSuffix.start_step
  UntouchedSuffix.touchAt_shift
  UntouchedSuffix.front_start_run
  UntouchedSuffix.arrival_cases
  UntouchedSuffix.sr_free
  UntouchedSuffix.rest_touched_block
  UntouchedSuffix.Nc
  UntouchedSuffix.cex_touch
  UntouchedSuffix.cex_B2_is_wrap
  UntouchedSuffix.hit_touch
  UntouchedSuffix.yy
  UntouchedSuffix.yyB2
  UntouchedSuffix.yy_run
  UntouchedSuffix.yy_B2
  UntouchedSuffix.yy_stop
  UntouchedSuffix.c15_touch
  UntouchedSuffix.c21_front
  UntouchedSuffix.c21_arrival
  UntouchedSuffix.A1u
  UntouchedSuffix.unsigned_run
  UntouchedSuffix.unsigned_item
  UntouchedSuffix.unsigned_stalls
-- Read-branch-return interface (ReadBranchReturn): Spec step (cyclic tag target; Rep/Prog relations; step clause modulo an unread junk tail; exit port x0), simulate_run/simulate_halt; the S K I control instance ctl : Spec kstep for p = 2, α = [1], [0 1], every word (Scott selector tapes, lazy append by self-application, program table); law-table witnesses ctl_breaks_twin, ctl_fifth_shape/used; datum_drives (S (S S) (S S) brings the second fresh item to the head, third untouched).
#audit_clean
  ReadBranchReturn.iter
  ReadBranchReturn.iter_add
  ReadBranchReturn.ctStep
  ReadBranchReturn.ctRun
  ReadBranchReturn.Spec
  ReadBranchReturn.ctRun_lt
  ReadBranchReturn.simulate_run
  ReadBranchReturn.simulate_halt
  ReadBranchReturn.iter_kstep
  ReadBranchReturn.krun_add
  ReadBranchReturn.krun_trans
  ReadBranchReturn.subst_ton
  ReadBranchReturn.subst_congr
  ReadBranchReturn.subst_var
  ReadBranchReturn.subst_fix
  ReadBranchReturn.kstep_subst
  ReadBranchReturn.krun_subst
  ReadBranchReturn.env
  ReadBranchReturn.krun_var
  ReadBranchReturn.krun_var1
  ReadBranchReturn.krun_det
  ReadBranchReturn.allv
  ReadBranchReturn.allv_occ
  ReadBranchReturn.subst_fix0
  ReadBranchReturn.subst_env_lt
  ReadBranchReturn.ab
  ReadBranchReturn.lam
  ReadBranchReturn.v
  ReadBranchReturn.Nil
  ReadBranchReturn.Cons
  ReadBranchReturn.enc
  ReadBranchReturn.A0
  ReadBranchReturn.pi
  ReadBranchReturn.Gc
  ReadBranchReturn.G
  ReadBranchReturn.endOf
  ReadBranchReturn.argOf
  ReadBranchReturn.a0c
  ReadBranchReturn.a0N
  ReadBranchReturn.a0z
  ReadBranchReturn.gcc
  ReadBranchReturn.gct
  ReadBranchReturn.a0cp
  ReadBranchReturn.gq
  ReadBranchReturn.nil_run
  ReadBranchReturn.cons0_run
  ReadBranchReturn.cons1_run
  ReadBranchReturn.a0_run
  ReadBranchReturn.a0c0_run
  ReadBranchReturn.a0c1_run
  ReadBranchReturn.a0z_run
  ReadBranchReturn.gc_run
  ReadBranchReturn.gcc0_run
  ReadBranchReturn.gcc1_run
  ReadBranchReturn.gct_run
  ReadBranchReturn.a0cp_run
  ReadBranchReturn.G_run
  ReadBranchReturn.gq_run
  ReadBranchReturn.Nil_c
  ReadBranchReturn.Cons_c
  ReadBranchReturn.A0_c
  ReadBranchReturn.G_c
  ReadBranchReturn.Gc_c
  ReadBranchReturn.pi_c
  ReadBranchReturn.enc_c
  ReadBranchReturn.gcc_lt
  ReadBranchReturn.a0c_lt
  ReadBranchReturn.KRep
  ReadBranchReturn.krep_back
  ReadBranchReturn.krep_of_krun
  ReadBranchReturn.krun_K
  ReadBranchReturn.krun_I
  ReadBranchReturn.enc_rep
  ReadBranchReturn.krep_inj
  ReadBranchReturn.Ak
  ReadBranchReturn.ak_back
  ReadBranchReturn.a0_inst
  ReadBranchReturn.a0z_inst
  ReadBranchReturn.app_rep
  ReadBranchReturn.Tab
  ReadBranchReturn.tab_back
  ReadBranchReturn.pi_sel
  ReadBranchReturn.tab_G
  ReadBranchReturn.KProg
  ReadBranchReturn.prog_open
  ReadBranchReturn.prog_next
  ReadBranchReturn.kstep_clause
  ReadBranchReturn.khalt_clause
  ReadBranchReturn.ctl
  ReadBranchReturn.ctl_demo
  ReadBranchReturn.ctl_demo_sim
  ReadBranchReturn.ctl_twin_free
  ReadBranchReturn.ctl_breaks_twin
  ReadBranchReturn.ctl_fifth_shape
  ReadBranchReturn.ctl_fifth_used
  ReadBranchReturn.ctl_fifth_start
  ReadBranchReturn.datum_drives

-- LawTwo (Goal J residue (a)): OK/Bad, bad windows (BadWin, BadAt), the invariant Ok2 (ok2_step, ok2_trun, ok2_trun_false, ok2_arrival); law2_or_bad (Law2 fails only after a bad window), law2_of_noBad, law2_no_bad_E0, law2_of_frozen_at; Law2 for y = S (law2_yS) and the KCert corollary conserve_second_SS.
#audit_clean
  LawTwo.OK
  LawTwo.Bad
  LawTwo.ok_or_bad
  LawTwo.not_ok_of_bad
  LawTwo.BadWin
  LawTwo.win_split
  LawTwo.Ok2
  LawTwo.not_ok2_x
  LawTwo.not_ok2_N
  LawTwo.ok2_items
  LawTwo.ok2_ton
  LawTwo.ok2_of_ton
  LawTwo.ok2_arrival
  LawTwo.ok2_step
  LawTwo.BadAt
  LawTwo.ok2_trun
  LawTwo.ok2_trun_false
  LawTwo.ok2_one
  LawTwo.trun_succ_start
  LawTwo.not_arrival_zero
  LawTwo.law2_or_bad
  LawTwo.law2_of_noBad
  LawTwo.law2_no_bad_E0
  LawTwo.trun_after_arrival
  LawTwo.law2_of_frozen_at
  LawTwo.law2_yS
  LawTwo.conserve_second_SS
-- Templates not headed by the driver (NonDriverHead, Goal J residue (b)): length-0 blocks off the driver head are no-ops (len0_noop), so every phase of a checked Visible certificate has 0 < blockLen and an S-headed block start (blockLen_pos, blockStart_S, head_classes); position_map / identity_conserves_top / identity_conserves_unrolled for S-headed templates (conditional on the abstraction run lasting the block); rest positions >= 3 in class W (front_trun_m, rest_touched_block_i: touched or frozen; LawAt open, lawAt_block); census: c15, c39, ofMulti c21, c3 driver-headed; all LinearCerts and MultiCert certificates S-headed; conserveAt_ofMulti.
#audit_clean
  NonDriverHead.NonVarHead
  NonDriverHead.subst_nonvar
  NonDriverHead.ton_subst_cancel
  NonDriverHead.thd_not_app
  NonDriverHead.nonvar_head_cases
  NonDriverHead.fill_var_head
  NonDriverHead.itrT_var_head
  NonDriverHead.thd_itrT_var
  NonDriverHead.itrT_nonvar
  NonDriverHead.blockStart_sr
  NonDriverHead.blockEnd_sw
  NonDriverHead.NoOp
  NonDriverHead.len0_eq
  NonDriverHead.len0_of_var_head
  NonDriverHead.noop_of_nonvar
  NonDriverHead.sw_ext
  NonDriverHead.blockStart_var
  NonDriverHead.len0_var_eq
  NonDriverHead.noop_of_head_eq
  NonDriverHead.noop_of_var_head
  NonDriverHead.noop_of_pumped_head
  NonDriverHead.len0_noop
  NonDriverHead.noop_occ
  NonDriverHead.noop_conserves
  NonDriverHead.noop_no_driver
  NonDriverHead.blockLen_pos
  NonDriverHead.blockStart_S
  NonDriverHead.head_classes
  NonDriverHead.position_map
  NonDriverHead.conserve_of_sr_sw
  NonDriverHead.identity_conserves_top
  NonDriverHead.unroll
  NonDriverHead.srU
  NonDriverHead.unrolled
  NonDriverHead.subst_unrolled
  NonDriverHead.identity_conserves_unrolled
  NonDriverHead.front_trun_m
  NonDriverHead.front_start_run_m
  NonDriverHead.getElem?_getD
  NonDriverHead.classW_forms
  NonDriverHead.rest_position_case
  NonDriverHead.rest_touched_block_i
  NonDriverHead.frozen_conserves
  NonDriverHead.LawAt
  NonDriverHead.lawAt_zero_of_law2
  NonDriverHead.okAt
  NonDriverHead.lawAt_of_stop
  NonDriverHead.lawAt_block
  NonDriverHead.headSy_i_wr_eq_rd
  NonDriverHead.drvHeaded
  NonDriverHead.mHeadS
  NonDriverHead.census_driver_headed
  NonDriverHead.linear_S_headed
  NonDriverHead.ofMulti_ph_cases
  NonDriverHead.conserveAt_ofMulti
  NonDriverHead.c00K
  NonDriverHead.ph00
  NonDriverHead.c00_top_stops
  NonDriverHead.π00
  NonDriverHead.P00
  NonDriverHead.c00_unrolled_run
  NonDriverHead.c00_block
  NonDriverHead.c00_top_S
  NonDriverHead.c00_identity
  NonDriverHead.c3
  NonDriverHead.ph3
  NonDriverHead.c3_top
  NonDriverHead.c3_cx
  NonDriverHead.c3_block
  NonDriverHead.c3_touch
  NonDriverHead.c3_rest_case
  NonDriverHead.c3_lawAt
  NonDriverHead.c3_slot2
-- Bad windows need a leak (BadWindow, Goal J residue (a)): the order invariant Tidy (after an x d-carrier only signed or free items, F = A2 :: R) survives every step but a leak window S p q c (p signed, q, c free); arrival_or_leak, law2_of_noLeak, bad_needs_leak; y = S (S S): ySS_touch, Law2 for A1 = S and S f; eight hand designs (fates, no leak); leak_sharp.
#audit_clean
  BadWindow.Tidy
  BadWindow.tidy_free
  BadWindow.tidy_of_ton
  BadWindow.tidy_ton_mem
  BadWindow.tidy_ton_transfer
  BadWindow.Leak
  BadWindow.tidy_window
  BadWindow.tidy_step
  BadWindow.LeakAt
  BadWindow.tidy_trun
  BadWindow.tidy_one
  BadWindow.tidy_arrival
  BadWindow.arrival_or_leak
  BadWindow.law2_of_noLeak
  BadWindow.tidy_window_node
  BadWindow.bad_needs_leak
  BadWindow.ySS
  BadWindow.trun_cons_step
  BadWindow.ySS_touch
  BadWindow.trun_cons_step2
  BadWindow.trun_cons_step3
  BadWindow.law2_ySS_Sf
  BadWindow.law2_ySS_S
  BadWindow.B2of
  BadWindow.run0
  BadWindow.SSt
  BadWindow.A1a
  BadWindow.A1b
  BadWindow.A1c
  BadWindow.A1d
  BadWindow.A1e
  BadWindow.d1_fate
  BadWindow.d2_fate
  BadWindow.d3_fate
  BadWindow.d4_fate
  BadWindow.d5_fate
  BadWindow.d6_fate
  BadWindow.d7_fate
  BadWindow.d8_fate
  BadWindow.leakB
  BadWindow.noLeak
  BadWindow.designs_no_leak
  BadWindow.leak_sharp
-- Where a leak can come from (LeakReach, Goal J residue (a)): leak_in_front (q, c are front items, front ≥ 4), leakA2_after_touch, leak_pred (hook S p q first or nested S p q c), two_front_birth (touch shape S S Q a → S a (Q a)), split_trun. Leak-freedom NOT proved; no leak designed.
#audit_clean
  LeakReach.ne_app_right
  LeakReach.eq_of_targs_nil
  LeakReach.split_trun
  LeakReach.leak_in_front
  LeakReach.leakA2_after_touch
  LeakReach.leak_pred
  LeakReach.two_front_birth

-- RestTidy (Goal J residue (b), rest positions >= 3): Tidy constrains every argument after A1' at an arrival (arrival_at_or_leak); LawAt at every m unless a leak (lawAt_of_noLeak, law2_and_lawAt_of_noLeak); KCert corollary headSy_i_noLeak; the unrolled run of an S-headed template split into template prefix + generic run of D (unrolled_split, splitEnd, position_map_split, identity_of_split); no bare driver arrival inside an S-headed block (unrolled_arrival_invalid, shape_no_arrival); instances c00/c01/c04.
#audit_clean
  RestTidy.tidy_after
  RestTidy.tidy_arrival_at
  RestTidy.arrival_at_or_leak
  RestTidy.lawAt_of_noLeak
  RestTidy.law2_and_lawAt_of_noLeak
  RestTidy.mem_getD
  RestTidy.headSy_i_noLeak
  RestTidy.unrolled_split
  RestTidy.unrolled_arrival_invalid
  RestTidy.shape_no_arrival
  RestTidy.splitEnd
  RestTidy.unrolled_of_splitEnd
  RestTidy.position_map_split
  RestTidy.identity_of_split
  RestTidy.pushOf
  RestTidy.c00_split
  RestTidy.c01K
  RestTidy.ph01
  RestTidy.π01
  RestTidy.P01
  RestTidy.c01_split
  RestTidy.c04K
  RestTidy.ph04
  RestTidy.P04
  RestTidy.c04_split
  RestTidy.c01_top_S
  RestTidy.c04_top_S
  RestTidy.c01_block
  RestTidy.c04_block
  RestTidy.c01_identity
  RestTidy.c04_identity

-- LeakDescent (Goal J residue (a)): no run reaches a leak when the free items are variables absent from y, A1 (no_leak), by an invariant on the front carried along the run (pair condition on rightmost leaves, (T), touch clauses); hence Law2 and LawAt at every rest position for that class (law2_and_lawAt).
#audit_clean
  LeakDescent.rl
  LeakDescent.isApp
  LeakDescent.C
  LeakDescent.Adj
  LeakDescent.Good
  LeakDescent.Z
  LeakDescent.C_congr
  LeakDescent.adj_cons_congr
  LeakDescent.adj_tail
  LeakDescent.adj_append
  LeakDescent.adj_of_nonFR
  LeakDescent.rl_last_targs
  LeakDescent.good_targs
  LeakDescent.adj_targs
  LeakDescent.good_wrap
  LeakDescent.thd_ne_S_of_var
  LeakDescent.thdS_of_thd
  LeakDescent.eq_S_app
  LeakDescent.snoc_eq_one
  LeakDescent.snoc_eq_two
  LeakDescent.Front
  LeakDescent.Inv
  LeakDescent.pair_step
  LeakDescent.S_notin
  LeakDescent.front_touch
  LeakDescent.front_wrap_last
  LeakDescent.getLast?_append_cons
  LeakDescent.front_deep
  LeakDescent.inv_step
  LeakDescent.occ_rl
  LeakDescent.nonFR_of_free
  LeakDescent.good_of_free
  LeakDescent.inv_one
  LeakDescent.inv_run
  LeakDescent.no_leak
  LeakDescent.law2_and_lawAt

-- LetterCell (Goal K part 1): the pure-S letter cell d 0 = S, d 1 = S S: d a C0 C1 R J… reaches C_a R jk_a J… in n a ∈ {1, 2} S steps for all C0 C1 R J (cell), unchosen continuation only in jk_a, J untouched.
#audit_clean
  LetterCell.v
  LetterCell.d
  LetterCell.n
  LetterCell.jk
  LetterCell.ch
  LetterCell.run0
  LetterCell.run1
  LetterCell.σ
  LetterCell.cell0
  LetterCell.cell1
  LetterCell.cell
  LetterCell.cell_unread
  LetterCell.iter_of_trun
  LetterCell.cell_clause
  LetterCell.pureS
  LetterCell.d_pureS
  LetterCell.seed_first
  LetterCell.seed_second

-- TapeCell (Goal K part 1, obstruction): the argument law (a variable stored as X R, X closed, is a direct argument only of closed terms in every S-only head run), so no tape cell X_a R C0 C1 J… ↠ C_a R jk J… exists, in the R-first or the program-first layout; the wrapped variant C_a (M R) is excluded R-first by ORD.
#audit_clean
  TapeCell.nv
  TapeCell.Arg
  TapeCell.tstep_nv
  TapeCell.tstep_not_x
  TapeCell.tstep_arg
  TapeCell.trun_arg
  TapeCell.arg_ton_head
  TapeCell.arg_ton
  TapeCell.not_head_first
  TapeCell.arg_of_nv
  TapeCell.v
  TapeCell.arg_tape
  TapeCell.start_first
  TapeCell.start_prog
  TapeCell.no_store_first
  TapeCell.no_store_prog
  TapeCell.no_tape_cell_first
  TapeCell.no_tape_cell_prog
  TapeCell.lettercell_not_arg
  TapeCell.hsteps_vsteps
  TapeCell.emb_inj
  TapeCell.ton_sub
  TapeCell.no_wrapped_first
-- LeakLift (Goal J residue, pumped slots): free items abstracted to fresh variables; a leak of the actual run lifts to one of the abstracted run while no free item is unfolded (leak_lift; private markers rule out literal coincidences); noLeak_of_noStall / noLeak_of_noUnfold; KCert corollary headSy_i_noUnfold; census_unfolds (c15, c39, c3 not covered); inst_* and cP instances.
#audit_clean
  LeakLift.zs
  LeakLift.absF
  LeakLift.absT
  LeakLift.sig
  LeakLift.mv
  LeakLift.mvL
  LeakLift.bnd
  LeakLift.lt_mv
  LeakLift.mv_le_mvL
  LeakLift.bnd_facts
  LeakLift.sig_lt
  LeakLift.subst_fix
  LeakLift.subst_zs
  LeakLift.subst_absT
  LeakLift.run_lift
  LeakLift.prefix_S
  LeakLift.ton_S_inj
  LeakLift.subst_S_headed
  LeakLift.getD_lt
  LeakLift.getD_ge
  LeakLift.Marked
  LeakLift.sz
  LeakLift.sz_le
  LeakLift.sz_lt
  LeakLift.coincide
  LeakLift.occ_back
  LeakLift.occ_absT
  LeakLift.mem_absF
  LeakLift.abs_no_leak
  LeakLift.leak_lift
  LeakLift.cleanAt
  LeakLift.thdS_subst_clean
  LeakLift.noLeak_of_noStall
  LeakLift.noUnfold
  LeakLift.noLeak_of_noUnfold
  LeakLift.headSy_i_noUnfold
  LeakLift.noUnfold_never
  LeakLift.census_shape
  LeakLift.census_unfolds
  LeakLift.ss
  LeakLift.inst_noUnfold
  LeakLift.inst_marked
  LeakLift.inst_noLeak
  LeakLift.inst_laws
  LeakLift.Dp
  LeakLift.B0
  LeakLift.A1p
  LeakLift.X2p
  LeakLift.cP
  LeakLift.cP_ok
  LeakLift.cP_reads
  LeakLift.cP_marked
  LeakLift.cP_noUnfold
  LeakLift.cP_conserves

-- ClosedFree (Goal J residue, census case): closed items as program; TidyC/LeakC (closed admitted after carriers); Law2/LawAt unless LeakC; laws_of_closed (all closed: laws outright); partial abstraction lift (slot-carrying items only, MarkedC, noUnfoldC with checked abstract no-LeakC); census slot 1 by Arrival.prefix_conserves, census_conserve; c3 and hand-built hb_* instances.
#audit_clean
  ClosedFree.Adm
  ClosedFree.TidyC
  ClosedFree.LeakC
  ClosedFree.LeakAtC
  ClosedFree.tidyC_of_tidy
  ClosedFree.tidyC_of_ton
  ClosedFree.tidyC_ton_transfer
  ClosedFree.tidyC_window
  ClosedFree.tidyC_step
  ClosedFree.tidyC_trun
  ClosedFree.tidyC_after
  ClosedFree.tidyC_arrival_at
  ClosedFree.arrivalC_or_leak
  ClosedFree.lawAtC_of_noLeakC
  ClosedFree.law2C_of_noLeakC
  ClosedFree.headSy_i_noLeakC
  ClosedFree.absL
  ClosedFree.absTC
  ClosedFree.subst_closed
  ClosedFree.hasVar_back
  ClosedFree.hasVar_fwd
  ClosedFree.map_absL
  ClosedFree.occ_absL
  ClosedFree.mem_absL
  ClosedFree.sig_at
  ClosedFree.occ_absTC
  ClosedFree.subst_absTC
  ClosedFree.run_liftC
  ClosedFree.sig_hasVar
  ClosedFree.MarkedC
  ClosedFree.coincideC
  ClosedFree.adm_back
  ClosedFree.leak_liftC
  ClosedFree.leakB
  ClosedFree.leakB_of_leakAt
  ClosedFree.noLeakUpTo
  ClosedFree.noLeak_of_upTo
  ClosedFree.noUnfoldC
  ClosedFree.noLeakC_of_noUnfoldC
  ClosedFree.headSy_i_noUnfoldC
  ClosedFree.no_leakC_closed
  ClosedFree.laws_of_closed
  ClosedFree.c39_prefix_conserves
  ClosedFree.c3_prefix_conserves
  ClosedFree.census_laws
  ClosedFree.c3_reads
  ClosedFree.c3_markedC
  ClosedFree.c3_noUnfoldC
  ClosedFree.c3_slot2_conserves
  ClosedFree.census_conserve
  ClosedFree.K0
  ClosedFree.hb_noUnfoldC
  ClosedFree.hb_not_leakLift
  ClosedFree.hb_markedC
  ClosedFree.hb_noLeakC
  ClosedFree.hb_laws

-- DriftOne (drift-one question, NAMED certificates only): the 44 samples are primitive, exponent 1, drift 1, simple (samples); omitted three and four powers (others); gauge shift sh; d21 (drift 1, Φ = Φ c21); e21 = seq c21 d21 and f21 (simple, four distinct entries) pass for t21, primitive, exponent 1, drift 2, Φ = (2, 32, 90); same_cuts, same_states, labels_differ (f21 and pow c21 2: same cut points and round states, different nAt, r ≤ 8); not_drift_one, not_drift_expo.
#audit_clean
  DriftOne.samples
  DriftOne.others
  DriftOne.up
  DriftOne.sh
  DriftOne.p0
  DriftOne.p1
  DriftOne.c21_phases
  DriftOne.d21
  DriftOne.e21
  DriftOne.f21
  DriftOne.d21_ok
  DriftOne.d21_drift
  DriftOne.d21_phi
  DriftOne.e21_check
  DriftOne.e21_primitive
  DriftOne.e21_expo
  DriftOne.e21_drift
  DriftOne.e21_phi
  DriftOne.f21_check
  DriftOne.f21_primitive
  DriftOne.f21_simple
  DriftOne.f21_expo
  DriftOne.f21_drift
  DriftOne.f21_phi
  DriftOne.f21_endless
  DriftOne.same_cuts
  DriftOne.same_states
  DriftOne.labels_differ
  DriftOne.not_drift_one
  DriftOne.not_drift_expo

-- GaugeDrift (Goal L, drift modulo gauge): iterated shift shN, PG/LG/GaugeEq with decisions pg/lg/gaugeEq (hole hypothesis; up_inj, sh_inj); gauge c s preserves phaseOk, check, steps, round states, drift (Slack hypothesis), Φ up to z + y·off 0; W = Σ(yb − cY) gauge-invariant, = drift when passing; not_gauge_drift_one (g21 = seq c21 c21s, gauge-primitive, drift 2) and not_gauge_drift_one' (h21, no cut; same cut points as pow c21 2 for every r).
#audit_clean
  GaugeDrift.shN
  GaugeDrift.upN
  GaugeDrift.σu
  GaugeDrift.up_eq
  GaugeDrift.σu_succ
  GaugeDrift.shN_top
  GaugeDrift.shN_blockLen
  GaugeDrift.shN_zn
  GaugeDrift.shN_push
  GaugeDrift.shN_frameLen
  GaugeDrift.shN_cY
  GaugeDrift.shN_ga
  GaugeDrift.shN_yb
  GaugeDrift.shN_fz
  GaugeDrift.shN_fpush
  GaugeDrift.shN_add
  GaugeDrift.up_itrT
  GaugeDrift.frameStart_sh
  GaugeDrift.frameEnd_sh
  GaugeDrift.frameEnd_shN
  GaugeDrift.frame_shN
  GaugeDrift.rc_shN
  GaugeDrift.sz
  GaugeDrift.c0
  GaugeDrift.sz_pos
  GaugeDrift.c0_up
  GaugeDrift.sz_up
  GaugeDrift.up_eq_u
  GaugeDrift.u_ne_x
  GaugeDrift.u_ne_c
  GaugeDrift.up_inj
  GaugeDrift.map_inj
  GaugeDrift.sh_inj
  GaugeDrift.shN_inj
  GaugeDrift.PG
  GaugeDrift.PG.refl
  GaugeDrift.PG.symm
  GaugeDrift.PG.trans
  GaugeDrift.pg
  GaugeDrift.pg_iff
  GaugeDrift.LG
  GaugeDrift.lg
  GaugeDrift.lg_iff
  GaugeDrift.rot
  GaugeDrift.length_rot
  GaugeDrift.GaugeEq
  GaugeDrift.gaugeEq
  GaugeDrift.gaugeEq_iff
  GaugeDrift.GPrim
  GaugeDrift.wt
  GaugeDrift.W
  GaugeDrift.W_append
  GaugeDrift.W_rot
  GaugeDrift.W_rep
  GaugeDrift.wt_PG
  GaugeDrift.W_LG
  GaugeDrift.length_LG
  GaugeDrift.GaugeEq.inv
  GaugeDrift.gauge
  GaugeDrift.off
  GaugeDrift.Slack
  GaugeDrift.len_gauge
  GaugeDrift.ph_gauge
  GaugeDrift.inst_up
  GaugeDrift.inst_upN
  GaugeDrift.itr_gauge
  GaugeDrift.X_gauge
  GaugeDrift.R_gauge
  GaugeDrift.phaseLen_gauge
  GaugeDrift.nxt_gauge
  GaugeDrift.phaseOut_gauge
  GaugeDrift.off_zero
  GaugeDrift.nAt_gauge
  GaugeDrift.steps_gauge
  GaugeDrift.rs0_gauge
  GaugeDrift.stateAt_gauge
  GaugeDrift.state_gauge
  GaugeDrift.phaseOk_gauge
  GaugeDrift.check_gauge
  GaugeDrift.cnt_gauge
  GaugeDrift.lenK_gauge
  GaugeDrift.drift_gauge
  GaugeDrift.Phi_gauge
  GaugeDrift.Phi_gauge0
  GaugeDrift.rsum
  GaugeDrift.rsum_shift
  GaugeDrift.rsum_congr
  GaugeDrift.rsum_sub
  GaugeDrift.rsum_succ
  GaugeDrift.rsum_W
  GaugeDrift.slack_ok
  GaugeDrift.cnt_last
  GaugeDrift.cnt_int
  GaugeDrift.drift_eq_W
  GaugeDrift.hole21
  GaugeDrift.small5
  GaugeDrift.small4
  GaugeDrift.g21
  GaugeDrift.g21_check
  GaugeDrift.g21_drift
  GaugeDrift.g21_len
  GaugeDrift.g21_W
  GaugeDrift.g21_gprim
  GaugeDrift.h21
  GaugeDrift.h21_check
  GaugeDrift.h21_drift
  GaugeDrift.h21_W
  GaugeDrift.p0g_not
  GaugeDrift.h21_key
  GaugeDrift.h21_gprim
  GaugeDrift.not_gauge_drift_one
  GaugeDrift.not_gauge_drift_one'
  GaugeDrift.num
  GaugeDrift.getD_map'
  GaugeDrift.steps_of_num
  GaugeDrift.h21_steps

-- WrapRest (wrapped-rest kill tests, filters not a construction): self_pop (S S z R A ↠ R A (z R A); Arg allows a second read); program-first duality from colour-ORD (prog_first_tape_needs_tape, no_bare_callback, no_tape_drive_clean); callback_point (trun_subst at the first variable head) and callback_as_posed_fails (C1 (X R) reached with passive continuations); probes probe_one, probe_two.
#audit_clean
  WrapRest.self_pop
  WrapRest.self_pop_arg
  WrapRest.lstart
  WrapRest.vstart
  WrapRest.erase_lstart
  WrapRest.lstart_nodes
  WrapRest.prog_first_tape_needs_tape
  WrapRest.cont
  WrapRest.sub_lift
  WrapRest.le_mu_of_occ
  WrapRest.mu_le_of_cont
  WrapRest.no_bare_callback
  WrapRest.no_tape_drive_clean
  WrapRest.thdS_ton
  WrapRest.trun_var_head
  WrapRest.callback_point
  WrapRest.passive_wrapped
  WrapRest.callback_as_posed_fails
  WrapRest.Q
  WrapRest.probe_one
  WrapRest.g
  WrapRest.probe_two

-- TapeHead (Goal M step 1, obstruction): from P C0 C1 T (x 3 not in P, C0 C1 generic) the tape T never reaches the head (tape_never_head, no_tape_first), is never touched for non-chain P (tape_untouched), and any tape instance T (e.g. X R) runs as the generic run with the same heads (agree, tape_instance); the continuation called first does not depend on the tape (trun_stop_unique, stop_head_indep, no_branch), so the program-first layout cannot meet the read-branch-return step (no_branch_spec).
#audit_clean
  TapeHead.lf_thd
  TapeHead.trun_stop
  TapeHead.trun_S3
  TapeHead.trun_S4
  TapeHead.chain_head
  TapeHead.J
  TapeHead.step_J
  TapeHead.run_J
  TapeHead.tape_never_head
  TapeHead.no_tape_first
  TapeHead.tape_untouched
  TapeHead.sig
  TapeHead.subst_fix
  TapeHead.thd_subst
  TapeHead.thdS_back
  TapeHead.agree
  TapeHead.tape_instance
  TapeHead.thdS_thd
  TapeHead.trun_stop_unique
  TapeHead.stop_head_indep
  TapeHead.no_branch
  TapeHead.no_branch_spec

-- TapeHead, any reduct: standardization for open pure-S terms (vsteps_split: any reduction = head steps then head-preserving internal parallel steps) carries tape_never_head, no_branch, no_branch_spec from the head run trun to any-position reduction VSteps, for pure-S P without x 3 (any_head_trun, tape_never_head_any, no_branch_any, no_branch_spec_any).
#audit_clean
  TapeHead.hsteps_trans
  TapeHead.hsteps_left
  TapeHead.VPar
  TapeHead.VPar.refl
  TapeHead.vstep_vpar
  TapeHead.VParI
  TapeHead.VParI.vpar
  TapeHead.VParI.hv_eq
  TapeHead.vpar_split
  TapeHead.vparI_step
  TapeHead.vpar_steps
  TapeHead.VParIs
  TapeHead.VParIs.hv_eq
  TapeHead.vsteps_split
  TapeHead.hv_head
  TapeHead.hstep_tstep
  TapeHead.hsteps_trun
  TapeHead.thd_emb_of_hv
  TapeHead.any_head_trun
  TapeHead.tape_never_head_any
  TapeHead.no_branch_any
  TapeHead.no_branch_spec_any

-- ChainGate (continuation-after-call route): with closed pure-S non-chain P, C0, C1 the run from P C0 C1 T never stops, keeps head S and T last and unused, for every T (closed_cont_dead, never_stops; any reduct: closed_cont_dead_any); a non-last T is dead when the three items before it are non-chains (locality, locality_closed); kernel traces of the chain gate and the fold cell (gate_trace, gate_stop, gate_after, gate_D, fold_var, fold_D).
#audit_clean
  ChainGate.ps
  ChainGate.sx
  ChainGate.sx_of_ps
  ChainGate.ps_of_sx
  ChainGate.lf_ps
  ChainGate.sx_targs
  ChainGate.head_S
  ChainGate.sx_tstep
  ChainGate.G
  ChainGate.G_thd
  ChainGate.G_thdS
  ChainGate.G_ne
  ChainGate.G_step
  ChainGate.G_run
  ChainGate.lift
  ChainGate.targs_subst
  ChainGate.Cl3
  ChainGate.x3_ne_S
  ChainGate.G_start
  ChainGate.closed_cont_dead
  ChainGate.never_stops
  ChainGate.closed_cont_dead_any
  ChainGate.locality
  ChainGate.locality_closed
  ChainGate.D
  ChainGate.gate
  ChainGate.gate_trace
  ChainGate.gate_stop
  ChainGate.lf_app
  ChainGate.gate_after
  ChainGate.Tp
  ChainGate.gate_D
  ChainGate.fold_var
  ChainGate.fold_D

-- RenewCell (Goal N, the fold cell X_a R = S x_a R): first_arg_fixed (R only as R k0); one-step branch x1 = S S, x0 = S (S S) (S S) for all R, K0, K1; the four words (three show the second letter); no_renew: for every closed non-chain first letter and every closed second letter the word never shows k1 second (locality + first arg + leaf count); one_live_letter in the layout (c, k0, k1).
#audit_clean
  RenewCell.cell
  RenewCell.x1
  RenewCell.x0
  RenewCell.x0c
  RenewCell.branch1
  RenewCell.branch0
  RenewCell.branch0_chain
  RenewCell.branch_stop
  RenewCell.letters_differ
  RenewCell.renew_S
  RenewCell.fa
  RenewCell.fa_cellR
  RenewCell.fa_app
  RenewCell.fa_ps
  RenewCell.fa_inv
  RenewCell.fa_cell_inv
  RenewCell.fa_redex
  RenewCell.fa_step
  RenewCell.fa_run
  RenewCell.fa_head
  RenewCell.first_arg_fixed
  RenewCell.fa_single
  RenewCell.lv
  RenewCell.lv_pos
  RenewCell.lv_step
  RenewCell.lv_run
  RenewCell.lf_of_thd
  RenewCell.word
  RenewCell.word_step
  RenewCell.x1_ne_S
  RenewCell.no_renew
  RenewCell.no_renew_01
  RenewCell.A0
  RenewCell.word00
  RenewCell.word01
  RenewCell.word10
  RenewCell.word11
  RenewCell.chain_app
  RenewCell.one_live_letter

-- Alternation (Goal O, part 1): a slot is consumed only while a chain stands among its three front items (ChainGate.locality on spines, at every point of a run); corollaries for TapeHead, ChainGate, RenewCell and TapeCell's R-first layout.
#audit_clean
  Alternation.spine
  Alternation.alternation
  Alternation.trun_from
  Alternation.alternation_run
  Alternation.consumed_needs_chain
  Alternation.trun_last
  Alternation.tape_untouched'
  Alternation.tape_never_head'
  Alternation.cont_dead'
  Alternation.word_k1_dead
  Alternation.chain_layout_k1_dead
  Alternation.rfirst_C1_dead

-- Interleave (Goal O, part 2): layout (c, k0, c, k1), c = S S. Letter S tags K0 at slot 3, before K1 (read_S, word_SS); genericity: for every closed letter whose generic read stops R-headed (at least 4 args), the read after a slot-3 tag not headed by k1 never reaches K1, so no k1-tag (second_read, tag_before_k1_obstructed). Tags after K1: open.
#audit_clean
  Interleave.c
  Interleave.rd
  Interleave.read_S
  Interleave.word_SS
  Interleave.sg
  Interleave.thdS_subst
  Interleave.lift
  Interleave.subst_ps
  Interleave.second_read
  Interleave.thd_subst_sg
  Interleave.targs_subst_sg
  Interleave.thd_sg_ne
  Interleave.stop_unique
  Interleave.tag_before_k1_obstructed

-- TagAfter (Goal O, part 3): layout (c, k0, c, k1), first read of every closed pure-S letter. Items keep their heads; K1 is touched only at the contact S a b K1 with {a, b} = {R-item, K0-item}, where the run stops (run_shape). Hence at most one K1-headed argument (one_k1_arg): the K1-tag after K1 is obstructed (tag1_after_k1_obstructed); slot 2 = c with a K1-headed slot 3 and any slot 4 is unreachable (tag_after_k1_obstructed, via the predecessor-closed set Bad). Not covered: later reads, loose slot 2.
#audit_clean
  TagAfter.nk
  TagAfter.nk_app
  TagAfter.nk_ps
  TagAfter.nk_thd
  TagAfter.nk_targs
  TagAfter.nk_step
  TagAfter.hasArg
  TagAfter.hasArg_step
  TagAfter.tstep_last
  TagAfter.Pre
  TagAfter.Contact
  TagAfter.trun_stop
  TagAfter.run_shape
  TagAfter.rd0
  TagAfter.pre_rd
  TagAfter.shape_rd
  TagAfter.isK1
  TagAfter.isK1_false
  TagAfter.isK1_true
  TagAfter.nK1
  TagAfter.nK1_append
  TagAfter.nK1_nk
  TagAfter.one_k1_arg
  TagAfter.tag1_after_k1_obstructed
  TagAfter.Bad
  TagAfter.no_app_tail
  TagAfter.eq_S
  TagAfter.bad_back
  TagAfter.bad_run
  TagAfter.not_bad_rd
  TagAfter.targs_snoc
  TagAfter.tag_after_k1_obstructed

-- HeadPersist (Goal O, closing gaps): general laws for every pure-S head run. Head persistence (non-S-headed items keep their heads until opened, which stops the run); multiplicity (the x j-headed count rises only through the spine of the opened item); fresh last datum (one x j-item up to the first contact, and after it if the contact stops; fresh_two: not in general). TagAfter.one_k1_arg re-derived from these laws (one_k1_arg_of_laws).
#audit_clean
  HeadPersist.persist
  HeadPersist.persist_var
  HeadPersist.isV
  HeadPersist.nV
  HeadPersist.nV_append
  HeadPersist.count_step
  HeadPersist.count_step_le
  HeadPersist.count_run
  HeadPersist.fr
  HeadPersist.fr_app
  HeadPersist.fr_thd
  HeadPersist.fr_targs
  HeadPersist.nV_fr
  HeadPersist.PreV
  HeadPersist.fresh_shape
  HeadPersist.isV_self
  HeadPersist.nV_pre
  HeadPersist.nV_contact
  HeadPersist.fresh_one
  HeadPersist.fresh_two
  HeadPersist.fresh_two_count
  HeadPersist.rd_contact
  HeadPersist.isK1_eq
  HeadPersist.nK1_eq
  HeadPersist.one_k1_arg_of_laws

-- LaterRead (Goal O, closing gaps): TagAfter's gaps. (a) loose slot 2: any S-headed slot 2 with a k1-headed slot 3 and any slot 4 is unreachable in the first read (tag_after_loose; BadL closed under predecessors up to EndS). (b) later reads: every run of rd0 x followed by any rest is the first read with the rest carried along (rest_read); at most one k1-item beyond the rest's, no new tag at slot 4 after k1 (one_k1_rest, tag1_after_rest, tag_after_rest; rest_mid: the bound is attained by an old tag).
#audit_clean
  LaterRead.BadL
  LaterRead.EndS
  LaterRead.app_tail
  LaterRead.ends_tail
  LaterRead.endS_back
  LaterRead.badL_back
  LaterRead.badL_run
  LaterRead.not_badL_rd
  LaterRead.tag_after_loose
  LaterRead.tag_after_c
  LaterRead.steps3
  LaterRead.run_lift
  LaterRead.two_le
  LaterRead.rd_steps
  LaterRead.rest_read
  LaterRead.one_k1_rest
  LaterRead.tag1_after_rest
  LaterRead.tag_after_rest
  LaterRead.rest_mid

-- LoopBody (Goal P, part 1a): S32's wrapped store is transparent to a second letter; one holder and one rest are a fixed point of a letter (186 + 52 d steps, 10 more than on the bare stack); the empty store calls the base program (65 / 55 steps); the handed store holds the program in its rest wrapper. No loop is built.
#audit_clean
  LoopBody.wrapped_pop
  LoopBody.bare_pop
  LoopBody.wrapped_empty
  LoopBody.bare_empty
  LoopBody.second
  LoopBody.holds_program
  LoopBody.rest_calls
  LoopBody.second_1
  LoopBody.second_2
  LoopBody.second_3

-- VaryTest (Goal P, part 2): under Uncoupled (KCert, every phase passing, len > 0), whether a counter slot is zero is eventually periodic in the phase index (zero_periodic, zero_res): a zero test along such a run is fixed by the clock, not the data. Converse (coupling suffices) not proved.
#audit_clean
  VaryTest.zero_step
  VaryTest.zero_periodic
  VaryTest.zero_res

-- ReLoop (Goal P, part 3): the reader handed to ReusedLoop's zero branch restarts the loop on any holder hl Y (S S R) (reload, 162 steps; resume, 252 + 78 j steps to the next round's reader on Y). Blocked: the only visitor that reaches the second store has its program called twice (end_cl by cl, end_letter / end_mu by the store's letter), both times on a pair; no program that passes on the first and reloads on the second is constructed. No endless run with a reused zero test.
#audit_clean
  ReLoop.reload
  ReLoop.rp_first
  ReLoop.rp_second
  ReLoop.rp_go
  ReLoop.resume
  ReLoop.end_cl
  ReLoop.end_letter
  ReLoop.end_mu

-- TwoCalls (Goal P, part 3b): the end visitor's program w meets the two pairs alike up to its first contact (first_contact: no non-S head without a variable at the head of the open run, whose instance the real run passes; any pure-S w, any P, r); both pairs give control back alike (pair_rule); the second sides differ by t ↦ nn u plus one extra fourth argument (x_one, x_two); a B that hands over its second argument sends call 1 to t and call 2 to u (direct_split). The general obstruction is NOT proved (the shift by one argument is not excluded); no w is constructed.
#audit_clean
  TwoCalls.pair_rule
  TwoCalls.re_hl
  TwoCalls.x_one
  TwoCalls.x_two
  TwoCalls.Hands
  TwoCalls.direct_split
  TwoCalls.sv
  TwoCalls.hd
  TwoCalls.sv_tstep
  TwoCalls.sv_trun
  TwoCalls.var_head
  TwoCalls.follow
  TwoCalls.first_contact

-- ShiftLaw (Goal P, part 3c): an order law of colour-ORD shape, proved independently on the open head run (Ok: every node f a has mx f ≤ mx a; kept by trun with mx; S never erases: rightmost leaf x n); at a contact every handed argument ends in x j with j ≥ p; shift_channel: a closed B whose first contact is its fifth or later argument hands control to adjacent outer entries in the two calls (r[p+1] vs r'[p]) on the same open arguments, none ending in a₁…a₄. two_calls_obstructed is NOT proved.
#audit_clean
  ShiftLaw.mx
  ShiftLaw.Ok
  ShiftLaw.rl
  ShiftLaw.tstep_ok
  ShiftLaw.trun_ok
  ShiftLaw.cl_ok
  ShiftLaw.ton_xs
  ShiftLaw.start_ok
  ShiftLaw.rl_ok
  ShiftLaw.rl_var
  ShiftLaw.never_erases
  ShiftLaw.ton_append
  ShiftLaw.on_cat
  ShiftLaw.spine
  ShiftLaw.ton_ok_head
  ShiftLaw.ton_ok
  ShiftLaw.contact_args
  ShiftLaw.contact_inst
  ShiftLaw.shift_channel

-- OuterLists (Goal P, part 3d): the explicit outer lists of the two calls (7 and 11 entries); two_contacts (any w, no equal-length assumption: the first contacts of both calls are entry i of P₁ :: L1 ++ r and of P₂ :: L2 ++ r'); where entries lead (call 1 at t only at i = 4, 7, where call 2 goes to a handed argument or back to w). The closed-B model of ShiftLaw does not occur in the real calls. two_calls_obstructed is NOT proved.
#audit_clean
  OuterLists.P1
  OuterLists.X2
  OuterLists.P2
  OuterLists.L1
  OuterLists.F2
  OuterLists.L2
  OuterLists.L1_length
  OuterLists.L2_length
  OuterLists.end_cl_list
  OuterLists.end_letter_list
  OuterLists.c1_rd
  OuterLists.c1_side
  OuterLists.c1_six
  OuterLists.c2_side
  OuterLists.c2_four
  OuterLists.c2_seven
  OuterLists.two_contacts

-- RowFour (Goal Q, kill check (a)): for EVERY closed w, the first variable its head run on x 0 … x (N-1) meets is x 0 or x 1 (invariant: x 2, x 3, … are untouched until the first contact). So the end visitor's first contact is never entry 4 (idea 1 dies as a first contact), and ShiftLaw.shift_channel's hypothesis is never met. c2_four_args records check (b).
#audit_clean
  RowFour.ind
  RowFour.kv
  RowFour.Inv
  RowFour.kv_append
  RowFour.hd_ton
  RowFour.thdS_ton
  RowFour.hd_mx
  RowFour.hd_atom
  RowFour.thdS_var
  RowFour.mx_ton
  RowFour.kv_pos
  RowFour.tstep_ton
  RowFour.s_rule
  RowFour.close_up
  RowFour.ind_mono
  RowFour.ind_le
  RowFour.ind_var
  RowFour.kv_le
  RowFour.mx_app_le
  RowFour.mx_app_zero
  RowFour.few
  RowFour.step
  RowFour.run_inv
  RowFour.first_contact_le_one
  RowFour.no_row_four
  RowFour.shift_channel_vacuous
  RowFour.c2_four_args

-- ReloadBase / ReloadRun (Goal Q, stage 2): the zero branch is handed R directly; the base program cb Y writes R ⬝ hl Y R (4 steps); R on hl Y R reloads (147 steps) to the pair rq, and Lq (rounds nw AND reloads rq) is closed, so passes iterate. pass: m decrements + a reload for all m. two_reloads: 2 + reload + 2 + reload + 2, then CD gets the packet, exactly 5926 + 104 k steps. Reload values are written terms (finitely many reloads); no fixed point, no universality.
#audit_clean
  ReloadBase.cb
  ReloadBase.cb_size
  ReloadBase.cb_rule
  ReloadBase.rq
  ReloadBase.reload
  ReloadBase.rq_second
  ReloadBase.rq_go
  ReloadBase.Lq
  ReloadBase.gq
  ReloadBase.fq
  ReloadBase.Lq.go
  ReloadBase.Lq.first
  ReloadBase.Lq.second
  ReloadBase.Lq.down
  ReloadBase.round
  ReloadBase.zero
  ReloadRun.ps
  ReloadRun.front
  ReloadRun.pass
  ReloadRun.finish
  ReloadRun.es
  ReloadRun.ends
  ReloadRun.Y2
  ReloadRun.Y1
  ReloadRun.X0
  ReloadRun.Start2
  ReloadRun.two_reloads
  ReloadRun.start2_pure

-- ReloadFix (Goal Q, stage 3): a head step ending in S α β came from S S y α (β = y α); so the letter, the base, every store and cb Y are never the end of a nonempty head run, and hl Y X only if X = y (T3 Y). No fixed point built; the obstruction for all Cz is not proved.
#audit_clean
  ReloadFix.step_cases
  ReloadFix.step_not_short
  ReloadFix.step_two
  ReloadFix.hd_not_short
  ReloadFix.hd_two
  ReloadFix.mu_unreach
  ReloadFix.ba_unreach
  ReloadFix.mus_unreach
  ReloadFix.cb_unreach
  ReloadFix.hl_reach

-- ReloadKeep (Goal Q, stage 3b): last-argument law (a head run only puts terms in front of the last argument; with hd_two the receiver α of S α β carries the start's last argument); a reserve copy S Y (zv q) is re-made at every return by D = S Y and read as Y. No endless run built.
#audit_clean
  ReloadKeep.last
  ReloadKeep.Rt
  ReloadKeep.Rt.trans
  ReloadKeep.step_last
  ReloadKeep.hd_last
  ReloadKeep.hd_two_last
  ReloadKeep.no_front_copy
  ReloadKeep.prefix_first
  ReloadKeep.keep_front
  ReloadKeep.keep_first

-- NoInstall (Goal Q, stage 4): in the zero branch C ⬝ n ⬝ R, the copy of C inside n (marked c₀) occurs only applied up to the first contact; no store has the copy as base; every store base is Ok. Stage-3 question NOT decided.
#audit_clean
  NoInstall.c₀
  NoInstall.Ok
  NoInstall.ok_cl
  NoInstall.not_ok_c0
  NoInstall.not_ok_ssc
  NoInstall.not_ok_J
  NoInstall.redex
  NoInstall.ok_step
  NoInstall.ok_run
  NoInstall.Sb
  NoInstall.Sb.trans
  NoInstall.arg_ok
  NoInstall.tJ
  NoInstall.tba
  NoInstall.tfm
  NoInstall.tmu
  NoInstall.tmus
  NoInstall.inst_store
  NoInstall.sb_tmus
  NoInstall.base_ok
  NoInstall.no_copy_base
  NoInstall.nh
  NoInstall.st
  NoInstall.ev
  NoInstall.ok_start
  NoInstall.inst_start
  NoInstall.install_image
  NoInstall.cb_open

-- ReloadFamily (Goal Q, stage 5): the Ok-shape base J C a₀ hands C the proxy a₀ n (R left behind); an old visitor as base calls its program on the new nn u with the old reader (cascade, chain); a zero branch on the family reloads the written Y through the old pair (zero_old). No endless run (needs an installer of nn u as a base).
#audit_clean
  ReloadFamily.proxy
  ReloadFamily.cascade
  ReloadFamily.bs
  ReloadFamily.chain
  ReloadFamily.zero_old

-- Installer (Goal Q, stage 6): no installer built. Two-wrap law (the second wrapper of a last argument contains it), keep_prefix, no_S_rewrap (J (nn u) never the last argument), orig_R (W from the original R forces receiver T3 Y, then R heads with Y R first). Obstruction for all Inst not proved.
#audit_clean
  Installer.target
  Installer.rt_sz
  Installer.sz_wrap
  Installer.hd_zero
  Installer.keep_prefix
  Installer.two_wrap
  Installer.no_S_rewrap
  Installer.orig_R
  Installer.orig_R_run

-- NoInstaller (Goal Q, stage 7, special case): every node on the last argument's right spine was made by a wrap step (wrap_origin); so no S-rewrap of the last argument at ANY later time (no_rewrap); at the first use of R (≥1 prefix step) the receiver's right spine holds no S (K (nn u)) and makes no W from R (first_use, first_use_noW). Full law over all copies of R not proved.
#audit_clean
  NoInstaller.rt_wrap_absurd
  NoInstaller.rt_antisymm
  NoInstaller.rt_comp
  NoInstaller.rt_same
  NoInstaller.wrap_origin
  NoInstaller.no_rewrap
  NoInstaller.nn_ne_S
  NoInstaller.first_use
  NoInstaller.first_use_noW
  NoInstaller.first_use_noW₂

-- NoInstallerLate (Goal Q, stage 8, partial): zero-step case (zero_step); the two-wrap law at any time (two_wrap_any); the class Good is closed under head runs (good_run) and excludes W (good_noW); both receivers of every ≥1-step contact from a Good prefix are Good (contact_good). Left parts of zero-step contacts are NOT controlled (gap_run); no_installer not proved.
#audit_clean
  NoInstallerLate.rt_last
  NoInstallerLate.sz_u_lt
  NoInstallerLate.rt_W
  NoInstallerLate.rt_N
  NoInstallerLate.zero_step
  NoInstallerLate.wrap_origin'
  NoInstallerLate.two_wrap_any
  NoInstallerLate.no_S_wrap_any
  NoInstallerLate.Good.mono
  NoInstallerLate.cx_of_rt
  NoInstallerLate.hd_atom
  NoInstallerLate.hd_nn
  NoInstallerLate.good_run
  NoInstallerLate.good_start
  NoInstallerLate.good_noW
  NoInstallerLate.contact_good
  NoInstallerLate.contact_zero
  NoInstallerLate.first_use_good
  NoInstallerLate.second_use_noW
  NoInstallerLate.gap_run

-- GapInstall (Goal Q, stage 9, negative): the installer through the zero-step gap is unbuildable. No head run from Inst ⬝ nn u (Inst pure, u an atom ≠ S) reaches S ⬝ S ⬝ y ⬝ (S ⬝ α ⬝ β) when Y = mus (ba e (nn u)) 0 lies on α's right spine (gap_unbuildable), so R's first use is never the gap_run contact (first_contact_unbuildable). Later zero-step contacts not excluded; no_installer still open.
#audit_clean
  GapInstall.y_eq
  GapInstall.pure_hd
  GapInstall.pure_rt
  GapInstall.not_pure_u
  GapInstall.not_pure_Y
  GapInstall.good_node
  GapInstall.no_ssn
  GapInstall.gap_unbuildable
  GapInstall.first_contact_unbuildable
  GapInstall.gap_alpha
  GapInstall.cb_alpha

-- NoInstallerAll (Goal Q, stage 10, reduction): at every time and every nesting depth, every left neighbour of a copy of R (atom ≠ S, ≠ u) in a term reached from Inst ⬝ nn u ⬝ R lies in Cl (Inst ⬝ nn u), the closure of the R-free prefix under head runs and both parts of S ⬝ a ⬝ b (left_of_R); so an installer puts V = S ⬝ (T3 ⬝ Y) into Cl (installer_needs_cl), as a part of a two-argument S (installer_needs_pair). V ∉ Cl NOT proved; no_installer still open.
#audit_clean
  NoInstallerAll.sub_refl
  NoInstallerAll.sub_l
  NoInstallerAll.sub_r
  NoInstallerAll.sub_atom
  NoInstallerAll.sub_pure
  NoInstallerAll.ln_step
  NoInstallerAll.ln_hd
  NoInstallerAll.ln_start
  NoInstallerAll.left_of_R
  NoInstallerAll.installer_needs_cl
  NoInstallerAll.cl_one_arg
  NoInstallerAll.installer_needs_pair

-- ClosureV / ClosureRoute (Goal Q, stage 11, partial): last-argument rigidity (step_last_rigid, two_reached); S α β w reached in ≥ 1 step has w = q ⬝ β or β = y ⬝ α (three_tail), so S S S (T3 Y), S (S S) S (T3 Y) are never reached in ≥ 1 step; V a direct part of a run-reached S α β forces the start's last argument to be V or T3 Y (v_part, via the two-wrap law); so an installer needs a Cl member ending in V or T3 Y, or a zero-step part S V b / S a V (installer_route). V ∉ Cl NOT proved; no_installer still open.
#audit_clean
  ClosureV.step_last_rigid
  ClosureV.two_reached
  ClosureV.three_tail
  ClosureV.sss_unreach
  ClosureV.ss2_unreach
  ClosureV.ssv_tail
  ClosureV.rt_inv
  ClosureV.rt_V
  ClosureV.v_part_core
  ClosureV.no_x_m
  ClosureV.v_part
  ClosureRoute.cl_cases
  ClosureRoute.installer_route

-- ClosureGrammar (Goal Q, stage 12, partial): Good u of the whole term is kept by head runs (good_step, good_hd); induction over Cl (cl_nested) merges both installer routes into one: an installer gives S c d, a direct part of a two-argument S member of Cl, with c not Good (installer_nested). Excluding that nested part is NOT proved; no_installer still open.
#audit_clean
  ClosureGrammar.good_step
  ClosureGrammar.good_hd
  ClosureGrammar.good_pure
  ClosureGrammar.not_good_V
  ClosureGrammar.cl_nested
  ClosureGrammar.installer_nested

-- NestedLaw (Goal Q, stage 13, partial): hereditary Good (HG) holds for pure terms and Inst ⬝ N, is inherited by BOTH parts of a two-argument S, and is kept by head steps except a root step from S y (S c) x with c not HG; so under MidOK on Cl, ¬ Nested and no installer. MidOK itself is NOT proved; no_installer still open.
#audit_clean
  NestedLaw.HG.good
  NestedLaw.HG.one
  NestedLaw.HG.two
  NestedLaw.HG.mono
  NestedLaw.hg_left
  NestedLaw.hg_right
  NestedLaw.hg_pure
  NestedLaw.rt_atom
  NestedLaw.hg_N
  NestedLaw.hg_start
  NestedLaw.hg_step
  NestedLaw.hg_hd
  NestedLaw.cl_hg
  NestedLaw.no_nested_of_mid
  NestedLaw.no_installer_of_mid

-- MidOK (Goal Q, stage 14, partial): HG3 (HG plus the middle of every three-argument spine node) holds for pure terms and Inst ⬝ N, is inherited by both parts of S a b, implies HG and MidOK (closing case (ii)), and is kept by every head step except S S b c r ↦ S c (b c) r with b c not HG3 (ChainOK, case (i)); so under ChainOK on Cl, MidOK on Cl and no installer. ChainOK is NOT proved; no_installer still open.
#audit_clean
  MidOK.HG3.good
  MidOK.HG3.one
  MidOK.HG3.two
  MidOK.HG3.three
  MidOK.HG3.mono
  MidOK.hg3_left
  MidOK.hg3_right
  MidOK.hg3_hg
  MidOK.hg3_mid
  MidOK.hg3_pure
  MidOK.hg3_N
  MidOK.hg3_start
  MidOK.hg3_step
  MidOK.hg3_hd
  MidOK.cl_hg3
  MidOK.cl_mid_of_chain
  MidOK.no_installer_of_chain

-- ChainReg (Goal Q, stage 15, refutation): for the pure inst0 = S (S (S S S)) S, the two-step member S S S (S N) (N (S N)) violates ChainOK and the three-step member S (S N) (S (S N)) (N (S N)) is not HG3; so HG3 is not an invariant of Cl and the hypothesis of no_installer_of_chain is false. MidOK is NOT refuted; no_installer still open.
#audit_clean
  ChainReg.inst0_pure
  ChainReg.hd_t1
  ChainReg.hd_t2
  ChainReg.cl_t1
  ChainReg.cl_t2
  ChainReg.not_good_SSN
  ChainReg.chain_fails
  ChainReg.hg3_fails
  ChainReg.chain_hyp_false
  ChainReg.cl_not_hg3

-- TrapModel (Goal Q): no_installer WITHOUT ChainOK, by a seven-element trap model (Z3 search, notes/checks/p3/trap/trap7_g3): S ↦ 0, K, I ↦ 1; pure terms have value 0; Reach = {1, 4} holds the start and is closed under the table H, which contains every root S-redex and is left-congruent; R ⬝ W has the sink value 3. For pure Inst and e, atoms u, R ≠ S, any rest and n. Tables checked by decide.
#audit_clean
  TrapModel.h_redex
  TrapModel.h_cong
  TrapModel.reach_h
  TrapModel.sink
  TrapModel.iv_pure
  TrapModel.iv_atom
  TrapModel.step_h
  TrapModel.hd_reach
  TrapModel.iv_RW
  TrapModel.no_installer
  TrapModel.no_installer_S

-- TrapModelAll (Goal Q, every depth): the same trap model; iv (mus (ba e (nn u)) m) = 6 for every m (6 is fixed by mu), so R ⬝ hl (mus (ba e (nn u)) m) R has the sink value 3. no_installer_all for pure Inst and e, atoms u, R ≠ S, any rest, n, m. Tables checked by decide.
#audit_clean
  TrapModelAll.iv_ba
  TrapModelAll.iv_mu
  TrapModelAll.iv_mus
  TrapModelAll.iv_RW_all
  TrapModelAll.no_installer_all

-- RFed (Goal R, D3): Ord R (every node f ⬝ x with R in f has R in x) is kept by every step? step and head run; Tc ⬝ p ⬝ R with Tc, p free of the atom R ≠ S satisfies it; so R is only fed terms containing R (fed_has) and the tie target R ⬝ p ⬝ rest is never reached (no_tie).
#audit_clean
  RFed.ord_free
  RFed.occ_S
  RFed.ord_step
  RFed.ord_hd
  RFed.occ_self
  RFed.ord_start
  RFed.ord_on
  RFed.ord_head
  RFed.fed_has
  RFed.no_tie

-- ConstClock (Goal R, D2 constant case): with k nested stores of the same count m, the run from call to call is labelled pat m k (m decrements, one reload, repeated); the n-th label is a decrement iff n % (m+1) ≠ m. Not a kill of data-driven D2.
#audit_clean
  ConstClock.Tr.append
  ConstClock.seg_dec
  ConstClock.seg_rel
  ConstClock.pass_tr
  ConstClock.clock
  ConstClock.pat_length
  ConstClock.pat_get

-- RTail (Goal R, D3 variant): RL R (every subterm containing the atom R ends in R) is kept by every step? step and head run; from Tc ⬝ p ⬝ R every argument R receives ends in R (fed_end), so p is never handed to R bare in any position (never_bare); reusing the pair through S p R' re-runs the same race to the same exit and leftover (reround_le, reround_gt).
#audit_clean
  RTail.rl_free
  RTail.occ_of_rl
  RTail.rl_step
  RTail.rl_hd
  RTail.rl_self
  RTail.rl_start
  RTail.rl_on
  RTail.rest_end
  RTail.fed_end
  RTail.never_bare
  RTail.reround_le
  RTail.reround_gt

/-- info: 'Invisible.order_seen' depends on axioms: [propext] -/
#guard_msgs in #print axioms Invisible.order_seen

/-- info: 'Invisible.last_seen' depends on axioms: [propext] -/
#guard_msgs in #print axioms Invisible.last_seen

-- UNIV-P4-FEEDBACK §116: the trail that words of `P` and `J` leave on the stack cannot be read by a base on a visitor `P M` or `J c M`, nor that of `P` on `mu`; a half layer with a letter in front loses what it holds
#audit_clean
  Trail.nt_app
  Trail.nt_two
  Trail.tm_three
  Trail.three_dead
  Trail.bury_hits
  Trail.no_end
  Trail.ends_hd
  Trail.Lr
  Trail.Lr.op
  Trail.Lr.cost
  Trail.step_PP
  Trail.step_JP
  Trail.step_PJ
  Trail.step_JJ
  Trail.third
  Trail.step_any
  Trail.wdl
  Trail.steps
  Trail.seen
  Trail.reach
  Trail.op_nt
  Trail.third_nt
  Trail.seen_hits
  Trail.word_hits
  Trail.blind_letters
  Trail.word_no_end
  Trail.blind_J
  Trail.wdl_P
  Trail.reach_P
  Trail.blind_P
  Trail.one_seen
  Trail.last_seen
  Trail.tail_needed
  Trail.mu
  Trail.nest
  Trail.mu_step
  Trail.mu_word
  Trail.first_seen
  Trail.free_lb
  Trail.exchange
  Trail.arr
  Trail.lay2
  Trail.mu_nt
  Trail.arr_hits
  Trail.one_arr
  Trail.lay2_hits
  Trail.arr_lay
  Trail.mu_arr
  Trail.mu_blind
  Trail.mu_no_end
  Trail.pure_no
  Trail.mu_one
  Trail.bury_two
  Trail.step_nt
  Trail.mu_arr1
  Trail.mu_blind_one
  Trail.zero_mu
  Trail.Fm
  Trail.Fm.nt
  Trail.Cut
  Trail.Cut.up
  Trail.tower_cut
  Trail.five_cut
  Trail.mu_blind_cut
  Trail.mu_blind_five
  Trail.two_no
  Trail.four_see
  Trail.front_any
  Trail.one_letter
  Trail.opn
  Trail.opn_rule
  Trail.half_is_letter
  Trail.half
  Trail.open_half
  Trail.halfL
  Trail.half_nt
  Trail.half_dead
  Trail.half_good
  Trail.lost_never
  Trail.lost
  Trail.cnt₀
  Trail.countdown_loses
  Trail.base_front

/-- info: 'Trail.bury_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.bury_hits

/-- info: 'Trail.no_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.no_end

/-- info: 'Trail.reach' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.reach

/-- info: 'Trail.blind_letters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.blind_letters

/-- info: 'Trail.word_no_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.word_no_end

/-- info: 'Trail.blind_J' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.blind_J

/-- info: 'Trail.reach_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.reach_P

/-- info: 'Trail.blind_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.blind_P

/-- info: 'Trail.mu_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.mu_word

/-- info: 'Trail.open_half' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.open_half

/-- info: 'Trail.lost_never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.lost_never

/-- info: 'Trail.lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.lost

/-- info: 'Trail.countdown_loses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.countdown_loses

/-- info: 'Trail.one_seen' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.one_seen

/-- info: 'Trail.last_seen' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.last_seen

/-- info: 'Trail.tail_needed' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.tail_needed

/-- info: 'Trail.exchange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.exchange

/-- info: 'Trail.mu_blind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.mu_blind

/-- info: 'Trail.mu_blind_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.mu_blind_one

/-- info: 'Trail.mu_no_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.mu_no_end

/-- info: 'Trail.mu_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.mu_one

/-- info: 'Trail.zero_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.zero_mu

/-- info: 'Trail.bury_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.bury_two

/-- info: 'Trail.mu_blind_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.mu_blind_five

/-- info: 'Trail.four_see' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Trail.four_see

/-- info: 'Trail.first_seen' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.first_seen

/-- info: 'Trail.front_any' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.front_any

/-- info: 'Trail.one_letter' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.one_letter

/-- info: 'Trail.base_front' depends on axioms: [propext] -/
#guard_msgs in #print axioms Trail.base_front
/-- info: 'SelfWrite.round_visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.round_visit

/-- info: 'SelfWrite.seen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.seen

/-- info: 'SelfWrite.size_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SelfWrite.size_step

/-- info: 'SelfWrite.c_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms SelfWrite.c_normal
-- UNIV-P4-FEEDBACK §80, §81, after review: one term one stack, the loops settle, the tape never ends; two unknown entries
#audit_clean
  AddrStack.hdS_on
  AddrStack.hd_uniq
  AddrStack.spine
  AddrStack.spine_on
  AddrStack.K_inj
  AddrStack.nil_not
  AddrStack.half_inj
  AddrStack.rep_inj
  AddrStack.pure_tp
  AddrStack.pure_full
  AddrStack.shape
  AddrStack.reach
  AddrStack.incs_end
  AddrStack.never_ends
  AddrStack.tape_never_ends
  AddrStack.self_steered
  AddrStack.Chain
  AddrStack.chain
  AddrStack.chain_length
  AddrStack.back_zero
  AddrStack.settles
  NoLetter.count_holds_steering
  NoLetter.no_clean_state
  NoLetter.Asc
  NoLetter.ord_step
  NoLetter.ord_steps
  NoLetter.ord_closed
  NoLetter.ord_start
  NoLetter.ord_sharp

/-- info: 'AddrStack.rep_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms AddrStack.rep_inj

/-- info: 'AddrStack.tape_never_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.tape_never_ends

/-- info: 'AddrStack.self_steered' does not depend on any axioms -/
#guard_msgs in #print axioms AddrStack.self_steered

/-- info: 'AddrStack.back_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.back_zero

/-- info: 'AddrStack.settles' does not depend on any axioms -/
#guard_msgs in #print axioms AddrStack.settles

/-- info: 'AddrStack.incs_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddrStack.incs_end

/-- info: 'AddrStack.pure_full' does not depend on any axioms -/
#guard_msgs in #print axioms AddrStack.pure_full

/-- info: 'NoLetter.count_holds_steering' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoLetter.count_holds_steering

/-- info: 'NoLetter.no_clean_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoLetter.no_clean_state

/-- info: 'NoLetter.ord_steps' depends on axioms: [propext] -/
#guard_msgs in #print axioms NoLetter.ord_steps

/-- info: 'NoLetter.ord_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoLetter.ord_start

-- B1Spec (2026-12-21): interface of a genuinely coupled, doubling certificate (blueprint B1); no instance built
#audit_clean
  B1Spec.B1
  B1Spec.ph_all
  B1Spec.genuine
  B1Spec.not_degree1
  B1Spec.visible
  B1Spec.not_conserve

/-- info: 'B1Spec.genuine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms B1Spec.genuine

/-- info: 'B1Spec.not_degree1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms B1Spec.not_degree1

-- LayerShape (2026-12-21): law P (no closed argument behind a function part holding the marked variable) is kept by head runs; written one-hole layers are right-spine
#audit_clean
  LayerShape.hI
  LayerShape.hI_app
  LayerShape.noI_of_closed
  LayerShape.P
  LayerShape.hI_on_mono
  LayerShape.p_step
  LayerShape.p_hd
  LayerShape.OneHole
  LayerShape.RightSpine
  LayerShape.oneHole_hI
  LayerShape.p_sub
  LayerShape.right_spine
  LayerShape.layer_right_spine

/-- info: 'LayerShape.p_hd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LayerShape.p_hd

/-- info: 'LayerShape.layer_right_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LayerShape.layer_right_spine

-- TowerFreeze (2026-12-21): behind a non-tower guard the marked argument is never consumed; blueprint B1.1 block impossible
#audit_clean
  TowerFreeze.tower
  TowerFreeze.IsTower
  TowerFreeze.Anch
  TowerFreeze.anch_not_tower
  TowerFreeze.NoI
  TowerFreeze.Inv
  TowerFreeze.hI_args
  TowerFreeze.args_xsg
  TowerFreeze.tower_of_args
  TowerFreeze.tower_of_args1
  TowerFreeze.inv_step
  TowerFreeze.freeze
  TowerFreeze.M
  TowerFreeze.A11
  TowerFreeze.a11_no_tower
  TowerFreeze.b11_freeze
  TowerFreeze.no_b11
  TowerFreeze.b11_router
  TowerFreeze.no_b11_from_start
  TowerFreeze.no_b11_all

/-- info: 'TowerFreeze.freeze' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFreeze.freeze

/-- info: 'TowerFreeze.no_b11_from_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFreeze.no_b11_from_start

/-- info: 'TowerFreeze.no_b11_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFreeze.no_b11_all

-- StoredMaterial (2026-12-21): closed material behind variables is built from the stored item; blueprint B1.2 dies
#audit_clean
  StoredMaterial.VT
  StoredMaterial.IV
  StoredMaterial.hK
  StoredMaterial.J
  StoredMaterial.tb_app
  StoredMaterial.hK_app
  StoredMaterial.on_mono
  StoredMaterial.acbc_S
  StoredMaterial.hK_le_tb
  StoredMaterial.iv_step
  StoredMaterial.j_step
  StoredMaterial.ivj_hd
  StoredMaterial.no_b12
  StoredMaterial.closed_node
  StoredMaterial.closed_arg
  StoredMaterial.start_iv_j
  StoredMaterial.not_vt_b12
  StoredMaterial.no_b12_start
  StoredMaterial.j_step_or_break
  StoredMaterial.must_break
  StoredMaterial.target_not_j
  StoredMaterial.break_from_start

/-- info: 'StoredMaterial.ivj_hd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StoredMaterial.ivj_hd

/-- info: 'StoredMaterial.no_b12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StoredMaterial.no_b12

/-- info: 'StoredMaterial.no_b12_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StoredMaterial.no_b12_start

/-- info: 'StoredMaterial.must_break' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms StoredMaterial.must_break
-- NoSelfRebuild (2026-12-20): S46 Question 7 answered NO from S34's descent invariant (NoQuine.run) and Waldmann
#audit_clean
  NoSelfRebuild.occ_of_sub
  NoSelfRebuild.occ_eq_of_sz
  NoSelfRebuild.only_self
  NoSelfRebuild.Opaque
  NoSelfRebuild.inert_ok
  NoSelfRebuild.start_ok
  NoSelfRebuild.only_self_on
  NoSelfRebuild.pure_fm
  NoSelfRebuild.pure_mu
  NoSelfRebuild.pure_ba
  NoSelfRebuild.pure_mus
  NoSelfRebuild.pure_cb
  NoSelfRebuild.occ_ba
  NoSelfRebuild.occ_mu
  NoSelfRebuild.occ_mus
  NoSelfRebuild.occ_cb
  NoSelfRebuild.store_big
  NoSelfRebuild.no_self_rebuilder
  NoSelfRebuild.no_self_rebuilder_on
  NoSelfRebuild.no_fix
  NoSelfRebuild.sz_mem_on
  NoSelfRebuild.on_split
  NoSelfRebuild.not_occ_inert
  NoSelfRebuild.gone_one
  NoSelfRebuild.keep
  NoSelfRebuild.gone
  NoSelfRebuild.no_return

/-- info: 'NoSelfRebuild.only_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoSelfRebuild.only_self

/-- info: 'NoSelfRebuild.no_self_rebuilder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoSelfRebuild.no_self_rebuilder

/-- info: 'NoSelfRebuild.no_self_rebuilder_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoSelfRebuild.no_self_rebuilder_on

/-- info: 'NoSelfRebuild.no_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoSelfRebuild.no_fix

/-- info: 'NoSelfRebuild.gone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoSelfRebuild.gone

/-- info: 'NoSelfRebuild.no_return' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoSelfRebuild.no_return
-- LoopContract (UNIV-ROAD step 1): the reload loop up to behaviour, by sufficient contracts. PairC, StoreC (exposes u by a predicate), HoldC, the weaker HoldB / HoldW, WriteC (a program writes a holder; asked at one u and R; the letter fm y is one). Closure: rh q t H for any HoldW holder, nw a case. reload_of_holdB: 122 + 5k + 2i steps. HoldC, HoldB not necessary (reload_other, other_not_holdB, for all step counts); ss_hold: a holder other than hl. visit, zero, round; pass names the reloaded store. round_lq, zero_lq, pass_lq: the statements of ReloadBase.round, ReloadBase.zero, ReloadRun.pass. two_passes: pass twice on literal stores. endless_of_chain: conditional, no instance known.
#audit_clean
  LoopContract.Go
  LoopContract.Go.trans
  LoopContract.Go.refl
  LoopContract.Go.cast
  LoopContract.Go.two
  LoopContract.go_of
  LoopContract.PairC
  LoopContract.StoreC
  LoopContract.HoldC
  LoopContract.HoldB
  LoopContract.HoldW
  LoopContract.HoldW.b
  LoopContract.HoldC.w
  LoopContract.WriteC
  LoopContract.BaseC
  LoopContract.BaseC.write
  LoopContract.rh
  LoopContract.rq_rh
  LoopContract.nw_rh
  LoopContract.hl_hold
  LoopContract.ss_hold
  LoopContract.ss_wrap
  LoopContract.nn_go
  LoopContract.hl_holdW
  LoopContract.fm_write
  LoopContract.cb_base
  LoopContract.LetU
  LoopContract.letter_store
  LoopContract.base_store
  LoopContract.rd_go
  LoopContract.HoldW.pair
  LoopContract.PairC.hl
  LoopContract.rh_shell
  LoopContract.rr_holder
  LoopContract.PairC.rh
  LoopContract.PairC.nw
  LoopContract.rl_0
  LoopContract.rl_1
  LoopContract.rl_2
  LoopContract.rl_3
  LoopContract.rl_4
  LoopContract.reload_of_holdB
  LoopContract.reload_of_hold
  LoopContract.reload_lit
  LoopContract.reload_other
  LoopContract.other_not_holdB
  LoopContract.other_not_holdC
  LoopContract.PairC.down
  LoopContract.visit
  LoopContract.zero
  LoopContract.round
  LoopContract.Chain
  LoopContract.chain_mus
  LoopContract.front
  LoopContract.pass
  LoopContract.two_passes
  LoopContract.endless_inv LoopContract.endless_of_chain
  LoopContract.lq_pairC
  LoopContract.round_lq
  LoopContract.zero_lq
  LoopContract.pass_lq
  LoopContract.PairC.mk
  LoopContract.PairC.go
  LoopContract.PairC.first
  LoopContract.PairC.second

-- LazyHolder: the lazy holder y (nn u) R (y pure). On inert (K-headed) u, R: only y = S brings the visitor to the head (only_S); HoldC fails for every Y, k (no_lazy_holder, not_all); HoldB forces y = S and u = R (no_lazy_holdB, lazy_same). On firing data: lazy_cv (u = cv w meets HoldW, first side R), S_loop (at the loop u = J C V and reader, y = S fails HoldB). no_visitor, no_contact: with one opaque datum d for nn u the visitor never comes to the head. Open: y ≠ S with firing u, R.
#audit_clean
  LazyHolder.hdI
  LazyHolder.hdI_on
  LazyHolder.Ok
  LazyHolder.hdI_of_hdK
  LazyHolder.Ok.hdI
  LazyHolder.Ok.pure
  LazyHolder.Tch
  LazyHolder.Tch.ok
  LazyHolder.pure_hdK
  LazyHolder.Tch.not_pure
  LazyHolder.Two
  LazyHolder.split
  LazyHolder.Dead
  LazyHolder.dead_zero
  LazyHolder.dead_step
  LazyHolder.dead_K
  LazyHolder.dead_K_on
  LazyHolder.dead_S
  LazyHolder.dead_in
  LazyHolder.three
  LazyHolder.two_two
  LazyHolder.Bad
  LazyHolder.Bad.app
  LazyHolder.inert_two
  LazyHolder.Bad.dead
  LazyHolder.bad_two
  LazyHolder.after_R
  LazyHolder.u_two
  LazyHolder.u_one
  LazyHolder.nn_tch
  LazyHolder.nn_dead
  LazyHolder.only_S
  LazyHolder.no_lazy_holder
  LazyHolder.not_all
  LazyHolder.lazy_write
  LazyHolder.on_snoc
  LazyHolder.spine_append
  LazyHolder.same_or
  LazyHolder.S_items
  LazyHolder.no_lazy_holdB
  LazyHolder.lazy_same
  LazyHolder.lazy_cv
  LazyHolder.S_loop
  LazyHolder.no_contact
  LazyHolder.sh
  LazyHolder.sh_step
  LazyHolder.sh_steps
  LazyHolder.lf0
  LazyHolder.hv_sh
  LazyHolder.no_visitor
  LazyHolder.Ok.S
  LazyHolder.Ok.inert
  LazyHolder.Ok.app
  LazyHolder.Tch.base
  LazyHolder.Tch.app
  LazyHolder.Bad.inert
  LazyHolder.Bad.two
  LazyHolder.Bad.more

-- The ordering law: origins are non-decreasing along the spine (UNIV-ROAD step 2's negative track)
#audit_clean SpineOrder.NonDec.pw SpineOrder.whnfL_of_none SpineOrder.ro_stepL SpineOrder.Ordered_stepL
  SpineOrder.argsL_erase SpineOrder.spAux_eq SpineOrder.origins_eq SpineOrder.nd_spAux
  SpineOrder.NonDec_origins SpineOrder.Pw_origins SpineOrder.erase_stepL SpineOrder.erase_iterL
  SpineOrder.Ordered_iterL SpineOrder.erase_lift SpineOrder.ro_lift SpineOrder.Ordered_lift
  SpineOrder.erase_startFrom SpineOrder.erase_startL SpineOrder.Ordered_startFrom SpineOrder.Ordered_startL
  SpineOrder.iter_le SpineOrder.ordering_law_gen SpineOrder.ordering_law SpineOrder.ordering_law_hd
  SpineOrder.ordering_law_hd_last SpineOrder.erase_relab SpineOrder.stepL_relab SpineOrder.labels_stepL
  SpineOrder.labels_iterL SpineOrder.argsT_spine SpineOrder.origins_length SpineOrder.stateL_erase
  SpineOrder.ordering_law_state

-- The cost law: why the zero branch's visitor never picks the released router (UNIV-ROAD step 2)
#audit_clean Cost.escape_routes Cost.t3_deposits Cost.cv_spine Necessity.zero_not_after Necessity.router_origins Necessity.alpha_item_first Necessity.le_after Cost.seed_picks

-- The adjacency lemma: no two adjacent spine items are the same bare argument
-- (UNIV-STEP2-LOG entries 92, 96, 108: the bounded searches those entries report, proved)
#audit_clean BareAdjacency.stepA_ap BareAdjacency.stepA_redex BareAdjacency.ro_stepA
  BareAdjacency.Inv.lf BareAdjacency.Inv.atm BareAdjacency.Inv.ap
  BareAdjacency.Inv_stepA BareAdjacency.Inv_iterA BareAdjacency.argsA_erase
  BareAdjacency.AdjOk.nil BareAdjacency.AdjOk.one BareAdjacency.AdjOk.cons
  BareAdjacency.AdjOk.tail BareAdjacency.adjOk_argsA BareAdjacency.AdjOk_items
  BareAdjacency.liftA_ne_atm BareAdjacency.erase_liftA BareAdjacency.ro_liftA
  BareAdjacency.Inv_liftA BareAdjacency.Inv_appAtoms BareAdjacency.Inv_startA
  BareAdjacency.erase_appAtoms BareAdjacency.erase_startA
  BareAdjacency.Nb.here BareAdjacency.Nb.there BareAdjacency.Nb.of_append
  BareAdjacency.Nb.mem_left BareAdjacency.Nb.mem_right BareAdjacency.nb_map
  BareAdjacency.adjOk_nb BareAdjacency.step?_app BareAdjacency.hdAtom_of_hdS
  BareAdjacency.erase_stepA BareAdjacency.run_states
  BareAdjacency.no_origin_i_before_atom BareAdjacency.no_adjacent_same_atom
  BareAdjacency.adjacency_law_hd BareAdjacency.items_are_spine
  BareAdjacency.kFree_liftA BareAdjacency.kFree_appAtoms BareAdjacency.kFree_startA
  BareAdjacency.kFree_stepA BareAdjacency.kFree_iterA BareAdjacency.kFree_mem_argsA
  BareAdjacency.erase_ne_K BareAdjacency.erase_eq_atom BareAdjacency.hdK_of_hdAtom
  BareAdjacency.no_adjacent_same_arg_spine BareAdjacency.adjacency_lemma
  BareAdjacency.stepA_relab BareAdjacency.labels_stepA BareAdjacency.labels_iterA
  BareAdjacency.atomK_shape BareAdjacency.tally_inj BareAdjacency.atomK_inj
  BareAdjacency.exC_pureS BareAdjacency.ex_hd BareAdjacency.ex_adjacency

/-- info: 'BareAdjacency.Inv_stepA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareAdjacency.Inv_stepA

/-- info: 'BareAdjacency.no_origin_i_before_atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareAdjacency.no_origin_i_before_atom

/-- info: 'BareAdjacency.no_adjacent_same_atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareAdjacency.no_adjacent_same_atom

/-- info: 'BareAdjacency.adjacency_law_hd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareAdjacency.adjacency_law_hd

/-- info: 'BareAdjacency.adjacency_lemma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareAdjacency.adjacency_lemma

/-- info: 'BareAdjacency.ex_adjacency' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms BareAdjacency.ex_adjacency

-- Independent Step 2 endless data-dependent pure-S reload machine (kiri)
#audit_clean Step2Reload.c_zero_pure Step2Reload.d_pure Step2Reload.start_pure
  Step2Reload.mk_wp_rule Step2Reload.c_zero_step Step2Reload.c_zero_rule
  Step2Reload.hl_wp Step2Reload.vk_wp Step2Reload.rr_wp Step2Reload.nw_wp
  Step2Reload.tb_new_zv Step2Reload.tb_new_wp Step2Reload.a1_rule
  Step2Reload.full_pass Step2Reload.k_passes Step2Reload.endless

-- `reload_o` was cited by S49 and sat outside the gate until 2026-12-23, contrary to this project's
-- rule that every result goes behind `#audit_clean`.  Found by an adversarial review of that paper.
#audit_clean Step2Reload.reload_o

/-- info: 'Step2Reload.reload_o' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Reload.reload_o

/-- info: 'Step2Reload.c_zero_pure' depends on axioms: [propext] -/
#guard_msgs in #print axioms Step2Reload.c_zero_pure

/-- info: 'Step2Reload.start_pure' does not depend on any axioms -/
#guard_msgs in #print axioms Step2Reload.start_pure

/-- info: 'Step2Reload.full_pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Reload.full_pass

/-- info: 'Step2Reload.k_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Reload.k_passes

/-- info: 'Step2Reload.endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Reload.endless

-- Pure-S inert-data obstruction theorems 1, A, B, C, D, E (kiri)
#audit_clean PureSObstructions.sat_B_preserved_P PureSObstructions.sat_B_preserved
  PureSObstructions.sat_B_no_bare_arg PureSObstructions.sat_B_no_apply_V
  PureSObstructions.tag_first_S PureSObstructions.tag_first_SS
  PureSObstructions.tag_first_unique_a PureSObstructions.tag_first_unique_b
  PureSObstructions.tag_first_unique PureSObstructions.inert_pair_classification
  PureSObstructions.no_distinct_inert_pair PureSObstructions.no_two_ignorer_app
  PureSObstructions.hd_succ_not_atom PureSObstructions.hd_succ_not_one_arg_atom
  PureSObstructions.hd_succ_two_arg_atom PureSObstructions.three_any_tail_free
  PureSObstructions.no_two_branch_m2_SS PureSObstructions.no_two_branch_m3
  PureSObstructions.three_channel_hl_obstruction

/-- info: 'PureSObstructions.sat_B_preserved_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSObstructions.sat_B_preserved_P

/-- info: 'PureSObstructions.tag_first_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSObstructions.tag_first_unique

/-- info: 'PureSObstructions.inert_pair_classification' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSObstructions.inert_pair_classification

/-- info: 'PureSObstructions.no_two_ignorer_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSObstructions.no_two_ignorer_app

/-- info: 'PureSObstructions.no_two_branch_m2_SS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSObstructions.no_two_branch_m2_SS

/-- info: 'PureSObstructions.no_two_branch_m3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSObstructions.no_two_branch_m3

/-- info: 'PureSObstructions.three_channel_hl_obstruction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PureSObstructions.three_channel_hl_obstruction

-- No two adjacent copies of a deposited firing packet (the entry-91 escape's own object)
#audit_clean VisitorAdjacency.IsPre.base VisitorAdjacency.IsPre.step
  VisitorAdjacency.IsPre.of_ap VisitorAdjacency.szL_pos VisitorAdjacency.IsPre.szL_lt
  VisitorAdjacency.IsPre.irrefl VisitorAdjacency.IsPre.hdOrigin_eq
  VisitorAdjacency.Good.lf VisitorAdjacency.Good.ap VisitorAdjacency.Good.ordered
  VisitorAdjacency.Good_stepL VisitorAdjacency.Good_iterL
  VisitorAdjacency.AdjOk.nil VisitorAdjacency.AdjOk.one VisitorAdjacency.AdjOk.cons
  VisitorAdjacency.AdjOk.tail VisitorAdjacency.adjOk_argsL VisitorAdjacency.AdjOk_items
  VisitorAdjacency.adjOk_nb VisitorAdjacency.nothing_from_P_before_copy
  VisitorAdjacency.no_adjacent_copies_nb VisitorAdjacency.no_adjacent_copies
  VisitorAdjacency.adjOk_no_second_copy VisitorAdjacency.adjOk_at_most_one_copy
  VisitorAdjacency.at_most_one_copy
  VisitorAdjacency.erase_labP VisitorAdjacency.hdOrigin_lift VisitorAdjacency.hdOrigin_labP
  VisitorAdjacency.ro_labP_le VisitorAdjacency.ro_labP_pos
  VisitorAdjacency.Good_lift VisitorAdjacency.Good_labP
  VisitorAdjacency.erase_startV VisitorAdjacency.Good_startV
  VisitorAdjacency.items_are_spine VisitorAdjacency.deposit_states
  VisitorAdjacency.no_two_adjacent_visitors VisitorAdjacency.loop_deposit
  VisitorAdjacency.visitor_adjacency_spine
  VisitorAdjacency.ex_state VisitorAdjacency.ex_erase VisitorAdjacency.ex_lemma_applies
  VisitorAdjacency.ex_hard_not_good
  VisitorAdjacency.ex_term_sentence_fails

/-- info: 'VisitorAdjacency.Good_stepL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VisitorAdjacency.Good_stepL

/-- info: 'VisitorAdjacency.nothing_from_P_before_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VisitorAdjacency.nothing_from_P_before_copy

/-- info: 'VisitorAdjacency.no_adjacent_copies_nb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VisitorAdjacency.no_adjacent_copies_nb

/-- info: 'VisitorAdjacency.at_most_one_copy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VisitorAdjacency.at_most_one_copy

/-- info: 'VisitorAdjacency.ex_hard_not_good' does not depend on any axioms -/
#guard_msgs in #print axioms VisitorAdjacency.ex_hard_not_good

/-- info: 'VisitorAdjacency.no_two_adjacent_visitors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VisitorAdjacency.no_two_adjacent_visitors

/-- info: 'VisitorAdjacency.loop_deposit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VisitorAdjacency.loop_deposit

/-- info: 'VisitorAdjacency.visitor_adjacency_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms VisitorAdjacency.visitor_adjacency_spine

/-- info: 'VisitorAdjacency.ex_term_sentence_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms VisitorAdjacency.ex_term_sentence_fails

-- The escape shape is unreachable for a copy of the visitor's own router (and routing does NOT
-- require the escape shape: `routing_without_escape`)
#audit_clean RouterEscape.Sub.refl RouterEscape.Sub.left RouterEscape.Sub.right
  RouterEscape.Sub_appL
  RouterEscape.W.lf RouterEscape.W.ap RouterEscape.W_sub RouterEscape.W_stepL RouterEscape.W_iterL
  RouterEscape.parent_of_copy RouterEscape.never_leaf_before_copy
  RouterEscape.erase_labW RouterEscape.erase_labX RouterEscape.erase_startR
  RouterEscape.hdOrigin_lift RouterEscape.hdOrigin_labW RouterEscape.hdOrigin_labX
  RouterEscape.hdOrigin_cell RouterEscape.Q1_not_leaf RouterEscape.off_packet
  RouterEscape.W_lift RouterEscape.lift_off RouterEscape.W_lift'
  RouterEscape.W_labW RouterEscape.W_labX RouterEscape.W_startR
  RouterEscape.startR_run RouterEscape.W_state
  RouterEscape.copy_under_T3 RouterEscape.copy_parent_erases
  RouterEscape.no_leaf_before_router RouterEscape.no_escape_state
  RouterEscape.sl_appL RouterEscape.copy_item_index_one RouterEscape.copy_item_index_one_run
  RouterEscape.copy_becomes_item
  RouterEscape.w_pure RouterEscape.nn_w_pure
  RouterEscape.diagonal_escapes RouterEscape.diagonal_closed_pure
  RouterEscape.ex_escape_erase RouterEscape.ex_escape_not_W
  RouterEscape.erase_eq_S RouterEscape.no_escape_term_of_reflection
  RouterEscape.routing_without_escape RouterEscape.routing_without_escape_pure
  RouterEscape.appL_app RouterEscape.spine_decomp RouterEscape.item_shape
  RouterEscape.copy_index_one_items
  RouterEscape.gap_erases RouterEscape.gap_is_W
  RouterEscape.spL_acc RouterEscape.spL_app RouterEscape.spL_on
  RouterEscape.zero_route_no_escape RouterEscape.nec_outside_false
  RouterEscape.run_never_escapes

/-- info: 'RouterEscape.W_stepL' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterEscape.W_stepL

/-- info: 'RouterEscape.W_startR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterEscape.W_startR

/-- info: 'RouterEscape.parent_of_copy' does not depend on any axioms -/
#guard_msgs in #print axioms RouterEscape.parent_of_copy

/-- info: 'RouterEscape.no_escape_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterEscape.no_escape_state

/-- info: 'RouterEscape.copy_item_index_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterEscape.copy_item_index_one

/-- info: 'RouterEscape.copy_becomes_item' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterEscape.copy_becomes_item

/-- info: 'RouterEscape.diagonal_escapes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterEscape.diagonal_escapes

/-- info: 'RouterEscape.routing_without_escape' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterEscape.routing_without_escape

/-- info: 'RouterEscape.run_never_escapes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterEscape.run_never_escapes

/-- info: 'RouterEscape.nec_outside_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterEscape.nec_outside_false

/-- info: 'RouterEscape.copy_index_one_items' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterEscape.copy_index_one_items

/-- info: 'RouterEscape.gap_is_W' does not depend on any axioms -/
#guard_msgs in #print axioms RouterEscape.gap_is_W

-- The head case of the router obstruction is FALSE: the copy of the visitor's router CAN head a
-- spine, the router shape `w R ⬝ cv v` is a reachable state, and the run reaches the reader.
-- (Not a counterexample to `Cost.CostLaw`: `hostI` is not `PureS`, and `Cost.Route`'s `Hd` never
-- leaves the `S` heads -- `no_hd_two`.)  Plus the two promoted scratch router facts.
#audit_clean RouterHead.W_head_allowed RouterHead.W_router_shape
  RouterHead.copy_heads_state RouterHead.copy_heads_sub RouterHead.head_case_false
  RouterHead.router_shape_reachable RouterHead.still_no_escape_state
  RouterHead.w_routes RouterHead.reaches_reader
  RouterHead.hdS_second RouterHead.head_not_S RouterHead.no_hd_two
  RouterHead.argsT_on RouterHead.Hd_zero RouterHead.Hd_one RouterHead.not_route_hostI
  RouterHead.zz_reader RouterHead.hh_reader RouterHead.np_second

/-- info: 'RouterHead.copy_heads_state' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterHead.copy_heads_state

/-- info: 'RouterHead.head_case_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterHead.head_case_false

/-- info: 'RouterHead.router_shape_reachable' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterHead.router_shape_reachable

/-- info: 'RouterHead.W_router_shape' does not depend on any axioms -/
#guard_msgs in #print axioms RouterHead.W_router_shape

/-- info: 'RouterHead.still_no_escape_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterHead.still_no_escape_state

/-- info: 'RouterHead.w_routes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterHead.w_routes

/-- info: 'RouterHead.reaches_reader' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterHead.reaches_reader

/-- info: 'RouterHead.no_hd_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterHead.no_hd_two

/-- info: 'RouterHead.not_route_hostI' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterHead.not_route_hostI

/-- info: 'RouterHead.zz_reader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterHead.zz_reader

/-- info: 'RouterHead.np_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterHead.np_second

-- The router's FIRST ARGUMENT.  The lemma itself (`FirstArg`, `FirstArgT`) is NAMED, not proved.
-- What is proved: the OCCURRENCE form is false for the closed pure-S host `T3 ⬝ S`, which really
-- does apply the deposit to the loop's visitor (`deposit_on_visitor`, `copy_on_visitor`,
-- `occurrence_form_false`); the mechanism is the pair's ORDER, the router being handed over as the
-- first half and a `cv`-term picking the second (`deposit_hands_pair`, `pair_picks_second`,
-- `bypassed`); and the head form reduces to item 0 alone (`head_prefix_source` with
-- `spine_transition`), both boundaries being closed (`wcv_not_long_prefix`,
-- `copy_not_under_bare_S`) while the inductive clause fails -- item 0 does acquire the weaker
-- prefix `w R`, so the copy heads the state with the visitor NOT first (`copy_heads_host0`,
-- `visitor_not_first_host0`).
#audit_clean RouterFirstArg.host0_pure
  RouterFirstArg.deposit_on_visitor RouterFirstArg.deposit_on_visitor_items
  RouterFirstArg.copy_on_visitor RouterFirstArg.copy_on_visitor_sub
  RouterFirstArg.occurrence_form_false RouterFirstArg.still_no_escape_state
  RouterFirstArg.deposit_hands_pair RouterFirstArg.pair_picks_second RouterFirstArg.bypassed
  RouterFirstArg.hdPre_refl RouterFirstArg.hdPre_snoc RouterFirstArg.hdPre_of_app
  RouterFirstArg.hdPre_app RouterFirstArg.hdPre_cons RouterFirstArg.on_eq_S
  RouterFirstArg.hdPre_S RouterFirstArg.hdPre_on
  RouterFirstArg.argsT_snoc RouterFirstArg.step_leading RouterFirstArg.spine_transition
  RouterFirstArg.head_prefix_source RouterFirstArg.wcv_not_long_prefix
  RouterFirstArg.copy_not_under_bare_S
  RouterFirstArg.copy_heads_host0 RouterFirstArg.visitor_not_first_host0

/-- info: 'RouterFirstArg.host0_pure' does not depend on any axioms -/
#guard_msgs in #print axioms RouterFirstArg.host0_pure

/-- info: 'RouterFirstArg.deposit_on_visitor' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.deposit_on_visitor

/-- info: 'RouterFirstArg.copy_on_visitor' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.copy_on_visitor

/-- info: 'RouterFirstArg.occurrence_form_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.occurrence_form_false

/-- info: 'RouterFirstArg.deposit_hands_pair' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.deposit_hands_pair

/-- info: 'RouterFirstArg.pair_picks_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterFirstArg.pair_picks_second

/-- info: 'RouterFirstArg.bypassed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterFirstArg.bypassed

/-- info: 'RouterFirstArg.spine_transition' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.spine_transition

/-- info: 'RouterFirstArg.head_prefix_source' does not depend on any axioms -/
#guard_msgs in #print axioms RouterFirstArg.head_prefix_source

/-- info: 'RouterFirstArg.wcv_not_long_prefix' does not depend on any axioms -/
#guard_msgs in #print axioms RouterFirstArg.wcv_not_long_prefix

/-- info: 'RouterFirstArg.copy_not_under_bare_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterFirstArg.copy_not_under_bare_S

/-- info: 'RouterFirstArg.copy_heads_host0' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.copy_heads_host0

/-- info: 'RouterFirstArg.visitor_not_first_host0' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.visitor_not_first_host0

-- and the reduction stated ON THE RUN: every `S`-headed state with three or more items steps to the
-- analysed shape (`on_hdLeaf_argsT`, `step_decomp`), so the case analysis applies to the run
-- (`head_prefix_step`) and leaves exactly two disjuncts for `w R ⬝ cv v` (`wcv_head_step`).
#audit_clean RouterFirstArg.on_hdLeaf_argsT RouterFirstArg.step_decomp
  RouterFirstArg.head_prefix_step RouterFirstArg.wcv_head_step

/-- info: 'RouterFirstArg.step_decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterFirstArg.step_decomp

/-- info: 'RouterFirstArg.head_prefix_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterFirstArg.head_prefix_step

/-- info: 'RouterFirstArg.wcv_head_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterFirstArg.wcv_head_step

-- and `FirstArgT` is not vacuous: `RouterHead.router_shape_reachable` refutes it for `hostI`.
#audit_clean RouterFirstArg.not_firstArgT_hostI

/-- info: 'RouterFirstArg.not_firstArgT_hostI' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.not_firstArgT_hostI

-- and `FirstArgT` -- the `Term` form, strictly stronger than the copy form `FirstArg` -- is FALSE
-- for a CLOSED PURE-S host, by RouterEscape's own diagonal at k = 0: `α := w S`, `R := S`,
-- `v := w S` puts the target shape in the start term.  So the class form of `FirstArgT` is refuted
-- outright and only the copy form `FirstArg` stays open (Wizard, 2026-12-23).
#audit_clean RouterFirstArg.not_firstArgT_diag RouterFirstArg.firstArgT_class_false

/-- info: 'RouterFirstArg.not_firstArgT_diag' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.not_firstArgT_diag

/-- info: 'RouterFirstArg.firstArgT_class_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.firstArgT_class_false

-- ### The faithful restatement of the route predicate (2026-12-23, kahuna's ruling)
-- `Cost.Route` is kept unchanged; `Cost.RouteF` replaces `Hd` with plain `iter` and restricts the
-- reader and visitor to pairs not built from the host (`Cost.Fresh`).  `costLaw_of_costLawF` shows
-- the new law is STRONGER, so nothing built on `CostLaw` is lost.  `diag_not_fresh` records that the
-- diagonal which refuted three statements on this line is excluded by construction, and
-- `routeF_not_route_hostI` is the case for the change: one host, routing in the intended sense,
-- accepted by `RouteF` and rejected by `Route`.
#audit_clean Cost.routeF_of_route Cost.costLaw_of_costLawF Cost.diag_not_fresh
#audit_clean RouterFirstArg.routeF_hostI RouterFirstArg.routeF_not_route_hostI

/-- info: 'Cost.costLaw_of_costLawF' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cost.costLaw_of_costLawF

/-- info: 'Cost.diag_not_fresh' does not depend on any axioms -/
#guard_msgs in #print axioms Cost.diag_not_fresh

/-- info: 'RouterFirstArg.routeF_not_route_hostI' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterFirstArg.routeF_not_route_hostI

-- ### Provenance: freshness is free, and the third flaw in the law (2026-12-23)
-- `fresh_of_not_pureS`: a reader and visitor with any K or I in them are fresh for EVERY closed
-- pure-S host, since PureS admits only S and application and so every subterm of a pure-S term is
-- pure S.  That makes `Cost.Fresh` free to satisfy -- and `costLawF_of_one_pair` shows the cost:
-- `¬ Cost.RouteF α` asks for ONE failing pair, so the whole law follows from blocking `(K, K)`.
-- The 2026-12-23 restatement fixed `Hd` and the diagonal and left the quantifier alone.
#audit_clean RouterProvenance.pureS_of_sub RouterProvenance.pureS_of_w RouterProvenance.pureS_of_cv
#audit_clean RouterProvenance.fresh_of_not_pureS RouterProvenance.fresh_K
#audit_clean RouterProvenance.costLawF_of_one_pair

-- And the universally-quantified repair `CostLawG` is FALSE, in one step, at `α := S ⬝ S` with
-- `R := S`, `v := K`: the pair is fresh, and `S ⬝ S ⬝ cv (w S) ⬝ cv K` is just S with three
-- arguments, so it becomes `on (S ⬝ cv K) [cv (w S) ⬝ cv K]` with nothing peeled.  FOURTH statement
-- on this line killed by a degenerate instantiation.  Non-occurrence is not opacity.
#audit_clean RouterProvenance.not_sub_wS RouterProvenance.not_sub_cvK RouterProvenance.fresh_SS
#audit_clean RouterProvenance.ss_reaches RouterProvenance.costLawG_false

-- `CostLawH` quantifies over NON-PURE pairs instead, which by `fresh_of_not_pureS` strengthens
-- `Cost.Fresh` and excludes the bare-S reader that killed `CostLawG`.
#audit_clean RouterProvenance.costLawF_of_costLawH RouterProvenance.costLaw_of_costLawH

/-- info: 'RouterProvenance.fresh_of_not_pureS' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.fresh_of_not_pureS

/-- info: 'RouterProvenance.costLawG_false' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.costLawG_false

/-- info: 'RouterProvenance.costLaw_of_costLawH' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.costLaw_of_costLawH

-- And the Term-level provenance invariant does NOT get off the ground, for a structural reason.
-- `Guarded R v t` ("every non-pure subterm descends from the packet") IS preserved -- `guarded_app`
-- is the whole step induction -- but the START fails it: an arbitrary non-pure R has non-pure proper
-- subterms of its own, guarded by nothing (`guarded_fails_at_start`, R := S ⬝ K).  It holds exactly
-- when R has no proper non-pure subterm, i.e. R is the bare K or I (`guarded_K`) -- and there the
-- statement stops being about routers.  Opacity wants the reader atomic; faithfulness wants it to be
-- a reader; Term has no atoms.  That is the common cause of all four failed statements on this line,
-- and it says the classification must be carried in the LABELLED calculus, where `lift o` already
-- tags each leaf with its origin.
#audit_clean RouterProvenance.sub_app_inv RouterProvenance.guarded_pureS RouterProvenance.guarded_app
#audit_clean RouterProvenance.guarded_fails_at_start RouterProvenance.guarded_K

/-- info: 'RouterProvenance.guarded_app' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.guarded_app

/-- info: 'RouterProvenance.guarded_fails_at_start' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.guarded_fails_at_start

-- ### The labelled provenance engine, which DOES start (2026-12-23)
-- Labels ride on leaves instead of being inferred from shape, so "descends from the packet" needs no
-- atom and no non-occurrence hypothesis.  `origIn_stepL` is the engine (stepL never invents an
-- origin; every clause only rearranges existing subterms), `origIn_startR4` is the start case that
-- `guarded_fails_at_start` shows is unreachable at the Term level, and `erase_startR4` is the join
-- back to Term, written before anything rests on it.  `labW4` gives R the fresh origin 4;
-- `RouterEscape.labW` puts R at 1, the wrapper's own origin, so it cannot trace the reader.
#audit_clean RouterProvenance.origIn_mono RouterProvenance.origIn_lift RouterProvenance.origIn_disjoint
#audit_clean RouterProvenance.origIn_stepL RouterProvenance.origIn_iterL
#audit_clean RouterProvenance.erase_startR4 RouterProvenance.origIn_startR4
#audit_clean RouterProvenance.run_origins RouterProvenance.host_origin RouterProvenance.reader_origin
#audit_clean RouterProvenance.origIn_sub RouterProvenance.host_cannot_forge_reader
#audit_clean RouterProvenance.host_ne_reader

/-- info: 'RouterProvenance.origIn_stepL' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.origIn_stepL

/-- info: 'RouterProvenance.erase_startR4' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.erase_startR4

/-- info: 'RouterProvenance.host_cannot_forge_reader' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterProvenance.host_cannot_forge_reader

-- ### The peeling event and its base case (2026-12-23)
-- The event the classification enumerates is reader material applied to NON-reader material: a node
-- A ⬝ B with every leaf of A at origin 4 and some leaf of B elsewhere.  `NoApp4` is its absence, and
-- `noApp4_startR4` is the base case -- the START PEELS NOTHING, because R occurs there only as the
-- ARGUMENT of S ⬝ S ⬝ R, inside each copy of zz R, and never in function position.  So the run's
-- first violation is created by a step, and that step is the peeling.
#audit_clean RouterProvenance.not_origIn4_lf RouterProvenance.not_origIn4_lift
#audit_clean RouterProvenance.not_origIn4_ap RouterProvenance.noApp4_ap_of_not4
#audit_clean RouterProvenance.noApp4_ap_of_both RouterProvenance.noApp4_lift
#audit_clean RouterProvenance.noApp4_labZZ4 RouterProvenance.noApp4_labHH4
#audit_clean RouterProvenance.noApp4_labW4 RouterProvenance.noApp4_labX4
#audit_clean RouterProvenance.noApp4_startR4

/-- info: 'RouterProvenance.noApp4_startR4' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.noApp4_startR4

/-- info: 'RouterProvenance.not_origIn4_lift' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.not_origIn4_lift

-- ### Which clause peels: only S, and only one way (2026-12-23)
-- stepL has three firing clauses and the two that DISCARD cannot peel: the I-clause returns the
-- argument and the K-clause a subterm of the function, both already free of peelings.  Only the
-- S-clause builds new nodes, and `peel_from_S` says a peeling built there is reader material from the
-- y- or z-slot meeting the argument.  `S ⬝ S ⬝ R ⬝ A →¹ S ⬝ A ⬝ (R ⬝ A)` is that event with R in the
-- z-slot -- zz R's own redex, one of INTERFACES.md's four shapes (zz R ⬝ A, 8 steps).  All three names
-- are axiom-FREE; `decOrigIn4` keeps the case splits out of Classical.choice.
#audit_clean RouterProvenance.noApp4_of_I RouterProvenance.noApp4_of_K RouterProvenance.peel_from_S

/-- info: 'RouterProvenance.peel_from_S' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.peel_from_S

-- ### The classification over a run (2026-12-23)
-- `node_peels`/`target_peels`: the target node has reader material on the left and the loop's visitor
-- (origin 2) on the right, so reaching the reader applied to the visitor IS a peeling, and NoApp4 is
-- hereditary.  `first_peel`: a run that ends peeled has a FIRST peeling step (decNoApp4 keeps the
-- minimality argument out of Classical.choice).  `reader_forces_peel` assembles base case, bridge and
-- minimality: reaching `R ⬝ cv v` forces a STRICTLY EARLIER step that first exposes the reader, and
-- `peel_from_S` says that step fires an S-redex with reader material in its y- or z-slot.
-- WHAT IT DOES NOT DO: name WHICH of INTERFACES.md's four shapes.  It localises the peeling to one
-- step and one clause; enumerating how R arrives in a y- or z-slot is still open.
#audit_clean RouterProvenance.noApp4_sub RouterProvenance.node_peels RouterProvenance.target_peels
#audit_clean RouterProvenance.start_lacks_target RouterProvenance.first_peel
#audit_clean RouterProvenance.reader_forces_peel

/-- info: 'RouterProvenance.node_peels' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.node_peels

/-- info: 'RouterProvenance.reader_forces_peel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterProvenance.reader_forces_peel

-- ### Naming the z-slot case: it is zz R's own redex (2026-12-23)
-- `peel_from_S` leaves two slots open; this pins the z-slot one to a NAMED shape, the first of the
-- four pinned down rather than listed.  In the start R occurs only as the z-slot of S ⬝ S ⬝ R inside
-- each copy of zz R.  `zz_peels` fires that redex, `zz_peels_to_target` shows that against the loop's
-- visitor it produces the goal's target node verbatim, and `erase_zz_inner` is the join: the redex
-- erases to S ⬝ S ⬝ R ⬝ A, the body of Cost.zz R -- INTERFACES.md's 8-step shape.  So the z-slot case
-- is that shape and not some fifth thing.  The y-slot case is still open.
#audit_clean RouterProvenance.labZZ4_eq RouterProvenance.zz_peels RouterProvenance.zz_peels_to_target
#audit_clean RouterProvenance.zz_reduct_peels RouterProvenance.erase_zz_inner RouterProvenance.zz_body

/-- info: 'RouterProvenance.zz_peels_to_target' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.zz_peels_to_target

/-- info: 'RouterProvenance.zz_reduct_peels' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.zz_reduct_peels

-- ### The leaf-application invariant, start case (2026-12-23)
-- §14's y-slot argument needs one more predicate: no node applies a NON-READER LEAF to reader
-- material, which is the node `.ap (.lf .cS o) (lift 4 R)` that the y-slot redex requires.
-- `noLeafApp4_startR4` shows the start has none, and `start_clean` is the full base case.
-- The qualification "non-reader" is load-bearing: inside `lift 4 R` itself a leaf IS applied to
-- reader material whenever R is an application (R = S ⬝ S gives `.ap (.lf .cS 4) (.lf .cS 4)`), and
-- the origin on the leaf is what tells those apart.  PRESERVATION IS NOT PROVED: it needs the reader
-- never to be a bare spine item, for which the spine machinery is not built here.
#audit_clean RouterProvenance.noLeafApp4_ap_of_ap RouterProvenance.noLeafApp4_ap_of_not4
#audit_clean RouterProvenance.noLeafApp4_lift RouterProvenance.noLeafApp4_zz_inner
#audit_clean RouterProvenance.noLeafApp4_labZZ4 RouterProvenance.noLeafApp4_labHH4
#audit_clean RouterProvenance.noLeafApp4_labW4 RouterProvenance.noLeafApp4_labX4
#audit_clean RouterProvenance.noLeafApp4_startR4 RouterProvenance.start_clean
#audit_clean RouterProvenance.not_origIn4_labZZ4 RouterProvenance.not_origIn4_labHH4
#audit_clean RouterProvenance.not_origIn4_labW4 RouterProvenance.not_origIn4_labX4

/-- info: 'RouterProvenance.noLeafApp4_startR4' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.noLeafApp4_startR4

-- ### The y-slot is excluded; the peeling is the z-slot case (2026-12-23)
-- `no_y_slot`: the y-slot redex contains the node `.ap (.lf .cS o) y` with y reader material, which is
-- exactly what NoLeafApp4 forbids -- so no spine indices are needed for the conditional form.
-- `peel_is_z_slot`: given BOTH invariants at the peeling state, peel_from_S's disjunction collapses to
-- ONE case, reader material in the z-slot with a non-reader argument -- the shape S ⬝ y ⬝ R ⬝ A, which
-- §13 identifies as zz R's redex.  The head leaf's own origin needs no hypothesis: if it were 4 the
-- whole redex is reader material and nothing it builds is a peeling.  Both AXIOM-FREE.
-- WHAT IS STILL CONDITIONAL: NoLeafApp4 is proved only at the START, not preserved.
#audit_clean RouterProvenance.no_y_slot RouterProvenance.peel_is_z_slot

/-- info: 'RouterProvenance.peel_is_z_slot' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.peel_is_z_slot

-- ### Wrapped: the invariant that IS preserved, and the unconditional classification (2026-12-23)
-- Preservation of NoLeafApp4 alone is FALSE (a reduct can be a non-reader leaf: `.ap (.lf .cI 1)
-- (.lf .cS 1)` reduces to `.lf .cS 1`).  `Wrapped` is the fix: reader material appears as an argument
-- only under zzPrefix = S ⬝ S, or inside the reader itself.  All three alternatives are load-bearing;
-- the third covers nodes INTERNAL to the reader, since `lift 4 (S ⬝ S)` applies a leaf to reader
-- material.  Preservation turns on one syntactic fact: a saturated S-redex's function is
-- `.ap (.ap (.lf .cS o) y) z`, structurally NOT zzPrefix, and in the recursive case f reduces while
-- zzPrefix does not (`stepL_zzPrefix`).
-- `run_noLeafApp4` then discharges §16's hypothesis at EVERY state, making `peel_z_slot_of_run`
-- unconditional in α, R, v and j.  CAVEAT, recorded in the docstring: it covers a peeling that fires
-- the redex AT THE HEAD; a peeling created deeper in the head spine is not excluded.
#audit_clean RouterProvenance.stepL_zzPrefix RouterProvenance.zz_inner_eq
#audit_clean RouterProvenance.wrapped_stepL RouterProvenance.wrapped_iterL
#audit_clean RouterProvenance.noLeafApp4_of_wrapped RouterProvenance.wrapped_lift
#audit_clean RouterProvenance.wrapped_zz_inner RouterProvenance.wrapped_labZZ4
#audit_clean RouterProvenance.wrapped_labHH4 RouterProvenance.wrapped_labW4
#audit_clean RouterProvenance.wrapped_labX4 RouterProvenance.wrapped_startR4
#audit_clean RouterProvenance.run_noLeafApp4 RouterProvenance.reader_forces_clean_peel
#audit_clean RouterProvenance.peel_z_slot_of_run

/-- info: 'RouterProvenance.wrapped_stepL' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.wrapped_stepL

/-- info: 'RouterProvenance.peel_z_slot_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RouterProvenance.peel_z_slot_of_run

-- ### A step cannot manufacture reader material (2026-12-23)
-- The NAIVE form is false: R = K ⬝ S makes `lift 4 R` equal `.ap (.lf .cK 4) (.lf .cS 4)`, so
-- `.ap (lift 4 R) (.lf .cS 0)` steps to `.lf .cS 4` -- non-reader material becoming reader material.
-- But that state is ITSELF a peeling, so under BOTH invariants the case cannot arise, which is why
-- `not_origIn4_stepL` takes NoApp4 and NoLeafApp4.  `recursive_clause_no_top_peel` is the consequence
-- that was missing: the recursive clause of stepL cannot create a peeling at the TOP node, so a
-- peeling must come from an S-redex.
#audit_clean RouterProvenance.not_origIn4_stepL RouterProvenance.recursive_clause_no_top_peel

/-- info: 'RouterProvenance.not_origIn4_stepL' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.not_origIn4_stepL

-- ### Three declarations that were outside the gate (2026-12-23)
-- `costLawF_of_costLawG` is cited in RouterProvenance's own header as what places CostLawG above the
-- other two forms, and it sat in no #audit_clean block -- the same defect as `reload_o` above, in a
-- module of mine, on the branch where I fixed `reload_o`.  Found by a Wizard audit of PR 192.
#audit_clean RouterProvenance.costLawF_of_costLawG RouterProvenance.costLaw_of_costLawG
#audit_clean RouterProvenance.costLawG_witness_excluded
#audit_clean RouterProvenance.origIn_lf RouterProvenance.origIn_ap

/-- info: 'RouterProvenance.costLawF_of_costLawG' depends on axioms: [propext] -/
#guard_msgs in #print axioms RouterProvenance.costLawF_of_costLawG

/-- info: 'RouterProvenance.costLawG_witness_excluded' does not depend on any axioms -/
#guard_msgs in #print axioms RouterProvenance.costLawG_witness_excluded
-- ActiveGrow: 305-leaf closed pure-S active-register unwinding machine
-- (exact `384 + 597 * k` checkpoint-to-checkpoint passes and `endless`; trace-level
-- non-periodicity / first-return minimality is not claimed).
#audit_clean ActiveGrow.d0_pure ActiveGrow.a_push_pure ActiveGrow.start_pure ActiveGrow.start_size
  ActiveGrow.tb_direct_wp ActiveGrow.tb_direct_zv_hl ActiveGrow.a_push_rule
  ActiveGrow.activeReg_o0 ActiveGrow.grow_pass ActiveGrow.k_grow_passes
  ActiveGrow.unbounded_pass_growth ActiveGrow.endless

/-- info: 'ActiveGrow.start_pure' does not depend on any axioms -/
#guard_msgs in #print axioms ActiveGrow.start_pure

/-- info: 'ActiveGrow.start_size' depends on axioms: [propext] -/
#guard_msgs in #print axioms ActiveGrow.start_size

/-- info: 'ActiveGrow.grow_pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveGrow.grow_pass

/-- info: 'ActiveGrow.k_grow_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveGrow.k_grow_passes

/-- info: 'ActiveGrow.unbounded_pass_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveGrow.unbounded_pass_growth

/-- info: 'ActiveGrow.endless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveGrow.endless

-- ThirdArgObstruction (Theorem F, W-INTRINSIC): exact tower classification
-- (`Hd n (P ⬝ a ⬝ b) (S ⬝ X ⬝ Y) → P = T n`), no 3rd-arg picker in pure S
-- (`¬ Hd n (P ⬝ a ⬝ b ⬝ c) (on c l)`), bare-3rd-arg-only under any atom `h`
-- (`args h = []`, `hasI M = true`, `PureS P`, `hdK a`, `hdK b`, `hasI a = false`,
-- `hasI b = false` → `M = c`), and no `B`/`C` combinators on inert args.
#audit_clean ThirdArgObstruction.lastTwoKI_step ThirdArgObstruction.step?_eq_S_pair
  ThirdArgObstruction.step?_eq_T_pair ThirdArgObstruction.exact_tower_general
  ThirdArgObstruction.exact_tower_of_two_inert ThirdArgObstruction.T_pair_eval
  ThirdArgObstruction.split_before_c ThirdArgObstruction.split_P_a_b_c
  ThirdArgObstruction.no_third_arg_picker ThirdArgObstruction.atom_head_bare_third
  ThirdArgObstruction.second_arg_bare_third ThirdArgObstruction.no_second_arg_transformed_third
  ThirdArgObstruction.no_B_combinator ThirdArgObstruction.no_C_combinator

/-- info: 'ThirdArgObstruction.exact_tower_of_two_inert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ThirdArgObstruction.exact_tower_of_two_inert

/-- info: 'ThirdArgObstruction.no_third_arg_picker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ThirdArgObstruction.no_third_arg_picker

/-- info: 'ThirdArgObstruction.atom_head_bare_third' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ThirdArgObstruction.atom_head_bare_third

/-- info: 'ThirdArgObstruction.second_arg_bare_third' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ThirdArgObstruction.second_arg_bare_third

/-- info: 'ThirdArgObstruction.no_second_arg_transformed_third' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ThirdArgObstruction.no_second_arg_transformed_third

/-- info: 'ThirdArgObstruction.no_B_combinator' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ThirdArgObstruction.no_B_combinator

/-- info: 'ThirdArgObstruction.no_C_combinator' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ThirdArgObstruction.no_C_combinator

#audit_clean
  ActiveGrow.D0 ActiveGrow.tb_direct ActiveGrow.A_push ActiveGrow.o0 ActiveGrow.start
  ActiveGrow.ActiveReg ActiveGrow.passDur ActiveGrow.totalSteps
  ThirdArgObstruction.T ThirdArgObstruction.hd ThirdArgObstruction.args
  ThirdArgObstruction.hasK ThirdArgObstruction.hasI ThirdArgObstruction.hdI
  ThirdArgObstruction.hasKI ThirdArgObstruction.ListLastTwoKI ThirdArgObstruction.LastTwoKI
  ThirdArgObstruction.on_nil ThirdArgObstruction.on_cons ThirdArgObstruction.on_append
  ThirdArgObstruction.on_hd_args ThirdArgObstruction.hd_not_app ThirdArgObstruction.hd_on
  ThirdArgObstruction.args_on ThirdArgObstruction.hasKI_app ThirdArgObstruction.hasKI_T
  ThirdArgObstruction.hd_of_pureS ThirdArgObstruction.hasI_of_pureS
  ThirdArgObstruction.hasKI_of_hdK ThirdArgObstruction.hd_of_hdK
  ThirdArgObstruction.hd_of_hdI ThirdArgObstruction.hasI_of_hdI
  ThirdArgObstruction.ne_app_right ThirdArgObstruction.hdS_iff_hd_eq_S
  ThirdArgObstruction.hd_stuck_eq ThirdArgObstruction.hd_det
  ThirdArgObstruction.step?_on_S ThirdArgObstruction.step?_inv
  ThirdArgObstruction.hasI_on ThirdArgObstruction.hasI_step ThirdArgObstruction.hasI_hd
  ThirdArgObstruction.hasI_of_mem_args ThirdArgObstruction.listLastTwoKI_append
  ThirdArgObstruction.listLastTwoKI_step ThirdArgObstruction.lastTwoKI_app2
#audit_clean
  FireDecidable.Cert
  FireDecidable.certBody
  FireDecidable.certStep
  FireDecidable.certT
  FireDecidable.certT_unroll
  FireDecidable.certT_case
  FireDecidable.certT_loop
  FireDecidable.certT_halt
  FireDecidable.certT_next
  FireDecidable.certT_complete
  FireDecidable.cert_sound
  FireDecidable.cert_semidec
  FireDecidable.hdS_of_pureS
  FireDecidable.step?_of_step
  FireDecidable.step?_none_of_hnf
  FireDecidable.step_of_step?_some
  FireDecidable.nxt_of_hnf
  FireDecidable.orb_add
  FireDecidable.orb_const_of_hnf
  FireDecidable.steps_to_hd
  FireDecidable.hd_to_steps
  FireDecidable.orb_to_steps
  FireDecidable.orb_pure
  FireDecidable.IsSModel
  FireDecidable.eval_step_smodel
  FireDecidable.eval_steps_smodel
  FireDecidable.fire_smodel_iff_init
  FireDecidable.pureSAut
  FireDecidable.pureSAut_eval_app
  FireDecidable.pureSAut_iff
  FireDecidable.no_package_of_smodel
  FireDecidable.fire_bounded_of_hnf
  FireDecidable.pureHnfAut
  FireDecidable.pureHnfAut_eval_app
  FireDecidable.pureHnfAut_spec
  FireDecidable.pureHnfAut_iff
  FireDecidable.witnesses_needs_bot_eternal
  FireDecidable.cut_apps_indep
  FireDecidable.pure_args_of_apps
  FireDecidable.steps_bot_apps
  FireDecidable.reach_bot_depth
  FireDecidable.cut_eventually_const
  FireDecidable.fire_bounded_of_depth_obs
  FireDecidable.prodIdx
  FireDecidable.fstIdx
  FireDecidable.sndIdx
  FireDecidable.fstIdx_prod
  FireDecidable.sndIdx_prod
  FireDecidable.orAut
  FireDecidable.orAut_eval
  FireDecidable.orAut_obs
  FireDecidable.botDepthAut
  FireDecidable.botDepthAut_eval_app
  FireDecidable.botDepthAut_eval_app_err_left
  FireDecidable.botDepthAut_eval_app_err_right
  FireDecidable.botDepthAut_eval_app_36_pos
  FireDecidable.botDepthAut_eval_app_36_zero
  FireDecidable.botDepthAut_eval_app_ge38_inc
  FireDecidable.botDepthAut_eval_app_ge38_cap
  FireDecidable.botDepthAut_eval_app_lt38
  FireDecidable.botDepthAut_spec
  FireDecidable.botDepthAut_sound
  FireDecidable.botDepthAut_complete
  FireDecidable.stopAut
  FireDecidable.no_package_of_depth_obs

/-- info: 'FireDecidable.cert_semidec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireDecidable.cert_semidec

/-- info: 'FireDecidable.fire_smodel_iff_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireDecidable.fire_smodel_iff_init

/-- info: 'FireDecidable.no_package_of_smodel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireDecidable.no_package_of_smodel

/-- info: 'FireDecidable.fire_bounded_of_hnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireDecidable.fire_bounded_of_hnf

/-- info: 'FireDecidable.witnesses_needs_bot_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireDecidable.witnesses_needs_bot_eternal

/-- info: 'FireDecidable.cut_eventually_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireDecidable.cut_eventually_const

/-- info: 'FireDecidable.fire_bounded_of_depth_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireDecidable.fire_bounded_of_depth_obs

/-- info: 'FireDecidable.no_package_of_depth_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireDecidable.no_package_of_depth_obs

#audit_clean
  FireUnbounded.allFin
  FireUnbounded.allFin_eq_true
  FireUnbounded.encFn
  FireUnbounded.decFn
  FireUnbounded.decFn_encFn
  FireUnbounded.actL
  FireUnbounded.actL_nil
  FireUnbounded.actL_snoc
  FireUnbounded.eval_apps
  FireUnbounded.OutConst
  FireUnbounded.outConst_comp
  FireUnbounded.aut_N_pos
  FireUnbounded.colN
  FireUnbounded.colN_pos
  FireUnbounded.colSink
  FireUnbounded.colBelow
  FireUnbounded.colBot
  FireUnbounded.colFold
  FireUnbounded.colEval
  FireUnbounded.colPhi
  FireUnbounded.colBelow_ne_zero
  FireUnbounded.colBelow_lt
  FireUnbounded.colFold_below
  FireUnbounded.colEval_below
  FireUnbounded.colBot_ge
  FireUnbounded.colBot_ne_zero
  FireUnbounded.colBot_not_lt
  FireUnbounded.colFold_bot
  FireUnbounded.colEval_bot
  FireUnbounded.colPhi_bot
  FireUnbounded.isOutConstB
  FireUnbounded.isOutConstB_eq_true
  FireUnbounded.collapseAut
  FireUnbounded.collapseAut_spec
  FireUnbounded.collapseAut_sound
  FireUnbounded.collapseAut_complete_aux
  FireUnbounded.collapseAut_complete
  FireUnbounded.stopCollapseAut
  FireUnbounded.cert_stopCollapse_sound
  FireUnbounded.witnesses_needs_non_collapsing_eternal
  FireUnbounded.no_package_of_eventual_outconst
  FireUnbounded.no_package_of_bounded_collapse
  FireUnbounded.no_package_of_resetting_right
  FireUnbounded.spineLen
  FireUnbounded.spineLen_apps
  FireUnbounded.tsize
  FireUnbounded.tsize_pos
  FireUnbounded.tsize_apps_ge
  FireUnbounded.spineLen_step_ge_two
  FireUnbounded.spineLen_steps_pos_ge_two
  FireUnbounded.decompose_non_hnf
  FireUnbounded.iterS
  FireUnbounded.strip_leading_S
  FireUnbounded.strip_S_steps
  FireUnbounded.spine_len_parity_both
  FireUnbounded.spineMod2Aut
  FireUnbounded.spineMod2Aut_eval
  FireUnbounded.spineMod2Aut_obs
  FireUnbounded.no_package_of_spine_mod2
  FireUnbounded.no_package_of_spineMod2Aut

/-- info: 'FireUnbounded.witnesses_needs_non_collapsing_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireUnbounded.witnesses_needs_non_collapsing_eternal

/-- info: 'FireUnbounded.no_package_of_eventual_outconst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireUnbounded.no_package_of_eventual_outconst

/-- info: 'FireUnbounded.no_package_of_bounded_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireUnbounded.no_package_of_bounded_collapse

/-- info: 'FireUnbounded.no_package_of_resetting_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireUnbounded.no_package_of_resetting_right

/-- info: 'FireUnbounded.spine_len_parity_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireUnbounded.spine_len_parity_both

/-- info: 'FireUnbounded.no_package_of_spine_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireUnbounded.no_package_of_spine_mod2

/-- info: 'FireUnbounded.no_package_of_spineMod2Aut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireUnbounded.no_package_of_spineMod2Aut
-- PointwiseFixedPoint (Open Question A6): pointwise fixed points f ⬝ t =_β t in closed pure S.
-- Right-multiplication rank certificate eliminates 21/38 blocks of t for arbitrary left-application
-- chains (no_left_chain_fp); link_wrap + ss_bound + no_S_p_p eliminates S ⬝ x ⬝ t =_β t for all
-- 20 acyclic blocks of x including non-normalizing x (no_fp_S_acyclic) plus all normalizing 1-item
-- HNFs (no_fp_hnf1_norm); lemma_TD + lemma_P3 + last_root + lemma_SS_sz eliminates t =_β S (S t) v
-- for arbitrary (possibly hnf-less) v (no_S_St_v, no_fp_block7); together with blocks 0, 3, 6, 17
-- this eliminates 13/38 blocks of f (no_fp_of_dead_f_block) and 35/38 blocks of t unconditionally
-- (pointwise_fp_restricts_t: fold t ∈ {25, 31, 36}), plus the exact 12/26 HNF/hnf-less split.
#audit_clean
  PointwiseFixedPoint.rRankB_eq
  PointwiseFixedPoint.rRank_le
  PointwiseFixedPoint.rRank_lt
  PointwiseFixedPoint.blk17B_eq
  PointwiseFixedPoint.blk17_step
  PointwiseFixedPoint.blk17SCC_closed
  PointwiseFixedPoint.not_mem_17_scc
  PointwiseFixedPoint.wrap_rRank_le
  PointwiseFixedPoint.wrap_pure
  PointwiseFixedPoint.wrap_rRank_lt
  PointwiseFixedPoint.no_wrap_conv_of_acyclic
  PointwiseFixedPoint.wrap_blk17SCC
  PointwiseFixedPoint.wrap_17_is_iterS
  PointwiseFixedPoint.iterS_shift
  PointwiseFixedPoint.no_iterS_succ_conv
  PointwiseFixedPoint.no_wrap_conv_17
  PointwiseFixedPoint.no_left_chain_fp
  PointwiseFixedPoint.link_wrap
  PointwiseFixedPoint.nonlit_of_S_fp
  PointwiseFixedPoint.sspath_of_S_acyclic
  PointwiseFixedPoint.no_fp_S_acyclic
  PointwiseFixedPoint.tower_nf
  PointwiseFixedPoint.tower_normalizing
  PointwiseFixedPoint.no_fp_S_norm
  PointwiseFixedPoint.no_fp_S_tower
  PointwiseFixedPoint.no_fp_hnf1_norm
  PointwiseFixedPoint.sStvB_eq
  PointwiseFixedPoint.fold_of_S_St_v
  PointwiseFixedPoint.xqSSB_eq
  PointwiseFixedPoint.xq_SS_is_1
  PointwiseFixedPoint.no_S_St_v
  PointwiseFixedPoint.blk7B_eq
  PointwiseFixedPoint.shape7
  PointwiseFixedPoint.no_fp_block3
  PointwiseFixedPoint.no_fp_block6
  PointwiseFixedPoint.no_fp_block7
  PointwiseFixedPoint.deadHnf1B_eq
  PointwiseFixedPoint.no_fp_of_dead_hnf1
  PointwiseFixedPoint.no_fp_of_dead_f_block
  PointwiseFixedPoint.botSplitB_eq
  PointwiseFixedPoint.no_hnf_fp_of_bot_block
  PointwiseFixedPoint.no_hnfless_fp_of_nonbot_block
  PointwiseFixedPoint.survivingTB_eq
  PointwiseFixedPoint.pointwise_fp_restricts_t

/-- info: 'PointwiseFixedPoint.no_left_chain_fp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PointwiseFixedPoint.no_left_chain_fp

/-- info: 'PointwiseFixedPoint.no_fp_S_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PointwiseFixedPoint.no_fp_S_acyclic

/-- info: 'PointwiseFixedPoint.no_fp_hnf1_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PointwiseFixedPoint.no_fp_hnf1_norm

/-- info: 'PointwiseFixedPoint.no_S_St_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PointwiseFixedPoint.no_S_St_v

/-- info: 'PointwiseFixedPoint.no_fp_of_dead_f_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PointwiseFixedPoint.no_fp_of_dead_f_block

/-- info: 'PointwiseFixedPoint.no_hnf_fp_of_bot_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PointwiseFixedPoint.no_hnf_fp_of_bot_block

/-- info: 'PointwiseFixedPoint.no_hnfless_fp_of_nonbot_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PointwiseFixedPoint.no_hnfless_fp_of_nonbot_block

/-- info: 'PointwiseFixedPoint.pointwise_fp_restricts_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PointwiseFixedPoint.pointwise_fp_restricts_t

#audit_clean
  PointwiseFixedPoint.rRankTable PointwiseFixedPoint.rRank PointwiseFixedPoint.rRankB
  PointwiseFixedPoint.blk17SCC PointwiseFixedPoint.blk17B PointwiseFixedPoint.iterS
  PointwiseFixedPoint.sStvB PointwiseFixedPoint.xqSSB PointwiseFixedPoint.blk7B
  PointwiseFixedPoint.deadHnf1Blocks PointwiseFixedPoint.deadHnf1B
  PointwiseFixedPoint.deadFBlocks PointwiseFixedPoint.botOnlyBlocks
  PointwiseFixedPoint.botSplitB PointwiseFixedPoint.survivingTB
-- A6Frontier (Open Question A6 frontier extension beyond PointwiseFixedPoint):
-- Closes S (S^{k+1} t) v for all k and arbitrary v (no_S_iterS_t_v), S (S S t) v for arbitrary v
-- (no_S_SSt_v) and block 13 (no_fp_block13, 14/38 f-blocks unconditionally dead), sharp collapse
-- of fold t = 25 to non-normalizing block-12 x with fold c ∈ blk17SCC (block25_exact), elimination
-- of 36/38 t-blocks for normalizing f (norm_fp_restricts_t: fold t = 31 ∨ fold t = 36), and
-- diagonal self-application for HNF terms (no_self_app_of_hnf).
#audit_clean
  A6Frontier.hnf1_iterS_conv
  A6Frontier.sz_iterS
  A6Frontier.no_S_iterS_t_v
  A6Frontier.blk4_13_15B_eq
  A6Frontier.shape2
  A6Frontier.shape4
  A6Frontier.shape13
  A6Frontier.shape15
  A6Frontier.sSStvB_eq
  A6Frontier.fold_of_S_SSt_v
  A6Frontier.beta1_not_sSStv
  A6Frontier.beta13_of_sSStv
  A6Frontier.fold_S_x_S_S_25
  A6Frontier.no_S_SSt_v
  A6Frontier.no_fp_block13
  A6Frontier.blk12DecompB_eq
  A6Frontier.wrap_12_is_SS
  A6Frontier.no_fp_S_blk12_acyclic
  A6Frontier.blk25B_eq
  A6Frontier.no_fp_of_dead_f_block14
  A6Frontier.block25_exact
  A6Frontier.no_norm_fp_block25
  A6Frontier.norm_fp_restricts_t
  A6Frontier.no_self_app_of_hnf

/-- info: 'A6Frontier.no_S_iterS_t_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.no_S_iterS_t_v

/-- info: 'A6Frontier.no_S_SSt_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.no_S_SSt_v

/-- info: 'A6Frontier.no_fp_block13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.no_fp_block13

/-- info: 'A6Frontier.no_fp_S_blk12_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.no_fp_S_blk12_acyclic

/-- info: 'A6Frontier.no_fp_of_dead_f_block14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.no_fp_of_dead_f_block14

/-- info: 'A6Frontier.block25_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.block25_exact

/-- info: 'A6Frontier.no_norm_fp_block25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.no_norm_fp_block25

/-- info: 'A6Frontier.norm_fp_restricts_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.norm_fp_restricts_t

/-- info: 'A6Frontier.no_self_app_of_hnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Frontier.no_self_app_of_hnf

#audit_clean
  A6Frontier.blk4_13_15B A6Frontier.sSStvB A6Frontier.blk12DecompB
  A6Frontier.blk25B A6Frontier.deadFBlocks14
-- A6Close (Open Question A6 Wall 1 & Wall 3):
-- Unbounded first-item comb t =_β S ⬝ t ⬝ v eliminates 34/38 blocks of v unconditionally
-- (no_S_t_v_restricts_v: fold v ∈ {25, 31, 34, 36}, no_S_t_v_of_not_col31); closes block 12
-- (f →* S ⬝ S ⬝ y) for all normalizing 1-item HNF y (no_fp_SS_hnf1_norm) and 9 unconditional
-- y-blocks (no_fp_SS_dead_y_blocks); and isolates the exact root-step structural wall for
-- hnf-less self-application p ⬝ p =_β p (firstStable_root_step, self_app_minimal_root).
#audit_clean
  A6Close.chain_of_S_t_v
  A6Close.fold_of_S_t_v
  A6Close.nonlit_of_S_t_v
  A6Close.no_S_t_Snt
  A6Close.col31B_eq
  A6Close.tower_eq_S_norm
  A6Close.no_S_t_v_restricts_v
  A6Close.no_S_t_v_of_not_col31
  A6Close.no_fp_SS_hnf1_norm
  A6Close.blk5_11_19B_eq
  A6Close.shape5
  A6Close.shape11
  A6Close.shape19
  A6Close.no_fp_SS_dead_y_blocks
  A6Close.firstStable_root_step
  A6Close.self_app_minimal_root

/-- info: 'A6Close.no_S_t_v_restricts_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close.no_S_t_v_restricts_v

/-- info: 'A6Close.no_S_t_v_of_not_col31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close.no_S_t_v_of_not_col31

/-- info: 'A6Close.no_fp_SS_hnf1_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close.no_fp_SS_hnf1_norm

/-- info: 'A6Close.no_fp_SS_dead_y_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close.no_fp_SS_dead_y_blocks

/-- info: 'A6Close.firstStable_root_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close.firstStable_root_step

/-- info: 'A6Close.self_app_minimal_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close.self_app_minimal_root

#audit_clean
  A6Close.col31B A6Close.blk5_11_19B A6Close.deadSSYBlocks
-- TwoStoreObstruction (Theorem G, W-INTRINSIC): hereditary `RightK` invariant under full
-- (arbitrary-order) pure-`S` reduction (`FullS` / `FullSStar`, with `K` and `I` inert).
-- Proves no 2-arg pure-`S` argument transformer under an inert head (`no_full_2arg_pureS_B`),
-- no cross-store `hl` or `S(S S ·)` pair update (`no_full_cross_store_hl`, `no_full_cross_store_ss`),
-- no full-reduction `B'` or Robin `R` combinator (`no_full_B_prime`, `no_full_R_combinator`),
-- head-reduction corollaries, and the positive sharpness witness `rightK_contaminated_witness`.
#audit_clean TwoStoreObstruction.fullS_of_step? TwoStoreObstruction.fullSStar_of_hd
  TwoStoreObstruction.hasK_fullS TwoStoreObstruction.no_fullS_of_pureI
  TwoStoreObstruction.rightK_fullS TwoStoreObstruction.rightK_fullSStar
  TwoStoreObstruction.rightK_subterm TwoStoreObstruction.rightK_app_forbids
  TwoStoreObstruction.no_full_2arg_pureS_B TwoStoreObstruction.no_full_cross_store_hl
  TwoStoreObstruction.no_full_cross_store_ss TwoStoreObstruction.no_full_B_prime
  TwoStoreObstruction.no_full_R_combinator TwoStoreObstruction.hd_no_2arg_pureS_B
  TwoStoreObstruction.hd_no_cross_store_hl TwoStoreObstruction.rightK_contaminated_witness

/-- info: 'TwoStoreObstruction.rightK_fullSStar' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.rightK_fullSStar

/-- info: 'TwoStoreObstruction.no_full_2arg_pureS_B' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.no_full_2arg_pureS_B

/-- info: 'TwoStoreObstruction.no_full_cross_store_hl' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.no_full_cross_store_hl

/-- info: 'TwoStoreObstruction.no_full_cross_store_ss' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.no_full_cross_store_ss

/-- info: 'TwoStoreObstruction.no_full_B_prime' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.no_full_B_prime

/-- info: 'TwoStoreObstruction.no_full_R_combinator' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.no_full_R_combinator

/-- info: 'TwoStoreObstruction.hd_no_2arg_pureS_B' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.hd_no_2arg_pureS_B

/-- info: 'TwoStoreObstruction.hd_no_cross_store_hl' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.hd_no_cross_store_hl

/-- info: 'TwoStoreObstruction.rightK_contaminated_witness' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwoStoreObstruction.rightK_contaminated_witness

#audit_clean
  TwoStoreObstruction.FullS TwoStoreObstruction.FullSStar TwoStoreObstruction.Subterm
  TwoStoreObstruction.hasK TwoStoreObstruction.hasS TwoStoreObstruction.pureI
  TwoStoreObstruction.RightK TwoStoreObstruction.T3 TwoStoreObstruction.hl
  TwoStoreObstruction.FullSStar.single TwoStoreObstruction.FullSStar.trans
  TwoStoreObstruction.fullS_on TwoStoreObstruction.subterm_on_head
  TwoStoreObstruction.hasK_of_pureS TwoStoreObstruction.hasS_of_pureS
  TwoStoreObstruction.hasS_false_of_pureI TwoStoreObstruction.rightK_of_pureS
  TwoStoreObstruction.rightK_P_K_I TwoStoreObstruction.rightK_P_g_K_I
-- ChurchObstruction (Theorem H, W-INTRINSIC): hereditary `NoKAppK` and `NoKAppKI` invariants
-- under full (arbitrary-order) pure-`S` reduction (`FullS` / `FullSStar`, with `K` and `I` inert).
-- Proves no Mockingbird (`K ⬝ K`) and no Church numerals `c_n` (`iterK (n + 2) I`) for any `n ≥ 2`
-- as subterms of any full-`S` reduct of `P ⬝ K` / `P ⬝ K ⬝ I`, with `ParityStack.Hd` corollaries
-- and exactness witnesses `church_zero_witness` (`c_0`) and `church_one_witness` (`c_1`).
#audit_clean ChurchObstruction.fullS_of_step? ChurchObstruction.fullSStar_of_hd
  ChurchObstruction.hasK_fullS ChurchObstruction.no_fullS_to_K
  ChurchObstruction.no_fullS_to_I ChurchObstruction.no_fullS_to_KI
  ChurchObstruction.noKAppK_fullS ChurchObstruction.noKAppK_fullSStar
  ChurchObstruction.no_full_mockingbird ChurchObstruction.no_full_K_app_K_2arg
  ChurchObstruction.noKAppKI_fullS ChurchObstruction.noKAppKI_fullSStar
  ChurchObstruction.no_full_church_two ChurchObstruction.no_full_church_ge_two
  ChurchObstruction.hd_no_mockingbird ChurchObstruction.hd_no_church_ge_two
  ChurchObstruction.church_zero_witness ChurchObstruction.church_one_witness

/-- info: 'ChurchObstruction.no_full_mockingbird' depends on axioms: [propext] -/
#guard_msgs in #print axioms ChurchObstruction.no_full_mockingbird

/-- info: 'ChurchObstruction.no_full_church_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms ChurchObstruction.no_full_church_two

/-- info: 'ChurchObstruction.no_full_church_ge_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms ChurchObstruction.no_full_church_ge_two

/-- info: 'ChurchObstruction.hd_no_mockingbird' depends on axioms: [propext] -/
#guard_msgs in #print axioms ChurchObstruction.hd_no_mockingbird

/-- info: 'ChurchObstruction.hd_no_church_ge_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms ChurchObstruction.hd_no_church_ge_two

/-- info: 'ChurchObstruction.church_zero_witness' depends on axioms: [propext] -/
#guard_msgs in #print axioms ChurchObstruction.church_zero_witness

/-- info: 'ChurchObstruction.church_one_witness' depends on axioms: [propext] -/
#guard_msgs in #print axioms ChurchObstruction.church_one_witness

#audit_clean
  ChurchObstruction.FullS ChurchObstruction.FullSStar ChurchObstruction.Subterm
  ChurchObstruction.hasK ChurchObstruction.NoKAppK ChurchObstruction.NoKAppKI
  ChurchObstruction.iterK ChurchObstruction.subterm_trans
  ChurchObstruction.subterm_on_head ChurchObstruction.hasK_of_pureS
  ChurchObstruction.noKAppK_of_pureS ChurchObstruction.noKAppK_P_K
  ChurchObstruction.noKAppK_P_K_I ChurchObstruction.noKAppK_subterm
  ChurchObstruction.noKAppKI_of_pureS ChurchObstruction.noKAppKI_P_K_I
  ChurchObstruction.noKAppKI_subterm ChurchObstruction.subterm_c2_iterK
-- WeakNormBlocks (Stage 1: exact 18/1/19 weak-normalization partition of S1's 38 blocks +
-- recursive WN laws + 39-state HnfProd productivity rejection cls t = 37 → ¬ Normalizing t).
#audit_clean
  WeakNormBlocks.normal_S
  WeakNormBlocks.normal_S1
  WeakNormBlocks.normal_S2
  WeakNormBlocks.norm_S
  WeakNormBlocks.norm_of_conv
  WeakNormBlocks.norm_S1_iff
  WeakNormBlocks.norm_S2_iff
  WeakNormBlocks.normal_isHnf
  WeakNormBlocks.not_norm_of_bot
  WeakNormBlocks.clsNormB_eq
  WeakNormBlocks.cls_ne_37_of_normal
  WeakNormBlocks.not_norm_of_cls_37
  WeakNormBlocks.alwaysNormDecompB_eq
  WeakNormBlocks.tower_normal
  WeakNormBlocks.norm_of_fold_in_tower
  WeakNormBlocks.shape2
  WeakNormBlocks.shape4
  WeakNormBlocks.shape5
  WeakNormBlocks.shape7
  WeakNormBlocks.shape8
  WeakNormBlocks.shape15
  WeakNormBlocks.shape19
  WeakNormBlocks.normalizing_of_alwaysNormBlock
  WeakNormBlocks.normal_of_isNormalB
  WeakNormBlocks.pureS_of_isPureSB
  WeakNormBlocks.mixedWitB_eq
  WeakNormBlocks.mixedBlock_has_both
  WeakNormBlocks.partitionB_eq
  WeakNormBlocks.block_partition_complete

/-- info: 'WeakNormBlocks.norm_of_conv' depends on axioms: [propext] -/
#guard_msgs in #print axioms WeakNormBlocks.norm_of_conv

/-- info: 'WeakNormBlocks.not_norm_of_cls_37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakNormBlocks.not_norm_of_cls_37

/-- info: 'WeakNormBlocks.normalizing_of_alwaysNormBlock' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakNormBlocks.normalizing_of_alwaysNormBlock

/-- info: 'WeakNormBlocks.mixedBlock_has_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakNormBlocks.mixedBlock_has_both

/-- info: 'WeakNormBlocks.block_partition_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakNormBlocks.block_partition_complete

-- ActiveScalingObstruction (Stage 2: zero-inert-atom arbitrary-order pure-S obstructions):
-- Universal non-contraction (no_nonincreasing_on_nf_numerals, no_finite_readout_on_nf_numerals)
-- and block-rigidity / wrapper-only collapse (35/38 blocks; tower_numeral_successor_only,
-- unary_chain_successor_only).
#audit_clean
  ActiveScalingObstruction.nf_sz_ge_add
  ActiveScalingObstruction.nf_sz_lt
  ActiveScalingObstruction.no_nonincreasing_on_nf_numerals
  ActiveScalingObstruction.sz_le_maxSz
  ActiveScalingObstruction.no_finite_readout_on_nf_numerals
  ActiveScalingObstruction.blockRigidB_eq
  ActiveScalingObstruction.no_block_preserver_of_29
  ActiveScalingObstruction.preserver_17_27_eq_S
  ActiveScalingObstruction.preserver_4_eq_S1
  ActiveScalingObstruction.fold_tower_ge4
  ActiveScalingObstruction.tower_numeral_successor_only
  ActiveScalingObstruction.uChain_pure
  ActiveScalingObstruction.unary_chain_successor_only

/-- info: 'ActiveScalingObstruction.no_nonincreasing_on_nf_numerals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveScalingObstruction.no_nonincreasing_on_nf_numerals

/-- info: 'ActiveScalingObstruction.no_finite_readout_on_nf_numerals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveScalingObstruction.no_finite_readout_on_nf_numerals

/-- info: 'ActiveScalingObstruction.no_block_preserver_of_29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveScalingObstruction.no_block_preserver_of_29

/-- info: 'ActiveScalingObstruction.tower_numeral_successor_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveScalingObstruction.tower_numeral_successor_only

/-- info: 'ActiveScalingObstruction.unary_chain_successor_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ActiveScalingObstruction.unary_chain_successor_only

#audit_clean
  ActiveScalingObstruction.maxSz ActiveScalingObstruction.wrapperOnlyBlocks
  ActiveScalingObstruction.activeBlocks ActiveScalingObstruction.blockRigidB
  ActiveScalingObstruction.uChain
  WeakNormBlocks.clsNormB WeakNormBlocks.alwaysNormBlocks WeakNormBlocks.mixedBlocks
  WeakNormBlocks.alwaysNormDecompB WeakNormBlocks.botTerm WeakNormBlocks.nfWit
  WeakNormBlocks.nonNormWit WeakNormBlocks.isNormalB WeakNormBlocks.isPureSB
  WeakNormBlocks.mixedWitB WeakNormBlocks.partitionB

-- FireTwoState (Two-state TreeAut classification, general left-only period-1/2 impossibility,
-- absorbing right-reset collapse, IMP2 target-true impossibility, and NOR/NAND/IMP1 delta-1 walls)
#audit_clean
  FireTwoState.IsLeftOnly
  FireTwoState.iterL
  FireTwoState.eval_left_only
  FireTwoState.iterL_add
  FireTwoState.actL_left_only
  FireTwoState.out_period2_eq
  FireTwoState.no_package_of_left_only_period_2
  FireTwoState.no_package_of_left_only_period_1
  FireTwoState.max_bot_strip
  FireTwoState.first_stable_root_of_bot
  FireTwoState.hnf2_of_app_bot
  FireTwoState.absorbing_reset_collapses_aux
  FireTwoState.absorbing_reset_collapses
  FireTwoState.evalTab
  FireTwoState.evalTab_app
  FireTwoState.other2
  FireTwoState.other2_ne
  FireTwoState.fin2_cases
  FireTwoState.normBit
  FireTwoState.normBit_spec
  FireTwoState.eval_eq_normTab
  FireTwoState.no_package_of_const_out
  FireTwoState.no_package_of_one_state
  FireTwoState.no_package_of_two_state_trivial
  FireTwoState.eternal_const_evalTab
  FireTwoState.no_package_of_two_state_unreachable_a
  FireTwoState.evalTab_apps_inj
  FireTwoState.outConst_of_mem_reset
  FireTwoState.imp2_hits_true_in_one_step
  FireTwoState.no_package_of_two_state_imp2_target_true
  FireTwoState.no_package_of_two_state_11
  FireTwoState.nor_forbids_delta1
  FireTwoState.nand_forbids_delta1
  FireTwoState.imp1Aut
  FireTwoState.imp1Aut_eval
  FireTwoState.imp1_forbids_delta1

/-- info: 'FireTwoState.no_package_of_left_only_period_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.no_package_of_left_only_period_1

/-- info: 'FireTwoState.no_package_of_left_only_period_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.no_package_of_left_only_period_2

/-- info: 'FireTwoState.absorbing_reset_collapses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.absorbing_reset_collapses

/-- info: 'FireTwoState.no_package_of_one_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.no_package_of_one_state

/-- info: 'FireTwoState.no_package_of_two_state_11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.no_package_of_two_state_11

/-- info: 'FireTwoState.no_package_of_two_state_imp2_target_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.no_package_of_two_state_imp2_target_true

/-- info: 'FireTwoState.nor_forbids_delta1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.nor_forbids_delta1

/-- info: 'FireTwoState.nand_forbids_delta1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.nand_forbids_delta1

/-- info: 'FireTwoState.imp1_forbids_delta1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState.imp1_forbids_delta1

-- FireTwoStateComplete (Arbitrary-size/period left-only tail-miss & tail-parity impossibility,
-- NOR/NAND/IMP1 root-parity collapse & even-jump FirstStable walls, IMP2 mirror wall,
-- and LEAF-MOD2 exact OddThird characterization)
#audit_clean
  FireTwoStateComplete.apps_append
  FireTwoStateComplete.fold_app_36
  FireTwoStateComplete.pure_head_of_apps
  FireTwoStateComplete.spine_len_diverges
  FireTwoStateComplete.no_package_of_left_only_eventually_ne
  FireTwoStateComplete.no_package_of_left_only_tail_parity
  FireTwoStateComplete.evalTab_apps_flip_parity
  FireTwoStateComplete.nor_forbids_false_root
  FireTwoStateComplete.nand_forbids_true_root
  FireTwoStateComplete.imp1_forbids_true_root
  FireTwoStateComplete.nor_even_jump_wall
  FireTwoStateComplete.nand_even_jump_wall
  FireTwoStateComplete.imp1_even_jump_wall
  FireTwoStateComplete.imp2_forbids_fold_a_36
  FireTwoStateComplete.imp2_delta1_forces_reset_w
  FireTwoStateComplete.leaves
  FireTwoStateComplete.evalTab_xnor_eq_leaves
  FireTwoStateComplete.leaves_apps
  FireTwoStateComplete.xnor_step_iff_odd_third
  FireTwoStateComplete.xnor_delta1_even_y

/-- info: 'FireTwoStateComplete.spine_len_diverges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.spine_len_diverges

/-- info: 'FireTwoStateComplete.no_package_of_left_only_eventually_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.no_package_of_left_only_eventually_ne

/-- info: 'FireTwoStateComplete.no_package_of_left_only_tail_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.no_package_of_left_only_tail_parity

/-- info: 'FireTwoStateComplete.nor_forbids_false_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.nor_forbids_false_root

/-- info: 'FireTwoStateComplete.nand_forbids_true_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.nand_forbids_true_root

/-- info: 'FireTwoStateComplete.imp1_forbids_true_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.imp1_forbids_true_root

/-- info: 'FireTwoStateComplete.nor_even_jump_wall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.nor_even_jump_wall

/-- info: 'FireTwoStateComplete.nand_even_jump_wall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.nand_even_jump_wall

/-- info: 'FireTwoStateComplete.imp1_even_jump_wall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.imp1_even_jump_wall

/-- info: 'FireTwoStateComplete.imp2_forbids_fold_a_36' depends on axioms: [propext] -/
#guard_msgs in #print axioms FireTwoStateComplete.imp2_forbids_fold_a_36

/-- info: 'FireTwoStateComplete.imp2_delta1_forces_reset_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.imp2_delta1_forces_reset_w

/-- info: 'FireTwoStateComplete.xnor_step_iff_odd_third' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.xnor_step_iff_odd_third

/-- info: 'FireTwoStateComplete.xnor_delta1_even_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoStateComplete.xnor_delta1_even_y

-- FireGlobal (Global algebraic theory of Univwild.Fire impossibility for arbitrary finite TreeAut α:
-- rational-certificate lifting, unreachable sub-algebra, step-invariant observers, homomorphism/quotient
-- transfer, left-ideal reset collapse, constructive pigeonhole & periodic-tail classification)
#audit_clean
  FireGlobal.no_package_of_bot_cert_aut
  FireGlobal.eval_mem_subalgebra
  FireGlobal.no_package_of_unreachable_subalgebra
  FireGlobal.no_package_of_step_invariant_obs
  FireGlobal.eval_hom
  FireGlobal.fire_iff_of_hom
  FireGlobal.no_package_of_hom
  FireGlobal.ideal_reset_collapses_aux
  FireGlobal.ideal_reset_collapses
  FireGlobal.ideal_reset_outConst
  FireGlobal.hasPrevMatch
  FireGlobal.hasPrevMatch_true
  FireGlobal.hasPrevMatch_false
  FireGlobal.fin_pigeonhole
  FireGlobal.left_only_eventually_periodic
  FireGlobal.no_package_of_left_only_size_le_2

/-- info: 'FireGlobal.no_package_of_bot_cert_aut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireGlobal.no_package_of_bot_cert_aut

/-- info: 'FireGlobal.no_package_of_unreachable_subalgebra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireGlobal.no_package_of_unreachable_subalgebra

/-- info: 'FireGlobal.no_package_of_step_invariant_obs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireGlobal.no_package_of_step_invariant_obs

/-- info: 'FireGlobal.no_package_of_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireGlobal.no_package_of_hom

/-- info: 'FireGlobal.ideal_reset_outConst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireGlobal.ideal_reset_outConst

/-- info: 'FireGlobal.fin_pigeonhole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireGlobal.fin_pigeonhole

/-- info: 'FireGlobal.left_only_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireGlobal.left_only_eventually_periodic

/-- info: 'FireGlobal.no_package_of_left_only_size_le_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireGlobal.no_package_of_left_only_size_le_2

-- FireNonCollapsing (Non-collapsing eternal fold=36 witnesses for 2-state XNOR/LEAF-MOD2,
-- 4-state LeafMod4 Z/4, 3-state Aperiodic3, plus 4-state rational certifier gEvenAut beyond OutConst)
#audit_clean
  FireNonCollapsing.list_snoc_cases
  FireNonCollapsing.IsG1
  FireNonCollapsing.IsG1.pure
  FireNonCollapsing.IsG1.leaves_even
  FireNonCollapsing.IsOdd
  FireNonCollapsing.IsOdd.pure
  FireNonCollapsing.IsOdd.leaves_odd
  FireNonCollapsing.orb_one_S_apps
  FireNonCollapsing.odd_frame_preserves_leaves_mod2
  FireNonCollapsing.xnorAut
  FireNonCollapsing.xnorAut_eval
  FireNonCollapsing.xnorAut_never_outConst
  FireNonCollapsing.w18
  FireNonCollapsing.w18_pure
  FireNonCollapsing.w18_fold
  FireNonCollapsing.w18_leaf_parity_const
  FireNonCollapsing.w18_xnor_eternal
  FireNonCollapsing.w18_non_collapsing
  FireNonCollapsing.leafMod4Aut
  FireNonCollapsing.leafMod4Aut_eval
  FireNonCollapsing.leafMod4Aut_never_outConst
  FireNonCollapsing.w9
  FireNonCollapsing.w9_pure
  FireNonCollapsing.w9_fold
  FireNonCollapsing.w9_orb6
  FireNonCollapsing.w9_leaves_ne_3_mod4
  FireNonCollapsing.w9_leafMod4_eternal
  FireNonCollapsing.w9_non_collapsing
  FireNonCollapsing.ap3Aut
  FireNonCollapsing.SSMag
  FireNonCollapsing.SSMag.pure
  FireNonCollapsing.SSMag.eval_ap3
  FireNonCollapsing.SSMag.to_apps
  FireNonCollapsing.GEven
  FireNonCollapsing.GEven.pure
  FireNonCollapsing.actL_ap3_ssmag
  FireNonCollapsing.eval_apps_ap3
  FireNonCollapsing.GEven.eval_ap3_ne_2
  FireNonCollapsing.GEven.orb_one
  FireNonCollapsing.GEven.orb_n
  FireNonCollapsing.GEven.ap3_eternal
  FireNonCollapsing.GEven.apps_args_ssmag
  FireNonCollapsing.w10
  FireNonCollapsing.w10_pure
  FireNonCollapsing.w10_fold
  FireNonCollapsing.w10_geeven
  FireNonCollapsing.w10_ap3_eternal
  FireNonCollapsing.w10_ap3_non_collapsing
  FireNonCollapsing.gEvenAut
  FireNonCollapsing.gEvenAut_spec
  FireNonCollapsing.gEvenAut_sound_geeven
  FireNonCollapsing.gEvenAut_sound_cert
  FireNonCollapsing.gEvenAut_certifies_w10

/-- info: 'FireNonCollapsing.w18_leaf_parity_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireNonCollapsing.w18_leaf_parity_const

/-- info: 'FireNonCollapsing.w18_xnor_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireNonCollapsing.w18_xnor_eternal

/-- info: 'FireNonCollapsing.w18_non_collapsing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireNonCollapsing.w18_non_collapsing

/-- info: 'FireNonCollapsing.w9_leaves_ne_3_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireNonCollapsing.w9_leaves_ne_3_mod4

/-- info: 'FireNonCollapsing.w9_leafMod4_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireNonCollapsing.w9_leafMod4_eternal

/-- info: 'FireNonCollapsing.w9_non_collapsing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireNonCollapsing.w9_non_collapsing

/-- info: 'FireNonCollapsing.w10_ap3_eternal' depends on axioms: [propext] -/
#guard_msgs in #print axioms FireNonCollapsing.w10_ap3_eternal

/-- info: 'FireNonCollapsing.w10_ap3_non_collapsing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireNonCollapsing.w10_ap3_non_collapsing

/-- info: 'FireNonCollapsing.gEvenAut_sound_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireNonCollapsing.gEvenAut_sound_cert

/-- info: 'FireNonCollapsing.gEvenAut_certifies_w10' depends on axioms: [propext] -/
#guard_msgs in #print axioms FireNonCollapsing.gEvenAut_certifies_w10

-- FireSubgrammar (Upgraded 4-state gEvenAut2 & GEven2Frozen closure for Aperiodic3,
-- plus 13-leaf non-periodic counting loop t13 eternal for 2-state XNOR target true)
#audit_clean
  FireSubgrammar.gEvenAut2
  FireSubgrammar.gEvenAut2_eval_pure
  FireSubgrammar.gEvenAut2_eval_ap3
  FireSubgrammar.gEvenAut2_app_11
  FireSubgrammar.gEvenAut2_app_21
  FireSubgrammar.gEvenAut2_eval_0_eq_S
  FireSubgrammar.gEvenAut2_step_closed
  FireSubgrammar.gEvenAut2_steps_closed
  FireSubgrammar.gEvenAut2_eternal
  FireSubgrammar.gEvenAut2_sound_cert
  FireSubgrammar.GEven2Frozen
  FireSubgrammar.actL_ap3_id
  FireSubgrammar.GEven2Frozen.ap3_eternal
  FireSubgrammar.C
  FireSubgrammar.C_pure
  FireSubgrammar.C_leaves_odd
  FireSubgrammar.loop_zero_steps
  FireSubgrammar.loop_succ_steps
  FireSubgrammar.loop_preserves_leaves_mod2
  FireSubgrammar.t13
  FireSubgrammar.t13_pure
  FireSubgrammar.t13_fold
  FireSubgrammar.t13_leaf_parity_odd
  FireSubgrammar.t13_xnor_eternal
  FireSubgrammar.t13_non_collapsing

/-- info: 'FireSubgrammar.gEvenAut2_step_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireSubgrammar.gEvenAut2_step_closed

/-- info: 'FireSubgrammar.gEvenAut2_sound_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireSubgrammar.gEvenAut2_sound_cert

/-- info: 'FireSubgrammar.GEven2Frozen.ap3_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireSubgrammar.GEven2Frozen.ap3_eternal

/-- info: 'FireSubgrammar.loop_preserves_leaves_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireSubgrammar.loop_preserves_leaves_mod2

/-- info: 'FireSubgrammar.t13_leaf_parity_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireSubgrammar.t13_leaf_parity_odd

/-- info: 'FireSubgrammar.t13_xnor_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireSubgrammar.t13_xnor_eternal

/-- info: 'FireSubgrammar.t13_non_collapsing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireSubgrammar.t13_non_collapsing

-- FireCertComplete (Parametric Aperiodic3 shielding refuting gEvenAut2 completeness +
-- two-parameter t13 counter breakout firing 2-state XNOR at exact step 6*(k+m)+16)
#audit_clean
  FireCertComplete.ap3_apps_ones
  FireCertComplete.ap3_app_11
  FireCertComplete.ap3_S_1
  FireCertComplete.ap3_S_11
  FireCertComplete.ap3_S_111
  FireCertComplete.shY
  FireCertComplete.shX
  FireCertComplete.shA
  FireCertComplete.shield
  FireCertComplete.shY_pure
  FireCertComplete.shY_ap3
  FireCertComplete.shX_pure
  FireCertComplete.shX_ap3
  FireCertComplete.shA_pure
  FireCertComplete.shA_ap3
  FireCertComplete.shield_pure
  FireCertComplete.gEvenAut2_app_err_left
  FireCertComplete.gEvenAut2_app_err_right
  FireCertComplete.gEvenAut2_apps_err
  FireCertComplete.shY_err
  FireCertComplete.shX_err
  FireCertComplete.shA_err
  FireCertComplete.shield_phase_A_succ
  FireCertComplete.shield_phase_A_zero
  FireCertComplete.shield_phase_Y
  FireCertComplete.shield_phase_X
  FireCertComplete.shield_countdown
  FireCertComplete.shield_full_cycle
  FireCertComplete.shield_loop_never_2
  FireCertComplete.shield_preamble
  FireCertComplete.shield_ap3_eternal
  FireCertComplete.shield_never_gEvenAut2
  FireCertComplete.uBomb
  FireCertComplete.uBomb_pure
  FireCertComplete.uBomb_ap3
  FireCertComplete.uBomb_fires_one
  FireCertComplete.shieldBomb
  FireCertComplete.shieldBomb_pure
  FireCertComplete.shieldBomb_fold
  FireCertComplete.shieldBomb_eternal
  FireCertComplete.gEvenAut2_eval_uBomb
  FireCertComplete.shieldBomb_not_cert_gEvenAut2
  FireCertComplete.shieldBomb_not_gEven2Frozen_0
  FireCertComplete.D
  FireCertComplete.D_pure
  FireCertComplete.D_leaves_odd
  FireCertComplete.breakout
  FireCertComplete.breakout_pure
  FireCertComplete.C_fold
  FireCertComplete.D_fold
  FireCertComplete.breakout_fold
  FireCertComplete.ss_countdown_steps
  FireCertComplete.D_eq_SS
  FireCertComplete.breakout_k_countdown
  FireCertComplete.breakout_m_launch
  FireCertComplete.breakout_d_countdown
  FireCertComplete.breakout_d0_fires
  FireCertComplete.breakout_leaves_odd_0
  FireCertComplete.breakout_exact
  FireCertComplete.breakout_odd_before
  FireCertComplete.breakout_fires_exact
  FireCertComplete.breakout_xnor_fires
  FireCertComplete.no_bounded_step_xnor_bot

/-- info: 'FireCertComplete.shield_ap3_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireCertComplete.shield_ap3_eternal

/-- info: 'FireCertComplete.shieldBomb_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireCertComplete.shieldBomb_eternal

/-- info: 'FireCertComplete.shieldBomb_not_cert_gEvenAut2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireCertComplete.shieldBomb_not_cert_gEvenAut2

/-- info: 'FireCertComplete.shieldBomb_not_gEven2Frozen_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireCertComplete.shieldBomb_not_gEven2Frozen_0

/-- info: 'FireCertComplete.breakout_fold' depends on axioms: [propext] -/
#guard_msgs in #print axioms FireCertComplete.breakout_fold

/-- info: 'FireCertComplete.breakout_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireCertComplete.breakout_exact

/-- info: 'FireCertComplete.breakout_xnor_fires' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireCertComplete.breakout_xnor_fires

/-- info: 'FireCertComplete.no_bounded_step_xnor_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireCertComplete.no_bounded_step_xnor_bot

-- FireTwoState27 (Complete unconditional NOR & NAND impossibility: 13/16 tables = 27/32 pairs,
-- plus exact parity-conditional firing shield (sPow k (S S)) for Aperiodic3 target 2)
#audit_clean
  FireTwoState27.tsize
  FireTwoState27.tsize_le_apps
  FireTwoState27.step_ne_S
  FireTwoState27.step_ne_S_app
  FireTwoState27.nor_no_step_to_S_ab
  FireTwoState27.nor_no_pred_S_abc
  FireTwoState27.nor_steps_eq_S_abc
  FireTwoState27.nor_no_uncollapsed_const
  FireTwoState27.nand_no_step_to_S_ab
  FireTwoState27.nand_no_pred_S_abc
  FireTwoState27.nand_steps_eq_S_abc
  FireTwoState27.nand_no_uncollapsed_const
  FireTwoState27.outConst_of_right_reset
  FireTwoState27.evalTab_const_of_eternal_two_state
  FireTwoState27.no_package_of_two_state_trivial_out
  FireTwoState27.no_package_of_two_state_nor
  FireTwoState27.no_package_of_two_state_nand
  FireTwoState27.no_package_of_two_state_13
  FireTwoState27.sPow
  FireTwoState27.sPow_pure
  FireTwoState27.sPow_SS_ap3
  FireTwoState27.shield_sPow_fold
  FireTwoState27.shield_fires_3_of_ap3_zero
  FireTwoState27.shield_parity_fire_iff

/-- info: 'FireTwoState27.nor_no_uncollapsed_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState27.nor_no_uncollapsed_const

/-- info: 'FireTwoState27.nand_no_uncollapsed_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState27.nand_no_uncollapsed_const

/-- info: 'FireTwoState27.no_package_of_two_state_nor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState27.no_package_of_two_state_nor

/-- info: 'FireTwoState27.no_package_of_two_state_nand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState27.no_package_of_two_state_nand

/-- info: 'FireTwoState27.no_package_of_two_state_13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState27.no_package_of_two_state_13

/-- info: 'FireTwoState27.shield_sPow_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState27.shield_sPow_fold

/-- info: 'FireTwoState27.shield_parity_fire_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireTwoState27.shield_parity_fire_iff

/-! ### `Ski.FireStep3`: first-firing minimality for the `Aperiodic3` shield -/

/-- info: 'FireStep3.eval_shY_of_zero' does not depend on any axioms -/
#guard_msgs in #print axioms FireStep3.eval_shY_of_zero

/-- info: 'FireStep3.eval_orb_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms FireStep3.eval_orb_zero

/-- info: 'FireStep3.eval_orb_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms FireStep3.eval_orb_one

/-- info: 'FireStep3.eval_orb_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireStep3.eval_orb_two

/-- info: 'FireStep3.shield_not_fires_before_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireStep3.shield_not_fires_before_3

/-- info: 'FireStep3.shield_first_fire_eq_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireStep3.shield_first_fire_eq_3

/-- info: 'FireStep3.shield_sPow_first_fire_eq_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireStep3.shield_sPow_first_fire_eq_3

#audit_clean FireStep3.eval_shY_of_zero FireStep3.eval_orb_zero FireStep3.eval_orb_one
  FireStep3.eval_orb_two FireStep3.shield_not_fires_before_3 FireStep3.shield_first_fire_eq_3
  FireStep3.shield_sPow_first_fire_eq_3

-- Step2Count (2026-12-25): Step2Reload's run with the count in the statements.
#audit_clean Step2Count.decT_closed Step2Count.passLen_mono_m Step2Count.dec_step_lit
  Step2Count.decs_exact Step2Count.zero_reload_exact Step2Count.pass_exact
  Step2Count.run_exact Step2Count.run_countdown Step2Count.decT_lt
  Step2Count.decT_lt_passLen Step2Count.pass_len_closed Step2Count.pass_len_lt
  Step2Count.countdown Step2Count.order Step2Count.nw_o_inj Step2Count.nw_o_ne_hl

/-- info: 'Step2Count.pass_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Count.pass_exact

/-- info: 'Step2Count.run_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Count.run_exact

/-- info: 'Step2Count.run_countdown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Count.run_countdown

/-- info: 'Step2Count.pass_len_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Count.pass_len_lt

/-- info: 'Step2Count.countdown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Count.countdown

/-- info: 'Step2Count.order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Step2Count.order

-- A2Parts (2026-12-25): the parts of a changing reload, each one head run.
#audit_clean A2Parts.hf_pair A2Parts.fac_rule A2Parts.delta_zv A2Parts.px_launches A2Parts.delta_pair
  A2Parts.lazy_create A2Parts.lazy_zv A2Parts.half_create A2Parts.half_launch A2Parts.half_delivers
  A2Parts.half_zv_lands A2Parts.sdelta_zv A2Parts.sdelta_cv A2Parts.beta_delivers A2Parts.rd_proxy A2Parts.closed
  A2Parts.sdelta_cv_last A2Parts.sdelta_launch A2Parts.lazy_launch

-- Step2Calls (2026-12-25): the count a walker reads in Step2Reload: calls of the marked generation pair.
#audit_clean Step2Calls.rep_add Step2Calls.GoT.of_go Step2Calls.GoT.trans Step2Calls.GoT.cast Step2Calls.GoT.call
  Step2Calls.Pair2T.gen0 Step2Calls.Pair2T.nw_o Step2Calls.Pair2T.reload Step2Calls.a1K_rule
  Step2Calls.dec_step Step2Calls.dec_steps Step2Calls.zero_reload Step2Calls.pass Step2Calls.tot_closed
  Step2Calls.calls Step2Calls.trip Step2Calls.dec_to Step2Calls.all_trips Step2Calls.tx_pure Step2Calls.er_startK Step2Calls.erase Step2Calls.same_run
-- FireXnorShield (IMP1/IMP2 structural walls + parametric shielding & parity dispatch for BOTH targets of 2-state XNOR)
#audit_clean
  FireXnorShield.imp1_pred_S_abc_form
  FireXnorShield.imp2_eval_apps_S_iff
  FireXnorShield.imp2_eval_apps_S_false_iff
  FireXnorShield.imp2_two_step_wall
  FireXnorShield.loop_zero_steps_u
  FireXnorShield.loop_succ_steps_u
  FireXnorShield.loop_preserves_leaves_mod2_u
  FireXnorShield.xnorShieldOdd
  FireXnorShield.xnorShieldEven
  FireXnorShield.xnorShieldOdd_pure
  FireXnorShield.xnorShieldEven_pure
  FireXnorShield.xnorShieldOdd_fold
  FireXnorShield.xnorShieldEven_fold
  FireXnorShield.xnorShieldOdd_eternal
  FireXnorShield.xnorShieldEven_eternal
  FireXnorShield.xnorBomb
  FireXnorShield.xnorBomb_pure
  FireXnorShield.xnorBomb_leaves_odd
  FireXnorShield.xnorBomb_fires_one
  FireXnorShield.xnorShieldOddBomb
  FireXnorShield.xnorShieldEvenBomb
  FireXnorShield.xnorShieldOddBomb_eternal
  FireXnorShield.xnorShieldEvenBomb_eternal
  FireXnorShield.xnorShieldOddBomb_non_collapsing
  FireXnorShield.xnorShieldEvenBomb_non_collapsing
  FireXnorShield.xnorShield_parity_fire_iff

/-- info: 'FireXnorShield.imp1_pred_S_abc_form' does not depend on any axioms -/
#guard_msgs in #print axioms FireXnorShield.imp1_pred_S_abc_form

/-- info: 'FireXnorShield.imp2_eval_apps_S_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireXnorShield.imp2_eval_apps_S_iff

/-- info: 'FireXnorShield.imp2_two_step_wall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireXnorShield.imp2_two_step_wall

/-- info: 'FireXnorShield.xnorShieldOdd_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireXnorShield.xnorShieldOdd_eternal

/-- info: 'FireXnorShield.xnorShieldEven_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireXnorShield.xnorShieldEven_eternal

/-- info: 'FireXnorShield.xnorShieldOddBomb_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireXnorShield.xnorShieldOddBomb_eternal

/-- info: 'FireXnorShield.xnorShieldEvenBomb_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireXnorShield.xnorShieldEvenBomb_eternal

/-- info: 'FireXnorShield.xnorShield_parity_fire_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FireXnorShield.xnorShield_parity_fire_iff

-- A6Walls (Universal tower first-item obstruction, blocks 14/29/30 collapse, block-12 y=3, blocks 16/24 spine)
#audit_clean
  A6Walls.steps_left
  A6Walls.lemma_S_SSS_sz
  A6Walls.steps_S_x_S_eq
  A6Walls.steps_S_x_S_S_eq
  A6Walls.steps_S_x_S_t1_eq
  A6Walls.lemma_S_SS_forms
  A6Walls.lemma_S_SS_sz
  A6Walls.blk8_16_24B_eq
  A6Walls.shape8
  A6Walls.shape16
  A6Walls.shape24
  A6Walls.sSSStvB_eq
  A6Walls.fold_of_S_S_SS_t_v
  A6Walls.no_S_S_SS_t_v
  A6Walls.fold_tower_mem
  A6Walls.sSTowerB_eq
  A6Walls.no_S_S_tower_succ_t_v
  A6Walls.no_S_S_tower_t_v
  A6Walls.iterS_succ_S
  A6Walls.no_S_S_iterS_S_t_v
  A6Walls.no_fp_S_SS_tower
  A6Walls.blk14_29B_eq
  A6Walls.block14_exact
  A6Walls.block29_exact
  A6Walls.no_fp_SS_y3
  A6Walls.no_fp_SS_dead_y_blocks10
  A6Walls.blk16_24BotB_eq
  A6Walls.block16_spine
  A6Walls.block24_spine

/-- info: 'A6Walls.no_S_S_SS_t_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Walls.no_S_S_SS_t_v

/-- info: 'A6Walls.no_S_S_iterS_S_t_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Walls.no_S_S_iterS_S_t_v

/-- info: 'A6Walls.no_fp_S_SS_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Walls.no_fp_S_SS_tower

/-- info: 'A6Walls.block14_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Walls.block14_exact

/-- info: 'A6Walls.block29_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Walls.block29_exact

/-- info: 'A6Walls.no_fp_SS_dead_y_blocks10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Walls.no_fp_SS_dead_y_blocks10

/-- info: 'A6Walls.block16_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Walls.block16_spine

/-- info: 'A6Walls.block24_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Walls.block24_spine

-- SDynamics (12-leaf non-periodic & spineLen % 3-avoiding witness w12 + spineMod3Aut non-collapsing eternal)
#audit_clean
  SDynamics.A_pure
  SDynamics.w12_pure
  SDynamics.w12_leaves
  SDynamics.w12_fold
  SDynamics.B_pure
  SDynamics.spineLen_B
  SDynamics.macro6
  SDynamics.w12_init12
  SDynamics.state_step11
  SDynamics.peel_step10
  SDynamics.peel_all
  SDynamics.w12_stage
  SDynamics.stageStep_ge_12
  SDynamics.stageStep_strict_mono
  SDynamics.w12_at_stage
  SDynamics.w12_avoids_mod3
  SDynamics.w12_avoids_mod6
  SDynamics.pureS_hnf_or_step
  SDynamics.orb_app_frozen
  SDynamics.w12_avoids_mod3_all_residues
  SDynamics.spineMod3Aut_left_only
  SDynamics.spineMod3Aut_eval
  SDynamics.spineMod3Aut_actL_val
  SDynamics.spineMod3Aut_non_collapsing
  SDynamics.spineMod3Aut_has_non_collapsing_eternal
  SDynamics.w12_isStageStart_at
  SDynamics.w12_not_isStageStart_between
  SDynamics.w12_not_eventually_periodic

/-- info: 'SDynamics.w12_avoids_mod3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamics.w12_avoids_mod3

/-- info: 'SDynamics.w12_avoids_mod6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamics.w12_avoids_mod6

/-- info: 'SDynamics.w12_avoids_mod3_all_residues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamics.w12_avoids_mod3_all_residues

/-- info: 'SDynamics.spineMod3Aut_has_non_collapsing_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamics.spineMod3Aut_has_non_collapsing_eternal

/-- info: 'SDynamics.w12_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamics.w12_not_eventually_periodic

-- ClassicOpen (A6 Block 29 collapse + non-normalizing Word Problem via InfNF / FirstStable tooth-fold separation)
#audit_clean
  ClassicOpen.lemma_S_SSS_forms
  ClassicOpen.blk29CertB_eq
  ClassicOpen.not_conv_hnf2_first_fold
  ClassicOpen.no_S_S_SSS_t_v
  ClassicOpen.no_S_S_SSSS_t_v
  ClassicOpen.block29_exact_12
  ClassicOpen.infNF_cut_conv
  ClassicOpen.firstStable?_sound
  ClassicOpen.toothFold?_conv
  ClassicOpen.not_conv_of_toothFold?_ne
  ClassicOpen.W8_pure
  ClassicOpen.XT_pure
  ClassicOpen.canonTeethB_eq
  ClassicOpen.canonical_fold36_pairwise_not_conv
  ClassicOpen.block16_tooth2_fold
  ClassicOpen.block24_tooth2_fold

/-- info: 'ClassicOpen.no_S_S_SSS_t_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen.no_S_S_SSS_t_v

/-- info: 'ClassicOpen.no_S_S_SSSS_t_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen.no_S_S_SSSS_t_v

/-- info: 'ClassicOpen.block29_exact_12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen.block29_exact_12

/-- info: 'ClassicOpen.infNF_cut_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen.infNF_cut_conv

/-- info: 'ClassicOpen.not_conv_of_toothFold?_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen.not_conv_of_toothFold?_ne

/-- info: 'ClassicOpen.canonical_fold36_pairwise_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen.canonical_fold36_pairwise_not_conv

/-- info: 'ClassicOpen.block16_tooth2_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen.block16_tooth2_fold

/-- info: 'ClassicOpen.block24_tooth2_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen.block24_tooth2_fold

-- WeakBases (Sharp phase transitions in weak combinator bases extending S)
#audit_clean
  WeakBases.pureSI_of_pureS
  WeakBases.pureSI_step
  WeakBases.pureSI_steps
  WeakBases.pureSI_wstep
  WeakBases.pureSI_wsteps
  WeakBases.pureSI_pointwise_fp
  WeakBases.pureSI_M
  WeakBases.mockingbird_wsteps
  WeakBases.pureSI_omega
  WeakBases.omega_wstep_cycle
  WeakBases.mockingbird_conv
  WeakBases.ofTermSI_inBasis
  WeakBases.BSteps.single
  WeakBases.BSteps.trans
  WeakBases.BSteps.appL
  WeakBases.BSteps.appR
  WeakBases.ofTermSI_wstep
  WeakBases.ofTermSI_wsteps
  WeakBases.bconv_of_bsteps
  WeakBases.varCount_of_inBasis
  WeakBases.varCount_mono_step
  WeakBases.varCount_mono
  WeakBases.no_K_in_nonerasing
  WeakBases.no_c0_in_nonerasing
  WeakBases.isApp_bstep
  WeakBases.isApp_bconv
  WeakBases.no_I_without_I
  WeakBases.evalM2_bstep
  WeakBases.evalM2_bconv
  WeakBases.no_C_in_SBWI
  WeakBases.no_T_in_SBWI
  WeakBases.no_J_in_SBWI
  WeakBases.varCountAll_of_inBasis
  WeakBases.varCountAll_mono_step
  WeakBases.rightVarLe1_of_inBasis
  WeakBases.rightVarLe1_bstep_eq
  WeakBases.noLinRightNest_bsteps
  WeakBases.no_B_in_SCWTI
  WeakBases.appM3_I
  WeakBases.appM3_S
  WeakBases.evalM3_closed
  WeakBases.evalM3_bstep
  WeakBases.evalM3_bconv
  WeakBases.no_W_in_SI
  WeakBases.no_B_in_SI
  WeakBases.no_C_in_SI
  WeakBases.no_T_in_SI
  WeakBases.no_K_in_SI
  WeakBases.no_c0_in_SI
  WeakBases.no_c2_in_SI
  WeakBases.no_J_in_SI
  WeakBases.siOnlyRightX_step
  WeakBases.siOnlyRightX_bsteps
  WeakBases.varCount_iterApp_1
  WeakBases.no_church_ge_two_in_SI
  WeakBases.W_st_inBasis
  WeakBases.M_st_inBasis
  WeakBases.W_st_spec
  WeakBases.M_st_spec
  WeakBases.churchSBI_inBasis
  WeakBases.churchSBI_spec
  WeakBases.W_sbci_inBasis
  WeakBases.T_sbci_inBasis
  WeakBases.Y_sbci_inBasis
  WeakBases.W_sbci_spec
  WeakBases.T_sbci_spec
  WeakBases.Y_sbci_conv
  WeakBases.sbci_minimal_phase_transition
  WeakBases.T_ij_inBasis
  WeakBases.Q_ij_inBasis
  WeakBases.R_ij_inBasis
  WeakBases.C_ij_inBasis
  WeakBases.B_ij_inBasis
  WeakBases.W_ij_inBasis
  WeakBases.S_ij_inBasis
  WeakBases.T_ij_spec
  WeakBases.Q_ij_spec
  WeakBases.R_ij_spec
  WeakBases.C_ij_spec
  WeakBases.B_ij_spec
  WeakBases.W_ij_spec
  WeakBases.S_ij_spec
  WeakBases.rosser_IJ_lambdaI_complete

/-- info: 'WeakBases.pureSI_pointwise_fp' does not depend on any axioms -/
#guard_msgs in #print axioms WeakBases.pureSI_pointwise_fp

/-- info: 'WeakBases.no_K_in_nonerasing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakBases.no_K_in_nonerasing

/-- info: 'WeakBases.no_I_without_I' depends on axioms: [propext] -/
#guard_msgs in #print axioms WeakBases.no_I_without_I

/-- info: 'WeakBases.no_C_in_SBWI' depends on axioms: [propext] -/
#guard_msgs in #print axioms WeakBases.no_C_in_SBWI

/-- info: 'WeakBases.no_B_in_SCWTI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakBases.no_B_in_SCWTI

/-- info: 'WeakBases.no_W_in_SI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakBases.no_W_in_SI

/-- info: 'WeakBases.no_church_ge_two_in_SI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakBases.no_church_ge_two_in_SI

/-- info: 'WeakBases.churchSBI_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms WeakBases.churchSBI_spec

/-- info: 'WeakBases.Y_sbci_conv' depends on axioms: [propext] -/
#guard_msgs in #print axioms WeakBases.Y_sbci_conv

/-- info: 'WeakBases.sbci_minimal_phase_transition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WeakBases.sbci_minimal_phase_transition

/-- info: 'WeakBases.rosser_IJ_lambdaI_complete' depends on axioms: [propext] -/
#guard_msgs in #print axioms WeakBases.rosser_IJ_lambdaI_complete

-- CubeInterior (Decidability & computational power on the 3-axis cube interior)
#audit_clean
  CubeInterior.appsL_step
  CubeInterior.appsL_steps
  CubeInterior.steps_of_step_eval
  CubeInterior.stepsN_of_steps
  CubeInterior.stepsN_det_step
  CubeInterior.stepsN_det_steps
  CubeInterior.div_M_of_steps_M_aux
  CubeInterior.div_M_of_steps_M
  CubeInterior.omega_no_whnf
  CubeInterior.pureSI_iterSI
  CubeInterior.fib_shift
  CubeInterior.iterSI_steps_fib
  CubeInterior.pureS_fib
  CubeInterior.wstep_of_step
  CubeInterior.wsteps_of_steps
  CubeInterior.pureS_wstep
  CubeInterior.pureS_wsteps
  CubeInterior.no_eval_of_wsteps_bot
  CubeInterior.stepH?_sound
  CubeInterior.whnf_of_isWhnfB
  CubeInterior.eval_of_runWhnfB
  CubeInterior.iterSI_0_I_M_eval
  CubeInterior.iterSI_1_I_M_no_whnf
  CubeInterior.iterSI_4_S_SS_eval
  CubeInterior.iterSI_5_S_SS_no_whnf
  CubeInterior.iterSI_5_S_S_eval
  CubeInterior.iterSI_6_S_S_no_whnf
  CubeInterior.fib_wsteps_congr
  CubeInterior.iterSI_6_I_S_eval
  CubeInterior.iterSI_7_I_S_no_whnf
  CubeInterior.si_breaks_C4_tower_collapse
  CubeInterior.succ_sbi_inBasis
  CubeInterior.add_sbi_inBasis
  CubeInterior.mul_sbi_inBasis
  CubeInterior.Theta_sbi_inBasis
  CubeInterior.iterApp_add
  CubeInterior.succ_sbi_spec
  CubeInterior.add_sbi_spec
  CubeInterior.iterApp_churchSBI
  CubeInterior.mul_sbi_spec
  CubeInterior.Theta_sbi_spec
  CubeInterior.no_pair_in_SBWI
  CubeInterior.noClosedRightOfX_of_var0_zero
  CubeInterior.noClosedRightOfX_bstep
  CubeInterior.yBeforeX_bstep
  CubeInterior.doubleYFreeOfX_bstep
  CubeInterior.noW_SBI_step
  CubeInterior.noW_SBI_bsteps
  CubeInterior.no_W_in_SBI
  CubeInterior.appMSB_S
  CubeInterior.appMSB_B
  CubeInterior.evalMSB_closed
  CubeInterior.evalMSB_bstep
  CubeInterior.evalMSB_bconv
  CubeInterior.no_W_in_SB
  CubeInterior.no_T_in_SB
  CubeInterior.appMSBCWJ_S
  CubeInterior.appMSBCWJ_B
  CubeInterior.appMSBCWJ_C
  CubeInterior.appMSBCWJ_W
  CubeInterior.appMSBCWJ_J
  CubeInterior.evalMSBCWJ_closed
  CubeInterior.evalMSBCWJ_bstep
  CubeInterior.evalMSBCWJ_bconv
  CubeInterior.no_T_in_SBCWJ
  CubeInterior.no_M_in_SBCWJ
  CubeInterior.cube_interior_summary

/-- info: 'CubeInterior.omega_no_whnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeInterior.omega_no_whnf

/-- info: 'CubeInterior.si_breaks_C4_tower_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeInterior.si_breaks_C4_tower_collapse

/-- info: 'CubeInterior.add_sbi_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeInterior.add_sbi_spec

/-- info: 'CubeInterior.mul_sbi_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeInterior.mul_sbi_spec

/-- info: 'CubeInterior.Theta_sbi_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms CubeInterior.Theta_sbi_spec

/-- info: 'CubeInterior.no_pair_in_SBWI' depends on axioms: [propext] -/
#guard_msgs in #print axioms CubeInterior.no_pair_in_SBWI

/-- info: 'CubeInterior.no_W_in_SBI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeInterior.no_W_in_SBI

/-- info: 'CubeInterior.no_W_in_SB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeInterior.no_W_in_SB

/-- info: 'CubeInterior.no_T_in_SBCWJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeInterior.no_T_in_SBCWJ

/-- info: 'CubeInterior.cube_interior_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeInterior.cube_interior_summary

-- SI3Decidability ({S,B,W,I} Church lower bound phi(n)>=n, sharp {S,B,C,I} crossings, {S,I} DivSI)
#audit_clean
  SI3Decidability.cnCount_of_sbwi
  SI3Decidability.cnCount_iterApp_vars
  SI3Decidability.varCount_iterApp_0
  SI3Decidability.varCount_iterApp_general
  SI3Decidability.cnCount_iterApp_general
  SI3Decidability.cnStep_varCount_mono
  SI3Decidability.noClosedRightOfCn_of_zero
  SI3Decidability.noClosedRightOfCn_iterApp
  SI3Decidability.hasActive_of_noClosed_cnStep
  SI3Decidability.cnCount_zero_step
  SI3Decidability.noClosedRightOfCn_step
  SI3Decidability.sbwiChurchInv_step
  SI3Decidability.sbwiChurchInv_steps
  SI3Decidability.sbwi_church_lower_bound
  SI3Decidability.no_pred_in_SBWI
  SI3Decidability.no_bounded_test_in_SBWI
  SI3Decidability.noClosedRightOfX_sbwi_step
  SI3Decidability.noClosedRightOfX_sbwi_bsteps
  SI3Decidability.no_absorb_in_SBWI
  SI3Decidability.absorb_sbci_inBasis
  SI3Decidability.pair_sbci_inBasis
  SI3Decidability.absorb_sbci_spec
  SI3Decidability.pair_sbci_spec
  SI3Decidability.church_absorb_spec
  SI3Decidability.siState_app_ge1
  SI3Decidability.siState_div_of_ge1
  SI3Decidability.divSI_no_whnf_aux
  SI3Decidability.divSI_no_whnf
  SI3Decidability.iterSI_3_S_I_eval
  SI3Decidability.iterSI_4_S_I_no_whnf
  SI3Decidability.si_five_adjacent_hnf_separations
  SI3Decidability.si3_summary

/-- info: 'SI3Decidability.sbwi_church_lower_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI3Decidability.sbwi_church_lower_bound

/-- info: 'SI3Decidability.no_pred_in_SBWI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI3Decidability.no_pred_in_SBWI

/-- info: 'SI3Decidability.no_bounded_test_in_SBWI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI3Decidability.no_bounded_test_in_SBWI

/-- info: 'SI3Decidability.no_absorb_in_SBWI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI3Decidability.no_absorb_in_SBWI

/-- info: 'SI3Decidability.absorb_sbci_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI3Decidability.absorb_sbci_spec

/-- info: 'SI3Decidability.pair_sbci_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI3Decidability.pair_sbci_spec

/-- info: 'SI3Decidability.divSI_no_whnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI3Decidability.divSI_no_whnf

/-- info: 'SI3Decidability.si_five_adjacent_hnf_separations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI3Decidability.si_five_adjacent_hnf_separations

/-- info: 'SI3Decidability.si3_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI3Decidability.si3_summary

-- HelperComplete (which non-erasing helpers complete S: the criterion over the 64 helper sets)
#audit_clean
  HelperComplete.inBasis_mono
  HelperComplete.bstep_mono
  HelperComplete.bsteps_mono
  HelperComplete.R_bt_inBasis
  HelperComplete.C_bt_inBasis
  HelperComplete.R_bt_spec
  HelperComplete.C_bt_spec
  HelperComplete.no_B_without_BJ
  HelperComplete.sub_IJ
  HelperComplete.sub_ST
  HelperComplete.sub_SBCI
  HelperComplete.complete_iff
  HelperComplete.no_C_without_CTJ
  HelperComplete.W_sci_spec
  HelperComplete.complete_iff_criterion
  HelperComplete.criterion_count

/-- info: 'HelperComplete.complete_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HelperComplete.complete_iff
-- SDynamicsMin (sharp 8-leaf non-periodic w8 + 11-leaf eternal mod-5 avoider w11)
#audit_clean
  SDynamicsMin.hdS_apps
  SDynamicsMin.step?_apps
  SDynamicsMin.orb_S_apps
  SDynamicsMin.spineLen_apps_add
  SDynamicsMin.apps_headArgs
  SDynamicsMin.leaves_pos
  SDynamicsMin.mem_allPureSFuel
  SDynamicsMin.no_bot_of_sz_check
  SDynamicsMin.no_bot_le_seven
  SDynamicsMin.le_seven_has_hnf
  SDynamicsMin.w8_pure
  SDynamicsMin.w8_leaves
  SDynamicsMin.w8_fold
  SDynamicsMin.w8_block10
  SDynamicsMin.w8_unwind
  SDynamicsMin.w8_stage_step
  SDynamicsMin.w8_init104
  SDynamicsMin.w8_stage_orbit
  SDynamicsMin.w8_spike4_at_stage
  SDynamicsMin.w8_no_spike4_interior
  SDynamicsMin.stageStep8_ge
  SDynamicsMin.w8_not_eventually_periodic
  SDynamicsMin.min_nonperiodic_size_eight
  SDynamicsMin.w11_pure
  SDynamicsMin.w11_leaves
  SDynamicsMin.w11_fold
  SDynamicsMin.C11_eq_W11_inner
  SDynamicsMin.w11_core10
  SDynamicsMin.w11_finish_W
  SDynamicsMin.w11_finish_Base
  SDynamicsMin.w11_intro
  SDynamicsMin.w11_peel
  SDynamicsMin.w11_base
  SDynamicsMin.w11_peel_all
  SDynamicsMin.w11_stage_step
  SDynamicsMin.w11_init19
  SDynamicsMin.w11_prefix_avoids_mod5
  SDynamicsMin.w11_stage_orbit
  SDynamicsMin.stageStep11_ge
  SDynamicsMin.stageStep11_cover
  SDynamicsMin.w11_avoids_mod5
  SDynamicsMin.w11_not_eventually_periodic
  SDynamicsMin.padS_pure
  SDynamicsMin.padS_fold36
  SDynamicsMin.padS_leaves
  SDynamicsMin.padS_orb
  SDynamicsMin.padS_spineLen
  SDynamicsMin.w11_avoids_mod5_all_residues
  SDynamicsMin.spineMod5Aut_left_only
  SDynamicsMin.spineMod5Aut_eval
  SDynamicsMin.spineMod5Aut_actL_val
  SDynamicsMin.spineMod5Aut_non_collapsing
  SDynamicsMin.spineMod5Aut_has_non_collapsing_eternal

/-- info: 'SDynamicsMin.no_bot_le_seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsMin.no_bot_le_seven

/-- info: 'SDynamicsMin.le_seven_has_hnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsMin.le_seven_has_hnf

/-- info: 'SDynamicsMin.w8_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsMin.w8_not_eventually_periodic

/-- info: 'SDynamicsMin.min_nonperiodic_size_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsMin.min_nonperiodic_size_eight

/-- info: 'SDynamicsMin.w11_avoids_mod5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsMin.w11_avoids_mod5

/-- info: 'SDynamicsMin.w11_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsMin.w11_not_eventually_periodic

/-- info: 'SDynamicsMin.w11_avoids_mod5_all_residues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsMin.w11_avoids_mod5_all_residues

/-- info: 'SDynamicsMin.spineMod5Aut_has_non_collapsing_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsMin.spineMod5Aut_has_non_collapsing_eternal

-- SINoCompose ({S, I} cannot compose: a model with S = I; exactly one Church numeral, by conversion)
#audit_clean
  SINoCompose.app_S
  SINoCompose.eval_closed
  SINoCompose.eval_closed_app
  SINoCompose.eval_bstep
  SINoCompose.eval_bconv
  SINoCompose.app_app
  SINoCompose.last_arg
  SINoCompose.eval_iterApp
  SINoCompose.church_iff
  SINoCompose.no_B
  SINoCompose.no_C
  SINoCompose.no_W
  SINoCompose.no_T
  SINoCompose.no_K
  SINoCompose.no_J

/-- info: 'SINoCompose.church_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SINoCompose.church_iff

-- ChurchFloor (with C the Church floor of {S, B, W, I} fails: B B (C I I) sends every c_n to c_1)
#audit_clean
  ChurchFloor.one_sbci_inBasis
  ChurchFloor.sub_SBI_SBCI
  ChurchFloor.one_sbci_steps
  ChurchFloor.one_sbci_spec
  ChurchFloor.wt_mk
  ChurchFloor.mk_back
  ChurchFloor.wt_mono
  ChurchFloor.P_step
  ChurchFloor.num_normal
  ChurchFloor.er_comb
  ChurchFloor.lift
  ChurchFloor.er_em
  ChurchFloor.em_nm
  ChurchFloor.em_P
  ChurchFloor.em_wt
  ChurchFloor.vs_closed
  ChurchFloor.wt_final
  ChurchFloor.run
  ChurchFloor.floor_terms
  ChurchFloor.no_pred_terms
  ChurchFloor.no_bounded_test_terms

/-- info: 'ChurchFloor.floor_terms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ChurchFloor.floor_terms

-- HelperTable (which basis {S} ∪ H defines which helper: the complete table, def_iff)
#audit_clean
  HelperTable.defJ_mono
  HelperTable.J_of_inBasis
  HelperTable.J_of_spec
  HelperTable.B_of_inBasis
  HelperTable.T_of_spec
  HelperTable.Q_of_spec
  HelperTable.R_of_spec
  HelperTable.C_of_spec
  HelperTable.B_of_spec
  HelperTable.defB_of_defJ
  HelperTable.sub_addI
  HelperTable.no_J_without_BJ
  HelperTable.W_sc_spec
  HelperTable.B_tj_inBasis
  HelperTable.C_tj_inBasis
  HelperTable.R_tj_spec
  HelperTable.C_tj_spec
  HelperTable.Q_tj_spec
  HelperTable.B_tj_spec
  HelperTable.no_step_to_var
  HelperTable.eq_of_no_pred
  HelperTable.no_pred_C
  HelperTable.no_pred_B
  HelperTable.no_pred_W
  HelperTable.varCount_zero_step
  HelperTable.lastZ_step
  HelperTable.lastZ_steps
  HelperTable.defW_of
  HelperTable.defT_of
  HelperTable.defC_of
  HelperTable.defB_of
  HelperTable.defJ_of
  HelperTable.not_defI
  HelperTable.not_defC_noTJ
  HelperTable.not_defC_noTI
  HelperTable.not_defC_noBJ
  HelperTable.not_defB_noJ
  HelperTable.not_defB_noTI
  HelperTable.not_defT_noCJ
  HelperTable.not_defT_noI
  HelperTable.not_defJ_noCT
  HelperTable.not_defW_noJ
  HelperTable.not_defW_noI
  HelperTable.table_complete
  HelperTable.pos_sound
  HelperTable.neg_sound
  HelperTable.def_iff
  HelperTable.table_counts
  HelperTable.G_tj_spec
  HelperTable.W_tj_spec
  HelperTable.S_tj_spec
  HelperTable.S_tj_inBasis

/-- info: 'HelperTable.def_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HelperTable.def_iff

-- BConfluence (the basis calculus BStep is confluent, for every basis; conversion to a normal form is reduction)
#audit_clean
  BConfluence.Par.refl
  BConfluence.par_of_bstep
  BConfluence.bsteps_app
  BConfluence.bsteps_of_par
  BConfluence.dev_I
  BConfluence.dev_T
  BConfluence.dev_W
  BConfluence.dev_S
  BConfluence.dev_B
  BConfluence.dev_C
  BConfluence.dev_J
  BConfluence.par_dev
  BConfluence.pars_of_bsteps
  BConfluence.bsteps_of_pars
  BConfluence.par_strip
  BConfluence.pars_confluent
  BConfluence.church_rosser
  BConfluence.bconv_join
  BConfluence.eq_of_bsteps_normal
  BConfluence.bconv_normal
  BConfluence.normal_unique
  BConfluence.normal_of_varOnly
  BConfluence.varOnly_iterApp
  BConfluence.subst_closed
  BConfluence.bstep_subst
  BConfluence.bsteps_subst

/-- info: 'BConfluence.church_rosser' depends on axioms: [propext] -/
#guard_msgs in #print axioms BConfluence.church_rosser

-- ConvUpgrade (the SI-series negatives for conversion: the helper table, the Church floor, the absorber)
#audit_clean
  ConvUpgrade.defconv_iff_def
  ConvUpgrade.defconv_iff
  ConvUpgrade.floor_terms_conv
  ConvUpgrade.no_pred_terms_conv
  ConvUpgrade.normal_xIy
  ConvUpgrade.no_absorb_conv
  ConvUpgrade.no_bounded_test_terms_conv
  ConvUpgrade.no_W_in_SBI_conv
  ConvUpgrade.no_church_ge_two_in_SI_conv
  ConvUpgrade.complete_iff_defconv

/-- info: 'ConvUpgrade.defconv_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ConvUpgrade.defconv_iff

-- FullTable (definability of each of S, B, C, W, T, I, J over every one of the 128 bases: def7_iff)
#audit_clean
  FullTable.varCount_eq_step
  FullTable.varCount_eq_steps
  FullTable.not_defS_linear
  FullTable.not_defW_linear
  FullTable.not_defJ_linear
  FullTable.argOne_of_inBasis
  FullTable.oneVar_step
  FullTable.argOne_step
  FullTable.argOne_steps
  FullTable.oneVar_var
  FullTable.argOne_start3
  FullTable.not_defS_noBJ
  FullTable.scan_fixed
  FullTable.scan_idem
  FullTable.scan_step
  FullTable.scan_steps
  FullTable.scan_closed
  FullTable.not_defS_noCTJ
  FullTable.not_argYZ_of_inBasis
  FullTable.no_pred_yz
  FullTable.argYZ_back
  FullTable.not_defS_noBTI
  FullTable.no_step_to_comb
  FullTable.no_pred_xz
  FullTable.pred_T1
  FullTable.pred_T2
  FullTable.pred_T3
  FullTable.closure3
  FullTable.not_defS_noCTI
  FullTable.W_cj_inBasis
  FullTable.CC_spec
  FullTable.CCC_spec
  FullTable.core_cj
  FullTable.P_cj_spec
  FullTable.G_cj_spec
  FullTable.W_cj_spec
  FullTable.S_of_spec
  FullTable.J_of2_spec
  FullTable.S_of_inBasis
  FullTable.J_of2_inBasis
  FullTable.pos7_sound
  FullTable.neg7_sound
  FullTable.def7_iff
  FullTable.table7_counts
  FullTable.complete7_iff
  FullTable.convS_iff
  FullTable.conv7_iff

/-- info: 'FullTable.def7_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms FullTable.def7_iff

-- TypedTable, TypedWeight (definability with simple types over every one of the 128 bases: tdef7_iff)
#audit_clean
  TypedTable.HasTy.S
  TypedTable.HasTy.B
  TypedTable.HasTy.C
  TypedTable.HasTy.W
  TypedTable.HasTy.T
  TypedTable.HasTy.I
  TypedTable.HasTy.J
  TypedTable.def7_of_tdef
  TypedTable.impl_self
  TypedTable.T_ci_ty
  TypedTable.R_bt_ty
  TypedTable.C_bt_ty
  TypedTable.W_sc_ty
  TypedTable.W_st_ty
  TypedTable.S_of_ty
  TypedTable.J_of2_ty
  TypedTable.Mat.ev_pt
  TypedTable.Mat.sound
  TypedTable.Mat.valid_of_hasTy
  TypedTable.Mat.valid_of_tdef
  TypedTable.matIJ_mp
  TypedTable.matSWIJ_mp
  TypedTable.matL3_mp
  TypedTable.matBIJ_mp
  TypedTable.matIJ_valid
  TypedTable.matSWIJ_valid
  TypedTable.matL3_valid
  TypedTable.matBIJ_valid
  TypedTable.implC
  TypedTable.implW
  TypedTable.implS
  TypedTable.tpos7_sound
  TypedTable.mneg_sound
  TypedTable.mneg7_sound
  TypedTable.tpos7_mneg7
  TypedTable.mtable7_counts
  TypedTable.RStep.toBStep
  TypedTable.RStep.count_le
  TypedTable.RSteps.count_le
  TypedTable.lw_eq
  TypedTable.good_nonneg
  TypedTable.closed_of_lw_zero
  TypedTable.good_of_noComb
  TypedTable.erase_app_inv
  TypedTable.erase_comb_inv
  TypedTable.aty_app_inv
  TypedTable.aty_comb_inv
  TypedTable.lift_step
  TypedTable.rsteps_of_typed
  TypedTable.annotate
  TypedTable.ctx_pos
  TypedTable.rsteps3
  TypedTable.rsteps2
  TypedTable.word_length
  TypedTable.word_nil
  TypedTable.word_of_inBasis
  TypedTable.word_step_noCT
  TypedTable.word_steps_noCT
  TypedTable.not_tdefT_noCT
  TypedTable.not_tdefC_noCT
  TypedTable.word_step_noSCT
  TypedTable.firstYZ_dup
  TypedTable.firstYZ_steps
  TypedTable.not_tdefS_noSCT
  TypedTable.rightVar_rstep
  TypedTable.rightVar_rsteps
  TypedTable.rightVar_start3
  TypedTable.not_tdefB_noB
  TypedTable.varCount_zero_of_closed
  TypedTable.argOne_rstep
  TypedTable.argOne_rsteps
  TypedTable.not_tdefS_noSB
  TypedTable.word_step_noBC
  TypedTable.lastZ_rsteps
  TypedTable.not_tdefC_noBC
  TypedTable.noComb_pos
  TypedTable.noComb_no_step
  TypedTable.srt_of_closed
  TypedTable.srt_step
  TypedTable.dup_ne
  TypedTable.invW_step
  TypedTable.invW_steps
  TypedTable.not_tdefW_noCWT
  TypedTable.matL3_basis
  TypedTable.not_tdefS_noSW
  TypedTable.not_tdefW_noSW
  TypedTable.tneg7_sound
  TypedTable.tdef7_iff
  TypedTable.ttable7_counts
  TypedTable.tpos7_J_free
  TypedTable.tconv_iff_tdef
  TypedTable.tconv7_iff

/-- info: 'TypedTable.tdef7_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TypedTable.tdef7_iff

-- TypedLogic (the typed table as a table of logics: normalization, thm7_iff)
#audit_clean
  TypedTable.pt_subst
  TypedTable.HasTy.subst'
  TypedTable.tyAs_of_gen
  TypedTable.hasTyV_of_hasTy
  TypedTable.red_exp
  TypedTable.red_neut
  TypedTable.red_comb
  TypedTable.red_of_ty
  TypedTable.normalize
  TypedTable.self_mem_sufs
  TypedTable.sufs_tail
  TypedTable.nc_suf
  TypedTable.nc_inv
  TypedTable.ctx4_flat
  TypedTable.ctx4_var
  TypedTable.ctx4_suf
  TypedTable.S_a
  TypedTable.S_ab
  TypedTable.S_abc
  TypedTable.S_b
  TypedTable.S_bc
  TypedTable.S_c
  TypedTable.B_a
  TypedTable.B_ab
  TypedTable.B_bc
  TypedTable.B_b
  TypedTable.B_c
  TypedTable.C_a
  TypedTable.C_b
  TypedTable.C_abc
  TypedTable.C_bc
  TypedTable.C_c
  TypedTable.W_a
  TypedTable.W_aab
  TypedTable.W_ab
  TypedTable.W_b
  TypedTable.T_a
  TypedTable.T_ab
  TypedTable.T_b
  TypedTable.I_a
  TypedTable.flat_dflt
  TypedTable.tdef_of_gen
  TypedTable.thm_of_tdef
  TypedTable.J_a
  TypedTable.J_abb
  TypedTable.J_bb
  TypedTable.J_b
  TypedTable.JN_count
  TypedTable.noJ_linear
  TypedTable.last_step
  TypedTable.last_steps
  TypedTable.JN_last
  TypedTable.noJ_last
  TypedTable.out_step
  TypedTable.JN_z
  TypedTable.JN_out
  TypedTable.noJ_out
  TypedTable.thm7_iff
  TypedTable.hil_iff
  TypedTable.hil7_iff
  TypedTable.thm7_J_free
  TypedTable.thm_IJ

/-- info: 'TypedTable.thm7_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TypedTable.thm7_iff

-- KTable, KNeg, KTab, KTyped (eight combinators with K: untyped table, typed table, table of logics)
#audit_clean
  KTable.KSteps.single
  KTable.KSteps.trans
  KTable.KSteps.appL
  KTable.KSteps.appR
  KTable.KStep.mono
  KTable.KSteps.mono
  KTable.KIn.mono
  KTable.Def8.mono
  KTable.Def8.self
  KTable.vsub_ap
  KTable.vsub_rhs
  KTable.kstep_vsub
  KTable.ksteps_vsub
  KTable.vsub_closed
  KTable.def8_of_vars
  KTable.csub_ap
  KTable.csub_rhs
  KTable.kstep_csub
  KTable.ksteps_csub
  KTable.kin_csub
  KTable.choose8
  KTable.Def8.trans
  KTable.step1_sound
  KTable.clo_sound
  KTable.kstep_of_bstep
  KTable.ksteps_of_bsteps
  KTable.kin_lift
  KTable.def8_of_def7
  KTable.old_rule
  KTable.I_wk
  KTable.I_ck
  KTable.B_sk
  KTable.W_sk
  KTable.C_sbk
  KTable.urules_sound
  KTable.upos8_sound
  KTable.vc_closed
  KTable.vcAll_closed
  KTable.vc_le_all
  KTable.vc_zero_step
  KTable.kfree_of_kin
  KTable.inb_unl
  KTable.bstep_of_kstep
  KTable.bsteps_of_ksteps
  KTable.pos7_of_def8
  KTable.no_K_without_K
  KTable.vc_step_noSWJ
  KTable.vc_steps_noSWJ
  KTable.not_def_noSWJ
  KTable.oneVar8_step
  KTable.argOne8_closed
  KTable.oneVar8_var
  KTable.argOne8_step
  KTable.argOne8_steps
  KTable.not_def_noSBJ
  KTable.vcAll_zero_step
  KTable.no_step_var
  KTable.pz_step
  KTable.not_defI_BJK
  KTable.tl_step
  KTable.not_defI_TK
  KTable.mem_word8
  KTable.word8_closed
  KTable.word_step_BIK
  KTable.not_def_BIK
  KTable.Rel.right
  KTable.Rel.left
  KTable.sorted_rel
  KTable.word_step_WIK
  KTable.not_defT_WIK
  KTable.run_append
  KTable.stp_mono
  KTable.sle_stp
  KTable.run_mono
  KTable.sle_run
  KTable.stp_idem
  KTable.run_replicate_succ
  KTable.stp_comm0
  KTable.const_replicate
  KTable.word_const
  KTable.acc_step
  KTable.not_defC_WTIK
  KTable.defI_of_W
  KTable.defI_of_C
  KTable.defW_of_S
  KTable.defC_of_TJ
  KTable.not_def_BJK
  KTable.uneg8_sound
  KTable.upos8_sound'
  KTable.uopen8_iff
  KTable.utable8_counts
  KTable.HasTy8.S
  KTable.HasTy8.B
  KTable.HasTy8.C
  KTable.HasTy8.W
  KTable.HasTy8.K
  KTable.pt8_subst
  KTable.HasTy8.subst'
  KTable.tyAs8_of_gen
  KTable.def8_of_tdef8
  KTable.thm8_of_tdef8
  KTable.TDef8.self
  KTable.TDef8.mono
  KTable.beh_of_vars
  KTable.hasTy8_csub
  KTable.TDef8.trans
  KTable.pt8_e8
  KTable.hasTy8_lift
  KTable.tdef8_of_tdef
  KTable.old_trule
  KTable.hasTy_unl
  KTable.thm_of_thm8
  KTable.tI_wk
  KTable.tI_ck
  KTable.tB_sk
  KTable.tW_sk
  KTable.tC_sbk
  KTable.trules_sound
  KTable.tpos8_sound
  KTable.ev_pt8
  KTable.sound8
  KTable.valid8_of_thm8
  KTable.mat16_mp
  KTable.mat16_valid
  KTable.not_thm_BWIJK
  KTable.hasTyV8_of
  KTable.red8_exp
  KTable.red8_neut
  KTable.red8_comb
  KTable.red8_of_ty
  KTable.normalize8
  KTable.noComb_unl
  KTable.lift_unl
  KTable.hasTyV_unl
  KTable.K_a
  KTable.tdef8_of_gen
  KTable.J_kkk_ty
  KTable.thm8_dropJ
  KTable.thmJ_of_K
  KTable.lpos8_sound
  KTable.gen8_e8
  KTable.lk8_sound
  KTable.lneg8_sound
  KTable.thm8_iff
  KTable.tneg8_sound
  KTable.topen8_iff
  KTable.ttable8_counts
  KTable.hil8_iff
  KTable.hil8_table

/-- info: 'KTable.thm8_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KTable.thm8_iff

-- Open Question A6: Block 21 collapse (block21_exact_12), Block 15 & 14 bridges, and diagonal self-application (p p ≠_β p)
#audit_clean
  A6Close2.a6Close2CertB
  A6Close2.a6Close2CertB_eq
  A6Close2.shape7
  A6Close2.shape17_head
  A6Close2.shape26
  A6Close2.steps_SS_of_fold6_or_12
  A6Close2.fold26_step_S_SS
  A6Close2.fold17_S_not_S_SS
  A6Close2.lemma_S_f6_sz
  A6Close2.lemma_S_f16_sz
  A6Close2.lemma_SS_b_SS_sz
  A6Close2.no_S_St_w_v_w27
  A6Close2.no_fp_block21_1_3
  A6Close2.no_S_St_w_v_w12
  A6Close2.no_fp_block21_1_6
  A6Close2.block21_exact_12
  A6Close2.block15_forces_bot_left_comb
  A6Close2.block14_exact_S_St_w_v
  A6Close2.no_diag_fp_of_hnf
  A6Close2.diag_fp_forces_bot_and_self_tooth
  A6Close2.diag_fp_toothFold?_eq_36
  A6Close2.diag_fp_not_conv_of_toothFold?_ne
  A6Close2.diag_fp_not_conv_canonical

/-- info: 'A6Close2.block21_exact_12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close2.block21_exact_12

/-- info: 'A6Close2.block15_forces_bot_left_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close2.block15_forces_bot_left_comb

/-- info: 'A6Close2.no_diag_fp_of_hnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close2.no_diag_fp_of_hnf

/-- info: 'A6Close2.diag_fp_not_conv_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Close2.diag_fp_not_conv_canonical

-- KInter ({B, W, I, K} does not define T, by counting types; the eight-combinator tables with those pairs closed)
#audit_clean
  KTable.ty_app_inv
  KTable.tyL_nil_inv
  KTable.tyL_cons_inv
  KTable.tyL_append
  KTable.tyL_split
  KTable.Eqv.refl
  KTable.Eqv.symm
  KTable.Eqv.trans
  KTable.Eqv.append
  KTable.tyL_expand
  KTable.tyL_bc_inv
  KTable.tyL_bc
  KTable.ty_expand
  KTable.ty_expands
  KTable.ty_var_inv
  KTable.ty_I_inv
  KTable.ty_K_inv
  KTable.ty_W_inv
  KTable.ty_B_inv
  KTable.tyL_one
  KTable.tyL_mem
  KTable.tyL_use
  KTable.HSteps.trans
  KTable.HSteps.appL
  KTable.apps_append
  KTable.HSteps.apps
  KTable.ty_hstep
  KTable.ty_hsteps
  KTable.hdv_apps
  KTable.hdv_hstep
  KTable.no_hstep_spine
  KTable.hstep_det
  KTable.hsteps_unique
  KTable.tyL_uses
  KTable.ty_uses
  KTable.ty_shape
  KTable.ty_spine
  KTable.ty_var_spine
  KTable.tyL_var
  KTable.ty_apps_vars
  KTable.ty_atom_hnf
  KTable.ty_pos
  KTable.tyL_len
  KTable.tyL_var_uses
  KTable.eqv_ne
  KTable.vc_fresh
  KTable.vsub_fresh
  KTable.map_vsub_fresh
  KTable.vsub_apps
  KTable.hstep_vsub
  KTable.hsteps_vsub
  KTable.uses_agree
  KTable.head_strict
  KTable.not_defT_BWIK
  KTable.defT_of_CI
  KTable.defT_of_SBIK
  KTable.defT_of_JI
  KTable.not_def_BWIK
  KTable.uneg8'_sound
  KTable.uopen8'_iff
  KTable.utable8'_counts
  KTable.tneg8'_sound
  KTable.ttable8'_total
  KTable.ttable8'_counts
  KTable.mem_bases8
  KTable.mem_combs8
  KTable.def8_iff_upos8
  KTable.tdef8_iff_tpos8

/-- info: 'KTable.not_defT_BWIK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KTable.not_defT_BWIK

-- KJK ({J, K} does not define B; the untyped table for eight combinators, complete)
#audit_clean
  KTable.tj_app_inv
  KTable.tjL_nil_inv
  KTable.tjL_cons_inv
  KTable.tjL_append
  KTable.tjL_split
  KTable.tj_var_inv
  KTable.tj_K_inv
  KTable.tj_J_inv
  KTable.tjL_one
  KTable.tjL_expand
  KTable.tjL_adc_inv
  KTable.tjL_adc
  KTable.tj_expand
  KTable.tj_expands
  KTable.JHs.trans
  KTable.JHs.appL
  KTable.hdv_jh
  KTable.no_jh_spine
  KTable.jh_det
  KTable.jhs_unique
  KTable.tj_hstep
  KTable.tj_hsteps
  KTable.tjL_uses
  KTable.tj_uses
  KTable.tj_shape
  KTable.tj_spine
  KTable.tj_var_spine
  KTable.tj_atom_hnf
  KTable.blind_step
  KTable.blind_steps
  KTable.blind_var
  KTable.vc_zero_jh
  KTable.vz_step
  KTable.vz_steps
  KTable.jhs_var
  KTable.not_defB_JK
  KTable.uneg8''_sound
  KTable.utable8_total
  KTable.def8_iff_upos8'
  KTable.utable8''_counts

/-- info: 'KTable.not_defB_JK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms KTable.not_defB_JK

-- Pure-S combinatory dynamics: 11-leaf exponential active-head doubling (e11) & universal mod-m 2-residue avoidance (W m, ∀ m ≥ 3)
#audit_clean
  SDynamicsGrowth.apps_append
  SDynamicsGrowth.DeltaLe2
  SDynamicsGrowth.deltaLe2_zero
  SDynamicsGrowth.deltaLe2_step
  SDynamicsGrowth.deltaLe2_add
  SDynamicsGrowth.e11
  SDynamicsGrowth.e11_pure
  SDynamicsGrowth.e11_leaves
  SDynamicsGrowth.e11_fold
  SDynamicsGrowth.aE
  SDynamicsGrowth.bE
  SDynamicsGrowth.pArg
  SDynamicsGrowth.qArg
  SDynamicsGrowth.spineLen_aE
  SDynamicsGrowth.spineLen_bE
  SDynamicsGrowth.spineLen_pArg
  SDynamicsGrowth.spineLen_qArg
  SDynamicsGrowth.e11_a0_step
  SDynamicsGrowth.aSteps
  SDynamicsGrowth.aTail
  SDynamicsGrowth.uSteps
  SDynamicsGrowth.uTail
  SDynamicsGrowth.two_pow_pos
  SDynamicsGrowth.e11_a_step
  SDynamicsGrowth.e11_b_step
  SDynamicsGrowth.e11_u_step
  SDynamicsGrowth.e11_pA_step
  SDynamicsGrowth.e11_pU_step
  SDynamicsGrowth.expGap
  SDynamicsGrowth.expStageStep
  SDynamicsGrowth.expGap_succ
  SDynamicsGrowth.expGap_ge_two_pow
  SDynamicsGrowth.e11_stage_step
  SDynamicsGrowth.e11_entry10
  SDynamicsGrowth.e11_entry49
  SDynamicsGrowth.e11_orb_stage
  SDynamicsGrowth.IsSpike3
  SDynamicsGrowth.expStageStep_mono
  SDynamicsGrowth.expStageStep_strictMono
  SDynamicsGrowth.expStageStep_unbounded
  SDynamicsGrowth.e11_stage_is_spike3
  SDynamicsGrowth.e11_no_interior_spike3
  SDynamicsGrowth.e11_exponential_stage_gaps
  SDynamicsGrowth.e11_not_eventually_periodic
  SDynamicsGrowth.iterS
  SDynamicsGrowth.iterS_pure
  SDynamicsGrowth.leaves_iterS
  SDynamicsGrowth.Wm
  SDynamicsGrowth.W
  SDynamicsGrowth.Wm_pure
  SDynamicsGrowth.W_pure
  SDynamicsGrowth.Wm_leaves
  SDynamicsGrowth.W_leaves
  SDynamicsGrowth.fold_iterS_ge1
  SDynamicsGrowth.Wm_fold
  SDynamicsGrowth.W_fold
  SDynamicsGrowth.fibT
  SDynamicsGrowth.fibOddArgs
  SDynamicsGrowth.fibOddArgs_length
  SDynamicsGrowth.fibT_even_apps
  SDynamicsGrowth.fibT_shift
  SDynamicsGrowth.iterS_unwind
  SDynamicsGrowth.macroT
  SDynamicsGrowth.W_peel_one
  SDynamicsGrowth.add_mod_of_dvd
  SDynamicsGrowth.mul_add_mod_zero
  SDynamicsGrowth.W_peel
  SDynamicsGrowth.wStageGap
  SDynamicsGrowth.wStageStep
  SDynamicsGrowth.W_stage_step
  SDynamicsGrowth.Wm_orb_stage
  SDynamicsGrowth.wStageStep_unbounded
  SDynamicsGrowth.Wm_only_two_residues
  SDynamicsGrowth.W_only_two_residues_mod_m
  SDynamicsGrowth.all_mod_m_avoids_m_minus_2
  SDynamicsGrowth.spineModAut
  SDynamicsGrowth.spineModAut_left_only
  SDynamicsGrowth.spineModAut_eval
  SDynamicsGrowth.spineModAut_actL_val
  SDynamicsGrowth.spineModAut_not_outConst
  SDynamicsGrowth.padS
  SDynamicsGrowth.padS_pure
  SDynamicsGrowth.padS_fold_bot
  SDynamicsGrowth.orb_padS
  SDynamicsGrowth.spineLen_padS
  SDynamicsGrowth.spineModAut_has_non_collapsing_eternal_all

/-- info: 'SDynamicsGrowth.e11_exponential_stage_gaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsGrowth.e11_exponential_stage_gaps

/-- info: 'SDynamicsGrowth.e11_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsGrowth.e11_not_eventually_periodic

/-- info: 'SDynamicsGrowth.W_only_two_residues_mod_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsGrowth.W_only_two_residues_mod_m

/-- info: 'SDynamicsGrowth.spineModAut_has_non_collapsing_eternal_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsGrowth.spineModAut_has_non_collapsing_eternal_all

-- Two consecutive spine lengths on every pure-S head run without hnf; closed forms of the stage
-- starts of w8 and e11; the run of w8 joins that of SmallestDivergent.B after 25 steps
#audit_clean
  SpineConsecutive.spine_len_consecutive_aux
  SpineConsecutive.spine_len_consecutive
  SpineConsecutive.succ_mod_ne
  SpineConsecutive.spine_len_two_residues
  SpineConsecutive.spine_len_not_const_mod
  SpineConsecutive.W_both_residues
  SpineConsecutive.stageStep8_closed
  SpineConsecutive.expStageStep_closed
  SpineConsecutive.apps_eq
  SpineConsecutive.orb_of_iter
  SpineConsecutive.orb_apps_frozen
  SpineConsecutive.linkArgs
  SpineConsecutive.linkArgs_pure
  SpineConsecutive.w8_link
  SpineConsecutive.w8_follows_B
  SpineConsecutive.w8_phase_start
  SpineConsecutive.x_eq_U8
  SpineConsecutive.w8_phase_after_stage
  SpineConsecutive.linkChain
  SpineConsecutive.w8_linkChain
  SpineConsecutive.w8_link_iter
  SpineConsecutive.two_residues_consecutive
  SpineConsecutive.endless_iff
  SpineConsecutive.W_steps_zero_one

/-- info: 'SpineConsecutive.spine_len_consecutive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineConsecutive.spine_len_consecutive

/-- info: 'SpineConsecutive.w8_phase_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineConsecutive.w8_phase_start

#audit_clean
  A6Wall2Diag.a6Wall2CertB
  A6Wall2Diag.a6Wall2CertB_eq
  A6Wall2Diag.finite_descent_of_step
  A6Wall2Diag.sz_le_of_conv_normal
  A6Wall2Diag.normal_S
  A6Wall2Diag.normal_S1
  A6Wall2Diag.normal_S2
  A6Wall2Diag.normalizing_of_S_SS_Sx
  A6Wall2Diag.no_S_S_c_t_v_norm_ge3
  A6Wall2Diag.no_S_S_c_t_v_norm
  A6Wall2Diag.no_fp_S_SS_Sc_norm
  A6Wall2Diag.no_fp_block29_norm
  A6Wall2Diag.no_fp_block30_2_11
  A6Wall2Diag.no_fp_block30_2_19
  A6Wall2Diag.no_fp_block30_2_20_16
  A6Wall2Diag.no_S_St_w_v_of_not_col31
  A6Wall2Diag.no_S_St_w_v_32
  A6Wall2Diag.no_diag_fp_wsteps
  A6Wall2Diag.no_left_comb_wsteps
  A6Wall2Diag.spineTooth?
  A6Wall2Diag.treeTooth?
  A6Wall2Diag.treeToothFold?
  A6Wall2Diag.diag_fp_spineTooth?_conv
  A6Wall2Diag.diag_fp_treeTooth?_conv
  A6Wall2Diag.diag_fp_treeToothFold?_eq_36
  A6Wall2Diag.diag_fp_not_conv_of_treeToothFold?_ne
  A6Wall2Diag.termsUpTo
  A6Wall2Diag.termsOfSize
  A6Wall2Diag.termsUpTo_length
  A6Wall2Diag.termsUpTo_getD_le
  A6Wall2Diag.termsOfSize_zero
  A6Wall2Diag.termsOfSize_one
  A6Wall2Diag.termsOfSize_succ_succ
  A6Wall2Diag.mem_termsOfSize
  A6Wall2Diag.diagPaths9
  A6Wall2Diag.hasNon36TreeToothB
  A6Wall2Diag.diag_fp_not_conv_of_hasNon36TreeToothB
  A6Wall2Diag.sz89DiagCertB
  A6Wall2Diag.sz89DiagCertB_eq
  A6Wall2Diag.leaves_eq_sz
  A6Wall2Diag.diag_fp_not_conv_of_sz_le_9
  A6Wall2Diag.dynDiagCertB
  A6Wall2Diag.dynDiagCertB_eq
  A6Wall2Diag.diag_fp_not_conv_dynamics

/-- info: 'A6Wall2Diag.no_S_S_c_t_v_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Diag.no_S_S_c_t_v_norm

/-- info: 'A6Wall2Diag.no_fp_block29_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Diag.no_fp_block29_norm

/-- info: 'A6Wall2Diag.no_S_St_w_v_32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Diag.no_S_St_w_v_32

/-- info: 'A6Wall2Diag.diag_fp_not_conv_of_sz_le_9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Diag.diag_fp_not_conv_of_sz_le_9

/-- info: 'A6Wall2Diag.diag_fp_not_conv_dynamics' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Diag.diag_fp_not_conv_dynamics

#audit_clean
  SDynamicsSharp.two_consecutive_spine_lengths_aux
  SDynamicsSharp.two_consecutive_spine_lengths
  SDynamicsSharp.spine_len_mod_ge_two_residues
  SDynamicsSharp.step?_none_of_isHnf
  SDynamicsSharp.orb_add_of_isHnf
  SDynamicsSharp.eventually_constant_of_fold_ne_36
  SDynamicsSharp.le_seven_eventually_constant
  SDynamicsSharp.le_seven_eventually_periodic
  SDynamicsSharp.w8_no_hnf
  SDynamicsSharp.e11_no_hnf
  SDynamicsSharp.e11_entry49_is_spike3
  SDynamicsSharp.e11_no_early_spike3_le10
  SDynamicsSharp.e11_no_early_spike3
  SDynamicsSharp.e11_isSpike3_iff
  SDynamicsSharp.bot8_0
  SDynamicsSharp.bot8_1
  SDynamicsSharp.bot8_2
  SDynamicsSharp.bot8_3
  SDynamicsSharp.bot8_4
  SDynamicsSharp.bot8_5
  SDynamicsSharp.bot8_6
  SDynamicsSharp.bot8_7
  SDynamicsSharp.bot8_8
  SDynamicsSharp.bot8_9
  SDynamicsSharp.bot8_10
  SDynamicsSharp.bot8_11
  SDynamicsSharp.bot8_12
  SDynamicsSharp.bot8_13
  SDynamicsSharp.bot8_14
  SDynamicsSharp.bot8Terms
  SDynamicsSharp.bot8Terms_length
  SDynamicsSharp.bot8Terms_eq_filter
  SDynamicsSharp.mem_bot8Terms
  SDynamicsSharp.bot8_orbit_merges
  SDynamicsSharp.bot8_14_not_eventually_periodic

/-- info: 'SDynamicsSharp.two_consecutive_spine_lengths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSharp.two_consecutive_spine_lengths

/-- info: 'SDynamicsSharp.spine_len_mod_ge_two_residues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSharp.spine_len_mod_ge_two_residues

/-- info: 'SDynamicsSharp.le_seven_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSharp.le_seven_eventually_periodic

/-- info: 'SDynamicsSharp.e11_isSpike3_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSharp.e11_isSpike3_iff

/-- info: 'SDynamicsSharp.bot8_14_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSharp.bot8_14_not_eventually_periodic

#audit_clean
  ClassicOpen2.w22CertB
  ClassicOpen2.w22CertB_eq
  ClassicOpen2.steps_SS_S4_eq
  ClassicOpen2.fold7_8_17_not_S_SS
  ClassicOpen2.fold7_8_17_not_SS_b_SS
  ClassicOpen2.no_S_St_w_v_w22
  ClassicOpen2.no_S_St_w_v_33
  ClassicOpen2.no_fp_block21_y4
  ClassicOpen2.spineTooth?_conv
  ClassicOpen2.treeTooth?_conv
  ClassicOpen2.treeToothFold?_conv
  ClassicOpen2.not_conv_of_treeToothFold?_ne
  ClassicOpen2.bot8Reps
  ClassicOpen2.sepByTooth5B
  ClassicOpen2.not_conv_of_sepByTooth5B
  ClassicOpen2.bot8SepCertB
  ClassicOpen2.bot8SepCertB_eq
  ClassicOpen2.bot8Reps_pure
  ClassicOpen2.bot8_reps_pairwise_not_conv
  ClassicOpen2.bot8_exact_conv_partition
  ClassicOpen2.diagPaths10
  ClassicOpen2.sz10DiagCertB
  ClassicOpen2.sz10DiagCertB_eq
  ClassicOpen2.diag_fp_not_conv_of_sz_le_10

/-- info: 'ClassicOpen2.no_S_St_w_v_33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen2.no_S_St_w_v_33

/-- info: 'ClassicOpen2.no_fp_block21_y4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen2.no_fp_block21_y4

/-- info: 'ClassicOpen2.treeToothFold?_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen2.treeToothFold?_conv

/-- info: 'ClassicOpen2.bot8_exact_conv_partition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen2.bot8_exact_conv_partition

/-- info: 'ClassicOpen2.diag_fp_not_conv_of_sz_le_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ClassicOpen2.diag_fp_not_conv_of_sz_le_10

-- Open Question A6 Wrap-Up (Ski.A6Wrap): unconditional no_S_St_w_v_w34 -> 34/38 blocks of w,
-- Block 21 y=19/20, Block 12 deadSSYNorm11 (11 normalizing y-blocks), and Block 16/24 period-2
-- tooth-fold obstruction ruling out all 6,918 closed pure-S terms of size <= 10.
#audit_clean
  A6Wrap.w34CertB
  A6Wrap.w34CertB_eq
  A6Wrap.steps_SS_Sr_eq
  A6Wrap.shape20_head
  A6Wrap.shape10_head
  A6Wrap.shape16
  A6Wrap.shape24
  A6Wrap.fold8_17_not_S_SS
  A6Wrap.fold15_16_26_not_S_SS
  A6Wrap.no_S_St_w_v_w34
  A6Wrap.no_S_St_w_v_34
  A6Wrap.no_fp_block21_y19
  A6Wrap.no_fp_block21_y20
  A6Wrap.no_fp_SS_y10_norm
  A6Wrap.no_fp_SS_y10_r6
  A6Wrap.no_fp_SS_y20_norm
  A6Wrap.no_fp_SS_y20_r16
  A6Wrap.deadSSYNorm11
  A6Wrap.no_fp_SS_dead_y_norm11
  A6Wrap.period2_toothFold?_spec
  A6Wrap.block16_toothFold?_spec
  A6Wrap.block24_toothFold?_spec
  A6Wrap.refutesB16And24B
  A6Wrap.b16_24_sz10CertB
  A6Wrap.b16_24_sz10CertB_eq
  A6Wrap.not_period2_of_refutesB16And24B
  A6Wrap.block16_not_conv_of_sz_le_10
  A6Wrap.block24_not_conv_of_sz_le_10

/-- info: 'A6Wrap.no_S_St_w_v_34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wrap.no_S_St_w_v_34

/-- info: 'A6Wrap.no_fp_block21_y19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wrap.no_fp_block21_y19

/-- info: 'A6Wrap.no_fp_block21_y20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wrap.no_fp_block21_y20

/-- info: 'A6Wrap.no_fp_SS_dead_y_norm11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wrap.no_fp_SS_dead_y_norm11

/-- info: 'A6Wrap.block16_not_conv_of_sz_le_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wrap.block16_not_conv_of_sz_le_10

/-- info: 'A6Wrap.block24_not_conv_of_sz_le_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wrap.block24_not_conv_of_sz_le_10

-- Non-Normalizing Word Problem (Ski.WordProblemBot): exact 65-class =_beta classification of all
-- 151 fold=36 closed pure-S terms of size <= 9 (15 size-8 + 136 size-9, with 4 internal WStep
-- merges), pairwise !=_beta of all 7 canonical dynamical witnesses (21/21 pairs), and infinite
-- parametric !=_beta family infBot.
#audit_clean
  WordProblemBot.wstepAt?
  WordProblemBot.wstepAt?_sound
  WordProblemBot.wstepsRun?
  WordProblemBot.wstepsRun?_sound
  WordProblemBot.convOfJoinB
  WordProblemBot.conv_of_convOfJoinB
  WordProblemBot.bot8List
  WordProblemBot.bot9List
  WordProblemBot.bot8RepIdx
  WordProblemBot.bot9NewRepIdx
  WordProblemBot.botLe9Reps
  WordProblemBot.bot8Joins
  WordProblemBot.bot9Joins
  WordProblemBot.checkJoinsB
  WordProblemBot.botLe9JoinCertB
  WordProblemBot.botLe9JoinCertB_eq
  WordProblemBot.wp9SepPaths
  WordProblemBot.sigsDisjointB
  WordProblemBot.not_conv_of_sigsDisjointB
  WordProblemBot.botLe9SepCertB
  WordProblemBot.botLe9SepCertB_eq
  WordProblemBot.isPureSB
  WordProblemBot.pureS_of_isPureSB
  WordProblemBot.botLe9Reps_isPureSB
  WordProblemBot.botLe9Reps_pure
  WordProblemBot.botLe9_reps_pairwise_not_conv
  WordProblemBot.conv_of_checkJoinsB
  WordProblemBot.botLe9_exact_conv_partition
  WordProblemBot.size9_four_internal_wstep_merges
  WordProblemBot.canonDyn7
  WordProblemBot.canonDyn7Paths
  WordProblemBot.canonDyn7SepCertB
  WordProblemBot.canonDyn7SepCertB_eq
  WordProblemBot.canonDyn7_pure
  WordProblemBot.canonDyn7_pairwise_not_conv
  WordProblemBot.infBot
  WordProblemBot.infBot_pure
  WordProblemBot.infBot_fold
  WordProblemBot.infBot_toothFold?_lt
  WordProblemBot.infBot_toothFold?_eq
  WordProblemBot.infBot_pairwise_not_conv

/-- info: 'WordProblemBot.botLe9_reps_pairwise_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot.botLe9_reps_pairwise_not_conv

/-- info: 'WordProblemBot.botLe9_exact_conv_partition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot.botLe9_exact_conv_partition

/-- info: 'WordProblemBot.size9_four_internal_wstep_merges' does not depend on any axioms -/
#guard_msgs in #print axioms WordProblemBot.size9_four_internal_wstep_merges

/-- info: 'WordProblemBot.canonDyn7_pairwise_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot.canonDyn7_pairwise_not_conv

/-- info: 'WordProblemBot.infBot_pairwise_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot.infBot_pairwise_not_conv

-- CT (the converse of the tooth lemma) for pure-S terms of block 36 with at most nine leaves
#audit_clean
  CtNine.restN_rest1
  CtNine.spineTooth?_eq_tooth
  CtNine.treeToothFold?_eq_of_tooth_conv
  CtNine.not_sigsDisjointB_of_tooth_conv
  CtNine.reps_sigsDisjointB
  CtNine.ct_nine

/-- info: 'CtNine.ct_nine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CtNine.ct_nine

-- Pure-S Dynamics (Ski.SDynamicsSuper): 10-leaf exponential-doubling witness e10
-- (Delta_m = 120 * 2^m - 12, beating e11's 11-leaf record), full-run Delta = +3 spike
-- characterization, non-periodicity, and =_beta separation from e11.
#audit_clean
  SDynamicsSuper.e10
  SDynamicsSuper.e10_pure
  SDynamicsSuper.e10_leaves
  SDynamicsSuper.e10_fold
  SDynamicsSuper.e10_no_hnf
  SDynamicsSuper.aE10
  SDynamicsSuper.bE10
  SDynamicsSuper.p10
  SDynamicsSuper.q10
  SDynamicsSuper.r10
  SDynamicsSuper.spineLen_aE10
  SDynamicsSuper.spineLen_bE10
  SDynamicsSuper.spineLen_p10
  SDynamicsSuper.spineLen_q10
  SDynamicsSuper.aSteps10
  SDynamicsSuper.uSteps10
  SDynamicsSuper.e10Gap
  SDynamicsSuper.e10SpikeTime
  SDynamicsSuper.e10StageTime
  SDynamicsSuper.e10_a0_step
  SDynamicsSuper.e10_a_step
  SDynamicsSuper.e10_a_step_le3
  SDynamicsSuper.e10_u_step
  SDynamicsSuper.e10_u_step_le3
  SDynamicsSuper.e10_stage_step
  SDynamicsSuper.isSpike3
  SDynamicsSuper.peelSpine
  SDynamicsSuper.e10Entry55B
  SDynamicsSuper.e10Entry55B_eq
  SDynamicsSuper.exists_apps_of_peel
  SDynamicsSuper.e10_entry55
  SDynamicsSuper.e10_stage_orb
  SDynamicsSuper.e10_isSpike3_iff
  SDynamicsSuper.e10_gap_formula
  SDynamicsSuper.e10_not_eventually_periodic
  SDynamicsSuper.e10_not_conv_e11

/-- info: 'SDynamicsSuper.e10_no_hnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSuper.e10_no_hnf

/-- info: 'SDynamicsSuper.e10_stage_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSuper.e10_stage_step

/-- info: 'SDynamicsSuper.e10_isSpike3_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSuper.e10_isSpike3_iff

/-- info: 'SDynamicsSuper.e10_gap_formula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSuper.e10_gap_formula

/-- info: 'SDynamicsSuper.e10_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSuper.e10_not_eventually_periodic

/-- info: 'SDynamicsSuper.e10_not_conv_e11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsSuper.e10_not_conv_e11

-- SI4 (Ski.SI4HnfIndex): constructive {S, I} HNF algebra lower-bound framework, kernel-certified
-- >= 43 > 38 state lower bound (no_38_state_hnf_algebra_SI), k-fold duplicator dupSI, and
-- {S, B, W, I} binary Church-function additive lower bound m + n - 1 <= k (ruling out max, min,
-- sub, projections, and all bounded binary comparisons in {S, B, W, I}).
#audit_clean
  SI4HnfIndex.HasWhnf
  SI4HnfIndex.HnfAlg
  SI4HnfIndex.SICtx
  SI4HnfIndex.SICtx.plug
  SI4HnfIndex.PureSICtx
  SI4HnfIndex.pureSI_plug
  SI4HnfIndex.HnfAlg.val_plug_congr
  SI4HnfIndex.HnfAlg.not_eq_of_sep
  SI4HnfIndex.nodup_lt_length_le
  SI4HnfIndex.nodup_map_of_pairwise_ne
  SI4HnfIndex.HnfAlg.card_ge_of_pairwise_sep
  SI4HnfIndex.isPureSB
  SI4HnfIndex.pureS_of_isPureSB
  SI4HnfIndex.isPureSIB
  SI4HnfIndex.pureSI_of_isPureSIB
  SI4HnfIndex.isPureSICtxB
  SI4HnfIndex.pureSICtx_of_isPureSICtxB
  SI4HnfIndex.hasPureSBotHeadB
  SI4HnfIndex.pureS_fold36_no_whnf
  SI4HnfIndex.no_whnf_app_left_aux
  SI4HnfIndex.no_whnf_app_left
  SI4HnfIndex.hasPureSBotHeadB_sound
  SI4HnfIndex.headStepSI?
  SI4HnfIndex.headStepSI?_sound
  SI4HnfIndex.isWhnfSIB
  SI4HnfIndex.whnf_of_isWhnfSIB
  SI4HnfIndex.isOneSIB
  SI4HnfIndex.isOneSIB_sound
  SI4HnfIndex.leafCnt
  SI4HnfIndex.siStateB
  SI4HnfIndex.siStateB_sound
  SI4HnfIndex.hasSI2HeadB
  SI4HnfIndex.hasSI2HeadB_sound
  SI4HnfIndex.certWhnfLoop
  SI4HnfIndex.certWhnfB
  SI4HnfIndex.certWhnfLoop_sound_true
  SI4HnfIndex.certWhnfLoop_sound_false
  SI4HnfIndex.whnf_of_isHnf
  SI4HnfIndex.wstep_of_step_si
  SI4HnfIndex.wsteps_of_steps_si
  SI4HnfIndex.beta_bot_left_si
  SI4HnfIndex.certWhnfB_sound_true
  SI4HnfIndex.certWhnfB_sound_false
  SI4HnfIndex.siClique43
  SI4HnfIndex.siCtxs16
  SI4HnfIndex.sigsSepB
  SI4HnfIndex.exists_ctx_sep_of_sigsSepB
  SI4HnfIndex.allPairsSepB
  SI4HnfIndex.allPairsSepB_getElem
  SI4HnfIndex.siClique43CertB
  SI4HnfIndex.siClique43CertB_eq
  SI4HnfIndex.si_hnf_index_ge_43
  SI4HnfIndex.no_38_state_hnf_algebra_SI
  SI4HnfIndex.dupSI
  SI4HnfIndex.dupSI_pureSI
  SI4HnfIndex.appsL_append_si
  SI4HnfIndex.dupSI_steps
  SI4HnfIndex.cmAtom
  SI4HnfIndex.cn2Atom
  SI4HnfIndex.cmCount
  SI4HnfIndex.cn2Count
  SI4HnfIndex.cmCount_of_sbwi
  SI4HnfIndex.cn2Count_of_sbwi
  SI4HnfIndex.cmCount_iterApp_vars
  SI4HnfIndex.cn2Count_iterApp_vars
  SI4HnfIndex.cmCount_iterApp_general
  SI4HnfIndex.cn2Count_iterApp_general
  SI4HnfIndex.Cn2Step
  SI4HnfIndex.Cn2Steps
  SI4HnfIndex.cn2Step_varCount_mono
  SI4HnfIndex.hasActive2
  SI4HnfIndex.NoClosedRightOfCn2
  SI4HnfIndex.noClosedRightOfCn2_of_zero
  SI4HnfIndex.noClosedRightOfCn2_iterApp
  SI4HnfIndex.cn2Count_zero_step
  SI4HnfIndex.hasActive2_of_noClosed_step
  SI4HnfIndex.noClosedRightOfCn2_step
  SI4HnfIndex.weight2
  SI4HnfIndex.weight2_app
  SI4HnfIndex.weight2_iterApp
  SI4HnfIndex.mul_ge_add_pred
  SI4HnfIndex.weight2_step_mono_or_var1
  SI4HnfIndex.SBWI2Inv
  SI4HnfIndex.sbwi2Inv_step
  SI4HnfIndex.sbwi2Inv_steps
  SI4HnfIndex.sbwi_binary_church_lower_bound
  SI4HnfIndex.no_max_in_SBWI
  SI4HnfIndex.no_min_in_SBWI
  SI4HnfIndex.no_sub_in_SBWI
  SI4HnfIndex.no_proj1_in_SBWI
  SI4HnfIndex.no_proj2_in_SBWI
  SI4HnfIndex.no_bounded_binary_test_in_SBWI
  SI4HnfIndex.si4_summary

/-- info: 'SI4HnfIndex.si_hnf_index_ge_43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI4HnfIndex.si_hnf_index_ge_43

/-- info: 'SI4HnfIndex.no_38_state_hnf_algebra_SI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI4HnfIndex.no_38_state_hnf_algebra_SI

/-- info: 'SI4HnfIndex.sbwi_binary_church_lower_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI4HnfIndex.sbwi_binary_church_lower_bound

/-- info: 'SI4HnfIndex.no_max_in_SBWI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI4HnfIndex.no_max_in_SBWI

/-- info: 'SI4HnfIndex.no_min_in_SBWI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI4HnfIndex.no_min_in_SBWI

/-- info: 'SI4HnfIndex.no_bounded_binary_test_in_SBWI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI4HnfIndex.no_bounded_binary_test_in_SBWI

/-- info: 'SI4HnfIndex.si4_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI4HnfIndex.si4_summary

-- The Church floor of {S,B,W,I} for several numeral terms, strict for two or more, attained by
-- addition for two (ChurchFloorMany); pure S needs exactly 35 elements (HnfIndexS)
#audit_clean
  ChurchFloor.appsB
  ChurchFloor.appsNum
  ChurchFloor.er_appsNum
  ChurchFloor.wt_appsNum
  ChurchFloor.P_appsNum
  ChurchFloor.floor_many
  ChurchFloor.floor_two
  ChurchFloor.no_proj1_terms
  ChurchFloor.no_proj2_terms
  ChurchFloor.no_max_terms
  ChurchFloor.no_min_terms
  ChurchFloor.no_bounded_binary_test_terms
  ChurchFloor.lc
  ChurchFloor.fm
  ChurchFloor.G
  ChurchFloor.lc_wt
  ChurchFloor.wt_lc
  ChurchFloor.lc_mono
  ChurchFloor.lc_zero
  ChurchFloor.one_step
  ChurchFloor.G_two
  ChurchFloor.G_step
  ChurchFloor.run2
  ChurchFloor.G_final
  ChurchFloor.lc_em
  ChurchFloor.lc_appsNum
  ChurchFloor.G_appsNum
  ChurchFloor.floor_many_strict
  ChurchFloor.floor_two_sharp
  ChurchFloor.sub_SBI_SBWI
  ChurchFloor.floor_two_attained
  ChurchFloor.atomSub
  ChurchFloor.atomSub_iterApp
  ChurchFloor.atomSub_of_inBasis
  ChurchFloor.atomSub_step
  ChurchFloor.atomSub_steps
  ChurchFloor.atoms_floor_two_sharp
  HnfIndexS.HnfAlgS
  HnfIndexS.HnfAlgS.val_plug_congr
  HnfIndexS.sClique35
  HnfIndexS.sClique35CertB
  HnfIndexS.sClique35CertB_eq
  HnfIndexS.sClique35_length
  HnfIndexS.s_hnf_index_ge_35
  HnfIndexS.isPureSB_of_pureS
  HnfIndexS.mul35
  HnfIndexS.val35
  HnfIndexS.delta_lt_35
  HnfIndexS.val35_dance
  HnfIndexS.alg35
  HnfIndexS.s_hnf_index_eq_35

/-- info: 'ChurchFloor.floor_many' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ChurchFloor.floor_many

/-- info: 'ChurchFloor.floor_two_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ChurchFloor.floor_two_sharp

/-- info: 'ChurchFloor.atoms_floor_two_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ChurchFloor.atoms_floor_two_sharp

/-- info: 'HnfIndexS.s_hnf_index_eq_35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfIndexS.s_hnf_index_eq_35

-- Non-Normalizing Word Problem at Size 10 (Ski.WordProblemBot10): generalized Berarducci-tree
-- observable bTreeFold? (teeth + HNF2 children, resolving the first size-10 treeToothFold?
-- collisions), exact 345-class =_beta partition of all 892 fold=36 terms of size <= 10
-- (15 size-8 + 136 size-9 + 741 size-10) via SepTree + BinTree WSteps chains, all 28/28 pairs
-- of the 8 canonical dynamical witnesses, and infinite exponential-doubling !=_beta family infExp.
#audit_clean
  WordProblemBot10.BStep
  WordProblemBot10.toHnf?
  WordProblemBot10.isHnf_of_isHnfB
  WordProblemBot10.hstep?_sound
  WordProblemBot10.toHnf?_sound
  WordProblemBot10.wstep_S2_inv
  WordProblemBot10.wsteps_S2_inv
  WordProblemBot10.conv_S2_inv
  WordProblemBot10.toothTerm?
  WordProblemBot10.toothTerm?_pure
  WordProblemBot10.toothTerm?_conv
  WordProblemBot10.wstep_of_step_wp10
  WordProblemBot10.wsteps_of_steps_wp10
  WordProblemBot10.conv_of_steps_wp10
  WordProblemBot10.bStepTerm?
  WordProblemBot10.bTreeTerm?
  WordProblemBot10.bTreeFold?
  WordProblemBot10.bStepTerm?_pure
  WordProblemBot10.bStepTerm?_conv
  WordProblemBot10.bTreeTerm?_conv
  WordProblemBot10.bTreeFold?_conv
  WordProblemBot10.size10_hnf2_child_separation_witness
  WordProblemBot10.SepTree
  WordProblemBot10.SepTree.leaves
  WordProblemBot10.allDistinctB
  WordProblemBot10.SepTree.check
  WordProblemBot10.botLe10SepTree
  WordProblemBot10.botLe10Reps
  WordProblemBot10.botLe10Reps_length
  WordProblemBot10.botLe10SepCertB_eq
  WordProblemBot10.sepTree_checkChildren_find
  WordProblemBot10.sepTree_check_pure
  WordProblemBot10.sepTree_checkChildren_pure
  WordProblemBot10.sepTree_check_pairwise
  WordProblemBot10.sepTree_checkChildren_pairwise
  WordProblemBot10.botLe10_reps_pairwise_not_conv
  WordProblemBot10.bot10List
  WordProblemBot10.botLe10List
  WordProblemBot10.convChainB
  WordProblemBot10.conv_of_convChainB
  WordProblemBot10.BinTree
  WordProblemBot10.BinTree.ofList
  WordProblemBot10.BinTree.get?
  WordProblemBot10.botLe10Chains
  WordProblemBot10.checkChainsB
  WordProblemBot10.botLe10JoinCertB
  WordProblemBot10.botLe10JoinCertB_eq
  WordProblemBot10.checkChainsB_sound
  WordProblemBot10.botLe10_exact_conv_partition
  WordProblemBot10.canonDyn8
  WordProblemBot10.canonDyn8Paths
  WordProblemBot10.bSigsSepB
  WordProblemBot10.not_conv_of_bSigsSepB
  WordProblemBot10.canonDyn8SepCertB
  WordProblemBot10.canonDyn8SepCertB_eq
  WordProblemBot10.canonDyn8_pure
  WordProblemBot10.canonDyn8_pairwise_not_conv
  WordProblemBot10.infExp
  WordProblemBot10.infExp_pure
  WordProblemBot10.infExp_fold
  WordProblemBot10.infExp_toothFold?_lt
  WordProblemBot10.infExp_toothFold?_eq
  WordProblemBot10.infExp_pairwise_not_conv
  WordProblemBot10.infExp_orb_spineLen
  WordProblemBot10.infExp_isSpike3_iff
  WordProblemBot10.infExp_not_eventually_periodic

/-- info: 'WordProblemBot10.bTreeFold?_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot10.bTreeFold?_conv

/-- info: 'WordProblemBot10.size10_hnf2_child_separation_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot10.size10_hnf2_child_separation_witness

/-- info: 'WordProblemBot10.botLe10_reps_pairwise_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot10.botLe10_reps_pairwise_not_conv

/-- info: 'WordProblemBot10.botLe10_exact_conv_partition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot10.botLe10_exact_conv_partition

/-- info: 'WordProblemBot10.canonDyn8_pairwise_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot10.canonDyn8_pairwise_not_conv

/-- info: 'WordProblemBot10.infExp_pairwise_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot10.infExp_pairwise_not_conv

/-- info: 'WordProblemBot10.infExp_isSpike3_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot10.infExp_isSpike3_iff

/-- info: 'WordProblemBot10.infExp_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms WordProblemBot10.infExp_not_eventually_periodic

-- CT (the converse of the tooth lemma) for pure-S terms of block 36 with at most ten leaves
#audit_clean
  CtTen.toothTerm?_eq_spineTooth?
  CtTen.bTreeFold?_eq_of_tooth_conv
  CtTen.toothOK
  CtTen.headOK_spec
  CtTen.toothOK_fold
  CtTen.goOK_fold
  CtTen.not_sep_of_teeth
  CtTen.sepTree_teeth
  CtTen.sepTree_children_teeth
  CtTen.ctTenDepths
  CtTen.botLe10_toothOK
  CtTen.mem_botLe10List
  CtTen.ct_ten

/-- info: 'CtTen.ct_ten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CtTen.ct_ten

-- Complete 15/15 Minimal 8-Leaf fold=36 Non-Periodicity Atlas & w10 Non-Periodicity (Ski.SDynamicsAtlas8):
-- Proves spine-length delta non-periodicity for ALL 8 minimal 8-leaf fold=36 orbit representatives
-- (bot8_0, bot8_1, bot8_2 via frozen-tail embedding into bot8_1, bot8_4, bot8_5, bot8_7, bot8_9, bot8_12 = w8),
-- lifting to all 15 minimal 8-leaf fold=36 terms (`all_bot8_not_eventually_periodic`) and proving `w10`
-- (10-leaf `S S (S S) (S S) (S S) (S S)`) has exact Δ = +4 stage gaps `2*m + 16` and is non-periodic.
#audit_clean
  SDynamicsAtlas8.EventuallyPeriodicDelta
  SDynamicsAtlas8.eventuallyPeriodicDelta_of_spineLen
  SDynamicsAtlas8.IsDelta
  SDynamicsAtlas8.isDelta_iff_sub
  SDynamicsAtlas8.DeltaPred
  SDynamicsAtlas8.deltaPred_zero
  SDynamicsAtlas8.deltaPred_step
  SDynamicsAtlas8.deltaPred_add
  SDynamicsAtlas8.not_epd_of_delta_markers
  SDynamicsAtlas8.not_epd_of_pair_markers
  SDynamicsAtlas8.not_epd_of_orb
  SDynamicsAtlas8.orb_apps_frozen
  SDynamicsAtlas8.not_epd_of_frozen_embed
  SDynamicsAtlas8.T0
  SDynamicsAtlas8.ST0
  SDynamicsAtlas8.X0_seed
  SDynamicsAtlas8.X0
  SDynamicsAtlas8.stageTerm0
  SDynamicsAtlas8.spineLen_X0
  SDynamicsAtlas8.bot8_0_peel6
  SDynamicsAtlas8.bot8_0_unwind
  SDynamicsAtlas8.bot8_0_stage_step
  SDynamicsAtlas8.bot8_0_init19
  SDynamicsAtlas8.stageStep0
  SDynamicsAtlas8.bot8_0_stage_orbit
  SDynamicsAtlas8.bot8_0_isDelta2_in_stage
  SDynamicsAtlas8.marker0
  SDynamicsAtlas8.bot8_0_not_eventually_periodic
  SDynamicsAtlas8.U1
  SDynamicsAtlas8.A1_0
  SDynamicsAtlas8.B1_0
  SDynamicsAtlas8.AB1
  SDynamicsAtlas8.stageTerm1
  SDynamicsAtlas8.bot8_1_A0_step
  SDynamicsAtlas8.bot8_1_S_step
  SDynamicsAtlas8.bot8_1_stage_step
  SDynamicsAtlas8.bot8_1_init40
  SDynamicsAtlas8.stageStep1
  SDynamicsAtlas8.bot8_1_stage_orbit
  SDynamicsAtlas8.marker1
  SDynamicsAtlas8.bot8_1_not_eventually_periodic
  SDynamicsAtlas8.bot8_2_embeds_bot8_1
  SDynamicsAtlas8.bot8_2_not_eventually_periodic
  SDynamicsAtlas8.A4
  SDynamicsAtlas8.P4
  SDynamicsAtlas8.X4_0
  SDynamicsAtlas8.iterP4
  SDynamicsAtlas8.stageTerm4
  SDynamicsAtlas8.bot8_4_peel3
  SDynamicsAtlas8.bot8_4_unwind
  SDynamicsAtlas8.bot8_4_macro7
  SDynamicsAtlas8.bot8_4_bridge3
  SDynamicsAtlas8.iterP4_succ_eq
  SDynamicsAtlas8.bot8_4_stage_step
  SDynamicsAtlas8.bot8_4_init19
  SDynamicsAtlas8.stageStep4
  SDynamicsAtlas8.bot8_4_stage_orbit
  SDynamicsAtlas8.bot8_4_deltas_in_stage
  SDynamicsAtlas8.marker4
  SDynamicsAtlas8.bot8_4_not_eventually_periodic
  SDynamicsAtlas8.K7
  SDynamicsAtlas8.U7
  SDynamicsAtlas8.B7_0
  SDynamicsAtlas8.C7_0
  SDynamicsAtlas8.C7
  SDynamicsAtlas8.stageTerm7
  SDynamicsAtlas8.bot8_7_C0_step
  SDynamicsAtlas8.bot8_7_C_step
  SDynamicsAtlas8.bot8_7_stage_step
  SDynamicsAtlas8.bot8_7_init121
  SDynamicsAtlas8.stageStep7
  SDynamicsAtlas8.bot8_7_stage_orbit
  SDynamicsAtlas8.marker7
  SDynamicsAtlas8.bot8_7_not_eventually_periodic
  SDynamicsAtlas8.J9
  SDynamicsAtlas8.U9
  SDynamicsAtlas8.A9_0
  SDynamicsAtlas8.B9_0
  SDynamicsAtlas8.X9_0
  SDynamicsAtlas8.ABX9
  SDynamicsAtlas8.stageTerm9
  SDynamicsAtlas8.bot8_9_A0_step
  SDynamicsAtlas8.bot8_9_SA_step
  SDynamicsAtlas8.bot8_9_X_step
  SDynamicsAtlas8.abx9_x_eq
  SDynamicsAtlas8.bot8_9_stage_step
  SDynamicsAtlas8.bot8_9_init151
  SDynamicsAtlas8.stageStep9
  SDynamicsAtlas8.bot8_9_stage_orbit
  SDynamicsAtlas8.marker9
  SDynamicsAtlas8.bot8_9_not_eventually_periodic
  SDynamicsAtlas8.P5
  SDynamicsAtlas8.q5_0
  SDynamicsAtlas8.q5
  SDynamicsAtlas8.r5
  SDynamicsAtlas8.stageTerm5
  SDynamicsAtlas8.bot8_5_SP5_step
  SDynamicsAtlas8.bot8_5_q0_step
  SDynamicsAtlas8.bot8_5_Sq_step
  SDynamicsAtlas8.bot8_5_half1
  SDynamicsAtlas8.bot8_5_half2
  SDynamicsAtlas8.bot8_5_init64
  SDynamicsAtlas8.stageStep5
  SDynamicsAtlas8.bot8_5_stage_orbit
  SDynamicsAtlas8.marker5
  SDynamicsAtlas8.bot8_5_not_eventually_periodic
  SDynamicsAtlas8.w10
  SDynamicsAtlas8.E10
  SDynamicsAtlas8.D10
  SDynamicsAtlas8.iterD10
  SDynamicsAtlas8.stageTerm10
  SDynamicsAtlas8.w10_pure
  SDynamicsAtlas8.w10_leaves
  SDynamicsAtlas8.w10_fold
  SDynamicsAtlas8.w10_peel2
  SDynamicsAtlas8.w10_unwind
  SDynamicsAtlas8.iterD10_succ_eq
  SDynamicsAtlas8.w10_stage_step
  SDynamicsAtlas8.w10_init18
  SDynamicsAtlas8.stageStep10
  SDynamicsAtlas8.w10_stage_orbit
  SDynamicsAtlas8.marker10
  SDynamicsAtlas8.w10_not_eventually_periodic
  SDynamicsAtlas8.bot8_12_not_eventually_periodic
  SDynamicsAtlas8.all_bot8_not_eventually_periodic
  SDynamicsAtlas8.all_bot8_spineLen_not_eventually_periodic
  SDynamicsAtlas8.atlas8_summary

/-- info: 'SDynamicsAtlas8.bot8_0_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.bot8_0_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.bot8_1_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.bot8_1_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.bot8_2_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.bot8_2_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.bot8_4_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.bot8_4_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.bot8_5_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.bot8_5_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.bot8_7_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.bot8_7_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.bot8_9_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.bot8_9_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.bot8_12_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.bot8_12_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.w10_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.w10_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.all_bot8_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.all_bot8_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.all_bot8_spineLen_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.all_bot8_spineLen_not_eventually_periodic

/-- info: 'SDynamicsAtlas8.atlas8_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsAtlas8.atlas8_summary

-- SI5: Shattering HnfIndexS under {S, I} contexts (>= 43 > 35 on pure S alone) & 100-state {S, I}
-- HNF index lower bound (>= 100) via eraseI confluence + 5-state SI6 divergence abstraction (Ski.SI5HnfIndex).
#audit_clean
  SI5HnfIndex.wstep_whnf
  SI5HnfIndex.wsteps_whnf
  SI5HnfIndex.wsteps_hasWhnf_iff
  SI5HnfIndex.eraseI
  SI5HnfIndex.wsteps_appL
  SI5HnfIndex.wsteps_appR
  SI5HnfIndex.wsteps_eraseI
  SI5HnfIndex.hasWhnf_eraseI_iff
  SI5HnfIndex.SI6
  SI5HnfIndex.si6_0_ne_S
  SI5HnfIndex.si6_0_ne_K
  SI5HnfIndex.si6_0_ne_K1
  SI5HnfIndex.si6_0_ne_S1
  SI5HnfIndex.si6_0_ne_S2
  SI5HnfIndex.si6_1_ne_S
  SI5HnfIndex.si6_1_ne_K
  SI5HnfIndex.si6_1_ne_I
  SI5HnfIndex.si6_1_ne_K1
  SI5HnfIndex.si6_1_ne_S2
  SI5HnfIndex.si6_3_ne_S
  SI5HnfIndex.si6_3_ne_K
  SI5HnfIndex.si6_3_ne_I
  SI5HnfIndex.si6_3_ne_K1
  SI5HnfIndex.si6_3_ne_S2
  SI5HnfIndex.si6_2_ne_S
  SI5HnfIndex.si6_2_ne_K
  SI5HnfIndex.si6_2_ne_I
  SI5HnfIndex.si6_2_ne_K1
  SI5HnfIndex.si6_2_ne_S1
  SI5HnfIndex.si6_4_not_whnf
  SI5HnfIndex.si6_1_inv_S
  SI5HnfIndex.si6_3_inv_S
  SI5HnfIndex.si6_2_inv_S2
  SI5HnfIndex.si6_app_s1_or_div
  SI5HnfIndex.si6_step
  SI5HnfIndex.si6_div_no_whnf
  SI5HnfIndex.siCls6App
  SI5HnfIndex.si6_of_siCls6App
  SI5HnfIndex.siCls6S
  SI5HnfIndex.siCls6S2
  SI5HnfIndex.si6_of_siCls6S
  SI5HnfIndex.si6_of_siCls6S2
  SI5HnfIndex.siCls6B
  SI5HnfIndex.si6_of_siCls6B
  SI5HnfIndex.no_whnf_of_siCls6B_4
  SI5HnfIndex.hasDivHeadB
  SI5HnfIndex.hasDivHeadB_sound
  SI5HnfIndex.certWhnfSI5
  SI5HnfIndex.certWhnfSI5_sound_true
  SI5HnfIndex.certWhnfSI5_sound_false
  SI5HnfIndex.exists_ctx_sep_of_sigsSepB_SI5
  SI5HnfIndex.siCtxs29
  SI5HnfIndex.siClique100
  SI5HnfIndex.pureSClique43
  SI5HnfIndex.siCtxs29PureB
  SI5HnfIndex.pureSClique43PureSB
  SI5HnfIndex.siClique100PureSIB
  SI5HnfIndex.siCtxs29PureB_eq
  SI5HnfIndex.pureSClique43PureSB_eq
  SI5HnfIndex.siClique100PureSIB_eq
  SI5HnfIndex.pureSClique43_length
  SI5HnfIndex.siClique100_length
  SI5HnfIndex.siClique100SepB
  SI5HnfIndex.siClique100SepB_eq
  SI5HnfIndex.si_hnf_index_ge_100
  SI5HnfIndex.no_99_state_hnf_algebra_SI
  SI5HnfIndex.pureS_under_SI_hnf_index_ge_43
  SI5HnfIndex.dance_not_congr_under_SI
  SI5HnfIndex.si5_summary

/-- info: 'SI5HnfIndex.wsteps_hasWhnf_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI5HnfIndex.wsteps_hasWhnf_iff

/-- info: 'SI5HnfIndex.si6_div_no_whnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI5HnfIndex.si6_div_no_whnf

/-- info: 'SI5HnfIndex.certWhnfSI5_sound_true' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI5HnfIndex.certWhnfSI5_sound_true

/-- info: 'SI5HnfIndex.certWhnfSI5_sound_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI5HnfIndex.certWhnfSI5_sound_false

/-- info: 'SI5HnfIndex.si_hnf_index_ge_100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI5HnfIndex.si_hnf_index_ge_100

/-- info: 'SI5HnfIndex.no_99_state_hnf_algebra_SI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI5HnfIndex.no_99_state_hnf_algebra_SI

/-- info: 'SI5HnfIndex.pureS_under_SI_hnf_index_ge_43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI5HnfIndex.pureS_under_SI_hnf_index_ge_43

/-- info: 'SI5HnfIndex.dance_not_congr_under_SI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI5HnfIndex.dance_not_congr_under_SI

/-- info: 'SI5HnfIndex.si5_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI5HnfIndex.si5_summary

-- Pure-S combinatory dynamics: sharp minimal 9-leaf exponential doubler `e9` (Δ_m = 32 · 2^m - 5) & global aperiodicity of `W m` for all `m ≥ 3`
#audit_clean
  SDynamicsHighGrowth.e9
  SDynamicsHighGrowth.e9_pure
  SDynamicsHighGrowth.e9_leaves
  SDynamicsHighGrowth.e9_fold
  SDynamicsHighGrowth.e9_no_hnf
  SDynamicsHighGrowth.A9
  SDynamicsHighGrowth.B9
  SDynamicsHighGrowth.p9
  SDynamicsHighGrowth.q9
  SDynamicsHighGrowth.r9
  SDynamicsHighGrowth.spineLen_A9
  SDynamicsHighGrowth.spineLen_B9
  SDynamicsHighGrowth.spineLen_q9
  SDynamicsHighGrowth.aSteps9
  SDynamicsHighGrowth.uSteps9
  SDynamicsHighGrowth.e9Gap
  SDynamicsHighGrowth.e9SpikeTime
  SDynamicsHighGrowth.e9StageTime
  SDynamicsHighGrowth.two_pow_pos_hg
  SDynamicsHighGrowth.aSteps9_ge6
  SDynamicsHighGrowth.uSteps9_ge13
  SDynamicsHighGrowth.e9Gap_ge27
  SDynamicsHighGrowth.e9Gap_ge_two_pow
  SDynamicsHighGrowth.isDelta_orb_add
  SDynamicsHighGrowth.e9_a0_step
  SDynamicsHighGrowth.e9_a_step
  SDynamicsHighGrowth.e9_u_step
  SDynamicsHighGrowth.e9_stage_step
  SDynamicsHighGrowth.e9_init30
  SDynamicsHighGrowth.e9_spike_zero
  SDynamicsHighGrowth.e9_stage_orb
  SDynamicsHighGrowth.e9_isDelta2_spike
  SDynamicsHighGrowth.e9_no_interior_delta2
  SDynamicsHighGrowth.e9SpikeTime_ge
  SDynamicsHighGrowth.e9_exponential_gaps
  SDynamicsHighGrowth.e9_not_eventually_periodic
  SDynamicsHighGrowth.e9_spineLen_not_eventually_periodic
  SDynamicsHighGrowth.e9_not_conv_e10
  SDynamicsHighGrowth.e9_not_conv_e11
  SDynamicsHighGrowth.spineLen_B_all
  SDynamicsHighGrowth.macroT_delta_iff
  SDynamicsHighGrowth.W_peel_one_delta_iff
  SDynamicsHighGrowth.W_peel_delta_iff
  SDynamicsHighGrowth.W_stage_delta_iff
  SDynamicsHighGrowth.Wm_delta_in_stage
  SDynamicsHighGrowth.wMarker
  SDynamicsHighGrowth.wMarker_eq
  SDynamicsHighGrowth.wMarker_succ
  SDynamicsHighGrowth.wMarker_ge
  SDynamicsHighGrowth.Wm_pair_marker_hit
  SDynamicsHighGrowth.Wm_pair_marker_no_interior
  SDynamicsHighGrowth.Wm_not_eventually_periodic
  SDynamicsHighGrowth.W_not_eventually_periodic
  SDynamicsHighGrowth.W_spineLen_not_eventually_periodic
  SDynamicsHighGrowth.highGrowth_summary

/-- info: 'SDynamicsHighGrowth.e9_stage_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsHighGrowth.e9_stage_step

/-- info: 'SDynamicsHighGrowth.e9_exponential_gaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsHighGrowth.e9_exponential_gaps

/-- info: 'SDynamicsHighGrowth.e9_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsHighGrowth.e9_not_eventually_periodic

/-- info: 'SDynamicsHighGrowth.e9_not_conv_e10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsHighGrowth.e9_not_conv_e10

/-- info: 'SDynamicsHighGrowth.e9_not_conv_e11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsHighGrowth.e9_not_conv_e11

/-- info: 'SDynamicsHighGrowth.Wm_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsHighGrowth.Wm_not_eventually_periodic

/-- info: 'SDynamicsHighGrowth.W_not_eventually_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsHighGrowth.W_not_eventually_periodic

/-- info: 'SDynamicsHighGrowth.highGrowth_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SDynamicsHighGrowth.highGrowth_summary

-- SI6: Fast-growing positive arithmetic strictly inside `{S, B, I}` (`exp`, `n^n`, `tower2`) contrasted with `ConvUpgrade.floor_terms_conv`
#audit_clean
  SI6Power.iterApp_add
  SI6Power.bsteps_iterApp_arg
  SI6Power.bsteps_iterApp_mul
  SI6Power.iterApp_churchSBI
  SI6Power.exp_sbi_spec
  SI6Power.powSelf_sbi
  SI6Power.powSelf_sbi_inBasis
  SI6Power.powSelf_sbi_spec
  SI6Power.tower2
  SI6Power.tower2_pos
  SI6Power.churchSBI_powSelf_step
  SI6Power.tower2_sbi_spec
  SI6Power.si6_fast_growing_summary

/-- info: 'SI6Power.exp_sbi_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI6Power.exp_sbi_spec

/-- info: 'SI6Power.powSelf_sbi_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI6Power.powSelf_sbi_spec

/-- info: 'SI6Power.tower2_sbi_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI6Power.tower2_sbi_spec

/-- info: 'SI6Power.si6_fast_growing_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI6Power.si6_fast_growing_summary

-- SI3Raise: one term over `{S, I}` that raises every numeral from 2 on to at least `tower2`.
#audit_clean
  SI3Raise.ActsAs
  SI3Raise.actsAs_church
  SI3Raise.actsAs_of_bsteps
  SI3Raise.iter_actsAs
  SI3Raise.actsAs_app
  SI3Raise.G
  SI3Raise.G_red
  SI3Raise.up
  SI3Raise.actsAs_G
  SI3Raise.lvl
  SI3Raise.actsAs_iter_G
  SI3Raise.raise
  SI3Raise.raise_inBasis_SI
  SI3Raise.raise_inBasis
  SI3Raise.raise_red
  SI3Raise.raise_actsAs
  SI3Raise.raise_spec
  SI3Raise.tower2_le_lvl
  SI3Raise.raise_ge_tower
  SI3Raise.lvl_one

-- SpineJumpWord: exact jump words of head runs (the morphic-jumps goal, 2026-12-31).
#audit_clean
  SpineJumpWord.J
  SpineJumpWord.J_length
  SpineJumpWord.J_add
  SpineJumpWord.sub
  SpineJumpWord.sub_apps
  SpineJumpWord.hs?
  SpineJumpWord.hs?_form
  SpineJumpWord.headS
  SpineJumpWord.headS_of_hs?
  SpineJumpWord.nxt_of_hs?
  SpineJumpWord.nxt_inst
  SpineJumpWord.spineLen_inst
  SpineJumpWord.okN
  SpineJumpWord.headS_of_okN
  SpineJumpWord.seg
  SpineJumpWord.J_eq_map

-- JumpW8: exact jump words of head runs (the morphic-jumps goal, 2026-12-31).
#audit_clean
  JumpW8.P
  JumpW8.word8
  JumpW8.J_block10
  JumpW8.J_unwind
  JumpW8.w8_stage_word
  JumpW8.w8_stage_word_orbit
  JumpW8.words8
  JumpW8.stageStep8_ge
  JumpW8.w8_jumps_from_104

-- JumpE9: exact jump words of head runs (the morphic-jumps goal, 2026-12-31).
#audit_clean
  JumpE9.aW9
  JumpE9.uW9
  JumpE9.wordE9
  JumpE9.uW9_zero
  JumpE9.uW9_succ
  JumpE9.J_cons
  JumpE9.J_a0
  JumpE9.J_a
  JumpE9.J_u
  JumpE9.e9_stage_word
  JumpE9.e9_stage_word_orbit
  JumpE9.wordsE9
  JumpE9.e9StageTime_succ
  JumpE9.e9StageTime_ge
  JumpE9.e9_jumps_from_30

-- JumpWm: exact jump words of head runs (the morphic-jumps goal, 2026-12-31).
#audit_clean
  JumpWm.macroW
  JumpWm.Q
  JumpWm.wordW
  JumpWm.J_one
  JumpWm.J_succ
  JumpWm.J_iterS_unwind
  JumpWm.spineLen_B2
  JumpWm.J_macro
  JumpWm.J_peel_one
  JumpWm.J_peel
  JumpWm.wm_stage_word
  JumpWm.wm_stage_word_orbit
  JumpWm.wordsW
  JumpWm.wStageStep_ge
  JumpWm.wm_jumps_from_1

-- JumpAtlasA: exact jump words of head runs (the morphic-jumps goal, 2026-12-31).
#audit_clean
  JumpAtlasA.rep
  JumpAtlasA.rep_snoc
  JumpAtlasA.rep_rotate
  JumpAtlasA.word0
  JumpAtlasA.word0_eq
  JumpAtlasA.peel0
  JumpAtlasA.unwind0
  JumpAtlasA.bot8_0_stage_word
  JumpAtlasA.bot8_0_stage_word_orbit
  JumpAtlasA.words0
  JumpAtlasA.stageStep0_ge
  JumpAtlasA.bot8_0_jumps_from_19
  JumpAtlasA.Q1
  JumpAtlasA.word1
  JumpAtlasA.unwind1
  JumpAtlasA.tail1
  JumpAtlasA.pass1
  JumpAtlasA.bot8_1_stage_word
  JumpAtlasA.bot8_1_stage_word_orbit
  JumpAtlasA.words1
  JumpAtlasA.stageStep1_ge
  JumpAtlasA.bot8_1_jumps_from_40
  JumpAtlasA.word4
  JumpAtlasA.peel4
  JumpAtlasA.unwind4
  JumpAtlasA.bot8_4_stage_word
  JumpAtlasA.bot8_4_stage_word_orbit
  JumpAtlasA.words4
  JumpAtlasA.stageStep4_ge
  JumpAtlasA.bot8_4_jumps_from_19

-- JumpAtlasB: exact jump words of head runs (the morphic-jumps goal, 2026-12-31).
#audit_clean
  JumpAtlasB.Q7
  JumpAtlasB.word7
  JumpAtlasB.J_one
  JumpAtlasB.orb_one
  JumpAtlasB.okN_C7_0
  JumpAtlasB.J_C7_0_skel
  JumpAtlasB.J_C7_0
  JumpAtlasB.J_C7
  JumpAtlasB.bot8_7_stage_word
  JumpAtlasB.bot8_7_stage_word_orbit
  JumpAtlasB.words7
  JumpAtlasB.stageStep7_ge
  JumpAtlasB.bot8_7_jumps_from_121
  JumpAtlasB.J_S
  JumpAtlasB.Q9
  JumpAtlasB.V9
  JumpAtlasB.word9
  JumpAtlasB.okN_SA9_0
  JumpAtlasB.J_SA9_0_skel
  JumpAtlasB.J_SA9_0
  JumpAtlasB.J_SA9
  JumpAtlasB.J_X9
  JumpAtlasB.block9
  JumpAtlasB.bot8_9_stage_word
  JumpAtlasB.bot8_9_stage_word_orbit
  JumpAtlasB.words9
  JumpAtlasB.stageStep9_ge
  JumpAtlasB.bot8_9_jumps_from_151
  JumpAtlasB.J_chain
  JumpAtlasB.J_S1
  JumpAtlasB.T5
  JumpAtlasB.Q5
  JumpAtlasB.word5a
  JumpAtlasB.word5b
  JumpAtlasB.word5
  JumpAtlasB.seg_SP5
  JumpAtlasB.J_SP5
  JumpAtlasB.orb_SP5
  JumpAtlasB.J_Sq0
  JumpAtlasB.J_Sq
  JumpAtlasB.bot8_5_half1_word
  JumpAtlasB.bot8_5_half2_word
  JumpAtlasB.bot8_5_stage_word
  JumpAtlasB.bot8_5_stage_word_orbit
  JumpAtlasB.words5
  JumpAtlasB.stageStep5_ge
  JumpAtlasB.bot8_5_jumps_from_64

-- JumpAtlasC: exact jump words of head runs (the morphic-jumps goal, 2026-12-31).
#audit_clean
  JumpAtlasC.J_apps_frozen
  JumpAtlasC.bot8_2_jumps_from_46

-- A6 Wall 2 Close: unconditional `no_S_St_w_v_w25` (35/38 blocks of `w`), Block 21 non-`(2, 12)` closure, Block 14 isolation, and `e9`/`e10` diagonal separation
#audit_clean
  A6Wall2Close.steps_SS_no_appS_eq
  A6Wall2Close.steps_S_x_SSS_SS_eq
  A6Wall2Close.w25CertB
  A6Wall2Close.w25CertB_eq
  A6Wall2Close.shape13_exact
  A6Wall2Close.steps_of_shape6
  A6Wall2Close.steps_of_shape12
  A6Wall2Close.fold3_6_12_not_S_SS
  A6Wall2Close.no_S_St_w_v_w25
  A6Wall2Close.no_S_St_w_v_35
  A6Wall2Close.fold_t_of_fp_block21
  A6Wall2Close.no_fp_block21_2_3
  A6Wall2Close.no_fp_block21_2_6
  A6Wall2Close.no_fp_block21_6_1
  A6Wall2Close.no_fp_block21_16_0
  A6Wall2Close.no_fp_block21_2_12_of_not30_31_36
  A6Wall2Close.no_fp_block21_restricts_y
  A6Wall2Close.no_fp_block14_restricts_to_80
  A6Wall2Close.diag_fp_not_conv_e9
  A6Wall2Close.diag_fp_not_conv_e10
  A6Wall2Close.a6Wall2Close_summary

/-- info: 'A6Wall2Close.no_S_St_w_v_w25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Close.no_S_St_w_v_w25

/-- info: 'A6Wall2Close.no_S_St_w_v_35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Close.no_S_St_w_v_35

/-- info: 'A6Wall2Close.no_fp_block21_restricts_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Close.no_fp_block21_restricts_y

/-- info: 'A6Wall2Close.no_fp_block14_restricts_to_80' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Close.no_fp_block14_restricts_to_80

/-- info: 'A6Wall2Close.diag_fp_not_conv_e9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Close.diag_fp_not_conv_e9

/-- info: 'A6Wall2Close.diag_fp_not_conv_e10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Close.diag_fp_not_conv_e10

/-- info: 'A6Wall2Close.a6Wall2Close_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall2Close.a6Wall2Close_summary

-- A6 Wall 2 Close (`w = 30`): unconditional `no_S_St_w_v_w30` → 36/38 `no_S_St_w_v_36` and sharpened Block 21 collapse
#audit_clean
  A6W30Close.steps_S_Sx_S_S_eq
  A6W30Close.steps_S_x_S_SS_cases
  A6W30Close.steps_S_x_SS_SSS_sz
  A6W30Close.steps_of_shape3_6_12
  A6W30Close.shape17_iterS
  A6W30Close.fold4_8_17_not_S_SS_self
  A6W30Close.fibT_fold36
  A6W30Close.fibT_add5_y0_fold36
  A6W30Close.w30CertB
  A6W30Close.w30CertB_eq
  A6W30Close.no_S_St_w_v_w30
  A6W30Close.no_S_St_w_v_36
  A6W30Close.no_fp_block21_restricts_y_31_36
  A6W30Close.a6W30Close_summary

/-- info: 'A6W30Close.no_S_St_w_v_w30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6W30Close.no_S_St_w_v_w30

/-- info: 'A6W30Close.no_S_St_w_v_36' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6W30Close.no_S_St_w_v_36

/-- info: 'A6W30Close.no_fp_block21_restricts_y_31_36' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6W30Close.no_fp_block21_restricts_y_31_36

/-- info: 'A6W30Close.a6W30Close_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6W30Close.a6W30Close_summary

-- λI Combinator Bases: Rosser's `{J, I}`, pure-β bracket abstraction, compact 22-node single-combinator λI basis `X22`, & impossibility of any proper single-combinator λI basis
#audit_clean
  LamIBasis.hasFree
  LamIBasis.isLamIB
  LamIBasis.IsLamI
  LamIBasis.closedAt
  LamIBasis.Closed
  LamIBasis.LConv
  LamIBasis.LConv.refl
  LamIBasis.LConv.symm
  LamIBasis.LConv.trans
  LamIBasis.LConv.of_steps
  LamIBasis.LConv.app
  LamIBasis.LConv.lam
  LamIBasis.LConv.normal_eq
  LamIBasis.hasFree_ren
  LamIBasis.isLamI_ren
  LamIBasis.hasFree_sub
  LamIBasis.isLamI_up
  LamIBasis.isLamI_sub
  LamIBasis.isLamI_beta1
  LamIBasis.isLamI_step_and_free
  LamIBasis.isLamI_step
  LamIBasis.isLamI_steps
  LamIBasis.lapps
  LamIBasis.lams
  LamIBasis.lsize
  LamIBasis.lamI
  LamIBasis.lamB
  LamIBasis.lamC
  LamIBasis.lamW
  LamIBasis.lamS
  LamIBasis.lamT
  LamIBasis.lamJ
  LamIBasis.std_combinators_closed_lamI
  LamIBasis.Gen
  LamIBasis.Gen.conv_transfer
  LamIBasis.BasisJI
  LamIBasis.BasisBCWI
  LamIBasis.BasisSBCI
  LamIBasis.T_ji
  LamIBasis.Q_ji
  LamIBasis.JT_ji
  LamIBasis.C_ji
  LamIBasis.B_ji
  LamIBasis.W_ji
  LamIBasis.S_bcw
  LamIBasis.J_sbc
  LamIBasis.W_jibct
  LamIBasis.T_ji_steps
  LamIBasis.C_ji_steps
  LamIBasis.B_ji_steps
  LamIBasis.W_jibct_steps
  LamIBasis.W_ji_steps
  LamIBasis.S_bcw_steps
  LamIBasis.J_sbc_steps
  LamIBasis.T_ji_gen
  LamIBasis.Q_ji_gen
  LamIBasis.JT_ji_gen
  LamIBasis.C_ji_gen
  LamIBasis.B_ji_gen
  LamIBasis.W_ji_gen
  LamIBasis.S_bcw_gen
  LamIBasis.J_sbc_gen
  LamIBasis.gen_BCWI_to_JI
  LamIBasis.gen_SBCI_to_BCWI
  LamIBasis.gen_JI_to_SBCI
  LamIBasis.unshift
  LamIBasis.ren_id_of_free
  LamIBasis.ren_succ_unshift
  LamIBasis.hasFree_unshift
  LamIBasis.GenBCWIOpen
  LamIBasis.closed_ren_id
  LamIBasis.genBCWIOpen_unshift
  LamIBasis.absBCWI
  LamIBasis.sub_up_beta1_ren2
  LamIBasis.lsteps_lamB
  LamIBasis.lsteps_lamC
  LamIBasis.lsteps_lamS
  LamIBasis.lsteps_app_lam_var0
  LamIBasis.lsteps_ren
  LamIBasis.absBCWI_spec
  LamIBasis.toBCWI
  LamIBasis.toBCWI_spec
  LamIBasis.lamI_complete_BCWI
  LamIBasis.lamI_complete_JI
  LamIBasis.lamX22
  LamIBasis.lamX25
  LamIBasis.lamX22_size
  LamIBasis.lamX25_size
  LamIBasis.lamX22_closed_lamI
  LamIBasis.lamX25_closed_lamI
  LamIBasis.T_x22
  LamIBasis.I_x22
  LamIBasis.J_x22
  LamIBasis.I_x25
  LamIBasis.J_x25
  LamIBasis.T_x22_steps
  LamIBasis.I_x22_steps
  LamIBasis.J_x22_steps
  LamIBasis.I_x25_steps
  LamIBasis.J_x25_steps
  LamIBasis.I_x22_gen
  LamIBasis.J_x22_gen
  LamIBasis.I_x25_gen
  LamIBasis.J_x25_gen
  LamIBasis.single_combinator_lamI_complete
  LamIBasis.single_combinator_lamI_complete_X25
  LamIBasis.NoBareVarLam
  LamIBasis.noBareVarLam_ren
  LamIBasis.noBareVarLam_up
  LamIBasis.noBareVarLam_sub
  LamIBasis.noBareVarLam_beta1
  LamIBasis.step_ne_var_of_noBareVarLam
  LamIBasis.noBareVarLam_step
  LamIBasis.noBareVarLam_steps
  LamIBasis.noBareVarLam_not_conv_I
  LamIBasis.gen_noBareVarLam_not_I
  LamIBasis.LamFree
  LamIBasis.lamFree_noBareVarLam
  LamIBasis.lams_noBareVarLam
  LamIBasis.no_I_from_SBCWTJ
  LamIBasis.gen_I_steps_I
  LamIBasis.gen_I_not_conv_J
  LamIBasis.no_proper_single_lamI_basis
  LamIBasis.lamIBasis_summary

/-- info: 'LamIBasis.isLamI_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIBasis.isLamI_steps

/-- info: 'LamIBasis.lamI_complete_BCWI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIBasis.lamI_complete_BCWI

/-- info: 'LamIBasis.lamI_complete_JI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIBasis.lamI_complete_JI

/-- info: 'LamIBasis.single_combinator_lamI_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIBasis.single_combinator_lamI_complete

/-- info: 'LamIBasis.single_combinator_lamI_complete_X25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIBasis.single_combinator_lamI_complete_X25

/-- info: 'LamIBasis.no_I_from_SBCWTJ' depends on axioms: [propext] -/
#guard_msgs in #print axioms LamIBasis.no_I_from_SBCWTJ

/-- info: 'LamIBasis.no_proper_single_lamI_basis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIBasis.no_proper_single_lamI_basis

/-- info: 'LamIBasis.lamIBasis_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIBasis.lamIBasis_summary

-- ChurchFloorAny: any reduct of `F n̄ v₁ … v_j` over `{S, B, W, I}` steps has at least `n - 1` leaves.
#audit_clean
  ChurchFloorAny.leaves
  ChurchFloorAny.leaves_church
  ChurchFloorAny.wt_le_leaves
  ChurchFloorAny.appsV
  ChurchFloorAny.appsM
  ChurchFloorAny.er_appsM
  ChurchFloorAny.P_appsM
  ChurchFloorAny.wt_appsM
  ChurchFloorAny.floor_any
  ChurchFloorAny.no_bounded_answers
  ChurchFloorAny.no_finite_answers

-- `{S, I}` Lark obstruction, `K`-free λI-Böhm separability, & infinite WN/HNF index in λI and `{S, B, I}`
#audit_clean
  LamIFpBohm.pigeonhole_fin
  LamIFpBohm.BothSidesHaveY
  LamIFpBohm.bothSidesHaveY_bstep
  LamIFpBohm.varCount1_zero_bstep_SI
  LamIFpBohm.LarkInv
  LamIFpBohm.larkInv_bstep
  LamIFpBohm.larkInv_bsteps
  LamIFpBohm.no_vx_app_y_in_SI
  LamIFpBohm.no_L_in_SI
  LamIFpBohm.HasLnf
  LamIFpBohm.lamM
  LamIFpBohm.lamOmega
  LamIFpBohm.lamM_closed_lamI
  LamIFpBohm.lamOmega_closed_lamI
  LamIFpBohm.lamM_normal
  LamIFpBohm.lamI_normal
  LamIFpBohm.lamOmega_step_eq
  LamIFpBohm.lamOmega_steps_eq
  LamIFpBohm.lamOmega_step_self
  LamIFpBohm.lamOmega_no_lnf
  LamIFpBohm.no_lnf_of_steps_omega
  LamIFpBohm.churchBody
  LamIFpBohm.churchLam
  LamIFpBohm.churchBody_closedAt
  LamIFpBohm.churchBody_isLamI
  LamIFpBohm.churchBody_hasFree0
  LamIFpBohm.churchBody_hasFree1_pos
  LamIFpBohm.churchLam_closed_lamI
  LamIFpBohm.iterLam
  LamIFpBohm.sub_churchBody
  LamIFpBohm.sub_closed_eq
  LamIFpBohm.churchLam_app_steps
  LamIFpBohm.lamStepI
  LamIFpBohm.lamStepI_closed_lamI
  LamIFpBohm.lamP
  LamIFpBohm.lamP_closed_lamI
  LamIFpBohm.lamStepI_app_steps
  LamIFpBohm.lamP_succ_app_steps
  LamIFpBohm.lamStepI_lamP_succ
  LamIFpBohm.lamStepI_lamM
  LamIFpBohm.lamStepI_lamI
  LamIFpBohm.iterLam_stepI_lamP_le
  LamIFpBohm.iterLam_stepI_lamI
  LamIFpBohm.iterLam_stepI_lamP_gt
  LamIFpBohm.lamP_app_lamM_omega
  LamIFpBohm.bohmSepE
  LamIFpBohm.bohmSepE_closed_lamI
  LamIFpBohm.bohmSepE_eq
  LamIFpBohm.bohmSepE_gt
  LamIFpBohm.lamI_bohm_sep_church
  LamIFpBohm.bohmSepD
  LamIFpBohm.bohmSepD_closed_lamI
  LamIFpBohm.bohmSepD_gt_steps
  LamIFpBohm.bohmSepD_le_steps
  LamIFpBohm.bohmSepD_iff_gt
  LamIFpBohm.LamWnAlg
  LamIFpBohm.no_finite_wn_algebra_lamI
  LamIFpBohm.bapps
  LamIFpBohm.bapps_inBasis
  LamIFpBohm.BHStep
  LamIFpBohm.BHSteps
  LamIFpBohm.BHSteps.trans
  LamIFpBohm.bhstep_bapps
  LamIFpBohm.bhsteps_bapps
  LamIFpBohm.bhstep_det
  LamIFpBohm.BWhnf
  LamIFpBohm.HasBWhnf
  LamIFpBohm.hasBWhnf_of_bhsteps
  LamIFpBohm.bwhnf_B2
  LamIFpBohm.mB
  LamIFpBohm.omegaB
  LamIFpBohm.omegaB_inBasis
  LamIFpBohm.iterI
  LamIFpBohm.omegaB_bapps_no_whnf
  LamIFpBohm.churchSBI_inBasis_gen
  LamIFpBohm.church_numerals_inf_hnf_sep
  LamIFpBohm.BHnfAlg
  LamIFpBohm.BHnfAlg.val_bapps_congr
  LamIFpBohm.no_finite_hnf_algebra_of_SBI
  LamIFpBohm.no_finite_hnf_algebra_SBI
  LamIFpBohm.no_finite_hnf_algebra_SBCI
  LamIFpBohm.lamIFpBohm_summary

/-- info: 'LamIFpBohm.no_L_in_SI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIFpBohm.no_L_in_SI

/-- info: 'LamIFpBohm.lamI_bohm_sep_church' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIFpBohm.lamI_bohm_sep_church

/-- info: 'LamIFpBohm.bohmSepD_iff_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIFpBohm.bohmSepD_iff_gt

/-- info: 'LamIFpBohm.no_finite_wn_algebra_lamI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIFpBohm.no_finite_wn_algebra_lamI

/-- info: 'LamIFpBohm.no_finite_hnf_algebra_SBI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIFpBohm.no_finite_hnf_algebra_SBI

/-- info: 'LamIFpBohm.no_finite_hnf_algebra_SBCI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIFpBohm.no_finite_hnf_algebra_SBCI

/-- info: 'LamIFpBohm.lamIFpBohm_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIFpBohm.lamIFpBohm_summary

-- Church's Conservation Theorem (`WN ↔ SN`) in non-erasing combinator bases & λI, plus λI-solvability vs. HNF
#audit_clean
  LamIConservation.BSN
  LamIConservation.BWN
  LamIConservation.BSN.step
  LamIConservation.BSN.steps
  LamIConservation.bsn_of_normal
  LamIConservation.bsn_appL
  LamIConservation.bsn_appR
  LamIConservation.bsn_subterms
  LamIConservation.bsn_bapps_head
  LamIConservation.BListStep
  LamIConservation.bListStep_length
  LamIConservation.bstep_bapps_left
  LamIConservation.bsteps_bapps_left
  LamIConservation.bstep_bapps_list
  LamIConservation.BListSN
  LamIConservation.bListSN_nil
  LamIConservation.bListSN_cons
  LamIConservation.bListSN_of_forall
  LamIConservation.bsn_bapps_listSN
  LamIConservation.hasBStep
  LamIConservation.hasBStep_sound
  LamIConservation.hasBStep_none
  LamIConservation.bsn_to_bwn
  LamIConservation.BIntPar
  LamIConservation.BIntPars
  LamIConservation.BIntSteps
  LamIConservation.BIntSteps.refl
  LamIConservation.BIntSteps.trans
  LamIConservation.bintSteps_of_bintPar
  LamIConservation.bintSteps_of_bintPars
  LamIConservation.par_factor
  LamIConservation.bintPar_bhstep_postpone
  LamIConservation.bintPar_bhsteps_postpone
  LamIConservation.bsteps_standard
  LamIConservation.bsize
  LamIConservation.bsize_pos
  LamIConservation.combArity
  LamIConservation.bapps_append
  LamIConservation.list_snoc_ind
  LamIConservation.bapps_head_eq
  LamIConservation.bstep_bapps_inert
  LamIConservation.bsn_bapps_inert
  LamIConservation.bintSteps_normal_spine
  LamIConservation.bstep_bapps_saturated
  LamIConservation.bsn_I_bapps
  LamIConservation.bsn_W_bapps
  LamIConservation.bsn_T_bapps
  LamIConservation.bsn_S_bapps
  LamIConservation.bsn_B_bapps
  LamIConservation.bsn_C_bapps
  LamIConservation.bsn_J_bapps
  LamIConservation.bsn_bhstep_back
  LamIConservation.bsn_bhsteps_back
  LamIConservation.bwn_to_bsn
  LamIConservation.bwn_iff_bsn
  LamIConservation.bsn_bstep_back
  LamIConservation.TermSN
  LamIConservation.TermWN
  LamIConservation.termSN_appR
  LamIConservation.termSN_wsteps
  LamIConservation.wn_not_sn_with_K
  LamIConservation.LSN
  LamIConservation.LSN.step
  LamIConservation.LSN.steps
  LamIConservation.lsn_of_normal
  LamIConservation.lsn_appL
  LamIConservation.lsn_appR
  LamIConservation.lsn_lam_inv
  LamIConservation.lsn_lam
  LamIConservation.lsn_lapps_head
  LamIConservation.lsn_to_hasLnf
  LamIConservation.LListStep
  LamIConservation.LListSN
  LamIConservation.lListSN_nil
  LamIConservation.lListSN_cons
  LamIConservation.lListSN_of_forall
  LamIConservation.lsn_lapps_listSN
  LamIConservation.lapps_append
  LamIConservation.lstep_lapps_left
  LamIConservation.lsteps_lapps_left
  LamIConservation.lstep_lapps_list
  LamIConservation.LHStep
  LamIConservation.LHSteps
  LamIConservation.LHSteps.trans
  LamIConservation.lhstep_lstep
  LamIConservation.lhsteps_appL
  LamIConservation.LIntPar
  LamIConservation.LIntPars
  LamIConservation.LIntSteps
  LamIConservation.LIntSteps.refl
  LamIConservation.LIntSteps.trans
  LamIConservation.lintSteps_of_lintPar
  LamIConservation.lintSteps_of_lintPars
  LamIConservation.lpar_sub_factor
  LamIConservation.lpar_factor
  LamIConservation.lintPar_lhstep_postpone
  LamIConservation.lintPar_lhsteps_postpone
  LamIConservation.lsteps_standard
  LamIConservation.lstep_ren
  LamIConservation.lstep_sub_body
  LamIConservation.LStepsPlus
  LamIConservation.LStepsPlus.appL
  LamIConservation.LStepsPlus.appR
  LamIConservation.LStepsPlus.lam
  LamIConservation.LStepsPlus.trans_steps
  LamIConservation.LSteps.trans_plus
  LamIConservation.lstep_sub_pos
  LamIConservation.lsn_plus_acc
  LamIConservation.lsn_of_sub_hasFree
  LamIConservation.lstep_lapps_var
  LamIConservation.lsn_lapps_var
  LamIConservation.lstep_lapps_beta
  LamIConservation.lsn_beta_lapps
  LamIConservation.lsn_lhstep_back_lamI
  LamIConservation.lsn_lhsteps_back_lamI
  LamIConservation.lsize_pos
  LamIConservation.lintSteps_normal_cases
  LamIConservation.isLamI_lapps_args
  LamIConservation.lamI_wn_to_sn
  LamIConservation.lamI_wn_iff_sn
  LamIConservation.lsn_lstep_back_lamI
  LamIConservation.lamI_subterm_wn
  LamIConservation.LamISolvable
  LamIConservation.isLamI_lapps
  LamIConservation.lamI_solvable_implies_sn
  LamIConservation.IsHeadVar
  LamIConservation.IsHNF
  LamIConservation.hOmega
  LamIConservation.hOmega_closed_lamI
  LamIConservation.hOmega_is_hnf
  LamIConservation.hOmega_lamK_solvable
  LamIConservation.hOmega_not_wn
  LamIConservation.hOmega_not_lamI_solvable
  LamIConservation.lamIConservation_summary

/-- info: 'LamIConservation.bwn_iff_bsn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIConservation.bwn_iff_bsn

/-- info: 'LamIConservation.bsn_bstep_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIConservation.bsn_bstep_back

/-- info: 'LamIConservation.wn_not_sn_with_K' does not depend on any axioms -/
#guard_msgs in #print axioms LamIConservation.wn_not_sn_with_K

/-- info: 'LamIConservation.lamI_wn_iff_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIConservation.lamI_wn_iff_sn

/-- info: 'LamIConservation.lsn_lstep_back_lamI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIConservation.lsn_lstep_back_lamI

/-- info: 'LamIConservation.lamI_solvable_implies_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIConservation.lamI_solvable_implies_sn

/-- info: 'LamIConservation.hOmega_not_lamI_solvable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIConservation.hOmega_not_lamI_solvable

/-- info: 'LamIConservation.lamIConservation_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms LamIConservation.lamIConservation_summary

#audit_clean
  CubeReify.lamI_complete_SBCI
  CubeReify.trBTerm
  CubeReify.trBTerm_closed_lamI
  CubeReify.ofGenSBCI
  CubeReify.ren_id_of_closedAt
  CubeReify.sub_id_of_closedAt
  CubeReify.ren_closed
  CubeReify.sub_closed
  CubeReify.sub_beta1_ren_succ
  CubeReify.sub_up_beta1_ren_upr_succ
  CubeReify.upN
  CubeReify.sub_upN_beta1_ren_add
  CubeReify.ren_add_zero
  CubeReify.lsteps_lamI1
  CubeReify.lsteps_lamT2
  CubeReify.lsteps_lamW2
  CubeReify.lsteps_lamB3
  CubeReify.lsteps_lamC3
  CubeReify.lsteps_lamS3
  CubeReify.lsteps_lamJ4
  CubeReify.trBTerm_bstep
  CubeReify.trBTerm_bsteps
  CubeReify.trBTerm_bconv
  CubeReify.lamApp
  CubeReify.absorb3
  CubeReify.absorb3_lamS
  CubeReify.absorb3_lamB
  CubeReify.absorb3_lamC
  CubeReify.absorb3_lamI
  CubeReify.absorb3_lamApp
  CubeReify.qS
  CubeReify.qB
  CubeReify.qC
  CubeReify.qI
  CubeReify.qApp
  CubeReify.quoteSBCI
  CubeReify.closedAt_mono
  CubeReify.qApp_closed_lamI
  CubeReify.quoteSBCI_closed_lamI
  CubeReify.quoteSBCI_inj
  CubeReify.evalSBCI
  CubeReify.evalSBCI_closed_lamI
  CubeReify.qS_eval
  CubeReify.qB_eval
  CubeReify.qC_eval
  CubeReify.qI_eval
  CubeReify.lsteps_lamApp2
  CubeReify.qApp_beta5
  CubeReify.lsteps_IIII
  CubeReify.quoteSBCI_eval_core
  CubeReify.evalSBCI_spec
  CubeReify.omegaB
  CubeReify.omegaB_inBasis
  CubeReify.evalSBCI_omegaB
  CubeReify.evalComb_SBCI_exists
  CubeReify.evalX22_exists
  CubeReify.no_first_proj_in_SBWI
  CubeReify.no_tag_dispatch_in_SBWI
  CubeReify.no_ast_destructor_in_SBWI
  CubeReify.BII
  CubeReify.BII_inBasis_SBI
  CubeReify.BII_inBasis_SBCI
  CubeReify.I_inBasis_SBI
  CubeReify.I_inBasis_SBCI
  CubeReify.BII_ne_I
  CubeReify.I_bnormal
  CubeReify.BII_bnormal
  CubeReify.trBTerm_BII_steps_I
  CubeReify.no_quote_SBI_general
  CubeReify.no_quote_SBCI_general
  CubeReify.quoteSBCI_BII_not_conv_I
  CubeReify.no_quote_lamI_quoteSBCI
  CubeReify.cubeReify_summary

/-- info: 'CubeReify.lamI_complete_SBCI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeReify.lamI_complete_SBCI

/-- info: 'CubeReify.evalSBCI_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeReify.evalSBCI_spec

/-- info: 'CubeReify.evalComb_SBCI_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeReify.evalComb_SBCI_exists

/-- info: 'CubeReify.evalX22_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeReify.evalX22_exists

/-- info: 'CubeReify.no_tag_dispatch_in_SBWI' depends on axioms: [propext] -/
#guard_msgs in #print axioms CubeReify.no_tag_dispatch_in_SBWI

/-- info: 'CubeReify.no_ast_destructor_in_SBWI' depends on axioms: [propext] -/
#guard_msgs in #print axioms CubeReify.no_ast_destructor_in_SBWI

/-- info: 'CubeReify.no_quote_SBCI_general' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeReify.no_quote_SBCI_general

/-- info: 'CubeReify.no_quote_lamI_quoteSBCI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeReify.no_quote_lamI_quoteSBCI

/-- info: 'CubeReify.cubeReify_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CubeReify.cubeReify_summary

#audit_clean
  SFReify.SFTerm
  SFReify.SFAtom
  SFReify.SFCompound
  SFReify.SFNorm
  SFReify.SFStep
  SFReify.SFSteps
  SFReify.SFSteps.single
  SFReify.SFSteps.trans
  SFReify.SFSteps.appL
  SFReify.SFSteps.appR
  SFReify.SFSteps.app
  SFReify.sfNorm_cases
  SFReify.sfNorm_is_normal
  SFReify.normal_is_sfNorm
  SFReify.sfNorm_iff_normal
  SFReify.K_sf
  SFReify.I_sf
  SFReify.B_sf
  SFReify.C_sf
  SFReify.W_sf
  SFReify.K_sf_steps
  SFReify.I_sf_steps
  SFReify.B_sf_steps
  SFReify.C_sf_steps
  SFReify.W_sf_steps
  SFReify.trueSF
  SFReify.falseSF
  SFReify.notSF
  SFReify.andSF
  SFReify.trueSF_steps
  SFReify.falseSF_steps
  SFReify.trueSF_ne_falseSF
  SFReify.trueSF_norm
  SFReify.falseSF_norm
  SFReify.notSF_true
  SFReify.notSF_false
  SFReify.andSF_steps
  SFReify.andSF_true
  SFReify.andSF_false
  SFReify.M_sf
  SFReify.thetaA_sf
  SFReify.Theta_sf
  SFReify.M_sf_steps
  SFReify.Theta_sf_steps
  SFReify.isAtom_sf
  SFReify.isAtom_sf_atom
  SFReify.isAtom_sf_comp
  SFReify.snd_sf
  SFReify.snd_sf_comp
  SFReify.SKS_sf
  SFReify.SKK_sf
  SFReify.SKS_sf_ext
  SFReify.SKK_sf_ext
  SFReify.discSKS
  SFReify.discSKS_sep
  SFReify.isS_arg1
  SFReify.isS_arg3
  SFReify.isS_atom
  SFReify.isS_atom_apply
  SFReify.isS_atom_S
  SFReify.isS_atom_F
  SFReify.onBoth
  SFReify.onBoth_steps
  SFReify.eqAtom_sf
  SFReify.eqAtom_sf_steps
  SFReify.eqAtom_sf_SS
  SFReify.eqAtom_sf_SF
  SFReify.eqAtom_sf_FS
  SFReify.eqAtom_sf_FF
  SFReify.eqAtomN
  SFReify.eqAtomN_steps
  SFReify.pairAnd
  SFReify.pairAnd_steps
  SFReify.eqPair
  SFReify.eqPair_steps
  SFReify.fFalse
  SFReify.eqComp
  SFReify.eqComp_steps
  SFReify.eqStep
  SFReify.eqStep_steps
  SFReify.eqSF
  SFReify.eqSF_spec
  SFReify.astS
  SFReify.astF
  SFReify.mkAstApp
  SFReify.astSF
  SFReify.astS_steps
  SFReify.astF_steps
  SFReify.mkAstApp_steps
  SFReify.astSF_inj
  SFReify.pairSF
  SFReify.mkAstAppComb
  SFReify.mkAstAppComb_steps
  SFReify.quoteAtom
  SFReify.quoteComp
  SFReify.quoteStep
  SFReify.quoteSF
  SFReify.quoteAtom_S
  SFReify.quoteAtom_F
  SFReify.quoteStep_steps
  SFReify.quoteSF_spec
  SFReify.evalDispatch
  SFReify.evalComp
  SFReify.evalStep
  SFReify.evalSF
  SFReify.evalStep_steps
  SFReify.evalSF_spec
  SFReify.evalSF_quoteSF_roundtrip
  SFReify.sfReify_summary

/-- info: 'SFReify.sfNorm_iff_normal' does not depend on any axioms -/
#guard_msgs in #print axioms SFReify.sfNorm_iff_normal

/-- info: 'SFReify.discSKS_sep' does not depend on any axioms -/
#guard_msgs in #print axioms SFReify.discSKS_sep

/-- info: 'SFReify.eqSF_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFReify.eqSF_spec

/-- info: 'SFReify.astSF_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFReify.astSF_inj

/-- info: 'SFReify.quoteSF_spec' does not depend on any axioms -/
#guard_msgs in #print axioms SFReify.quoteSF_spec

/-- info: 'SFReify.evalSF_spec' does not depend on any axioms -/
#guard_msgs in #print axioms SFReify.evalSF_spec

/-- info: 'SFReify.evalSF_quoteSF_roundtrip' does not depend on any axioms -/
#guard_msgs in #print axioms SFReify.evalSF_quoteSF_roundtrip

/-- info: 'SFReify.sfReify_summary' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFReify.sfReify_summary

#audit_clean
  A6B14Wall3.conv_app
  A6B14Wall3.b22CertB
  A6B14Wall3.b22CertB_eq
  A6B14Wall3.block22_normal_head
  A6B14Wall3.block22_fp_bot_spine
  A6B14Wall3.block14_fp_bot_spine
  A6B14Wall3.norm_S_S_SS
  A6B14Wall3.norm_of_fold6
  A6B14Wall3.norm_of_fold16
  A6B14Wall3.norm_iterS
  A6B14Wall3.iterS_pure
  A6B14Wall3.no_fp_block30_2_8
  A6B14Wall3.no_fp_block30_2_17
  A6B14Wall3.no_fp_block30_2_20_16
  A6B14Wall3.no_fp_block30_2_27_norm
  A6B14Wall3.no_fp_block12_y10_06
  A6B14Wall3.no_fp_block12_y20_16
  A6B14Wall3.no_fp_block12_y27_norm
  A6B14Wall3.refutesDiagD0
  A6B14Wall3.refutesDiagD1
  A6B14Wall3.refutesDiagD2
  A6B14Wall3.diag_firstStable_props
  A6B14Wall3.not_diag_fp_of_D0
  A6B14Wall3.not_diag_fp_of_D1
  A6B14Wall3.not_diag_fp_of_D2
  A6B14Wall3.refutesDiagFastB
  A6B14Wall3.refutesWall3B
  A6B14Wall3.checkSplit11
  A6B14Wall3.checkSplit10S
  A6B14Wall3.checkSplit11_sound
  A6B14Wall3.checkSplit10S_sound
  A6B14Wall3.wall3_sz11_s1
  A6B14Wall3.wall3_sz11_s2
  A6B14Wall3.wall3_sz11_s3
  A6B14Wall3.wall3_sz11_s4
  A6B14Wall3.wall3_sz11_s5
  A6B14Wall3.wall3_sz11_s6
  A6B14Wall3.wall3_sz11_s7
  A6B14Wall3.wall3_sz11_s8
  A6B14Wall3.wall3_sz11_s9
  A6B14Wall3.wall3_sz10S_s1
  A6B14Wall3.wall3_sz10S_s2
  A6B14Wall3.wall3_sz10S_s3
  A6B14Wall3.wall3_sz10S_s4
  A6B14Wall3.wall3_sz10S_s5
  A6B14Wall3.wall3_sz10S_s6
  A6B14Wall3.wall3_sz10S_s7
  A6B14Wall3.wall3_sz10S_s8
  A6B14Wall3.wall3_sz10S_s9
  A6B14Wall3.fold_ne_31_36_of_sz_le_3
  A6B14Wall3.eq_S_of_sz_1
  A6B14Wall3.wall3_sz11_of_non36_head
  A6B14Wall3.sz_b_le_3_of_fold_a_36
  A6B14Wall3.block16_not_conv_of_sz_le_11
  A6B14Wall3.block24_not_conv_of_sz_le_11
  A6B14Wall3.diag_fp_not_conv_of_sz_le_11
  A6B14Wall3.a6B14Wall3_summary

/-- info: 'A6B14Wall3.block22_fp_bot_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6B14Wall3.block22_fp_bot_spine

/-- info: 'A6B14Wall3.block14_fp_bot_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6B14Wall3.block14_fp_bot_spine

/-- info: 'A6B14Wall3.no_fp_block30_2_17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6B14Wall3.no_fp_block30_2_17

/-- info: 'A6B14Wall3.no_fp_block12_y10_06' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6B14Wall3.no_fp_block12_y10_06

/-- info: 'A6B14Wall3.block16_not_conv_of_sz_le_11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6B14Wall3.block16_not_conv_of_sz_le_11

/-- info: 'A6B14Wall3.block24_not_conv_of_sz_le_11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6B14Wall3.block24_not_conv_of_sz_le_11

/-- info: 'A6B14Wall3.diag_fp_not_conv_of_sz_le_11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6B14Wall3.diag_fp_not_conv_of_sz_le_11

/-- info: 'A6B14Wall3.a6B14Wall3_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6B14Wall3.a6B14Wall3_summary

#audit_clean
  SFConfluence.SFPar
  SFConfluence.SFPar.refl
  SFConfluence.sfpar_of_sfstep
  SFConfluence.sfsteps_of_sfpar
  SFConfluence.sfpar_S_inv
  SFConfluence.sfpar_F_inv
  SFConfluence.sfpar_S1_inv
  SFConfluence.sfpar_F1_inv
  SFConfluence.sfpar_S2_inv
  SFConfluence.sfpar_F2_inv
  SFConfluence.sfCompound_par
  SFConfluence.sfpar_comp_inv
  SFConfluence.sfdev
  SFConfluence.sfdev_S_red
  SFConfluence.sfdev_F_atom
  SFConfluence.sfdev_F_comp
  SFConfluence.sfdev_app_nonredex
  SFConfluence.sfpar_dev
  SFConfluence.sfpar_diamond
  SFConfluence.SFPars
  SFConfluence.SFPars.trans
  SFConfluence.sfpars_of_sfsteps
  SFConfluence.sfsteps_of_sfpars
  SFConfluence.sfpars_strip
  SFConfluence.sfpars_confluent
  SFConfluence.sfsteps_confluent
  SFConfluence.SFConv
  SFConfluence.sfconv_of_sfsteps
  SFConfluence.SFConv.appL
  SFConfluence.SFConv.appR
  SFConfluence.SFConv.app
  SFConfluence.sfconv_iff_join
  SFConfluence.sfNorm_steps_eq
  SFConfluence.sfconv_normal_eq
  SFConfluence.sfconv_to_normal
  SFConfluence.not_sfconv_true_false
  SFConfluence.not_sfconv_SKS_SKK
  SFConfluence.eqSF_eq_true_iff
  SFConfluence.eqSF_eq_false_iff
  SFConfluence.quoteSF_conv_inj
  SFConfluence.diagQuoteSF
  SFConfluence.diagQuoteSF_spec
  SFConfluence.evalSF_diagQuoteSF_spec
  SFConfluence.selfQuoteSF
  SFConfluence.evalFP_sf
  SFConfluence.selfQuoteSF_spec
  SFConfluence.evalFP_sf_spec
  SFConfluence.sfConfluence_summary

/-- info: 'SFConfluence.sfpar_dev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFConfluence.sfpar_dev

/-- info: 'SFConfluence.sfsteps_confluent' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFConfluence.sfsteps_confluent

/-- info: 'SFConfluence.sfconv_normal_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFConfluence.sfconv_normal_eq

/-- info: 'SFConfluence.not_sfconv_SKS_SKK' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFConfluence.not_sfconv_SKS_SKK

/-- info: 'SFConfluence.eqSF_eq_true_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFConfluence.eqSF_eq_true_iff

/-- info: 'SFConfluence.quoteSF_conv_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFConfluence.quoteSF_conv_inj

/-- info: 'SFConfluence.diagQuoteSF_spec' does not depend on any axioms -/
#guard_msgs in #print axioms SFConfluence.diagQuoteSF_spec

/-- info: 'SFConfluence.sfConfluence_summary' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFConfluence.sfConfluence_summary

-- No quoter on two normal terms (S K S, S K K); the all-terms statement from confluence
-- and unjoinable codes, in SKI and in SF.
#audit_clean SKS_normal SKK_normal no_quote_pair_of_separated no_quote_two_normal no_quote_IK
  sf_no_quote_all

/-! ## SI7: Universal Pure-`S` Compiler `treeSI`, `SI6` Self-Interaction Collapse, `{S, I}` Conjunction, & `≥ 136` HNF Lower Bound -/

#audit_clean
  SI7InfIndex.substS
  SI7InfIndex.substS_S
  SI7InfIndex.treeSI
  SI7InfIndex.treeSI_pureSI
  SI7InfIndex.treeSI_spec
  SI7InfIndex.treeSI_generates_all_pureS
  SI7InfIndex.treeSI_si6
  SI7InfIndex.treeSI_compound_si6_2
  SI7InfIndex.treeSI_app_treeSI_div
  SI7InfIndex.treeSI_self_app_div
  SI7InfIndex.treeSI_app_M_div
  SI7InfIndex.si_conj_iff_of_I
  SI7InfIndex.hasWhnf_appL
  SI7InfIndex.si_conj_div_left
  SI7InfIndex.rightCtxAcc
  SI7InfIndex.rightCtxAcc_pureSI
  SI7InfIndex.treeSI_preserves_right_sep
  SI7InfIndex.treeSI_disjoint_of_whnf_M
  SI7InfIndex.treeSI_doubles_pureS_clique
  SI7InfIndex.siCtxs34
  SI7InfIndex.siClique136
  SI7InfIndex.pureSClique44
  SI7InfIndex.siClique136PureSIB
  SI7InfIndex.pureSClique44PureSB
  SI7InfIndex.siCtxs34PureB
  SI7InfIndex.siClique136SepB
  SI7InfIndex.siClique136_length
  SI7InfIndex.pureSClique44_length
  SI7InfIndex.siClique136PureSIB_eq
  SI7InfIndex.pureSClique44PureSB_eq
  SI7InfIndex.siCtxs34PureB_eq
  SI7InfIndex.siClique136SepB_eq
  SI7InfIndex.si_hnf_index_ge_136
  SI7InfIndex.no_135_state_hnf_algebra_SI
  SI7InfIndex.pureS_under_SI_hnf_index_ge_44
  SI7InfIndex.si7_summary

/-- info: 'SI7InfIndex.treeSI_generates_all_pureS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI7InfIndex.treeSI_generates_all_pureS

/-- info: 'SI7InfIndex.treeSI_app_treeSI_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI7InfIndex.treeSI_app_treeSI_div

/-- info: 'SI7InfIndex.si_conj_iff_of_I' depends on axioms: [propext] -/
#guard_msgs in #print axioms SI7InfIndex.si_conj_iff_of_I

/-- info: 'SI7InfIndex.treeSI_doubles_pureS_clique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI7InfIndex.treeSI_doubles_pureS_clique

/-- info: 'SI7InfIndex.si_hnf_index_ge_136' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI7InfIndex.si_hnf_index_ge_136

/-- info: 'SI7InfIndex.pureS_under_SI_hnf_index_ge_44' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI7InfIndex.pureS_under_SI_hnf_index_ge_44

/-- info: 'SI7InfIndex.si7_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SI7InfIndex.si7_summary

/-! ## SFBasis: Unique 2-Leaf Single-Combinator Intensional Basis (`S ⋆ F`) & Live Structural Primitives -/

#audit_clean
  SFBasis.sfSize
  SFBasis.sfSize_pos
  SFBasis.SFGen
  SFBasis.X2
  SFBasis.eF2
  SFBasis.eS2
  SFBasis.eF2_gen
  SFBasis.eS2_gen
  SFBasis.eF2_steps_F
  SFBasis.eS2_steps_S
  SFBasis.X2_generates_F
  SFBasis.X2_generates_S
  SFBasis.single_combinator_SF_complete_steps
  SFBasis.single_combinator_SF_complete
  SFBasis.X3
  SFBasis.eS3
  SFBasis.eF3
  SFBasis.eS3_gen
  SFBasis.eF3_gen
  SFBasis.eS3_steps_S
  SFBasis.eF3_steps_F
  SFBasis.X3_complete
  SFBasis.PureS_sf
  SFBasis.pureS_sf_ne_F
  SFBasis.pureS_sf_step
  SFBasis.pureS_sf_steps
  SFBasis.pureS_sf_gen
  SFBasis.pureS_sf_not_complete
  SFBasis.PureF_sf
  SFBasis.pureF_sf_ne_S
  SFBasis.pureF_sf_step
  SFBasis.pureF_sf_steps
  SFBasis.pureF_sf_gen
  SFBasis.pureF_sf_not_complete
  SFBasis.OnlyFS
  SFBasis.onlyFS_ne_S
  SFBasis.onlyFS_ne_F
  SFBasis.onlyFS_ne_S1
  SFBasis.onlyFS_ne_S2
  SFBasis.onlyFS_ne_F_comp
  SFBasis.onlyFS_step
  SFBasis.onlyFS_steps
  SFBasis.onlyFS_gen
  SFBasis.FS_not_complete
  SFBasis.no_single_atom_SF_complete
  SFBasis.sf_unique_min_single_basis
  SFBasis.isCompoundSF
  SFBasis.isCompoundSF_atom
  SFBasis.isCompoundSF_comp
  SFBasis.leftSF
  SFBasis.rightSF
  SFBasis.leftSF_spec
  SFBasis.rightSF_spec
  SFBasis.iterApp
  SFBasis.iterApp_add
  SFBasis.iterApp_sfsteps_arg
  SFBasis.sizeP1
  SFBasis.sizeP1_steps
  SFBasis.sizeP2
  SFBasis.sizeP2_steps
  SFBasis.sizeStep
  SFBasis.sizeStep_steps
  SFBasis.sizeSF
  SFBasis.sizeSF_unfold
  SFBasis.sizeSF_atom
  SFBasis.sizeSF_comp
  SFBasis.sizeSF_spec
  SFBasis.sizeSF_sep_SKS_SKK
  SFBasis.sfBasis_summary

/-- info: 'SFBasis.single_combinator_SF_complete_steps' does not depend on any axioms -/
#guard_msgs in #print axioms SFBasis.single_combinator_SF_complete_steps

/-- info: 'SFBasis.sf_unique_min_single_basis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SFBasis.sf_unique_min_single_basis

/-- info: 'SFBasis.leftSF_spec' does not depend on any axioms -/
#guard_msgs in #print axioms SFBasis.leftSF_spec

/-- info: 'SFBasis.rightSF_spec' does not depend on any axioms -/
#guard_msgs in #print axioms SFBasis.rightSF_spec

/-- info: 'SFBasis.sizeSF_spec' depends on axioms: [propext] -/
#guard_msgs in #print axioms SFBasis.sizeSF_spec

/-- info: 'SFBasis.sfBasis_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SFBasis.sfBasis_summary

/-! ## A6Wall3: Infinite-Tooth Spectra, Minimum-Size Move-B Obstructions, & Wall 1/2 Normalizing Sweeps -/

#audit_clean
  A6Wall3.beta_36_left
  A6Wall3.rest1_tooth1_of_bot_app
  A6Wall3.diag_inf_teeth
  A6Wall3.block16_unfold
  A6Wall3.block16_inf_teeth
  A6Wall3.block24_unfold
  A6Wall3.block24_inf_teeth
  A6Wall3.diag_min_no_0step
  A6Wall3.block16_min_no_0step
  A6Wall3.block16_shift_min_no_1step
  A6Wall3.block24_min_no_0step
  A6Wall3.block24_shift_min_1step_forces_nonlit
  A6Wall3.norm_of_fold24
  A6Wall3.no_fp_block30_2_20_24
  A6Wall3.no_fp_block30_2_10_06
  A6Wall3.no_fp_block30_2_5
  A6Wall3.no_fp_block12_y20_24
  A6Wall3.a6Wall3_summary

/-- info: 'A6Wall3.diag_inf_teeth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall3.diag_inf_teeth

/-- info: 'A6Wall3.block16_inf_teeth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall3.block16_inf_teeth

/-- info: 'A6Wall3.block24_inf_teeth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall3.block24_inf_teeth

/-- info: 'A6Wall3.block16_shift_min_no_1step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall3.block16_shift_min_no_1step

/-- info: 'A6Wall3.block24_shift_min_1step_forces_nonlit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall3.block24_shift_min_1step_forces_nonlit

/-- info: 'A6Wall3.a6Wall3_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms A6Wall3.a6Wall3_summary
