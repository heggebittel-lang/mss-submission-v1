import MSSBundleReport
import MSSFigures
import MSSGeometricFloor
import MSSGraphLabels
import MSSIntervalRows
import MSSMultilinear
import MSSPrediction
import MSSRowRatios
import MSSSignUtility
import MSSTailExample
import MSSUnitUtility
import MSSUniversalOpen
import MSSVariationMinimum
import Lean.Util.CollectAxioms

/-! Check every theorem declaration in the imported local modules, including
private and generated theorems. The Python verifier also checks module coverage. -/
open Lean

/-! Core definitions and fully explicit statement types. -/
run_cmd logInfo "BEGIN DEFINITIONS"
#print MSS.PL.Report
#print MSS.PL.Report.support
#print MSS.Gain
#print MSS.PL.Loss
#print MSS.PL.Test
#print MSS.PL.FiniteFit
#print MSS.PL.CurveFit
#print MSS.PL.Realized
#print MSS.PL.Implemented
#print MSS.PL.Fixed
#print MSS.PL.AdditiveFit
#print MSS.Unit.Occurs
#print MSS.Unit.reportGraph
#print MSS.Unit.ComponentValues
#print MSS.Variation.Grid
#print MSS.Variation.slopes
#print MSS.Variation.ν
#print MSS.Variation.V
#print MSS.Variation.observationValues
#print MSS.Variation.utilityValues
#print MSS.Variation.axisValues
#print MSS.Variation.CurveCap
#print MSS.Variation.FiniteCap
#print MSS.Variation.compatible
#print MSS.Variation.assigned
#print MSS.Variation.starts
#print MSS.Variation.FixedSigns
#print MSS.Variation.FreeSigns
#print MSS.Variation.FiniteAssigned
#print MSS.BundleCone.Attainable
#print MSS.BundleCone.Fresh
#print MSS.BundleCone.Rays
#print MSS.BundleCone.AlwaysFits
#print MSS.BundleCone.Excludes
#print MSS.OpenCosts.Presented
#print MSS.OpenCosts.costs
#print MSS.Design.exactCosts
#print MSS.Design.Optimal
#print MSS.Design.openQuestions
#print MSS.PL.Four.RatioSet
#print MSS.PL.Four.PairRatios
#print MSS.PL.Four.Peak
#print MSS.Interval.Survey
#print MSS.Interval.Feasible
#print MSS.Interval.Program
#print MSS.Interval.Compatible
#print MSS.Binary.vote
#print MSS.Binary.Direct
#print MSS.Binary.either
#print MSS.Binary.signed
#print MSS.Binary.directCosts
#print MSS.Binary.Reference
#print MSS.Volume.closedBox
#print MSS.Volume.centersRaw
#print MSS.Volume.revealed
#print MSS.Volume.rawShares
#print MSS.Incidence.Critical

run_cmd logInfo "BEGIN EXPLICIT TYPES"
set_option pp.explicit true in
set_option pp.proofs true in
set_option pp.universes true in
set_option pp.fullNames true in
set_option pp.maxSteps 1000000 in
run_cmd do
  let env ← getEnv
  for x in [``MSS.PL.additiveTest,
            ``MSS.PL.theorem1,
            ``MSS.Unit.proposition1,
            ``MSS.Variation.proposition2,
            ``MSS.Variation.proposition2Free,
            ``MSS.BundleCone.proposition3,
            ``MSS.Design.singletonEmpty,
            ``MSS.Design.twoEmpty,
            ``MSS.Design.theorem3and5,
            ``MSS.Design.theorem3and5Open,
            ``MSS.Design.universalBox,
            ``MSS.PL.Four.proposition4,
            ``MSS.Variation.Repeated.Goods.proposition5,
            ``MSS.Variation.Repeated.forceV,
            ``MSS.PL.Four.theorem4,
            ``MSS.PL.Four.peak_iff,
            ``MSS.PL.Four.normalizedRange,
            ``MSS.Space.zeroSaturation,
            ``MSS.Design.convexAtZero,
            ``MSS.Design.noConcaveAtZero,
            ``MSS.Volume.corollary1,
            ``MSS.Volume.rawCorollary2,
            ``MSS.Binary.directTable,
            ``MSS.Binary.directFour,
            ``MSS.Binary.treeFloor,
            ``MSS.Volume.rawProposition6,
            ``MSS.Variation.averages,
            ``MSS.Variation.exactV,
            ``MSS.Interval.Survey.compressedOptimum,
            ``MSS.Interval.retentionBisection] do
    let some info := env.find? x | throwError "Missing declaration {x}"
    logInfo m!"Signature {x}\n{info.type}"
run_cmd logInfo "END EXPLICIT TYPES"

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut groups : Nat := 0
  for m in env.header.modules, d in env.header.moduleData do
    let key := m.module.toString
    if key.startsWith "MSS" || key.startsWith "Kodd." || key.startsWith "JetLegacy." then
      let mut count : Nat := 0
      for x in d.constNames, info in d.constants do
        if let .axiomInfo _ := info then
          throwError "New axiom in {key}: {x}"
        if let .thmInfo _ := info then
          let ax ← collectAxioms x
          for a in ax do
            unless a == `propext || a == `Classical.choice || a == `Quot.sound do
              throwError "Unexpected axiom {a} in {x}"
          count := count+1
      logInfo m!"Module {key} checked {count} theorem constants"
      groups := groups+1
      total := total+count
  if total == 0 then throwError "No local theorems found"
  logInfo m!"Axiom scan passed for {total} theorem constants in {groups} modules"
