import MSSOrderedCosts
import MSSStartConflict
import MSSTableNine
import MSSTableSix
import Lean.Util.CollectAxioms

/-! Check every theorem declaration in the imported local modules, including
private and generated theorems. The Python verifier also checks module coverage. -/
open Lean

/-! Core definitions and fully explicit statement types. -/
run_cmd logInfo "BEGIN DEFINITIONS"
#print Kodd.OrderedReport.KnotClass
#print Kodd.OrderedReport.StarSpec
#print Kodd.OrderedReport.Dataset
#print Kodd.OrderedReport.StarSpec.queryCount
#print Kodd.OrderedReport.Dataset.queryCount
#print Kodd.OrderedReport.Support
#print Kodd.OrderedReport.Support.bucket
#print Kodd.OrderedReport.Support.normalize
#print Kodd.compatibleEntry
#print Kodd.compatibleCompletion
#print Kodd.startsWith
#print Kodd.switchCount
#print Kodd.reversalAtMost
#print Kodd.base
#print Kodd.fixedAt
#print Kodd.commonAt
#print Kodd.OrderedReport.Dataset.FixedFits
#print Kodd.OrderedReport.Dataset.CommonFits
#print Kodd.OrderedReport.fixedBudget
#print MSS.ThreeEdges.Certificate
#print Kodd.OrderedReport.CriticalNormalForm
#print MSS.Singleton.policy
#print MSS.Singleton.admissible
#print MSS.Singleton.price
#print MSS.Singleton.costs
#print MSS.Singleton.leastQuestions
#print MSS.Singleton.M
#print MSS.Singleton.E
#print MSS.Singleton.BoxOn
#print MSS.Singleton.openCosts
#print MSS.Singleton.bound

run_cmd logInfo "BEGIN EXPLICIT TYPES"
set_option pp.explicit true in
set_option pp.proofs true in
set_option pp.universes true in
set_option pp.fullNames true in
set_option pp.maxSteps 1000000 in
run_cmd do
  let env ← getEnv
  for x in [``Kodd.OrderedReport.fixed_lower,
            ``Kodd.OrderedReport.path_common_lower,
            ``MSS.ThreeEdges.unconditional,
            ``MSS.Singleton.rawPointwise,
            ``MSS.Singleton.realBudgets,
            ``MSS.Singleton.subfieldBudgets,
            ``MSS.Singleton.lowDimension,
            ``MSS.Singleton.physicalMinimum,
            ``MSS.Singleton.physicalBox,
            ``MSS.Singleton.fixedCompletion,
            ``MSS.Tables.Conflict.essential,
            ``MSS.Tables.Six.minima,
            ``MSS.Tables.Nine.minima,
            ``Kodd.OpenDesign.common_open_attainment,
            ``Kodd.OpenDesign.fixed_open_attainment,
            ``MSS.Tables.Conflict.impossible,
            ``MSS.Tables.Conflict.wholeFit,
            ``MSS.Tables.Nine.lower,
            ``MSS.Tables.Nine.preserves,
            ``MSS.Tables.Nine.shortFit,
            ``MSS.Tables.Nine.wholeFit,
            ``MSS.Tables.Ordered.columns,
            ``MSS.Tables.Six.lower,
            ``MSS.Tables.Six.preserves,
            ``MSS.Tables.Six.shortFit,
            ``MSS.Tables.Six.wholeFit,
            ``MSS.Tables.exactCompletion] do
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
