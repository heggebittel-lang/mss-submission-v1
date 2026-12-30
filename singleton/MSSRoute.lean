import MSSIntegrated
namespace MSS.Singleton
open Kodd Kodd.OrderedReport Kodd.OpenDesign
variable {n K : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem pathLower (D : Dataset n F) (h : separates true D K) :
    price true K ≤ D.queryCount :=
  path_common_budget_lower D K h.1 h.2

theorem pathRealMinimum (hn : K+3 ≤ n) : IsLeast (costs n ℝ true K) (price true K) := by
  obtain ⟨ι,ft,S,U,_,⟨a,m⟩,h⟩ := openReports true hn
  obtain ⟨p,c,r⟩ := h a m
  exact ⟨⟨_,c,r⟩,by rintro _ ⟨D,rfl,s⟩; exact pathLower D s⟩

theorem pathSubfieldMinimum (B : Subfield ℝ) (hn : K+3 ≤ n) :
    IsLeast (costs n B true K) (price true K) := by
  obtain ⟨ι,ft,S,U,op,ne,h⟩ := openReports true hn
  let f : (ι → ℚ) → ι → ℝ := fun a i => a i
  have dense : DenseRange f := DenseRange.piMap (fun _ : ι => Rat.denseRange_cast)
  obtain ⟨a,m⟩ := dense.exists_mem_open op ne
  obtain ⟨p,c,r⟩ := h (f a) m
  have pos : ∀ i, 0 < a i := by
    intro i
    have x : 0 < (a i : ℝ) := p i
    exact_mod_cast x
  let D := S.normalize a pos
  have eq (τ : Ori) (k : ℕ) :
      (ofRat B D).FixedFits τ k ↔ (S.normalize (f a) p).FixedFits τ k :=
    (ofRat_subfield_fixedFits B D τ k).trans (fixedFits_cast_iff S a pos p τ k).symm
  have iff (k : ℕ) : admissible true (ofRat B D) k ↔ admissible true (S.normalize (f a) p) k := by
    simp [admissible,commonFits_iff,eq]
  refine ⟨⟨ofRat B D,?_,(iff _).mpr r.1,fun z => r.2 ((iff _).mp z)⟩,?_⟩
  · rw [ofRat_count,← c,Support.queryCount]
    exact (S.queryCount (f a) p).symm
  · rintro _ ⟨D',rfl,s⟩
    exact pathLower D' s

end MSS.Singleton

#check MSS.Singleton.pathRealMinimum
#print axioms MSS.Singleton.pathRealMinimum
#check MSS.Singleton.pathSubfieldMinimum
#print axioms MSS.Singleton.pathSubfieldMinimum

namespace MSS.Route
open Lean
private partial def visit (env : Environment) (x : Name) : StateM NameSet Unit := do
  if (← get).contains x then return
  modify fun s => s.insert x
  if let some ci := env.find? x then
    if let some v := ci.value? true then
      for y in v.getUsedConstants do
        if y.getRoot == `Kodd || y.getRoot == `MSS || y.getRoot == `_private then
          visit env y

run_cmd do
  let env ← getEnv
  for root in [``MSS.Singleton.pathRealMinimum, ``MSS.Singleton.pathSubfieldMinimum] do
    let seen := ((visit env root).run {}).2
    for x in [``Kodd.OrderedReport.path_common_lower, ``Kodd.OrderedReport.ordered_normal_form_exists,
        ``MSS.ThreeEdges.unconditional, ``MSS.ThreeEdges.atMostThree,
        ``Kodd.directHead, ``Kodd.stoppedFit,
        ``MSS.Critical.firstZero, ``MSS.Critical.endpoint, ``MSS.Critical.feedback,
        ``Kodd.OrderedReport.assigned_outside_star] do
      unless seen.contains x do throwError "Missing dependency {x} for {root}"
    for x in [``Kodd.OrderedReport.common_lower, ``Kodd.OrderedReport.common_budget_lower,
        ``Kodd.OrderedReport.common_zero_lower,
        ``Kodd.OrderedReport.critical_common_escape, ``Kodd.affine_neutral_escape,
        ``Kodd.head_network_endpoint, ``MSS.Singleton.realMinimum, ``MSS.Singleton.subfieldMinimum] do
      if seen.contains x then throwError "Unexpected dependency {x} for {root}"
    logInfo m!"{root}: project proof dependency checks passed"
  let root := ``MSS.ThreeEdges.unconditional
  let seen := ((visit env root).run {}).2
  for x in [``MSS.ThreeEdges.atMostThree, ``MSS.ThreeEdges.count,
      ``MSS.ThreeEdges.unique, ``MSS.ThreeEdges.fromLines] do
    unless seen.contains x do throwError "Missing dependency {x} for {root}"
  for x in [``Kodd.OrderedReport.common_lower, ``Kodd.OrderedReport.path_common_lower,
      ``Kodd.OrderedReport.common_zero_lower, ``MSS.Singleton.realMinimum,
      ``MSS.Singleton.subfieldMinimum, ``MSS.Singleton.pathRealMinimum,
      ``MSS.Singleton.pathSubfieldMinimum] do
    if seen.contains x then throwError "Unexpected dependency {x} for {root}"
  logInfo m!"{root}: project proof dependency checks passed"
end MSS.Route
