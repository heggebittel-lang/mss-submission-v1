import Kodd.LinearCells
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FunProp

set_option autoImplicit false

namespace Kodd

variable {n : Nat}

theorem continuous_rowEval (r : Row n ℝ) : Continuous (fun α : Row n ℝ => rowEval r α) := by
  unfold rowEval
  fun_prop

theorem weakCone_isClosed (hs ms gs : List (Row n ℝ)) : IsClosed (weakCone hs ms gs) := by
  simp only [weakCone, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    ((isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_eq (continuous_rowEval r) continuous_const).inter
    ((isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_rowEval r)).inter
    (isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_rowEval r))))

/-- Weakening strict coordinate and M constraints gives the closure precisely
    when the ORIGINAL mixed strict/weak cell is nonempty. No strictly positive
    curvature point is assumed. -/
theorem closure_strictCone (hs ms gs : List (Row n ℝ))
    (hne : (strictCone hs ms gs).Nonempty) :
    closure (strictCone hs ms gs) = weakCone hs ms gs := by
  apply Set.Subset.antisymm
  · exact closure_minimal (strictCone_subset_weakCone hs ms gs) (weakCone_isClosed hs ms gs)
  · intro z hz
    obtain ⟨x, hx⟩ := hne
    have hc : Continuous (fun t : ℝ => fun i => z i + t*x i) := by fun_prop
    have hzero : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
    have h := map_mem_closure hc hzero
      (fun t ht => positive_perturbation hs ms gs z x hz hx t ht)
    simpa using h

theorem closure_matrixCell (D : Data n ℝ) (patterns : List (List Ori))
    (hne : {α | matrixCell D patterns α}.Nonempty) :
    closure {α | matrixCell D patterns α} = weakCone (H D) (M D) (G D.stars patterns) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hlen, _⟩ := (matrixCell_iff_strictCone D patterns x).mp hx
  have heq : {α | matrixCell D patterns α} = strictCone (H D) (M D) (G D.stars patterns) := by
    ext α
    simp [matrixCell_iff_strictCone, hlen]
  rw [heq]
  exact closure_strictCone _ _ _ (heq ▸ ⟨x, hx⟩)

end Kodd
