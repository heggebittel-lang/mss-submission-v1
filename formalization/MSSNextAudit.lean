import MSSRepeatedWitness
import MSSCriterion
import MSSUnitReport
import MSSInterval
namespace MSS.Variation.Repeated
open PL

def Budgets (b : ℝ) (s : List GapWidth) : Set ℕ :=
  { k | ∃ (L : ℝ → ℝ) (A : ℝ), Loss L ∧ 0 < A ∧ L b = A ∧ increments L A b s ∧
      ∀ t, Grid 0 t → ν (slopes L 0 t) ≤ k }

theorem minimum (b : ℝ) (hb : 0 < b) (s : List GapWidth) (h : Positive s) :
    IsLeast (Budgets b s) (ν (1/b :: s.map (fun p => 1/p.2))) := by
  obtain ⟨L,lt,e,f,m⟩ := witness b hb s h
  refine ⟨⟨L,1,lt,zero_lt_one,e,f,m.1⟩,?_⟩
  rintro k ⟨M,A,l,ha,eq,inc,cap⟩
  obtain ⟨t,g,le⟩ := lower M A b s h ha hb inc (by rw [eq,l.2.2.1,sub_zero])
  exact le.trans (cap t g)

end MSS.Variation.Repeated
#check MSS.Variation.Repeated.minimum
#print axioms MSS.Variation.Repeated.minimum
#check MSS.Variation.commonGrid
#print axioms MSS.Variation.commonGrid
#check MSS.Variation.refinedProfile
#print axioms MSS.Variation.refinedProfile
#check MSS.Unit.forceStrict
#print axioms MSS.Unit.forceStrict
#check MSS.Unit.forceEqual
#print axioms MSS.Unit.forceEqual
