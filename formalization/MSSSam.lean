import MSSPairRatios
import MSSEightWitness

/-! The outdoor-time report. All membership claims refer to a raw
four-question report and use the same valuation throughout a fit. -/
namespace MSS.PL.Four
open Set
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι] (F : Four ι)

def outdoors : Times4 := ⟨2,3,4,6,by norm_num,by norm_num,by norm_num,by norm_num⟩

def floors : Set ℝ := {γ | γ ∈ Icc (0:ℝ) 1 ∧ Fixed (F.data outdoors) γ (-1)}

theorem samFloors : F.floors = Ico 0 (1/2) := by
  ext γ
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    have e := (F.theorem4 outdoors a b).2.1.mp h
    norm_num [outdoors] at e
    exact ⟨a,by linarith⟩
  intro e
  obtain ⟨a,b⟩ := mem_Ico.mp e
  have k : γ ≤ 1 := by linarith
  exact ⟨⟨a,k⟩,(F.theorem4 outdoors a k).2.1.mpr (by norm_num [outdoors]; linarith)⟩

theorem samEndpoint : sSup F.floors = 1/2 ∧ sSup F.floors ∉ F.floors := by
  rw [samFloors,csSup_Ico (by norm_num : (0:ℝ) < 1/2)]
  simp

theorem samRatios :
    F.RatioSet outdoors 0 = Ioo 0 (1/2) ∧ F.PairRatios outdoors 0 = Ioo 0 (1/2) := by
  rw [F.pairRatios outdoors zero_le_one,and_self,F.ratios outdoors zero_le_one]
  ext ρ
  simp only [outdoors,Set.mem_ofPred_eq,mem_Ioo]
  constructor
  · rintro ⟨u,_,_,v⟩
    exact ⟨u,by norm_num at v; exact v⟩
  rintro ⟨u,v⟩
  exact ⟨u,by linarith,u.le,by norm_num; exact v⟩

def illustration := offer F.A F.B F.C 4 2 2 2
def oneThird := offer F.A F.B F.C 1 1 (5/2) (5/6)

theorem figure1 :
    Gain 1 F.illustration ∧
    Realized (F.data outdoors) F.illustration (fun _ => 0) ∧
    F.illustration {F.A} = 2 ∧ F.illustration {F.B} = 4 ∧ F.illustration {F.C} = 6 ∧
    F.illustration {F.A,F.B} = 6 ∧ F.illustration {F.A,F.C} = 8 ∧
    F.illustration {F.B,F.C} = 10 ∧
    F.Secants outdoors F.illustration (fun x y z w => x = 1 ∧ y = 4 ∧ z = 2 ∧ w = 1) := by
  have g : Gain 1 F.illustration :=
    offer_gain F.t (by norm_num) (by norm_num) le_rfl (by norm_num [Pair])
  refine ⟨g,(F.realized outdoors g 0).mpr ?_,?_⟩
  · obtain ⟨a,b,c,d⟩ := levels F.t 4 2 2 2
    norm_num [Ordered,Secants,MonotoneAt,illustration,a,b,c,d]
  norm_num [illustration,offer,weight,Secants,outdoors,F.t.ab,F.t.ac,F.t.bc,
    F.t.ab.symm,F.t.ac.symm,F.t.bc.symm]

theorem samThird :
    Gain (1/3) F.oneThird ∧ F.OnePair F.oneThird ∧
    Realized (F.data outdoors) F.oneThird (fun _ => -1) ∧
    F.oneThird {F.A} = 5/2 ∧ F.oneThird {F.B} = 1 ∧ F.oneThird {F.C} = 11/3 ∧
    Marg F.oneThird F.A {F.B,F.C} = (1/3) * F.oneThird {F.A} ∧
    F.Secants outdoors F.oneThird (fun x y z w => x = 5/4 ∧ y = 1 ∧ z = 1 ∧ w = 1/12) := by
  have g : Gain (1/3) F.oneThird :=
    offer_gain F.t (by norm_num) (by norm_num) (by norm_num) (by norm_num [Pair])
  refine ⟨g,F.offerPair _ _ (by norm_num),(F.realized outdoors g (-1)).mpr ?_,?_⟩
  · obtain ⟨a,b,c,d⟩ := levels F.t 1 1 (5/2) (5/6)
    norm_num [Ordered,Secants,MonotoneAt,outdoors,oneThird,a,b,c,d]
  norm_num [oneThird,Marg,offer,weight,Secants,outdoors,F.t.ab,F.t.ac,F.t.bc,
    F.t.ab.symm,F.t.ac.symm,F.t.bc.symm]

end
end MSS.PL.Four
#check MSS.PL.Four.samFloors
#print axioms MSS.PL.Four.samFloors
#check MSS.PL.Four.samEndpoint
#print axioms MSS.PL.Four.samEndpoint
#check MSS.PL.Four.samRatios
#print axioms MSS.PL.Four.samRatios
#check MSS.PL.Four.figure1
#print axioms MSS.PL.Four.figure1
#check MSS.PL.Four.samThird
#print axioms MSS.PL.Four.samThird
