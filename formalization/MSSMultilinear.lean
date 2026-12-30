import Mathlib.Analysis.Calculus.Deriv.Add
import MSSPreferences
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Appendix D.1. Independence, the expectation formula, and a positive
partial derivative on the whole cube, including its boundary. -/
namespace MSS.Utility
noncomputable section
variable {ι : Type} [DecidableEq ι] {W : Finset ι → ℝ} {x : ι → ℝ}
  {l m : List ι} {i : ι}

def weight (x : ι → ℝ) (B T : Finset ι) :=
  ∏ a ∈ B, if a ∈ T then x a else 1-x a

theorem expectation (W : Finset ι → ℝ) (x : ι → ℝ) (nd : l.Nodup) (S : Finset ι) :
    mix W x l S = ∑ T ∈ l.toFinset.powerset, weight x l.toFinset T * W (S ∪ T) := by
  induction l generalizing S with
  | nil => simp [mix,weight]
  | cons j l ih =>
    obtain ⟨nj,dl⟩ := List.nodup_cons.mp nd
    have n : j ∉ l.toFinset := by simpa
    rw [mix,blend,ih dl S,ih dl (insert j S),List.toFinset_cons,Finset.sum_powerset_insert n,
        Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro T e
      have a : j ∉ T := fun b => n ((Finset.mem_powerset.mp e) b)
      simp [weight,Finset.prod_insert n,a,mul_assoc]
    apply Finset.sum_congr rfl
    intro T _
    have b : weight x l.toFinset (insert j T) = weight x l.toFinset T := by
      apply Finset.prod_congr rfl
      intro a h
      have u : a ≠ j := by rintro rfl; contradiction
      simp [u]
    have e : weight x (insert j l.toFinset) (insert j T) = x j * weight x l.toFinset T := by
      rw [← b,weight,Finset.prod_insert n]
      simp [weight]
    rw [e,Finset.insert_union,Finset.union_insert,mul_assoc]

theorem weight_nonneg (h : Cube x) (B T : Finset ι) : 0 ≤ weight x B T := by
  apply Finset.prod_nonneg
  intro a _
  split
  · exact (h a).1
  exact sub_nonneg.mpr (h a).2

theorem totalMass (x : ι → ℝ) (nd : l.Nodup) :
    ∑ T ∈ l.toFinset.powerset, weight x l.toFinset T = 1 := by
  have a (S : Finset ι) : mix (fun _ => 1) x l S = 1 := by
    clear nd
    induction l generalizing S with
    | nil => rfl
    | cons j l ih => simp [mix,blend,ih]
  simpa using (expectation (fun _ => 1) x nd ∅).symm.trans (a ∅)

theorem permute (W : Finset ι → ℝ) (x : ι → ℝ) (p : l.Perm m) (S : Finset ι) :
    mix W x l S = mix W x m S := by
  induction p generalizing S with
  | nil => rfl
  | cons _ _ ih => simp only [mix,ih]
  | swap a b l =>
    simp only [mix,blend,Finset.insert_comm a b]
    ring
  | trans _ _ a b => exact (a S).trans (b S)

theorem unaffected (W : Finset ι → ℝ) (x : ι → ℝ) (n : i ∉ l) (t : ℝ) (S : Finset ι) :
    mix W (Function.update x i t) l S = mix W x l S := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at n
    simp only [mix,Function.update_of_ne (Ne.symm n.1),ih n.2]

theorem expectedMarginal (W : Finset ι → ℝ) (x : ι → ℝ) (n : i ∉ l) (S : Finset ι) :
    mix (Marg W i) x l S = mix W x l (insert i S) - mix W x l S := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at n
    simp only [mix,blend,ih n.2,Finset.insert_comm a i]
    ring

theorem affineIn (W : Finset ι → ℝ) (x : ι → ℝ) (nd : l.Nodup) (m : i ∈ l)
    (S : Finset ι) (t : ℝ) :
    mix W (Function.update x i t) l S =
      mix W x (l.erase i) S + t * mix (Marg W i) x (l.erase i) S := by
  have n : i ∉ l.erase i := nd.not_mem_erase
  rw [permute W _ (List.perm_cons_erase m),mix,blend,Function.update_self,
    unaffected W _ n,unaffected W _ n,expectedMarginal W _ n]
  ring

variable [Fintype ι]

theorem positivePartial (h : Inc W) (c : Cube x) (i : ι) :
    let B := (Finset.univ : Finset ι).toList.erase i
    let d := mix (Marg W i) x B ∅
    0 < d ∧ HasDerivAt
      (fun t => mix W (Function.update x i t) Finset.univ.toList ∅) d (x i) := by
  intro B d
  have n : i ∉ B := Finset.univ.nodup_toList.not_mem_erase
  constructor
  · unfold d
    rw [expectedMarginal _ _ n]
    exact sub_pos.mpr (mix_insert h c i n ∅ (by simp))
  have p : i ∈ (Finset.univ : Finset ι).toList := by simp
  simp_rw [affineIn W x Finset.univ.nodup_toList p]
  have z := (HasDerivAt.add (hasDerivAt_const (x i) (mix W x B ∅))
    ((hasDerivAt_id' (x i)).mul_const d))
  rw [zero_add,one_mul] at z
  exact z

end
end MSS.Utility
#check MSS.Utility.expectation
#print axioms MSS.Utility.expectation
#check MSS.Utility.weight_nonneg
#print axioms MSS.Utility.weight_nonneg
#check MSS.Utility.totalMass
#print axioms MSS.Utility.totalMass
#check MSS.Utility.expectedMarginal
#print axioms MSS.Utility.expectedMarginal
#check MSS.Utility.affineIn
#print axioms MSS.Utility.affineIn
#check MSS.Utility.positivePartial
#print axioms MSS.Utility.positivePartial
