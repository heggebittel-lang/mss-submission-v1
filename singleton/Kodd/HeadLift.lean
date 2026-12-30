import Kodd.NeutralNetwork

set_option autoImplicit false

namespace Kodd

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : Nat}

noncomputable def headFactor (b : F) (first head : Fin n) : F := by
  classical
  exact if head = first then 1 else b

noncomputable def headLift (S : Finset (Fin n)) (first J head : Fin n) (b : F)
    (α : Row n F) (ν : {i // i ∈ S} → F) (hh : head ∈ S) : Row n F := by
  classical
  exact fun i => if i = first then headFactor b first head * ν ⟨head, hh⟩
    else if i = J then (headFactor b first head / b) * ν ⟨head, hh⟩
    else if hi : i ∈ S then ν ⟨i, hi⟩ else α i

theorem headFactor_positive (b : F) (first head : Fin n) (hb : 0 < b) :
    0 < headFactor b first head := by
  classical
  unfold headFactor
  split_ifs
  · exact zero_lt_one
  · exact hb

theorem headLift_positive (S : Finset (Fin n)) (first J head : Fin n) (b : F)
    (α : Row n F) (ν : {i // i ∈ S} → F) (hh : head ∈ S)
    (hb : 0 < b) (ha : ∀ i, 0 < α i) (hv : ∀ i, 0 < ν i) :
    ∀ i, 0 < headLift S first J head b α ν hh i := by
  classical
  intro i
  unfold headLift
  split_ifs
  · exact mul_pos (headFactor_positive b first head hb) (hv _)
  · exact mul_pos (div_pos (headFactor_positive b first head hb) hb) (hv _)
  · exact hv _
  · exact ha i

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem headLift_first (S : Finset (Fin n)) (first J head : Fin n) (b : F)
    (α : Row n F) (ν : {i // i ∈ S} → F) (hh : head ∈ S) :
    headLift S first J head b α ν hh first = headFactor b first head * ν ⟨head, hh⟩ := by
  classical
  simp [headLift]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem headLift_J (S : Finset (Fin n)) (first J head : Fin n) (b : F)
    (α : Row n F) (ν : {i // i ∈ S} → F) (hh : head ∈ S) (hne : first ≠ J) :
    headLift S first J head b α ν hh J = (headFactor b first head/b) * ν ⟨head, hh⟩ := by
  classical
  simp [headLift, Ne.symm hne]

omit [IsStrictOrderedRing F] in
theorem headLift_source (S : Finset (Fin n)) (first J head : Fin n) (b : F)
    (α : Row n F) (ν : {i // i ∈ S} → F) (hh : head ∈ S)
    (hb : 0 < b) (hne : first ≠ J)
    (hfirst : first ∈ S ↔ head = first) (hJ : J ∈ S ↔ head = J)
    (i : {i // i ∈ S}) : headLift S first J head b α ν hh i = ν i := by
  classical
  by_cases hi : i.val = first
  · have hhead : head = first := hfirst.mp (hi ▸ i.property)
    have hidx : (⟨head, hh⟩ : {i // i ∈ S}) = i := Subtype.ext (hhead.trans hi.symm)
    rw [hi, headLift_first, hidx]
    simp [headFactor, hhead]
  · by_cases hiJ : i.val = J
    · have hhead : head = J := hJ.mp (hiJ ▸ i.property)
      have hidx : (⟨head, hh⟩ : {i // i ∈ S}) = i := Subtype.ext (hhead.trans hiJ.symm)
      rw [hiJ, headLift_J S first J head b α ν hh hne, hidx]
      simp [headFactor, hhead, Ne.symm hne, hb.ne']
    · simp [headLift, hi, hiJ, i.property]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem headLift_fixed (S : Finset (Fin n)) (first J head : Fin n) (b : F)
    (α : Row n F) (ν : {i // i ∈ S} → F) (hh : head ∈ S)
    (i : Fin n) (hfirst : i ≠ first) (hJ : i ≠ J) (hS : i ∉ S) :
    headLift S first J head b α ν hh i = α i := by
  classical
  simp [headLift, hfirst, hJ, hS]

theorem headLift_zero_head (S : Finset (Fin n)) (first J head : Fin n) (b : F)
    (α : Row n F) (ν : {i // i ∈ S} → F) (hh : head ∈ S) (hne : first ≠ J) :
    headLift S first J head b α ν hh first/b - headLift S first J head b α ν hh J = 0 := by
  rw [headLift_first, headLift_J S first J head b α ν hh hne]
  ring

theorem headLift_first_movement (S : Finset (Fin n)) (first J head : Fin n) (b : F)
    (α : Row n F) (ν : {i // i ∈ S} → F) (hh : head ∈ S) (τ : Ori) (hb : 0 < b)
    (hproxy : directionNonnegative τ (α first-headFactor b first head*α head))
    (hm : directionNonnegative τ (α head-ν ⟨head, hh⟩)) :
    directionNonnegative τ (α first-headLift S first J head b α ν hh first) := by
  have hscaled := directionNonnegative_mul τ (headFactor b first head) _
    (headFactor_positive b first head hb).le hm
  have hsum := directionNonnegative_add τ _ _ hproxy hscaled
  have heq : α first-headLift S first J head b α ν hh first =
      (α first-headFactor b first head*α head) +
        headFactor b first head*(α head-ν ⟨head, hh⟩) := by rw [headLift_first]; ring
  exact heq ▸ hsum

end Kodd
