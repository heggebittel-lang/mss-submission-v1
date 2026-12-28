import MSSBox
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace MSS
namespace Adjust
variable {ι : Type} [DecidableEq ι] {γ a b : ℝ} {S T R : Finset ι}

noncomputable def bump (W : Finset ι → ℝ) (i : ι) (v : ℝ) (S : Finset ι) :=
  W S + if i ∈ S then v else 0

theorem increase {W : Finset ι → ℝ} (h : Gain 1 W) (i : ι) {v : ℝ} (hv : 0 ≤ v) :
    Gain 1 (bump W i v) := by
  obtain ⟨x,k,e⟩ := (additive_iff W).mp h
  apply (additive_iff _).mpr
  refine ⟨fun j => x j + if i = j then v else 0,?_,?_⟩
  · intro j
    dsimp only
    split <;> linarith [k j]
  · intro S
    simp [bump,e,Finset.sum_add_distrib, Finset.sum_ite_eq]

theorem relax {W : Finset ι → ℝ} (h : Gain 1 W) (hu : γ ≤ 1) : Gain γ W := by
  refine ⟨h.zero,h.pos,h.sub,?_⟩
  intro i T hi
  have x : 0 < W {i} := by simpa [Marg,h.zero] using h.pos i ∅ (by simp)
  exact (mul_le_mul_of_nonneg_right hu x.le).trans (h.floor i T hi)

private theorem tiny (S T : Finset ι) (ha : 0 < a) (ab : a < b) :
    ∃ W, Gain 1 W ∧ W S + W T < a ∧ W T < b-a ∧ 0 ≤ W S ∧ 0 ≤ W T := by
  let m := min a (b-a)
  let n := (S.card : ℝ) + T.card
  let δ := m/(n+1)
  have hm : 0 < m := lt_min ha (sub_pos.mpr ab)
  have hn : 0 ≤ n := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hd : 0 < δ := div_pos hm (by linarith)
  have e : δ*(n+1) = m := div_mul_cancel₀ _ (by linarith)
  have l : 0 ≤ (S.card : ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hd.le
  have r : 0 ≤ (T.card : ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hd.le
  have k : (S.card : ℝ)*δ + (T.card : ℝ)*δ < m := by unfold n at e; linarith
  refine ⟨fun U => (U.card : ℝ)*δ,(additive_iff _).mpr
    ⟨fun _ => δ,fun _ => hd,fun U => by simp⟩,k.trans_le (min_le_left _ _),?_,l,r⟩
  exact lt_of_lt_of_le (by linarith : (T.card : ℝ)*δ < m) (min_le_right _ _)

theorem two (ha : 0 < a) (ab : a < b) (s : S.Nonempty) (t : ¬T ⊆ S) :
    ∃ W, Gain 1 W ∧ W S = a ∧ W T = b := by
  obtain ⟨i,hi⟩ := s
  obtain ⟨j,hj,nj⟩ := Finset.not_subset.mp t
  obtain ⟨V,k,e,f,l,r⟩ := tiny S T ha ab
  let F := bump V i (a-V S)
  have m : Gain 1 F := increase k i (by linarith)
  have x : F S = a := by simp [F,bump,hi]
  have y : F T < b := by unfold F bump; split <;> linarith
  exact ⟨bump F j (b-F T),increase m j (by linarith),by simp [bump,nj,x],by simp [bump,hj]⟩

theorem three (ha : 0 < a) (ab : a < b) (s : S.Nonempty) (t : ¬T ⊆ S)
    (rs : ¬R ⊆ S) (rt : ¬R ⊆ T) :
    ∃ W, Gain 1 W ∧ W S = a ∧ W T = b ∧ b < W R := by
  by_cases cover : R ⊆ S ∪ T
  · obtain ⟨i,ir,it⟩ := Finset.not_subset.mp rt
    obtain ⟨j,jr,js⟩ := Finset.not_subset.mp rs
    have si := (Finset.mem_union.mp (cover ir)).resolve_right it
    have tj := (Finset.mem_union.mp (cover jr)).resolve_left js
    obtain ⟨V,k,e,f,l,r⟩ := tiny S T ha ab
    have vr : 0 ≤ V R := by
      obtain ⟨x,y,z⟩ := (additive_iff V).mp k
      rw [z]
      exact Finset.sum_nonneg (fun i _ => (y i).le)
    refine ⟨bump (bump V i (a-V S)) j (b-V T),
      increase (increase k i (by linarith)) j (by linarith),?_,?_,?_⟩
    · simp [bump,si,js]
    · simp [bump,it,tj]
    · simp only [bump,if_pos ir,if_pos jr]; linarith
  obtain ⟨i,ir,n⟩ := Finset.not_subset.mp cover
  simp only [Finset.mem_union,not_or] at n
  obtain ⟨V,k,l,r⟩ := two ha ab s t
  refine ⟨bump V i (max 0 (b-V R)+1),increase k i (by linarith [le_max_left (0:ℝ) (b-V R)]),
    by simp [bump,n.1,l],by simp [bump,n.2,r],?_⟩
  simp only [bump,if_pos ir]
  linarith [le_max_right (0:ℝ) (b-V R)]
theorem mono {W : Finset ι → ℝ} (h : Gain γ W) (st : S ⊆ T) : W S ≤ W T := by
  have all (R : Finset ι) : W S ≤ W (R ∪ S) := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert i R _ ih =>
      rw [Finset.insert_union]
      by_cases e : i ∈ R ∪ S
      · rwa [Finset.insert_eq_of_mem e]
      exact ih.trans (sub_pos.mp (h.pos i _ e)).le
  simpa [Finset.union_eq_left.mpr st] using all T
end Adjust
end MSS
