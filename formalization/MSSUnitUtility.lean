import MSSQuotientPath
import MSSPreferences

/-! Proposition 1 for the utility components themselves. The inserted
vertex and the negative axis of the measured commodity use the same
component as the one that appears in the trade equations. -/
namespace MSS.Unit
open PL Utility
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def ComponentValues (D : Report ι) (j : ι) (v : Option ι → ℝ) :=
  ∃ u L : ι → ℝ → ℝ, (∀ i, Continuous (u i) ∧ StrictMono (u i) ∧
    u i 0 = 0 ∧ u i 1 = v (some i) ∧ Loss (L i) ∧
    ∀ t : ℝ, 0 ≤ t → u i (-t) = -L i t) ∧
    -u j (-1) = v none ∧
    ∀ p S t, D.asks p S t → (∑ i, u i (trade S p t i)) = 0

theorem values_iff (D : Report ι) (j : ι) (s : Space.Single D) (v : Option ι → ℝ) :
    ComponentValues D j v ↔ Representation D j v := by
  constructor
  · rintro ⟨u,L,g,e,r⟩
    have z : L j 1 = v none := by simpa [(g j).2.2.2.2.2 1 zero_le_one] using e
    refine ⟨L,?_,fun p => (g p).2.2.2.2.1,?_⟩
    · intro a
      cases a with
      | none =>
        rw [← e,neg_pos]
        simpa [(g j).2.2.1] using (g j).2.1 (by norm_num : (-1 : ℝ) < 0)
      | some i =>
        simpa [(g i).2.2.1,(g i).2.2.2.1] using (g i).2.1 zero_lt_one
    rintro p t _ (⟨i,rfl,x⟩|⟨rfl,rfl,rfl⟩)
    · obtain ⟨_,ne,pos⟩ := D.legal _ _ _ x
      have b (l : ι) : u l (trade {i} p t l) =
          (if l = i then v (some i) else 0) - (if l = p then L p t else 0) := by
        by_cases h : l = p
        · subst l
          simpa [trade,ne,show p ≠ i by simpa using ne] using (g p).2.2.2.2.2 t pos.le
        by_cases y : l = i
        · subst l
          simp [trade,h,(g i).2.2.2.1]
        simp [trade,h,y,(g l).2.2.1]
      have a := r _ _ _ x
      simp only [b,Finset.sum_sub_distrib] at a
      simpa [Finset.sum_ite_eq'] using (sub_eq_zero.mp a).symm
    exact z
  rintro ⟨L,p,m,o⟩
  let W := fun S : Finset ι => ∑ i ∈ S, v (some i)
  have e (i : ι) : W {i} = v (some i) := by simp [W]
  have k : Gain 1 W := (additive_iff W).mpr ⟨_,fun i => p (some i),fun _ => rfl⟩
  obtain ⟨u,g,f⟩ := additiveRealization k m
  refine ⟨u,L,?_,?_,?_⟩
  · intro i
    obtain ⟨c,a,z,b,d⟩ := g i
    exact ⟨c,a,z,b.trans (e i),m i,d⟩
  · rw [(g j).2.2.2.2 1 zero_le_one,neg_neg]
    exact o _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩)
  intro l S t x
  obtain ⟨i,rfl⟩ := s _ _ _ x
  obtain ⟨_,n,b⟩ := D.legal _ _ _ x
  rw [f _ _ n _ b.le,e,o _ _ _ (Or.inl ⟨i,rfl,x⟩),sub_self]

theorem proposition1 (D : Report ι) (j : ι) (s : Space.Single D) (h : Space.Consistent D) :
    ((∀ v, ComponentValues D j v → v (some j) < v none) ↔
      StrictPath (reportGraph D j) (some j) none) ∧
    ((∀ v, ComponentValues D j v → v none < v (some j)) ↔
      StrictPath (reportGraph D j) none (some j)) ∧
    ((∀ v, ComponentValues D j v → v (some j) = v none) ↔
      Reach (reportGraph D j) (some j) none ∧ Reach (reportGraph D j) none (some j)) ∧
    (¬ Reach (reportGraph D j) (some j) none → ¬ Reach (reportGraph D j) none (some j) →
      (∃ v, ComponentValues D j v ∧ v (some j) < v none) ∧
      (∃ v, ComponentValues D j v ∧ v none < v (some j)) ∧
      ∃ v, ComponentValues D j v ∧ v (some j) = v none) := by
  simp_rw [values_iff D j s]
  obtain ⟨a,b,c⟩ := reportIdentification D j s h
  obtain ⟨_,f⟩ := initial D j h
  exact ⟨a,b,c,incomparable D j (augment D j s) f⟩

end MSS.Unit
#check MSS.Unit.values_iff
#print axioms MSS.Unit.values_iff
#check MSS.Unit.proposition1
#print axioms MSS.Unit.proposition1
