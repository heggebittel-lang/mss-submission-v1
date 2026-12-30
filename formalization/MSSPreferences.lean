import MSSOrdinal
import MSSKink

/-! Additive utility on the entire commodity space, ordinal re-spacing
under strict inclusion, and the total-curvature interpretation. -/
namespace MSS.PL
open Utility Set
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Each component is normalized at the reference bundle. Equality with
the reference utility is tested by summing the actual component values. -/
def AdditiveFit (D : Report ι) (x σ : ι → ℝ) :=
  ∃ u L : ι → ℝ → ℝ, (∀ j, Continuous (u j) ∧ StrictMono (u j) ∧
    u j 0 = 0 ∧ u j 1 = x j ∧ (∀ t : ℝ, 0 ≤ t → u j (-t) = -L j t) ∧
    Loss (L j) ∧ ConvexOn ℝ (Ici 0) (fun t => σ j * L j t)) ∧
    ∀ j S t, D.asks j S t → (∑ i, u i (trade S j t i)) = 0

theorem additiveTest (D : Report ι) (x σ : ι → ℝ) :
    AdditiveFit D x σ ↔ (∀ i, 0 < x i) ∧ FiniteFit D (fun S => ∑ i ∈ S, x i) σ := by
  rw [shared]
  constructor
  · rintro ⟨u,L,p,q⟩
    refine ⟨fun j => ?_,L,fun j => (p j).2.2.2.2.2,?_⟩
    · simpa [(p j).2.2.1,(p j).2.2.2.1] using (p j).2.1 zero_lt_one
    intro j S t a
    obtain ⟨_,hj,ht⟩ := D.legal _ _ _ a
    have e (i : ι) : u i (trade S j t i) =
        (if i ∈ S then x i else 0) - (if i = j then L j t else 0) := by
      by_cases ij : i = j
      · subst i
        simpa [trade,hj] using (p j).2.2.2.2.1 t ht.le
      by_cases hi : i ∈ S
      · simpa [trade,hi,ij] using (p i).2.2.2.1
      simp [trade,hi,ij,(p i).2.2.1]
    have f := q _ _ _ a
    simp only [e,Finset.sum_sub_distrib] at f
    rw [← Finset.sum_filter] at f
    simpa [Finset.sum_ite_eq'] using (sub_eq_zero.mp f).symm
  rintro ⟨pos,L,g,e⟩
  have a : Gain 1 (fun S => ∑ i ∈ S, x i) := (additive_iff _).mpr ⟨x,pos,fun _ => rfl⟩
  obtain ⟨u,p,t⟩ := additiveRealization a (L := L) (fun j => (g j).1)
  refine ⟨u,L,fun j => ?_,?_⟩
  · obtain ⟨c,m,z,v,r⟩ := p j
    exact ⟨c,m,z,by simpa using v,r,g j⟩
  intro j S b h
  obtain ⟨_,n,d⟩ := D.legal _ _ _ h
  rw [t S j n b d.le,e _ _ _ h,sub_self]

theorem additiveBridge (D : Report ι) (σ : ι → ℝ) :
    (∃ x, AdditiveFit D x σ) ↔ ∃ W, Gain 1 W ∧ Realized D W σ := by
  constructor
  · rintro ⟨x,p⟩
    obtain ⟨pos,h⟩ := (additiveTest _ _ _).mp p
    have g : Gain 1 (fun S => ∑ i ∈ S, x i) := (additive_iff _).mpr ⟨x,pos,fun _ => rfl⟩
    exact ⟨_,g,(full D σ (fun j S n => sub_pos.mp (g.pos j S n)) g.zero).mp h⟩
  rintro ⟨W,g,r⟩
  obtain ⟨x,p,e⟩ := (additive_iff W).mp g
  have m := (full D σ (fun j S n => sub_pos.mp (g.pos j S n)) g.zero).mpr r
  rw [funext e] at m
  exact ⟨x,(additiveTest _ _ _).mpr ⟨p,m⟩⟩

theorem theorem1 (D : Report ι) (h : Space.Single D) (c : Space.Consistent D) :
    (∃ x, AdditiveFit D x (fun _ => 1)) ∧ (∃ x, AdditiveFit D x (fun _ => -1)) := by
  obtain ⟨p,q,_⟩ := Space.singleBoth D h c (γ := 1) le_rfl
  exact ⟨(additiveBridge _ _).mpr p,(additiveBridge _ _).mpr q⟩

open Filter
theorem inclusionOnly (D : Report ι) (c : Space.Consistent D) (σ : ℝ)
    (s : σ = 1 ∨ σ = -1) :
    ∃ W, W ∅ = 0 ∧ Inc W ∧ Realized D W (fun _ => σ) := by
  obtain ⟨V,L,z,i,m,o⟩ := c
  obtain ⟨k,hk,q⟩ := ((eventually_gt_atTop (0:ℝ)).and (Space.simultaneous D s m)).exists
  let W := fun S => Space.scale σ k (V S)
  have w : W ∅ = 0 := by simp [W,z,Space.zero]
  have j : Inc W := fun a T n => Space.increasing s hk (i a T n)
  exact ⟨W,w,j,(full D _ j w).mp ⟨fun a t => Space.scale σ k (L a t),
    fun a T t e => congrArg (Space.scale σ k) (o a T t e),q⟩⟩

end
end MSS.PL

namespace MSS
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι] {W : Finset ι → ℝ}

def terminalRatio (W : Finset ι → ℝ) (i : ι) :=
  Marg W i (Finset.univ.erase i) / W {i}

def totalCurvature (W : Finset ι → ℝ) :=
  1 - Finset.univ.inf' Finset.univ_nonempty (terminalRatio W)

theorem curvatureFloor (h : Gain 0 W) (γ : ℝ) :
    Gain γ W ↔ totalCurvature W ≤ 1-γ := by
  unfold totalCurvature
  rw [sub_le_sub_iff_left,Finset.le_inf'_iff]
  have p (i) : 0 < W {i} := by simpa [Marg,h.zero] using h.pos i ∅ (by simp)
  constructor
  · exact fun g i _ => (le_div_iff₀ (p i)).mpr (g.floor _ _ (Finset.notMem_erase _ _))
  intro k
  refine ⟨h.zero,h.pos,h.sub,?_⟩
  intro i S n
  have u : S ⊆ Finset.univ.erase i := by
    intro a m
    exact Finset.mem_erase.mpr ⟨fun e => n (e ▸ m),Finset.mem_univ _⟩
  exact ((le_div_iff₀ (p i)).mp (k i (Finset.mem_univ _))).trans
    (h.sub i S _ u (Finset.notMem_erase _ _))

theorem curvatureRange (h : Gain 0 W) :
    0 ≤ totalCurvature W ∧ totalCurvature W < 1 := by
  obtain ⟨γ,p,_,g⟩ := Space.positiveFloor h
  refine ⟨?_,((curvatureFloor h γ).mp g).trans_lt (by linarith)⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have v : 0 < W {i} := by simpa [Marg,h.zero] using h.pos i ∅ (by simp)
  have m := h.sub i ∅ (Finset.univ.erase i) (Finset.empty_subset _) (Finset.notMem_erase _ _)
  unfold totalCurvature
  apply sub_nonneg.mpr
  refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
  apply (div_le_one v).mpr
  simpa [Marg,h.zero] using m

end
end MSS
#check MSS.PL.additiveTest
#print axioms MSS.PL.additiveTest
#check MSS.PL.additiveBridge
#print axioms MSS.PL.additiveBridge
#check MSS.PL.theorem1
#print axioms MSS.PL.theorem1
#check MSS.PL.inclusionOnly
#print axioms MSS.PL.inclusionOnly
#check MSS.curvatureFloor
#print axioms MSS.curvatureFloor
#check MSS.curvatureRange
#print axioms MSS.curvatureRange
