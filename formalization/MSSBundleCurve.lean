import MSSIndexed
import MSSBundleOrder
import MSSConvexCriterion

namespace MSS.BundleCone
open PL Set
noncomputable section

variable {ι : Type} {m : ℕ}

def clock (t : Fin m → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => stretch t i

theorem clock_gap (t : Fin m → ℝ) (i : ℕ) (h : i < m) :
    clock t (i+1) - clock t i = width t ⟨i,h⟩ := by
  cases i <;> simp [clock,width,stretch,h]
  simp [show _ < m from Nat.lt_of_succ_lt h]

def Curve (S : ℕ → Finset ι) (t : Fin m → ℝ) (σ : ℝ) :=
  ∃ a : ι → ℝ, (∀ j, 0 < a j) ∧ ∃ L : ℝ → ℝ, Loss L ∧
    (∀ i : Fin m, L (t i) = bundleValue a (S (i.val+1))) ∧
    ConvexOn ℝ (Ici 0) (fun x => σ * L x)

theorem curve_iff (S : ℕ → Finset ι) (s : S 0 = ∅)
    (t : Fin m → ℝ) (p : ∀ i, 0 < width t i) (σ : ℝ) :
    Curve S t σ ↔ ∃ a : ι → ℝ, (∀ j, 0 < a j) ∧ (∀ i < m, 0 < delta S a i) ∧
      ∀ i j, i < j → j < m → σ*(delta S a i / stretch (width t) i) ≤
        σ*(delta S a j / stretch (width t) j) := by
  have ord (i : ℕ) (h : i < m) : clock t i < clock t (i+1) :=
    sub_pos.mp ((clock_gap t i h).symm ▸ p ⟨i,h⟩)
  unfold Curve
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  let Y := fun i => bundleValue a (S i)
  have eq := Indexed.curve (clock t) Y σ m rfl (by simp [Y,s,bundleValue]) ord
  have obs (L : ℝ → ℝ) : (∀ i : Fin m, L (t i) = bundleValue a (S (i.val+1))) ↔
      ∀ i < m, L (clock t (i+1)) = Y (i+1) :=
    ⟨fun i j h => by simpa [clock,stretch,h,Y] using i ⟨j,h⟩,
     fun i j => by simpa [clock,stretch,j.isLt,Y] using i j j.isLt⟩
  simp_rw [obs]
  rw [eq]
  have val (i : ℕ) (h : i < m) : Indexed.ratio (clock t) Y i =
      delta S a i / stretch (width t) i := by
    simp [Indexed.ratio,Y,delta,clock_gap t i h,stretch,h]
  constructor
  · rintro ⟨b,q⟩
    refine ⟨fun i h => sub_pos.mpr (b i h),fun i j l h => ?_⟩
    rw [← val i (l.trans h),← val j h]
    exact q i j l h
  rintro ⟨b,q⟩
  refine ⟨fun i h => sub_pos.mp (b i h),fun i j l h => ?_⟩
  rw [val i (l.trans h),val j h]
  exact q i j l h

theorem convex_iff (S : ℕ → Finset ι) (s : S 0 = ∅) (t : Fin m → ℝ)
    (p : ∀ i, 0 < width t i) :
    Curve S t 1 ↔ ConvexFeasible S m (stretch (width t)) := by
  simpa [ConvexFeasible] using curve_iff S s t p 1

theorem concave_iff (S : ℕ → Finset ι) (s : S 0 = ∅) (t : Fin m → ℝ)
    (p : ∀ i, 0 < width t i) :
    Curve S t (-1) ↔ Feasible (interiorGain S) (width t) := by
  rw [curve_iff S s t p]
  simp only [neg_one_mul,neg_le_neg_iff]
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨inc S a,⟨a,b,rfl⟩,fun i => c _ i.isLt,fun i j l => ?_⟩
    simpa [inc,stretch] using d i j l j.isLt
  rintro ⟨_,⟨a,b,rfl⟩,c,d⟩
  refine ⟨a,b,fun i h => c ⟨i,h⟩,fun i j l h => ?_⟩
  simpa [inc,stretch,l.trans h,h] using d ⟨i,l.trans h⟩ ⟨j,h⟩ l


theorem everyConvex (S : ℕ → Finset ι) (s : S 0 = ∅) (m : ℕ) :
    (∀ t : Fin m → ℝ, (∀ i, 0 < width t i) → Curve S t 1) ↔ Fresh S m := by
  classical
  rw [← convexCriterion S m s]
  constructor
  · intro fit w p
    obtain ⟨t,e⟩ := widthOnto (m := m) (fun i => w i.val)
    have h : ∀ i, 0 < width t i := by rw [e]; exact fun i => p _
    obtain ⟨a,b,c,d⟩ := (convex_iff _ s t h).mp (fit t h)
    refine ⟨a,b,c,fun i j l u => ?_⟩
    simpa [stretch,e,l.trans u,u] using d i j l u
  intro fit t p
  exact (convex_iff S s t p).mpr (fit _ (fun i => by
    unfold stretch; split; exact p _; exact zero_lt_one))

theorem everyConcave [DecidableEq ι] [Fintype ι] (S : ℕ → Finset ι) (s : S 0 = ∅)
    (base : ∃ a : ι → ℝ, (∀ j, 0 < a j) ∧ ∀ i < m, 0 < delta S a i) :
    (∀ t : Fin m → ℝ, (∀ i, 0 < width t i) → Curve S t (-1)) ↔ Rays (m := m) (cone S) := by
  obtain ⟨a,p,q⟩ := base
  have init : ∃ g : Fin m → ℝ, interiorGain S g ∧ ∀ i, 0 < g i :=
    ⟨inc S a,⟨a,p,rfl⟩,fun i => q _ i.isLt⟩
  rw [← orderedConcave S init]
  constructor
  · intro fit w hp
    obtain ⟨t,rfl⟩ := widthOnto w
    exact (concave_iff _ s _ hp).mp (fit _ hp)
  exact fun fit t h => (concave_iff S s t h).mpr (fit _ h)

def OpenFailure (S : ℕ → Finset ι) (m : ℕ) (σ : ℝ) :=
  ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U.Nonempty ∧
    ∀ t ∈ U, (∀ i, 0 < width t i) ∧ ¬ Curve S t σ

theorem failConvex [DecidableEq ι] (S : ℕ → Finset ι) (s : S 0 = ∅)
    (fail : ¬ Fresh S m) : OpenFailure S m 1 := by
  obtain ⟨U,o,n,d⟩ := convexOpen S s fail
  exact ⟨U,o,n,fun t h => ⟨(d _ h).1,fun k => (d _ h).2
    ((convex_iff S s t (d _ h).1).mp k)⟩⟩

theorem failConcave [DecidableEq ι] [Fintype ι] (S : ℕ → Finset ι) (s : S 0 = ∅)
    (fail : ¬ Rays (m := m) (cone S)) : OpenFailure S m (-1) := by
  obtain ⟨U,o,n,d⟩ := concaveOpen S fail
  exact ⟨U,o,n,fun t h => ⟨(d _ h).1,fun k => (d _ h).2
    ((concave_iff S s t (d _ h).1).mp k)⟩⟩

end
end MSS.BundleCone
#check MSS.BundleCone.curve_iff
#print axioms MSS.BundleCone.curve_iff
#check MSS.BundleCone.everyConvex
#print axioms MSS.BundleCone.everyConvex
#check MSS.BundleCone.everyConcave
#print axioms MSS.BundleCone.everyConcave
#check MSS.BundleCone.failConvex
#print axioms MSS.BundleCone.failConvex
#check MSS.BundleCone.failConcave
#print axioms MSS.BundleCone.failConcave
