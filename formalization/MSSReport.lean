import MSSLoss
import MSSBox
namespace MSS.PL
open Set Utility
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Raw questions are indexed by payment good and nonempty gift set.
-- The node list contains exactly the distinct reported thresholds.
structure Report (ι : Type) where
  asks : ι → Finset ι → ℝ → Prop
  legal : ∀ j S t, asks j S t → S.Nonempty ∧ j ∉ S ∧ 0 < t
  unique : ∀ j S t u, asks j S t → asks j S u → t = u
  nodes : ι → List ℝ
  cover : ∀ j t, t ∈ nodes j ↔ ∃ S, asks j S t
  sorted : ∀ j (y : ℝ → ℝ), Times 0 ((nodes j).map (fun t => (t,y t)))

def FiniteFit (D : Report ι) (W : Finset ι → ℝ) (σ : ι → ℝ) :=
  ∃ Y : ι → ℝ → ℝ, (∀ j S t, D.asks j S t → Y j t = W S) ∧
    ∀ j, Test (σ j) ((D.nodes j).map (fun t => (t,Y j t)))

def CurveFit (D : Report ι) (W : Finset ι → ℝ) (σ : ι → ℝ) (L : ι → ℝ → ℝ) :=
  (∀ j, Loss (L j) ∧ ConvexOn ℝ (Ici 0) (fun t => σ j * L j t)) ∧
  ∀ j S t, D.asks j S t → L j t = W S

omit [Fintype ι] [DecidableEq ι] in
theorem shared (D : Report ι) (W : Finset ι → ℝ) (σ : ι → ℝ) :
    FiniteFit D W σ ↔ ∃ L, CurveFit D W σ L := by
  constructor
  · rintro ⟨Y,h,k⟩
    choose L a b c using fun j => construct (k j)
    refine ⟨L,fun j => ⟨a j,c j⟩,?_⟩
    intro j S t e
    have m := (D.cover j t).mpr ⟨S,e⟩
    exact (b j (t,Y j t) (List.mem_map.mpr ⟨t,m,rfl⟩)).trans (h j S t e)
  · rintro ⟨L,h,k⟩
    refine ⟨L,k,fun j => (finite_test (D.sorted j (L j)) _).mpr ⟨L j,(h j).1,?_,(h j).2⟩⟩
    intro p hp
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
    rfl

def Realized (D : Report ι) (W : Finset ι → ℝ) (σ : ι → ℝ) :=
  ∃ (L : ι → ℝ → ℝ) (u : (ι → ℝ) → ℝ),
    (∀ j, Loss (L j) ∧ ConvexOn ℝ (Ici 0) (fun t => σ j * L j t)) ∧
    Continuous u ∧ StrictMono u ∧ u 0 = 0 ∧
    (∀ S j, j ∉ S → ∀ t : ℝ, 0 ≤ t → u (trade S j t) = W S - L j t) ∧
    ∀ j S t, D.asks j S t → u (trade S j t) = 0

theorem full (D : Report ι) {W : Finset ι → ℝ} (σ : ι → ℝ)
    (hw : Inc W) (zero : W ∅ = 0) : FiniteFit D W σ ↔ Realized D W σ := by
  rw [shared]
  constructor
  · rintro ⟨L,h,k⟩
    obtain ⟨u,c,s,z,t⟩ := implementation hw zero (L := L)
      (fun i => (h i).1.2.2.1) (fun i => (h i).1.1) (fun i => (h i).1.2.1)
    refine ⟨L,u,h,c,s,z,t,?_⟩
    intro j S a e
    have l := D.legal j S a e
    rw [t S j l.2.1 a l.2.2.le,k j S a e,sub_self]
  · rintro ⟨L,u,h,_,_,_,t,k⟩
    refine ⟨L,h,?_⟩
    intro j S a e
    have l := D.legal j S a e
    exact (sub_eq_zero.mp ((t S j l.2.1 a l.2.2.le).symm.trans (k j S a e))).symm

theorem goodSpecific (D : Report ι) (γ : ℝ) :
    (∃ W σ, Gain γ W ∧ (∀ j, σ j = 1 ∨ σ j = -1) ∧ FiniteFit D W σ) ↔
    (∃ W σ, Gain γ W ∧ (∀ j, σ j = 1 ∨ σ j = -1) ∧ Realized D W σ) := by
  constructor
  · rintro ⟨W,σ,w,s,h⟩
    exact ⟨W,σ,w,s,(full D σ (fun i S hi => sub_pos.mp (w.pos i S hi)) w.zero).mp h⟩
  · rintro ⟨W,σ,w,s,h⟩
    exact ⟨W,σ,w,s,(full D σ (fun i S hi => sub_pos.mp (w.pos i S hi)) w.zero).mpr h⟩
end MSS.PL

