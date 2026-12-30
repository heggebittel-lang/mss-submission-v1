import MSSPreferences
import Mathlib.Algebra.Ring.GeomSum

/-! The geometric gain schedules in Theorems 1 and 5.
Ranks count distinct, smaller nonnegative values. -/
namespace MSS.Geometric
open Filter Real PL Utility
noncomputable section

def rank (V : Finset ℝ) (x : ℝ) :=
  (V.filter (fun y => 0 ≤ y ∧ y < x)).card

def Z (R : ℝ) (r : ℕ) := ∑ i ∈ Finset.range r, R^i

theorem rankZero (V : Finset ℝ) : rank V 0 = 0 := by
  have e : V.filter (fun y => 0 ≤ y ∧ y < 0) = ∅ := by
    ext x
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun h => h.2.2.not_ge h.2.1
  simp [rank,e]

theorem ranked {V : Finset ℝ} {x y : ℝ} (m : x ∈ V) (z : 0 ≤ x) (p : x < y) :
    rank V x < rank V y := by
  apply Finset.card_lt_card
  constructor
  · intro u f
    obtain ⟨a,b,c⟩ := Finset.mem_filter.mp f
    exact Finset.mem_filter.mpr ⟨a,b,c.trans p⟩
  intro sub
  exact lt_irrefl _ (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨m,z,p⟩))).2.2

theorem increasing {R : ℝ} (h : 0 < R) : StrictMono (Z R) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Z,Z,Finset.sum_range_succ]
  exact lt_add_of_pos_right _ (pow_pos h _)

theorem schedule (σ k : ℝ) (n : ℕ) :
    Space.scale σ k (n:ℝ) = Space.scale σ k 1 * Z (exp (k*σ)) n := by
  simp only [Space.scale,mul_one,Z]
  rw [mul_assoc, mul_comm (exp (k*σ)-1),geom_sum_mul,← Real.exp_nat_mul]
  ring_nf

variable {ι : Type} {D : Report ι} {L : ι → ℝ → ℝ} {V : Finset ℝ}

theorem rankTest {M : ℝ → ℝ} (l : Loss M) (z : (0:ℝ) ∈ V) (s : List ℝ)
    (ord : Times 0 (s.map fun t => (t,M t))) (cover : ∀ t ∈ s, M t ∈ V) :
    Test 0 (s.map fun t => (t,(rank V (M t):ℝ))) := by
  have strict (a : ℝ) (p : 0 ≤ a) (m : M a ∈ V) (r : List ℝ)
      (o : Times a (r.map fun t => (t,M t))) (v : ∀ t ∈ r, M t ∈ V) :
      strictPoints a (rank V (M a)) (r.map fun t => (t,(rank V (M t):ℝ))) := by
    induction r generalizing a with
    | nil => trivial
    | cons t r ih =>
      have u : 0 ≤ M a := by
        simpa [l.2.2.1] using l.2.1.monotoneOn (le_refl (0:ℝ)) p p
      have at' : a < t := o.1
      have q := p.trans at'.le
      exact ⟨at',Nat.cast_lt.mpr (ranked m u (l.2.1 p q at')),
        ih t q (v t (by simp)) o.2 (fun b g => v b (List.mem_cons_of_mem _ g))⟩
  have run (x y w : ℝ) (ps : List (ℝ × ℝ)) : Run 0 x y w ps := by
    induction ps generalizing x y w with
    | nil => trivial
    | cons a ps ih => exact ⟨by simp,ih _ _ _⟩
  have e := strict 0 le_rfl (by rwa [l.2.2.1]) s ord cover
  rw [l.2.2.1,rankZero,Nat.cast_zero] at e
  exact ⟨e,run _ _ _ _⟩

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] [Fintype ι] in
theorem fitRanks (D : Report ι) (z : (0:ℝ) ∈ V) (m : ∀ j, Loss (L j))
    (c : ∀ j S t, D.asks j S t → L j t ∈ V) :
    ∃ M : ι → ℝ → ℝ, (∀ j, Loss (M j)) ∧
      ∀ j S t, D.asks j S t → M j t = rank V (L j t) := by
  have o (j) := rankTest (m j) z (D.nodes j) (D.sorted j (L j)) (fun t h => by
    obtain ⟨S,e⟩ := (D.cover j t).mp h
    exact c j S t e)
  choose M a b _ using fun j => construct (o j)
  refine ⟨M,a,?_⟩
  intro j S t e
  exact b j (t,_) (List.mem_map.mpr ⟨t,(D.cover _ _).mpr ⟨S,e⟩,rfl⟩)

def prizes (W : Finset ι → ℝ) := insert 0 (Finset.univ.image fun i => W {i})

theorem singletonSchedule (D : Report ι) (u : Space.Single D)
    {W : Finset ι → ℝ} (z : W ∅ = 0) (i : Inc W) (m : ∀ j, Loss (L j))
    (o : ∀ j S t, D.asks j S t → L j t = W S)
    {σ : ℝ} (s : σ = 1 ∨ σ = -1) :
    ∀ᶠ k : ℝ in atTop, AdditiveFit D
      (fun j => Z (exp (k*σ)) (rank (prizes W) (W {j}))) (fun _ => σ) := by
  have r : (0:ℝ) ∈ prizes W := Finset.mem_insert_self _ _
  obtain ⟨M,l,e⟩ := fitRanks D r m (by
    intro j S t b
    obtain ⟨a,rfl⟩ := u _ _ _ b
    rw [o _ _ _ b]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  filter_upwards [eventually_gt_atTop (0:ℝ),Space.simultaneous D s l] with k hk q
  let x := fun j => Z (exp (k*σ)) (rank (prizes W) (W {j}))
  have xp (j) : 0 < x j := by
    have p : 0 < W {j} := by simpa [z] using i j ∅ (by simp)
    have v := increasing (exp_pos (k*σ)) (ranked r le_rfl p)
    simpa [rankZero,Z,x] using v
  let d := Space.scale σ k 1
  have dp : 0 < d := by simpa [Space.zero,d] using Space.increasing s hk zero_lt_one
  let H := fun S : Finset ι => ∑ j ∈ S, x j
  have g : Gain 1 H := (additive_iff _).mpr ⟨x,xp,fun _ => rfl⟩
  have a := Interval.rescale 1 g dp
  have f : FiniteFit D (fun S => d*H S) (fun _ => σ) := by
    refine ⟨fun j t => Space.scale σ k (M j t),?_,q⟩
    intro j S t b
    obtain ⟨j',rfl⟩ := u _ _ _ b
    simp only [H,Finset.sum_singleton,e _ _ _ b,o _ _ _ b,schedule]
    rfl
  have b := ((full D _ (fun a' S h => sub_pos.mp (a.pos a' S h)) a.zero).mp f).scale
    (inv_pos.mpr dp)
  simp only [inv_mul_cancel_left₀ dp.ne'] at b
  exact (additiveTest _ _ _).mpr ⟨xp,(full D _ (fun a' S h => sub_pos.mp
    (g.pos a' S h)) g.zero).mpr b⟩

end
end MSS.Geometric
#check MSS.Geometric.ranked
#print axioms MSS.Geometric.ranked
#check MSS.Geometric.schedule
#print axioms MSS.Geometric.schedule
#check MSS.Geometric.fitRanks
#print axioms MSS.Geometric.fitRanks
#check MSS.Geometric.singletonSchedule
#print axioms MSS.Geometric.singletonSchedule
