import JetLegacy.FinitePrecision
set_option maxHeartbeats 800000

open Set

noncomputable section

namespace FinitePrecision

def NearCone (a : Fin 4 → ℝ) : Prop :=
  Nonnegative a ∧ a 0 = a 1 ∧ a 3 ≤ a 0 ∧ 2 * a 1 ≤ a 0 ∧ 2 * a 0 ≤ a 2

def FarCone (a : Fin 4 → ℝ) : Prop :=
  Nonnegative a ∧ 2 * a 1 ≤ a 0 ∧ 2 * a 0 ≤ a 1 ∧ a 3 ≤ a 0

def BoundaryRay (a : Fin 4 → ℝ) : Prop :=
  a 0 = 0 ∧ a 1 = 0 ∧ 0 ≤ a 2 ∧ a 3 = 0

theorem nearCone_iff_ray (a : Fin 4 → ℝ) : NearCone a ↔ BoundaryRay a := by
  constructor
  · rintro ⟨hn, heq, hd, hab, hc⟩
    have ha0 := hn 0
    have ha1 := hn 1
    have ha3 := hn 3
    exact ⟨by linarith, by linarith, hn 2, by linarith⟩
  · rintro ⟨ha, hb, hc, hd⟩
    refine ⟨?_, by simp [ha,hb], by simp [ha,hd], by simp [ha,hb], ?_⟩
    · intro i
      fin_cases i <;> simp_all
    · simpa [ha] using hc

theorem farCone_iff_ray (a : Fin 4 → ℝ) : FarCone a ↔ BoundaryRay a := by
  constructor
  · rintro ⟨hn, hab, hba, hd⟩
    have ha0 := hn 0
    have ha1 := hn 1
    have ha3 := hn 3
    exact ⟨by linarith, by linarith, hn 2, by linarith⟩
  · rintro ⟨ha,hb,hc,hd⟩
    refine ⟨?_, by simp [ha,hb], by simp [ha,hb], by simp [ha,hd]⟩
    intro i
    fin_cases i <;> simp_all

theorem same_cone (a : Fin 4 → ℝ) : NearCone a ↔ FarCone a :=
  (nearCone_iff_ray a).trans (farCone_iff_ray a).symm

def PointCone (a : Fin 4 → ℝ) : Prop :=
  Nonnegative a ∧ a 1 / 2 ≤ a 0 ∧ (2:ℝ)/3 * a 2 ≤ a 1 ∧
    (3:ℝ)/4 * a 3 ≤ a 2 ∧ 4 * a 0 ≤ a 3 ∧ a 1 / 2 ≤ a 2

theorem pointCone_iff_ray (a : Fin 4 → ℝ) :
    PointCone a ↔ 0 ≤ a 0 ∧ a 1 = 2*a 0 ∧ a 2 = 3*a 0 ∧ a 3 = 4*a 0 := by
  constructor
  · rintro ⟨hn,h01,h12,h23,h30,hextra⟩
    exact ⟨hn 0, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨?_, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    intro i
    fin_cases i <;> simp_all

theorem exact_point_example_rejected {a : Fin 4 → ℝ}
    (ha : PointCone a) (htie : a 0 = a 2) : ¬ Positive a := by
  intro hp
  obtain ⟨h0,h1,h2,h3⟩ := (pointCone_iff_ray a).mp ha
  have hp0 := hp 0
  linarith

theorem point_simplex_unique {a : Fin 4 → ℝ} (ha : PointCone a)
    (hnorm : a 0 + a 1 + a 2 + a 3 = 1) :
    a = ![(1:ℝ)/10, (2:ℝ)/10, (3:ℝ)/10, (4:ℝ)/10] := by
  obtain ⟨h0,h1,h2,h3⟩ := (pointCone_iff_ray a).mp ha
  funext i
  fin_cases i <;> simp <;> linarith

structure Observation (n : ℕ) where
  gain : Fin n
  comp : Fin n
  center : ℝ

def Components {n : ℕ} (u : Fin n → ℝ → ℝ) : Prop :=
  ∀ i, StrictMono (u i) ∧ ConcaveOn ℝ univ (u i) ∧ u i 0 = 0

def BracketWitness {n : ℕ} (qs : List (Observation n)) (e : ℝ)
    (u : Fin n → ℝ → ℝ) : Prop :=
  ∀ q ∈ qs, ∃ t : ℝ, q.center-e ≤ t ∧ t ≤ q.center+e ∧
    u q.gain 1 = -u q.comp (-t)

def Feasible {n : ℕ} (qs : List (Observation n)) (e : ℝ) : Prop :=
  ∃ u, Components u ∧ BracketWitness qs e u

def nearData : List (Observation 4) :=
  [⟨0,3,1⟩, ⟨1,3,1⟩, ⟨2,3,2⟩, ⟨0,1,2⟩]
def farData : List (Observation 4) :=
  [⟨0,1,2⟩, ⟨1,0,2⟩, ⟨0,3,1⟩]
def pointData : List (Observation 4) :=
  [⟨0,1,(1:ℝ)/2⟩, ⟨1,2,(2:ℝ)/3⟩, ⟨2,3,(3:ℝ)/4⟩,
   ⟨3,0,4⟩, ⟨2,1,(1:ℝ)/2⟩]

theorem component_loss_lower {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u)
    (hzero : u 0 = 0) {t : ℝ} (ht : 0 ≤ t) : t * u 1 ≤ -u (-t) := by
  have hd : 0 < t + 1 := by positivity
  have hab : 1 / (t+1) + t / (t+1) = 1 := by field_simp; ring
  have heq : 1 / (t+1) * (-t) + t / (t+1) * 1 = 0 := by ring
  have hh := hu.2 (Set.mem_univ (-t)) (Set.mem_univ (1:ℝ))
    (show 0 ≤ 1/(t+1) by positivity) (show 0 ≤ t/(t+1) by positivity) hab
  simp only [smul_eq_mul] at hh
  rw [heq,hzero] at hh
  have hr : 1 / (t+1) * u (-t) + t / (t+1) * u 1 =
      (u (-t) + t*u 1)/(t+1) := by ring
  rw [hr] at hh
  have hh' := (div_le_iff₀ hd).mp hh
  linarith

theorem gain_positive {n : ℕ} {u : Fin n → ℝ → ℝ}
    (hu : Components u) (i : Fin n) : 0 < u i 1 := by
  have h := (hu i).1 (show (0:ℝ) < 1 by norm_num)
  simpa [(hu i).2.2] using h

theorem query_lower {n : ℕ} {u : Fin n → ℝ → ℝ} (hu : Components u)
    {qs : List (Observation n)} {e : ℝ} (hw : BracketWitness qs e u)
    {q : Observation n} (hq : q ∈ qs) (he : e < q.center) :
    (q.center-e) * u q.comp 1 ≤ u q.gain 1 := by
  obtain ⟨t,hlo,hhi,heq⟩ := hw q hq
  have ht : 0 ≤ t := by linarith
  have hbase := component_loss_lower (hu q.comp).2.1 (hu q.comp).2.2 ht
  have hmul := mul_le_mul_of_nonneg_right hlo (gain_positive hu q.comp).le
  linarith

theorem far_eventually_rejected {e : ℝ} (he : e < 1) : ¬ Feasible farData e := by
  rintro ⟨u,hu,hw⟩
  have h01 := query_lower hu hw (q := ⟨0,1,2⟩) (by simp [farData]) (by dsimp; linarith)
  have h10 := query_lower hu hw (q := ⟨1,0,2⟩) (by simp [farData]) (by dsimp; linarith)
  dsimp at h01 h10
  have h0 := gain_positive hu 0
  have h1 := gain_positive hu 1
  have hm0 := mul_pos (show 0 < 1-e by linarith) h0
  have hm1 := mul_pos (show 0 < 1-e by linarith) h1
  nlinarith

/-- This affine family is globally defined; no interval-only component is used. -/
def linearU (m : ℝ) : ℝ → ℝ := fun x => m*x

theorem linearU_properties {m : ℝ} (hm : 0 < m) :
    StrictMono (linearU m) ∧ ConcaveOn ℝ univ (linearU m) ∧ linearU m 0 = 0 := by
  refine ⟨?_, ?_, by simp [linearU]⟩
  · intro x y hxy
    exact mul_lt_mul_of_pos_left hxy hm
  · refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [linearU,smul_eq_mul]
    ring_nf
    exact le_rfl

end FinitePrecision
