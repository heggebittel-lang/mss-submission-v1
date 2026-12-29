import JetLegacy.WeakInterpolation
import JetLegacy.Examples
import Mathlib.Topology.Order.IntermediateValue

set_option maxHeartbeats 800000

open Set

noncomputable section

namespace FinitePrecision

def OrderedFrom (b : ℝ) : List ℝ → Prop
  | [] => True
  | c :: rest => b < c ∧ OrderedFrom c rest

theorem orderedFrom_lt {b : ℝ} {xs : List ℝ} (ho : OrderedFrom b xs)
    {x : ℝ} (hx : x ∈ xs) : b < x := by
  induction xs generalizing b with
  | nil => simp at hx
  | cons c xs ih =>
    rcases ho with ⟨hbc,hrest⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbc
    · exact hbc.trans (ih hrest hx)

/-- Convexity supplies every adjacent secant row on an arbitrary ordered grid. -/
theorem convex_sample_rows {L : ℝ → ℝ} (hL : ConvexOn ℝ univ L)
    {b s : ℝ} {xs : List ℝ} (ho : OrderedFrom b xs)
    (hfirst : ∀ x ∈ xs, s*(x-b) ≤ L x-L b) :
    RowsFrom b (L b) s (xs.map (fun x => (x,L x))) := by
  induction xs generalizing b s with
  | nil => trivial
  | cons c xs ih =>
    rcases ho with ⟨hbc,hrest⟩
    refine ⟨hbc, hfirst c (by simp), ih hrest ?_⟩
    intro x hx
    have hcx := orderedFrom_lt hrest hx
    have hcross := convex_secant_cross hL hbc hcx
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (sub_pos.mpr hbc)).mpr hcross

theorem component_loss_convex {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u) :
    ConvexOn ℝ univ (fun t => -u (-t)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hh := hu.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) hp hq hpq
  simp only [smul_eq_mul] at *
  have heq : p * -x + q * -y = -(p*x+q*y) := by ring
  rw [heq] at hh
  linarith

theorem component_sample_rows {u : ℝ → ℝ} (hc : ConcaveOn ℝ univ u)
    (hzero : u 0 = 0) {xs : List ℝ} (ho : OrderedFrom 0 xs) :
    RowsFrom 0 0 (u 1) (xs.map (fun x => (x,-u (-x)))) := by
  have hh := convex_sample_rows (component_loss_convex hc) ho
    (s := u 1) (by
      intro x hx
      have hlo := component_loss_lower hc hzero (orderedFrom_lt ho hx).le
      simpa [hzero, mul_comm] using hlo)
  simpa [hzero] using hh

def EndpointGridCovers {n : ℕ} (xs : Fin n → List ℝ)
    (qs : List (Observation n)) (e : ℝ) : Prop :=
  ∀ q ∈ qs, q.center-e ∈ 0 :: xs q.comp ∧ q.center+e ∈ 0 :: xs q.comp

/-- A finite system in gain and endpoint values; repeated query endpoints share values. -/
def FiniteEndpointRows {n : ℕ} (xs : Fin n → List ℝ)
    (qs : List (Observation n)) (e : ℝ) (a : Fin n → ℝ) : Prop :=
  ∃ ks : Fin n → List (ℝ × ℝ),
    (∀ j, (ks j).map Prod.fst = xs j ∧ RowsFrom 0 0 (a j) (ks j)) ∧
    ∀ q ∈ qs, ∃ l h : ℝ,
      (q.center-e,l) ∈ (0,0) :: ks q.comp ∧
      (q.center+e,h) ∈ (0,0) :: ks q.comp ∧ l ≤ a q.gain ∧ a q.gain ≤ h

def GainModel {n : ℕ} (qs : List (Observation n)) (e : ℝ) : Set (Fin n → ℝ) :=
  {a | ∃ u, Components u ∧ BracketWitness qs e u ∧ ∀ j, u j 1 = a j}

theorem sample_mem_anchored {L : ℝ → ℝ} (hzero : L 0 = 0)
    {xs : List ℝ} {x : ℝ} (hx : x ∈ 0 :: xs) :
    (x,L x) ∈ (0,0) :: xs.map (fun t => (t,L t)) := by
  rcases List.mem_cons.mp hx with rfl | hx
  · simp [hzero]
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem lossCurve_mem_anchored {a : ℝ} {ks : List (ℝ × ℝ)} (F : LossCurve a)
    (hk : ∀ p ∈ ks, F.val p.1 = p.2) {x y : ℝ}
    (hxy : (x,y) ∈ (0,0) :: ks) : F.val x = y := by
  rcases List.mem_cons.mp hxy with heq | hxy
  · cases heq
    exact lossCurve_zero F
  · exact hk (x,y) hxy

theorem endpoint_rows_of_model {n : ℕ} {xs : Fin n → List ℝ}
    {qs : List (Observation n)} {e : ℝ} {a : Fin n → ℝ}
    (ho : ∀ j, OrderedFrom 0 (xs j)) (hcover : EndpointGridCovers xs qs e)
    (ha : a ∈ GainModel qs e) : FiniteEndpointRows xs qs e a := by
  obtain ⟨u,hu,hw,hgain⟩ := ha
  refine ⟨fun j => (xs j).map (fun t => (t,-u j (-t))), ?_, ?_⟩
  · intro j
    refine ⟨by simp [List.map_map, Function.comp_def], ?_⟩
    rw [← hgain j]
    exact component_sample_rows (hu j).2.1 (hu j).2.2 (ho j)
  · intro q hq
    obtain ⟨t,htlo,hthi,heq⟩ := hw q hq
    have hmono := (reflected_strictMono (hu q.comp).1).monotone
    have hlo := hmono htlo
    have hhi := hmono hthi
    have hzero : -u q.comp (-(0:ℝ)) = 0 := by simp [(hu q.comp).2.2]
    refine ⟨-u q.comp (-(q.center-e)), -u q.comp (-(q.center+e)),
      sample_mem_anchored hzero (hcover q hq).1,
      sample_mem_anchored hzero (hcover q hq).2, ?_, ?_⟩
    · simpa only [← heq, hgain q.gain] using hlo
    · simpa only [← heq, hgain q.gain] using hhi

/-- Positive gains recover actual global components and an exact root in every bracket. -/
theorem model_of_endpoint_rows {n : ℕ} {xs : Fin n → List ℝ}
    {qs : List (Observation n)} {e : ℝ} {a : Fin n → ℝ}
    (he : 0 ≤ e) (ha : Positive a) (hs : FiniteEndpointRows xs qs e a) :
    a ∈ GainModel qs e := by
  obtain ⟨ks,hks,hqs⟩ := hs
  have hf : ∀ j, ∃ F : LossCurve (a j), ∀ p ∈ ks j, F.val p.1 = p.2 :=
    fun j => finite_rows_interpolant (hks j).2
  choose F hF using hf
  let u : Fin n → ℝ → ℝ := fun j x => -(F j).val (-x)
  have hu : Components u := by
    intro j
    have hp := lossCurve_component (F j) (ha j)
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hgain : ∀ j, u j 1 = a j := fun j =>
    (lossCurve_component (F j) (ha j)).2.2.2
  refine ⟨u,hu,?_,hgain⟩
  intro q hq
  obtain ⟨l,h,hlo,hhi,hla,hah⟩ := hqs q hq
  have hfl := lossCurve_mem_anchored (F q.comp) (hF q.comp) hlo
  have hfh := lossCurve_mem_anchored (F q.comp) (hF q.comp) hhi
  have hv : a q.gain ∈ Icc ((F q.comp).val (q.center-e))
      ((F q.comp).val (q.center+e)) := by
    rw [hfl,hfh]
    exact ⟨hla,hah⟩
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc (show q.center-e ≤ q.center+e by linarith)
    (F q.comp).continuous.continuousOn hv
  refine ⟨t,ht.1,ht.2,?_⟩
  rw [hgain]
  change a q.gain = -(-(F q.comp).val (-(-t)))
  simpa only [neg_neg] using heq.symm

/-- Exact equality with the positive part of the finite endpoint system. -/
theorem model_iff_endpoint_rows {n : ℕ} {xs : Fin n → List ℝ}
    {qs : List (Observation n)} {e : ℝ} {a : Fin n → ℝ}
    (he : 0 ≤ e) (ho : ∀ j, OrderedFrom 0 (xs j))
    (hcover : EndpointGridCovers xs qs e) :
    a ∈ GainModel qs e ↔ Positive a ∧ FiniteEndpointRows xs qs e a := by
  constructor
  · intro hmodel
    refine ⟨?_, endpoint_rows_of_model ho hcover hmodel⟩
    obtain ⟨u,hu,hw,hgain⟩ := hmodel
    intro j
    rw [← hgain j]
    exact gain_positive hu j
  · rintro ⟨ha,hs⟩
    exact model_of_endpoint_rows he ha hs

end FinitePrecision
