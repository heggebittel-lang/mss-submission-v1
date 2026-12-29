import Kodd.Interpolation
import Kodd.DictionaryDimension

set_option autoImplicit false

namespace Kodd

variable {n : Nat}

noncomputable def Star.points (st : Star n ℝ) (α : Row n ℝ) : List (ℝ × ℝ) :=
  st.knots.map fun k => (k.threshold, rowEval k.rep α)

def orderedThresholds (D : Data n ℝ) : Prop :=
  ∀ st ∈ D.stars, increasingFrom 0 (st.knots.map Knot.threshold)

def uniqueTargets (D : Data n ℝ) : Prop := (D.stars.map Star.target).Nodup

def representativesRecorded (D : Data n ℝ) : Prop :=
  ∀ st ∈ D.stars, ∀ k ∈ st.knots, k.rep ∈ k.sources

theorem strictPoints_knots_iff (α : Row n ℝ) (b x : ℝ) (ks : List (Knot n ℝ)) :
    strictPoints b x (ks.map fun k => (k.threshold, rowEval k.rep α)) ↔
      increasingFrom b (ks.map Knot.threshold) ∧
      increasingFrom x (ks.map fun k => rowEval k.rep α) := by
  induction ks generalizing b x with
  | nil => simp [strictPoints, increasingFrom]
  | cons k ks ih =>
    simp [strictPoints, increasingFrom, ih, and_assoc, and_left_comm]

theorem star_loss_spec (st : Star n ℝ) (α : Row n ℝ)
    (hα : 0 < α st.target)
    (hb : increasingFrom 0 (st.knots.map Knot.threshold))
    (hx : increasingFrom 0 (gainValues st α)) :
    Continuous (interpolate 0 0 (α st.target) (st.points α)) ∧
    StrictMono (interpolate 0 0 (α st.target) (st.points α)) ∧
    interpolate 0 0 (α st.target) (st.points α) 0 = 0 ∧
    ∀ k ∈ st.knots, interpolate 0 0 (α st.target) (st.points α) k.threshold = rowEval k.rep α := by
  have hpts := (strictPoints_knots_iff α 0 0 st.knots).mpr ⟨hb, hx⟩
  obtain ⟨hc, hm, h0, hp⟩ := interpolate_spec 0 0 (α st.target) (st.points α) hα hpts
  exact ⟨hc, hm, h0, fun k hk => hp _ (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩

def finiteLossFormula (D : Data n ℝ) (α : Row n ℝ) (j : Fin n) (L : ℝ → ℝ) : Prop :=
  L = (fun t => α j*t) ∨ ∃ st ∈ D.stars, st.target = j ∧
    L = interpolate 0 0 (α st.target) (st.points α)

/-- The lookup is per attribute, not per query or per star witness. Unique
    targets ensure that selecting a star cannot disconnect shared components. -/
theorem shared_losses_exist (D : Data n ℝ) (α : Row n ℝ)
    (hbase : base D α) (hord : orderedThresholds D) (hunique : uniqueTargets D) :
    ∃ L : Fin n → ℝ → ℝ,
      (∀ j, Continuous (L j) ∧ StrictMono (L j) ∧ L j 0 = 0 ∧ finiteLossFormula D α j (L j)) ∧
      ∀ st ∈ D.stars, ∀ k ∈ st.knots, L st.target k.threshold = rowEval k.rep α := by
  classical
  have hj : ∀ j : Fin n, ∃ L : ℝ → ℝ,
      (Continuous L ∧ StrictMono L ∧ L 0 = 0 ∧ finiteLossFormula D α j L) ∧
      ∀ st ∈ D.stars, st.target = j → ∀ k ∈ st.knots, L k.threshold = rowEval k.rep α := by
    intro j
    by_cases hs : ∃ st ∈ D.stars, st.target = j
    · obtain ⟨st, hst, htarget⟩ := hs
      obtain ⟨hc, hm, h0, hvals⟩ := star_loss_spec st α (hbase.1 st.target)
        (hord st hst) (hbase.2 st hst).2
      refine ⟨interpolate 0 0 (α st.target) (st.points α),
        ⟨hc, hm, h0, Or.inr ⟨st, hst, htarget, rfl⟩⟩, ?_⟩
      intro t ht htarget' k hk
      have heq : t = st := List.inj_on_of_nodup_map hunique ht hst
        (htarget'.trans htarget.symm)
      subst t
      exact hvals k hk
    · refine ⟨fun t => α j*t, ⟨by fun_prop, ?_, by simp, Or.inl rfl⟩, ?_⟩
      · intro u v huv
        exact mul_lt_mul_of_pos_left huv (hbase.1 j)
      · intro st hst htarget
        exact (hs ⟨st, hst, htarget⟩).elim
  choose L hL using hj
  exact ⟨L, fun j => (hL j).1, fun st hst k hk => (hL st.target).2 st hst rfl k hk⟩

def normalizedUtilities (u : Fin n → ℝ → ℝ) (α : Row n ℝ) : Prop :=
  ∀ j, Continuous (u j) ∧ StrictMono (u j) ∧ u j 0 = 0 ∧ u j 1 = α j

def exactObservations (D : Data n ℝ) (α : Row n ℝ) (u : Fin n → ℝ → ℝ) : Prop :=
  ∀ st ∈ D.stars, ∀ k ∈ st.knots, ∀ c ∈ k.sources,
    u st.target (-k.threshold) = -rowEval c α

def finiteUtilityFormula (D : Data n ℝ) (α : Row n ℝ) (u : Fin n → ℝ → ℝ) : Prop :=
  ∀ j, ∃ L, finiteLossFormula D α j L ∧ u j = utilityFromLoss (α j) L

theorem shared_utilities_exist (D : Data n ℝ) (α : Row n ℝ)
    (hbase : base D α) (hord : orderedThresholds D) (hunique : uniqueTargets D) :
    ∃ u : Fin n → ℝ → ℝ, normalizedUtilities u α ∧ exactObservations D α u ∧
      finiteUtilityFormula D α u := by
  obtain ⟨L, hL, hvals⟩ := shared_losses_exist D α hbase hord hunique
  let u : Fin n → ℝ → ℝ := fun j => utilityFromLoss (α j) (L j)
  have hspec (j : Fin n) := utilityFromLoss_spec (α j) (hbase.1 j) (L j)
    (hL j).1 (hL j).2.1 (hL j).2.2.1
  refine ⟨u, (fun j => ⟨(hspec j).1, (hspec j).2.1,
    (hspec j).2.2.1, (hspec j).2.2.2.1⟩), ?_, ?_⟩
  · intro st hst k hk c hc
    have hkpos : 0 < k.threshold := increasingFrom_all_lt 0 _ (hord st hst)
      k.threshold (List.mem_map.mpr ⟨k, hk, rfl⟩)
    calc
      u st.target (-k.threshold) = -L st.target k.threshold :=
        (hspec st.target).2.2.2.2 k.threshold hkpos.le
      _ = -rowEval k.rep α := by rw [hvals st hst k hk]
      _ = -rowEval c α := congrArg Neg.neg ((hbase.2 st hst).1 k hk c hc).symm
  · intro j
    exact ⟨L j, (hL j).2.2.2, rfl⟩

theorem increasingFrom_map_strictMono (L : ℝ → ℝ) (hm : StrictMono L)
    (b : ℝ) (bs : List ℝ) (h : increasingFrom b bs) :
    increasingFrom (L b) (bs.map L) := by
  induction bs generalizing b with
  | nil => trivial
  | cons c cs ih => exact ⟨hm h.1, ih c h.2⟩

theorem utilities_imply_base (D : Data n ℝ) (α : Row n ℝ) (u : Fin n → ℝ → ℝ)
    (hu : normalizedUtilities u α) (hobs : exactObservations D α u)
    (hord : orderedThresholds D) (hrep : representativesRecorded D) : base D α := by
  refine ⟨?_, ?_⟩
  · intro j
    have h := (hu j).2.1 (show (0 : ℝ) < 1 by norm_num)
    simpa only [(hu j).2.2.1, (hu j).2.2.2] using h
  · intro st hst
    have hrepObs : ∀ k ∈ st.knots, rowEval k.rep α = -u st.target (-k.threshold) := by
      intro k hk
      have h := hobs st hst k hk k.rep (hrep st hst k hk)
      linarith
    refine ⟨?_, ?_⟩
    · intro k hk c hc
      have h1 := hobs st hst k hk c hc
      have h2 := hrepObs k hk
      linarith
    · let L : ℝ → ℝ := fun t => -u st.target (-t)
      have hm : StrictMono L := by
        intro a b hab
        exact neg_lt_neg ((hu st.target).2.1 (neg_lt_neg hab))
      have h0 : L 0 = 0 := by simp [L, (hu st.target).2.2.1]
      have hi := increasingFrom_map_strictMono L hm 0 _ (hord st hst)
      have heq : (st.knots.map Knot.threshold).map L = gainValues st α := by
        simp only [List.map_map, gainValues]
        apply List.map_congr_left
        intro k hk
        exact (hrepObs k hk).symm
      rwa [h0, heq] at hi

theorem finite_utility_representation (D : Data n ℝ) (τ : Ori) (K : Nat) (α : Row n ℝ)
    (hord : orderedThresholds D) (hunique : uniqueTargets D) (hrep : representativesRecorded D) :
    fixedAt D τ K α ↔
      (∃ u : Fin n → ℝ → ℝ, normalizedUtilities u α ∧ exactObservations D α u ∧
        finiteUtilityFormula D α u) ∧
      ∀ st ∈ D.stars, reversalAtMost τ K (curvature st α) := by
  constructor
  · rintro ⟨hb, hs⟩
    exact ⟨shared_utilities_exist D α hb hord hunique, hs⟩
  · rintro ⟨⟨u, hu, hobs, _⟩, hs⟩
    exact ⟨utilities_imply_base D α u hu hobs hord hrep, hs⟩

end Kodd
