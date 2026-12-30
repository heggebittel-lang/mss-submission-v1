import Kodd.OrderedCompression
import Kodd.OrderedEndpointCount

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem base_iff (D : Dataset n F) (α : Row n F) :
    base D.toData α ↔ BaseFeasible D α := by
  simp only [base,Dataset.toData,List.forall_mem_map,exact_ties,ordered_gains,
    BaseFeasible,PositiveAssignment,TieConsistent,StrictGainOrder]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun st hs => (h st hs).1,fun st hs =>
      ((increasingFrom_iff 0 _).mp (h st hs).2).2⟩
  · rintro ⟨hp,ht,ho⟩
    refine ⟨hp,fun st hs => ⟨ht st hs,(increasingFrom_iff 0 _).mpr ⟨?_,ho st hs⟩⟩⟩
    intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact hp k.rep

omit [IsStrictOrderedRing F] in
theorem secantTail_eq (α : Row n F) (b x : F) (ks : List (KnotClass n F)) :
    secantsFrom α b x (ks.map KnotClass.toKnot) = secantTail α b x ks := by
  induction ks generalizing b x with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,secantsFrom,KnotClass.toKnot,rowEval_basis,secantTail,ih]

omit [IsStrictOrderedRing F] in
theorem pos_secants_eq (st : StarSpec n F) (α : Row n F) :
    secantsFrom α 0 0 st.toStar.knots = positiveSecants α st := by
  simp only [StarSpec.toStar,secantTail_eq,positiveSecants]
  cases st.knots <;> simp [secantTail]

omit [IsStrictOrderedRing F] in
theorem curvature_eq (st : StarSpec n F) (α : Row n F) :
    curvature st.toStar α = curvatureDiffs α st := by
  rw [curvature,pos_secants_eq]
  rfl

theorem fixedFits_iff_exists (D : Dataset n F) (τ : Ori) (K : ℕ) :
    D.FixedFits τ K ↔ ∃ α : Row n F, BaseFeasible D α ∧
      ∀ st ∈ D.stars, reversalAtMost τ K (curvatureDiffs α st) := by
  simp only [Dataset.FixedFits,fixedAt,base_iff]
  simp only [Dataset.toData,List.forall_mem_map,curvature_eq]

omit [IsStrictOrderedRing F] in
theorem diff_length (st : StarSpec n F) (α : Row n F) :
    (curvatureDiffs α st).length = st.knots.length := by
  rw [← curvature_eq,curvature_length]
  exact List.length_map ..

/-- Appendix B.1, assembled with the original exterior stars, so the low
    fit uses the one vector constructed in the focal interpolation. -/
theorem fixedFits_of_small_capacity (D : Dataset n F) (st : StarSpec n F)
    (τ : Ori) (K : ℕ) (hst : st ∈ D.stars) (hhh : D.FixedFits τ (K+1))
    (hq : D.queryCount-st.queryCount ≤ K+1) (hc : protectionCapacity D st ≤ K+1) :
    D.FixedFits τ K := by
  rw [fixedFits_iff_exists] at hhh ⊢
  obtain ⟨α,hb,hh⟩ := hhh
  obtain ⟨β,hβ⟩ := arbitrary_depth_focal_compression D st α τ (K+1) hst hb (hh st hst)
  refine ⟨β,hβ.base,fun t ht => ?_⟩
  by_cases h : t = st
  · subst t
    exact reversal_mono (by omega) hβ.reversal
  · rw [hβ.outside_curvature t ht h]
    refine tighten_of_length_le τ K _ (hh t ht) ?_
    rw [diff_length]
    exact (outside_depth_le_count D st t hst ht h).trans hq

def fixedBudget (K : ℕ) : ℕ := K+2+(K+3)/2

private theorem focal_at_small_budget (D : Dataset n F) (τ : Ori) (K : ℕ)
    (hh : D.FixedFits τ (K+1)) (hl : ¬D.FixedFits τ K) (hQ : D.queryCount ≤ fixedBudget K) :
    ∃ st ∈ D.stars, K+2 ≤ st.knots.length ∧
      K+2 ≤ protectionCapacity D st ∧ (K+3)/2 ≤ D.queryCount-st.queryCount := by
  obtain ⟨s,hs,hd⟩ := fixed_separator_has_deep_star D.toData τ K hh hl
  obtain ⟨st,hst,rfl⟩ := List.mem_map.mp hs
  change K+2 ≤ (st.knots.map KnotClass.toKnot).length at hd
  rw [List.length_map] at hd
  have hcount := star_depth_le_count st
  have hq : D.queryCount-st.queryCount ≤ K+1 := by unfold fixedBudget at hQ; omega
  have hc : K+2 ≤ protectionCapacity D st := by
    by_contra hn
    exact hl (fixedFits_of_small_capacity D st τ K hst hh hq (by omega))
  have hcap : protectionCapacity D st ≤ 2*(D.queryCount-st.queryCount) :=
    protection_count_le_twice D st hst
  exact ⟨st,hst,hd,hc,by omega⟩

/-- Theorem 3.1, fixed orientation, for both orientations and arbitrary
    ordered-field threshold and gain data. -/
theorem fixed_lower (D : Dataset n F) (τ : Ori) (K : ℕ)
    (hh : D.FixedFits τ (K+1)) (hl : ¬D.FixedFits τ K) :
    fixedBudget K ≤ D.queryCount := by
  by_contra hn
  obtain ⟨st,_,hd,_,hq⟩ := focal_at_small_budget D τ K hh hl (by omega)
  have hs := star_depth_le_count st
  unfold fixedBudget at hn
  omega

/-- The critical equality and the unique deep focal star at B.2.
    The equalities distinguish focal depth from physical query count. -/
theorem critical_counts (D : Dataset n F) (τ : Ori) (K : ℕ)
    (hh : D.FixedFits τ (K+1)) (hl : ¬D.FixedFits τ K) (hQ : D.queryCount ≤ fixedBudget K) :
    D.queryCount = fixedBudget K ∧
    ∃ st ∈ D.stars, st.knots.length = K+2 ∧ st.queryCount = K+2 ∧
      D.queryCount-st.queryCount = (K+3)/2 ∧ K+2 ≤ protectionCapacity D st ∧
      ∀ u ∈ D.stars, u ≠ st → u.knots.length ≤ (K+3)/2 := by
  obtain ⟨st,hst,hd,hc,hq⟩ := focal_at_small_budget D τ K hh hl hQ
  have he : D.queryCount = fixedBudget K := le_antisymm hQ (fixed_lower D τ K hh hl)
  have hs := star_depth_le_count st
  have he' := he
  unfold fixedBudget at he'
  have hstQ : st.queryCount = K+2 := by omega
  have hq' : D.queryCount-st.queryCount = (K+3)/2 := by omega
  refine ⟨he,st,hst,by omega,hstQ,hq',hc,fun u hu hne => ?_⟩
  rw [← hq']
  exact outside_depth_le_count D st u hst hu hne

theorem common_low_below_budget (D : Dataset n F) (K : ℕ)
    (hQ : D.queryCount < fixedBudget K) (hh : D.CommonFits (K+1)) : D.CommonFits K := by
  rw [commonFits_iff] at hh ⊢
  by_contra hn
  rcases hh with hp | hm
  · have h := fixed_lower D .plus K hp (fun h => hn (Or.inl h))
    omega
  · have h := fixed_lower D .minus K hm (fun h => hn (Or.inr h))
    omega

end Kodd.OrderedReport
