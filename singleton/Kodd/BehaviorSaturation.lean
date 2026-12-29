import Kodd.BehaviorLevels
import Kodd.Utility
import Kodd.OrderedGains

set_option autoImplicit false

namespace Kodd

variable {n : ℕ}

def SingletonRows (D : Data n ℝ) : Prop :=
  ∀ st ∈ D.stars, ∀ k ∈ st.knots, (∃ i, k.rep = basisRow i) ∧
    ∀ c ∈ k.sources, ∃ i, c = basisRow i

def FirstSignAt (D : Data n ℝ) (τ : Ori) (α : Row n ℝ) : Prop :=
  ∀ st ∈ D.stars, match st.knots with
    | [] => True
    | k::_ => compatibleEntry (rowEval k.rep α/k.threshold - α st.target) τ

def BottomTwoHeads (D : Data n ℝ) (α : Row n ℝ) : Prop :=
  ∀ st ∈ D.stars, ∀ k ks, st.knots = k::ks →
    ∃ i, k.rep = basisRow i ∧ BottomTwo α i

private theorem compatible_head {τ : Ori} {K : ℕ} {x : ℝ} {xs : List ℝ}
    (h : reversalAtMost τ K (x::xs)) : compatibleEntry x τ := by
  obtain ⟨σ,hc,hs,_⟩ := h
  change List.Forall₂ compatibleEntry (x::xs) σ at hc
  cases hc with
  | cons hc _ =>
    rw [← hs]
    exact hc

theorem fixedAt_firstSign (D : Data n ℝ) (τ : Ori) (K : ℕ) (α : Row n ℝ)
    (h : fixedAt D τ K α) : FirstSignAt D τ α := by
  intro st hst
  cases hk : st.knots with
  | nil => trivial
  | cons k ks =>
    have hc := h.2 st hst
    rw [curvature,hk] at hc
    simpa only [secantsFrom,differences,sub_zero] using compatible_head hc

private theorem go_replicate_same (τ : Ori) (m : ℕ) :
    switchCount.go τ (List.replicate m τ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ,switchCount.go,ih]

private theorem go_replicate_le_one (τ σ : Ori) (m : ℕ) :
    switchCount.go τ (List.replicate m σ) ≤ 1 := by
  cases m with
  | zero => simp [switchCount.go]
  | succ m =>
    simp only [List.replicate_succ,switchCount.go,go_replicate_same,add_zero]
    split <;> decide

private theorem completion_replicate (τ : Ori) (xs : List ℝ)
    (h : ∀ x ∈ xs, compatibleEntry x τ) :
    compatibleCompletion xs (List.replicate xs.length τ) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih =>
    exact List.Forall₂.cons (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem compatible_either (τ : Ori) (x : ℝ) :
    compatibleEntry x τ ∨ compatibleEntry x τ.flip := by
  cases τ
  · exact le_total 0 x
  · exact le_total x 0

/-- Once the first entry has the prescribed sign, only the second may lie
    on either side. A tail of opposite signs then needs at most one switch. -/
theorem one_switch_of_tail (τ : Ori) (xs : List ℝ)
    (hfirst : ∀ x, xs.head? = some x → compatibleEntry x τ)
    (htail : ∀ x ∈ xs.drop 2, compatibleEntry x τ.flip) :
    reversalAtMost τ 1 xs := by
  cases xs with
  | nil => exact ⟨[],List.Forall₂.nil,trivial,by decide⟩
  | cons x xs =>
    have hx := hfirst x rfl
    cases xs with
    | nil => exact ⟨[τ],List.Forall₂.cons hx List.Forall₂.nil,rfl,by simp [switchCount,switchCount.go]⟩
    | cons y ys =>
      have comp := completion_replicate τ.flip ys htail
      rcases compatible_either τ y with hy | hy
      · refine ⟨τ::τ::List.replicate ys.length τ.flip,
          List.Forall₂.cons hx (List.Forall₂.cons hy comp),rfl,?_⟩
        simpa [switchCount,switchCount.go] using
          go_replicate_le_one τ τ.flip ys.length
      · refine ⟨τ::τ.flip::List.replicate ys.length τ.flip,
          List.Forall₂.cons hx (List.Forall₂.cons hy comp),rfl,?_⟩
        cases τ <;> simp [switchCount,switchCount.go,Ori.flip,go_replicate_same]

private noncomputable def widthRatio (a b c : ℝ) : ℝ :=
  if a < b ∧ b < c then min ((c-b)/(b-a)) ((b-a)/(c-b)) else 1

private theorem widthRatio_pos (a b c : ℝ) : 0 < widthRatio a b c := by
  unfold widthRatio
  split
  · rename_i h
    exact lt_min (div_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1))
      (div_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2))
  · exact zero_lt_one

private theorem finite_width_ratio (D : Data n ℝ) :
    ∃ δ > 0, ∀ st ∈ D.stars, ∀ a ∈ st.knots, ∀ b ∈ st.knots, ∀ c ∈ st.knots,
      a.threshold < b.threshold → b.threshold < c.threshold →
      δ ≤ (c.threshold-b.threshold)/(b.threshold-a.threshold) ∧
      δ ≤ (b.threshold-a.threshold)/(c.threshold-b.threshold) := by
  classical
  let rs := D.stars.flatMap fun st => st.knots.flatMap fun a =>
    st.knots.flatMap fun b => st.knots.map fun c =>
      widthRatio a.threshold b.threshold c.threshold
  let s := insert 1 rs.toFinset
  have hs : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ := s.min' hs
  have hδ : 0 < δ := by
    change 0 < s.min' hs
    have hm := Finset.min'_mem s hs
    rcases Finset.mem_insert.mp hm with h | h
    · simpa only [h] using (show (0 : ℝ) < 1 from zero_lt_one)
    · obtain ⟨st,_,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
      obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
      obtain ⟨c,_,h⟩ := List.mem_map.mp h
      rw [← h]
      exact widthRatio_pos _ _ _
  refine ⟨δ,hδ,?_⟩
  intro st hst a ha b hb c hc hab hbc
  have hm : widthRatio a.threshold b.threshold c.threshold ∈ s := by
    apply Finset.mem_insert_of_mem
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨st,hst,List.mem_flatMap.mpr
      ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨c,hc,rfl⟩⟩⟩⟩)
  have hr := Finset.min'_le s _ hm
  change δ ≤ widthRatio a.threshold b.threshold c.threshold at hr
  simp only [widthRatio,if_pos (And.intro hab hbc)] at hr
  exact ⟨hr.trans (min_le_left _ _),hr.trans (min_le_right _ _)⟩

private theorem opposite_secant_change (τ : Ori) {δ x y u v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 < u) (hv : 0 < v)
    (h₁ : δ ≤ v/u) (h₂ : δ ≤ u/v) (h : FavorableGap τ δ x y) :
    compatibleEntry (y/v-x/u) τ.flip := by
  cases τ
  · change y ≤ δ*x at h
    change y/v-x/u ≤ 0
    apply sub_nonpos.mpr
    apply (div_le_div_iff₀ hv hu).mpr
    have hδ := (le_div_iff₀ hu).mp h₁
    nlinarith only [mul_le_mul_of_nonneg_right h hu.le,mul_le_mul_of_nonneg_right hδ hx]
  · change x ≤ δ*y at h
    change 0 ≤ y/v-x/u
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hu hv).mpr
    have hδ := (le_div_iff₀ hv).mp h₂
    nlinarith only [mul_le_mul_of_nonneg_right h hv.le,mul_le_mul_of_nonneg_right hδ hy]

private theorem reprofile_star_tail {α β : Row n ℝ} {τ : Ori} {δ : ℝ}
    (hr : ReprofiledGains τ δ α β) (st : Star n ℝ)
    (hs : ∀ k ∈ st.knots, ∃ i, k.rep = basisRow i)
    (hw : ∀ a ∈ st.knots, ∀ b ∈ st.knots, ∀ c ∈ st.knots,
      a.threshold < b.threshold → b.threshold < c.threshold →
      δ ≤ (c.threshold-b.threshold)/(b.threshold-a.threshold) ∧
      δ ≤ (b.threshold-a.threshold)/(c.threshold-b.threshold)) :
    ∀ (a b : Knot n ℝ) (rest : List (Knot n ℝ)), a ∈ st.knots → b ∈ st.knots →
      (∀ k ∈ rest, k ∈ st.knots) →
      increasingFrom a.threshold ((b::rest).map Knot.threshold) →
      increasingFrom (rowEval a.rep α) ((b::rest).map (fun k => rowEval k.rep α)) →
      ∀ x ∈ differences ((rowEval b.rep β-rowEval a.rep β)/(b.threshold-a.threshold))
        (secantsFrom β b.threshold (rowEval b.rep β) rest), compatibleEntry x τ.flip := by
  intro a b rest
  induction rest generalizing a b with
  | nil => simp [secantsFrom,differences]
  | cons c rest ih =>
    intro ha hb hmem ht hg x hx
    have hc := hmem c List.mem_cons_self
    have hab : a.threshold < b.threshold := ht.1
    have hbc : b.threshold < c.threshold := ht.2.1
    obtain ⟨u,hu⟩ := hs a ha
    obtain ⟨v,hv⟩ := hs b hb
    obtain ⟨w,hw'⟩ := hs c hc
    have hu₁ : α u < α v := by simpa only [hu,hv,rowEval_basis] using hg.1
    have hu₂ : α v < α w := by simpa only [hv,hw',rowEval_basis] using hg.2.1
    obtain ⟨h₁,h₂⟩ := hw a ha b hb c hc hab hbc
    simp only [secantsFrom,differences,List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hu,hv,hw',rowEval_basis,rowEval_basis,rowEval_basis]
      exact opposite_secant_change τ
        (sub_nonneg.mpr ((hr.order u v).mpr hu₁).le)
        (sub_nonneg.mpr ((hr.order v w).mpr hu₂).le)
        (sub_pos.mpr hab) (sub_pos.mpr hbc) h₁ h₂ (hr.gap u v w hu₁ hu₂)
    · exact ih b c hb hc (fun k hk => hmem k (List.mem_cons_of_mem _ hk)) ht.2 hg.2 x hx

private theorem reprofile_base {α β : Row n ℝ} {τ : Ori} {δ : ℝ}
    (hr : ReprofiledGains τ δ α β) (D : Data n ℝ)
    (hs : SingletonRows D) (ha : base D α) : base D β := by
  refine ⟨hr.pos,?_⟩
  intro st hst
  obtain ⟨htie,hinc⟩ := ha.2 st hst
  refine ⟨?_,?_⟩
  · intro k hk c hc
    obtain ⟨⟨i,hi⟩,hm⟩ := hs st hst k hk
    obtain ⟨j,hj⟩ := hm c hc
    rw [hi,hj,rowEval_basis,rowEval_basis]
    exact (hr.eq_iff j i).mpr (by simpa only [hi,hj,rowEval_basis] using htie k hk c hc)
  · rw [gainValues,increasingFrom_iff]
    rw [gainValues,increasingFrom_iff] at hinc
    constructor
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,hi⟩ := (hs st hst k hk).1
      rw [hi,rowEval_basis]
      exact hr.pos i
    · rw [List.pairwise_map]
      rw [List.pairwise_map] at hinc
      apply List.Pairwise.imp_of_mem _ hinc.2
      intro a b ha hb hab
      obtain ⟨i,hi⟩ := (hs st hst a ha).1
      obtain ⟨j,hj⟩ := (hs st hst b hb).1
      rw [hi,hj,rowEval_basis,rowEval_basis] at hab ⊢
      exact (hr.order i j).mpr hab

/-- A single shared reprofiling works for every star on the same report. -/
theorem one_switch_of_bottom_two_with_rational_witness (D : Data n ℝ) (τ : Ori) (α : Row n ℝ)
    (hord : orderedThresholds D) (hs : SingletonRows D) (ha : base D α)
    (hfirst : FirstSignAt D τ α) (hbottom : BottomTwoHeads D α) :
    ∃ β, fixedAt D τ 1 β ∧ ((∀ i, RationalValue (α i)) → ∀ i, RationalValue (β i)) := by
  obtain ⟨δ,hδ,hw⟩ := finite_width_ratio D
  obtain ⟨β,hβ⟩ := reprofile_gains τ δ hδ α ha.1
  refine ⟨β,⟨reprofile_base hβ D hs ha,?_⟩,hβ.rational⟩
  intro st hst
  apply one_switch_of_tail
  · intro x hx
    cases hk : st.knots with
    | nil => simp [curvature,hk,secantsFrom,differences] at hx
    | cons k ks =>
      obtain ⟨i,hi,hlow⟩ := hbottom st hst k ks hk
      have hf := hfirst st hst
      rw [hk] at hf
      change compatibleEntry (rowEval k.rep α/k.threshold - α st.target) τ at hf
      have hm := hβ.move st.target
      simp only [curvature,hk,secantsFrom,differences,List.head?_cons,Option.some.injEq,
        sub_zero] at hx
      rw [← hx,hi,rowEval_basis,hβ.anchor i hlow]
      rw [hi,rowEval_basis] at hf
      cases τ <;> simp only [compatibleEntry] at hf hm ⊢ <;> linarith
  · intro x hx
    cases hk : st.knots with
    | nil => simp [curvature,hk,secantsFrom,differences] at hx
    | cons a ks =>
      cases ks with
      | nil => simp [curvature,hk,secantsFrom,differences] at hx
      | cons b rest =>
        have ht := hord st hst
        have hg := (ha.2 st hst).2
        rw [gainValues,hk] at hg
        rw [hk] at ht
        simp only [curvature,hk,secantsFrom,differences,List.drop_succ_cons,List.drop_zero] at hx
        exact reprofile_star_tail hβ st (fun k hk => (hs st hst k hk).1) (hw st hst)
          a b rest (by simp [hk]) (by simp [hk]) (by intro k hk'; simp [hk,hk'])
          ht.2 hg.2 x hx

theorem one_switch_of_bottom_two (D : Data n ℝ) (τ : Ori) (α : Row n ℝ)
    (hord : orderedThresholds D) (hs : SingletonRows D) (ha : base D α)
    (hfirst : FirstSignAt D τ α) (hbottom : BottomTwoHeads D α) :
    ∃ β, fixedAt D τ 1 β := by
  obtain ⟨β,hβ,_⟩ := one_switch_of_bottom_two_with_rational_witness D τ α hord hs ha hfirst hbottom
  exact ⟨β,hβ⟩

end Kodd
