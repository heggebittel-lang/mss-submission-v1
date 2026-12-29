import MSSRawSix
namespace MSS.Five
open Kodd
variable {n : ℕ}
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
    (ord : ∀ i j, β i < β j ↔ α i < α j)
    (gap : ∀ i j k, α i < α j → α j < α k → FavorableGap τ δ (β j-β i) (β k-β j)) (st : Star n ℝ)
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
        (sub_nonneg.mpr ((ord u v).mpr hu₁).le)
        (sub_nonneg.mpr ((ord v w).mpr hu₂).le)
        (sub_pos.mpr hab) (sub_pos.mpr hbc) h₁ h₂ (gap u v w hu₁ hu₂)
    · exact ih b c hb hc (fun k hk => hmem k (List.mem_cons_of_mem _ hk)) ht.2 hg.2 x hx

private theorem reprofile_base {α β : Row n ℝ}
    (pos : ∀ i, 0 < β i) (ord : ∀ i j, β i < β j ↔ α i < α j) (D : Data n ℝ)
    (hs : SingletonRows D) (ha : base D α) : base D β := by
  refine ⟨pos,?_⟩
  intro st hst
  obtain ⟨htie,hinc⟩ := ha.2 st hst
  refine ⟨?_,?_⟩
  · intro k hk c hc
    obtain ⟨⟨i,hi⟩,hm⟩ := hs st hst k hk
    obtain ⟨j,hj⟩ := hm c hc
    rw [hi,hj,rowEval_basis,rowEval_basis]
    have eq : β j = β i ↔ α j = α i := by simp only [le_antisymm_iff,← not_lt,ord]
    exact eq.mpr (by simpa only [hi,hj,rowEval_basis] using htie k hk c hc)
  · rw [gainValues,increasingFrom_iff]
    rw [gainValues,increasingFrom_iff] at hinc
    constructor
    · intro x hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      obtain ⟨i,hi⟩ := (hs st hst k hk).1
      rw [hi,rowEval_basis]
      exact pos i
    · rw [List.pairwise_map]
      rw [List.pairwise_map] at hinc
      apply List.Pairwise.imp_of_mem _ hinc.2
      intro a b ha hb hab
      obtain ⟨i,hi⟩ := (hs st hst a ha).1
      obtain ⟨j,hj⟩ := (hs st hst b hb).1
      rw [hi,hj,rowEval_basis,rowEval_basis] at hab ⊢
      exact (ord i j).mpr hab


private noncomputable def limit (β : Row n ℝ) (st : Star n ℝ) :=
  match st.knots with
  | a::b::_ => (rowEval b.rep β-rowEval a.rep β)/(b.threshold-a.threshold)*a.threshold
  | _ => 0

theorem freeOne (D : Data n ℝ) (α : Row n ℝ) (ho : orderedThresholds D)
    (hs : SingletonRows D) (ha : base D α) : ∃ g, freeAt D 1 g := by
  classical
  obtain ⟨δ,hδ,hw⟩ := finite_width_ratio D
  obtain ⟨β,r⟩ := reprofile_gains .plus δ hδ α ha.1
  let S := insert (0:ℝ) (D.stars.map (limit β)).toFinset
  let c := S.max' ⟨0,Finset.mem_insert_self _ _⟩
  have cp : 0 ≤ c := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  let g i := β i+c
  have pos (i) : 0 < g i := add_pos_of_pos_of_nonneg (r.pos _) cp
  have ord (i j) : g i < g j ↔ α i < α j := by simpa [g] using r.order i j
  have gap (i j k) (u : α i < α j) (v : α j < α k) :
      FavorableGap .plus δ (g j-g i) (g k-g j) := by simpa [g] using r.gap i j k u v
  refine ⟨g,reprofile_base pos ord D hs ha,?_⟩
  intro st hst
  have neg : ∀ x ∈ (curvature st g).drop 1, compatibleEntry x .minus := by
    intro x hx
    cases e : st.knots with
    | nil => simp [curvature,e,secantsFrom,differences] at hx
    | cons a ks =>
      cases ks with
      | nil => simp [curvature,e,secantsFrom,differences] at hx
      | cons b rest =>
        have t := ho st hst
        have v := (ha.2 st hst).2
        rw [gainValues,e] at v
        rw [e] at t
        simp only [curvature,e,secantsFrom,differences,List.drop_succ_cons,List.drop_zero,
          List.mem_cons] at hx
        rcases hx with rfl|h
        · have bound : limit β st ≤ c := Finset.le_max' _ _
            (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨st,hst,rfl⟩)))
          obtain ⟨i,hi⟩ := (hs st hst a (by simp [e])).1
          obtain ⟨j,hj⟩ := (hs st hst b (by simp [e])).1
          apply sub_nonpos.mpr
          apply (le_div_iff₀ (sub_pos.mpr t.1)).mpr
          simp [limit,e,hi,hj,rowEval_basis,g] at bound ⊢
          linarith [r.pos i]
        exact reprofile_star_tail ord gap st (fun k hk => (hs st hst k hk).1) (hw st hst)
          a b rest (by simp [e]) (by simp [e]) (by intro k hk; simp [e,hk]) t.2 v.2 x h
  cases eq : curvature st g with
  | nil => exact ⟨.plus,reversal_nil _ _⟩
  | cons a l =>
    simp only [eq,List.drop_succ_cons,List.drop_zero] at neg
    rcases le_total 0 a with p|p
    · refine ⟨.plus,one_switch_of_tail _ _ ?_ ?_⟩
      · intro x e
        simp at e
        exact e ▸ p
      intro x h
      exact neg x (List.mem_of_mem_drop h)
    · refine ⟨.minus,reversal_mono (Nat.zero_le _) ((reversal_zero_iff _ _).mpr ?_)⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact p
      exact neg x h

theorem singletonFree (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (α : Row n ℝ) (h : base (singletonData E a ha) α) :
    ∃ g, freeAt (singletonData E a ha) 1 g :=
  freeOne _ α (normalizedBundleData_ordered _) (singletonData_singletonRows E a ha) h
end MSS.Five
#check MSS.Five.singletonFree
#print axioms MSS.Five.singletonFree
