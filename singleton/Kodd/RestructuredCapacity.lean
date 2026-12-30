import Kodd.AffineData
import Kodd.TerminalEarlyExit
import Kodd.OrderedGains
import Mathlib.Algebra.Order.Field.Basic

set_option autoImplicit false

namespace Kodd.Restructured

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {n : ℕ}

/-- Appendix C.1 tests the current smoothing value, including equality. -/
noncomputable def capacityUpdate (τ : Ori) (A w : F) : F := by
  classical
  exact if directionNonnegative τ (w-A) then w else A

omit [IsStrictOrderedRing F] in
theorem capacityUpdate_closed (τ : Ori) (A : F) : capacityUpdate τ A A = A := by
  simp [capacityUpdate]

omit [IsStrictOrderedRing F] in
theorem capacityUpdate_smooth (τ : Ori) {A w : F}
    (h : directionNonnegative τ (w-A)) : capacityUpdate τ A w = w := by
  simp only [capacityUpdate,if_pos h]

omit [IsStrictOrderedRing F] in
theorem capacityUpdate_blocked (τ : Ori) {A w : F}
    (h : ¬directionNonnegative τ (w-A)) :
    capacityUpdate τ A w = A ∧ A ≠ w := by
  refine ⟨by simp only [capacityUpdate,if_neg h],?_⟩
  intro he
  apply h
  rw [he,sub_self]
  cases τ <;> exact le_rfl

structure CapacityStep (τ : Ori) (x A w y : F) : Prop where
  between : min x w ≤ y ∧ y ≤ max x w
  movement : directionNonnegative τ (x-y)
  bound : directionNonnegative τ (y-A)
  branch : (directionNonnegative τ (w-A) ∧ y = w) ∨
    (¬directionNonnegative τ (w-A) ∧ y = A ∧ y ≠ w)

theorem capacity_step (τ : Ori) (x A w : F)
    (hm : directionNonnegative τ (x-w)) (hb : directionNonnegative τ (x-A)) :
    CapacityStep τ x A w (capacityUpdate τ A w) := by
  classical
  by_cases hs : directionNonnegative τ (w-A)
  · rw [capacityUpdate_smooth τ hs]
    exact ⟨⟨min_le_right _ _,le_max_right _ _⟩,hm,hs,Or.inl ⟨hs,rfl⟩⟩
  · obtain ⟨hy,hn⟩ := capacityUpdate_blocked τ hs
    rw [hy]
    refine ⟨?_,hb,?_,Or.inr ⟨hs,rfl,hn⟩⟩
    · cases τ with
      | plus =>
        have hwA : w < A := lt_of_not_ge (fun h => hs (sub_nonneg.mpr h))
        exact ⟨(min_le_right _ _).trans hwA.le,(sub_nonneg.mp hb).trans (le_max_left _ _)⟩
      | minus =>
        have hAw : A < w := lt_of_not_ge (fun h => hs (sub_nonpos.mpr h))
        exact ⟨(min_le_left _ _).trans (sub_nonpos.mp hb),hAw.le.trans (le_max_right _ _)⟩
    · rw [sub_self]
      cases τ <;> exact le_rfl

omit [IsStrictOrderedRing F] in
theorem CapacityStep.strict_left {τ : Ori} {x A w y l : F}
    (step : CapacityStep τ x A w y) (hx : l < x) (hw : l < w) : l < y :=
  (lt_min hx hw).trans_le step.between.1

omit [IsStrictOrderedRing F] in
theorem CapacityStep.strict_right {τ : Ori} {x A w y r : F}
    (step : CapacityStep τ x A w y) (hx : x < r) (hw : w < r) : y < r :=
  step.between.2.trans_lt (max_lt hx hw)

theorem signed_secant_iff (τ : Ori) {x A b : F} (hb : 0 < b) :
    directionNonnegative τ (x/b-A) ↔ directionNonnegative τ (x-b*A) := by
  cases τ
  · change 0 ≤ x/b-A ↔ 0 ≤ x-b*A
    rw [sub_nonneg,sub_nonneg,le_div_iff₀ hb,mul_comm A]
  · change x/b-A ≤ 0 ↔ x-b*A ≤ 0
    rw [sub_nonpos,sub_nonpos,div_le_iff₀ hb,mul_comm A]

theorem capacity_internal_step (τ : Ori) {l x r A h k : F} (hl : l < x) (hr : x < r)
    (hh : 0 < h) (hk : 0 < k)
    (hm : directionNonnegative τ (x-chordMean l r h k))
    (hb : directionNonnegative τ (x-A)) :
    let w := chordMean l r h k
    let y := capacityUpdate τ A w
    l < y ∧ y < r ∧ directionNonnegative τ (x-y) ∧ directionNonnegative τ (y-A) ∧
      ((y = w ∧ (r-y)/k-(y-l)/h = 0) ∨ (y = A ∧ y ≠ w)) := by
  intro w y
  have step : CapacityStep τ x A w y := capacity_step τ x A w hm hb
  have hw := chordMean_between l r h k (hl.trans hr) hh hk
  refine ⟨step.strict_left hl hw.1,step.strict_right hr hw.2,step.movement,step.bound,?_⟩
  rcases step.branch with ⟨_,hy⟩ | ⟨_,hy,hn⟩
  · exact Or.inl ⟨hy,by rw [hy]; exact chordMean_zero_curvature l r h k hh hk⟩
  · exact Or.inr ⟨hy,hn⟩

theorem capacity_terminal_step (τ : Ori) {a b x A h k : F} (hab : a < b) (hbx : b < x)
    (hh : 0 < h) (hk : 0 < k)
    (hm : directionNonnegative τ (x-terminalMean a b h k))
    (hb : directionNonnegative τ (x-A)) :
    let w := terminalMean a b h k
    let y := capacityUpdate τ A w
    b < y ∧ directionNonnegative τ (x-y) ∧ directionNonnegative τ (y-A) ∧
      ((y = w ∧ (y-b)/k-(b-a)/h = 0) ∨ (y = A ∧ y ≠ w)) := by
  intro w y
  have step : CapacityStep τ x A w y := capacity_step τ x A w hm hb
  refine ⟨step.strict_left hbx (terminalMean_above a b h k hab hh hk),step.movement,step.bound,?_⟩
  rcases step.branch with ⟨_,hy⟩ | ⟨_,hy,hn⟩
  · exact Or.inl ⟨hy,by rw [hy]; exact terminalMean_zero_curvature a b h k hh hk⟩
  · exact Or.inr ⟨hy,hn⟩

/-- In depth three the predecessor in the terminal formula is the current
    first gain. The two later nodes and their threshold gaps are the anchors. -/
theorem terminal_depth_three_recalculation (b₁ b₂ b₃ x₁ x₂ δ : F) :
    terminalMean (x₁+δ) x₂ (b₂-b₁) (b₃-b₂) -
      terminalMean x₁ x₂ (b₂-b₁) (b₃-b₂) = -((b₃-b₂)/(b₂-b₁))*δ :=
  terminalMean_update x₁ x₂ (b₂-b₁) (b₃-b₂) δ

/-- The focal head and the first physical external inequality use the same
    gain units after dividing the latter by the first threshold. -/
theorem short_star_first_capacity (st : Star n F) (α : Row n F) (τ : Ori) (K : ℕ)
    (f : Knot n F) (fs : List (Knot n F)) (hk : st.knots = f::fs)
    (hp : 0 < f.threshold) (hK : fs.length ≤ K) :
    reversalAtMost τ K (curvature st α) ↔
      directionNonnegative τ (rowEval f.rep α-f.threshold*α st.target) := by
  simp only [curvature,hk,secantsFrom,differences,sub_zero]
  have hlen : (differences (rowEval f.rep α/f.threshold)
      (secantsFrom α f.threshold (rowEval f.rep α) fs)).length = fs.length := by
    have h := curvature_length st α
    simp only [curvature,hk,secantsFrom,differences,sub_zero,List.length_cons] at h
    exact Nat.succ.inj h
  rw [saturated_cons _ _ _ _ (hlen ▸ hK)]
  cases τ with
  | plus =>
    change (0 ≤ _ - _ ↔ 0 ≤ _ - _)
    rw [sub_nonneg,sub_nonneg,le_div_iff₀ hp,mul_comm (α st.target)]
  | minus =>
    change (_ - _ ≤ 0 ↔ _ - _ ≤ 0)
    rw [sub_nonpos,sub_nonpos,div_le_iff₀ hp,mul_comm (α st.target)]

omit [IsStrictOrderedRing F] in
theorem short_star_zero_first (st : Star n F) (α : Row n F) (f : Knot n F)
    (fs : List (Knot n F)) (hk : st.knots = f::fs) (hp : 0 < f.threshold)
    (he : rowEval f.rep α = f.threshold*α st.target) :
    zeroHead (curvature st α) := by
  refine Or.inr ⟨differences (rowEval f.rep α/f.threshold)
    (secantsFrom α f.threshold (rowEval f.rep α) fs),?_⟩
  simp only [curvature,hk,secantsFrom,sub_zero,differences,List.cons.injEq,and_true]
  rw [he,mul_div_cancel_left₀ _ hp.ne',sub_self]

/-- At a tie the coordinates are assigned together, along one segment. -/
def setGroup (α : Row n F) (ids : Finset (Fin n)) (y : F) : Row n F :=
  fun i => if i ∈ ids then y else α i

theorem base_on_affine_segment (D : Data n F) (α β : Row n F) (t : F)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (ha : base D α) (hb : base D β) :
    base D (affineGains t α β) := by
  refine ⟨fun i => affineAt_positive t (α i) (β i) ht ht₁ (ha.1 i) (hb.1 i),?_⟩
  intro st hs
  refine ⟨affineGains_ties st t α β (ha.2 st hs).1 (hb.2 st hs).1,?_⟩
  simpa only [affineAt,mul_zero,add_zero,gainValues] using
    increasingFrom_affineGains t α β 0 0 st.knots ht ht₁ (ha.2 st hs).2 (hb.2 st hs).2

theorem setGroup_base_between (D : Data n F) (α : Row n F) (ids : Finset (Fin n))
    {x w y : F} (hx : ∀ i ∈ ids, α i = x) (ha : base D α) (hw : base D (setGroup α ids w))
    (hy : min x w ≤ y ∧ y ≤ max x w) : base D (setGroup α ids y) := by
  classical
  by_cases he : w = x
  · rw [he,min_self,max_self] at hy
    have hye : y = x := hy.2.antisymm hy.1
    have hr : setGroup α ids y = α := by
      funext i
      by_cases hi : i ∈ ids
      · simp [setGroup,hi,hx i hi,hye]
      · simp [setGroup,hi]
    rw [hr]
    exact ha
  · let t := (y-x)/(w-x)
    have ht : 0 ≤ t ∧ t ≤ 1 := by
      rcases lt_or_gt_of_ne he with h | h
      · have hd : w-x < 0 := sub_neg.mpr h
        rw [min_eq_right h.le,max_eq_left h.le] at hy
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hy.2) hd.le,
          (div_le_iff_of_neg hd).mpr (by linarith [hy.1])⟩
      · have hd : 0 < w-x := sub_pos.mpr h
        rw [min_eq_left h.le,max_eq_right h.le] at hy
        exact ⟨div_nonneg (sub_nonneg.mpr hy.1) hd.le,(div_le_iff₀ hd).mpr (by linarith [hy.2])⟩
    have hr : affineGains t α (setGroup α ids w) = setGroup α ids y := by
      funext i
      by_cases hi : i ∈ ids
      · simp only [affineGains,setGroup,if_pos hi,hx i hi,affineAt,t]
        field_simp [sub_ne_zero.mpr he]
        ring
      · simp only [affineGains,setGroup,if_neg hi,affineAt]
        ring
    rw [← hr]
    exact base_on_affine_segment D α _ t ht.1 ht.2 ha hw

end Kodd.Restructured
