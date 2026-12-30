import MSSTiedTriad

/-! Three-good rows in Sections 5.4 and 6.3. -/
namespace MSS.Three
open PL Set
noncomputable section
variable {a b c x y z p v γ : ℝ}

theorem threeSlopes (ha : 0 < a) (ab : a < b) (bc : b < c)
    {L : ℝ → ℝ} (h : Good True L) (u : L a = x) (w : L b = y) (r : L c = z) :
    Mono3 (x/a) ((y-x)/(b-a)) ((z-y)/(c-b)) := by
  subst x y z
  rcases h.2 trivial with g|g
  · exact .inl ⟨by simpa [h.1.2.2.1] using g.slope_mono_adjacent (le_refl (0:ℝ)) (ha.trans ab).le ha ab,
      g.slope_mono_adjacent ha.le ((ha.trans ab).trans bc).le ab bc⟩
  exact .inr ⟨g.slope_anti_adjacent ha.le ((ha.trans ab).trans bc).le ab bc,
    by simpa [h.1.2.2.1] using g.slope_anti_adjacent (le_refl (0:ℝ)) (ha.trans ab).le ha ab⟩

private theorem comparisons (ha : 0 < a) (hp : 0 < p) (hx : 0 < x) (y : ℝ) :
    (x/a ≤ (y-x)/p ↔ 1+p/a ≤ y/x) ∧
    ((y-x)/p ≤ x/a ↔ y/x ≤ 1+p/a) := by
  constructor
  · rw [div_le_div_iff₀ ha hp,le_div_iff₀ hx]
    field_simp
    constructor <;> intro h <;> linarith
  rw [div_le_div_iff₀ hp ha,div_le_iff₀ hx]
  field_simp
  constructor <;> intro h <;> linarith

theorem ratioBounds (ha : 0 < a) (hp : 0 < p) (hv : 0 < v) (hx : 0 < x) (y : ℝ) :
    Mono3 (x/a) ((y-x)/p) (x/v) ↔
      1+p/max a v ≤ y/x ∧ y/x ≤ 1+p/min a v := by
  obtain ⟨m,n⟩ := comparisons ha hp hx y
  obtain ⟨s,t⟩ := comparisons hv hp hx y
  rw [Mono3,m,n,s,t]
  rcases le_total a v with h|h
  · rw [max_eq_right h,min_eq_left h]
    have b := div_le_div_of_nonneg_left hp.le ha h
    constructor
    · rintro (⟨i,j⟩|⟨i,j⟩)
      · constructor <;> linarith
      exact ⟨i,j⟩
    exact .inr
  rw [max_eq_left h,min_eq_right h]
  have b := div_le_div_of_nonneg_left hp.le hv h
  constructor
  · rintro (⟨i,j⟩|⟨i,j⟩)
    · exact ⟨i,j⟩
    constructor <;> linarith
  exact .inl

theorem additiveRow (ha : 0 < a) (ab : a < b) (bc : b < c) (hx : 0 < x) (y : ℝ) :
    (∃ L, Good True L ∧ L a = x ∧ L b = y ∧ L c = x+y) ↔
      1+(b-a)/max a (c-b) ≤ y/x ∧ y/x ≤ 1+(b-a)/min a (c-b) := by
  have r := ratioBounds ha (sub_pos.mpr ab) (sub_pos.mpr bc) hx y
  constructor
  · rintro ⟨L,g,u,w,k⟩
    have q := threeSlopes ha ab bc g u w k
    rw [add_sub_cancel_right] at q
    exact r.mp q
  intro h
  have z := div_pos (sub_pos.mpr ab) (lt_max_of_lt_left ha : (0:ℝ) < max a (c-b))
  have e := (one_lt_div hx).mp (show 1 < y/x by linarith [h.1])
  exact triple ha ab bc hx e (lt_add_of_pos_left _ hx)
    (fun _ => by rw [add_sub_cancel_right]; exact r.mpr h)

theorem retentionBounds (ha : 0 < a) (hp : 0 < p) (hv : 0 < v) (hx : 0 < x)
    (lo : γ*x ≤ z) (hi : z ≤ x) (m : Mono3 (x/a) ((y-x)/p) (z/v)) :
    min (1/a) (γ/v) ≤ (y/x-1)/p ∧ (y/x-1)/p ≤ max (1/a) (1/v) := by
  have q : (y/x-1)/p = ((y-x)/p)/x := by field_simp
  have h : 1/a = (x/a)/x := by field_simp
  have g : γ/v = (γ*x/v)/x := by field_simp
  have f : 1/v = (x/v)/x := by field_simp
  rw [q,h,g,f]
  have l := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right lo hv.le) hx.le
  have u := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hi hv.le) hx.le
  rcases m with ⟨b,c⟩|⟨b,c⟩
  · exact ⟨min_le_of_left_le (div_le_div_of_nonneg_right b hx.le),
      le_max_of_le_right ((div_le_div_of_nonneg_right c hx.le).trans u)⟩
  exact ⟨min_le_of_right_le (l.trans (div_le_div_of_nonneg_right b hx.le)),
    le_max_of_le_left (div_le_div_of_nonneg_right c hx.le)⟩

theorem gainBounds {ι : Type} [DecidableEq ι] {W : Finset ι → ℝ} {i k : ι}
    (h : i ≠ k) (g : Gain γ W) (ha : 0 < a) (ab : a < b) (bc : b < c)
    {L : ℝ → ℝ} (l : Good True L) (u : L a = W {i}) (w : L b = W {k})
    (r : L c = W {i,k}) :
    min (1/a) (γ/(c-b)) ≤ (W {k}/W {i}-1)/(b-a) ∧
      (W {k}/W {i}-1)/(b-a) ≤ max (1/a) (1/(c-b)) := by
  have x : 0 < W {i} := by simpa [Marg,g.zero] using g.pos i ∅ (by simp)
  have hi := g.sub i ∅ {k} (by simp) (by simp [h])
  simp only [Marg,g.zero,sub_zero] at hi
  exact retentionBounds ha (sub_pos.mpr ab) (sub_pos.mpr bc) x
    (g.floor i {k} (by simp [h])) hi (threeSlopes ha ab bc l u w r)

end
end MSS.Three
#check MSS.Three.threeSlopes
#print axioms MSS.Three.threeSlopes
#check MSS.Three.ratioBounds
#print axioms MSS.Three.ratioBounds
#check MSS.Three.additiveRow
#print axioms MSS.Three.additiveRow
#check MSS.Three.retentionBounds
#print axioms MSS.Three.retentionBounds
#check MSS.Three.gainBounds
#print axioms MSS.Three.gainBounds
