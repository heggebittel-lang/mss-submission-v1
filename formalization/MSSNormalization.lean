import MSSInterval
import MSSRawFour

/-! Scaling in the homogeneous exact test. One factor applies to every
gift value, loss and utility, including rows with tied observations. -/
namespace MSS.PL
open Set Utility
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : Report ι} {W : Finset ι → ℝ} {σ : ι → ℝ} {γ : ℝ}

omit [Fintype ι] in
theorem Realized.scale (h : Realized D W σ) {r : ℝ} (hr : 0 < r) :
    Realized D (fun S => r * W S) σ := by
  obtain ⟨L,u,a,c,m,z,v,e⟩ := h
  refine ⟨fun j t => r * L j t,fun x => r * u x,?_,continuous_const.mul c,
    fun _ _ q => mul_lt_mul_of_pos_left (m q) hr,by simp [z],?_,?_⟩
  · intro j
    refine ⟨Interval.scaleLoss (a j).1 hr,?_⟩
    have eq : (fun t => σ j * (r * L j t)) = r • (fun t => σ j * L j t) := by
      funext t
      exact mul_left_comm _ _ _
    rw [eq]
    exact (a j).2.smul hr.le
  · intro S j n t p
    simp only [v S j n t p,mul_sub]
  intro j S t g
  simp only [e j S t g,mul_zero]

omit [DecidableEq ι] in
theorem separateValues (W : Finset ι → ℝ) :
    ∃ r > (0:ℝ), ∀ S T, W S < W T → 1 ≤ r * W T - r * W S := by
  classical
  let gaps := (Finset.univ : Finset (Finset ι × Finset ι)).image fun z => W z.2 - W z.1
  let pos := insert (1:ℝ) (gaps.filter fun v => 0 < v)
  obtain ⟨b,hb,k⟩ := Finset.exists_min_image pos id (Finset.insert_nonempty _ _)
  have p : 0 < b := by
    rcases Finset.mem_insert.mp hb with rfl|t
    · norm_num
    exact (Finset.mem_filter.mp t).2
  refine ⟨b⁻¹,inv_pos.mpr p,?_⟩
  intro S T ht
  have q : b ≤ W T - W S := k _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(S,T),Finset.mem_univ _,rfl⟩,sub_pos.mpr ht⟩))
  rw [← mul_sub,inv_mul_eq_div]
  exact (one_le_div p).mpr q

def UnitRows (D : Report ι) (W : Finset ι → ℝ) :=
  (∀ i, 1 ≤ W {i}) ∧
  (∀ j S t, D.asks j S t → 1 ≤ W S) ∧
  ∀ j S T t u, D.asks j S t → D.asks j T u → t < u → 1 ≤ W T - W S

theorem scaleTest (h : FiniteFit D W σ) (g : Gain γ W) :
    ∃ r > (0:ℝ), let V := fun S => r * W S
      Gain γ V ∧ FiniteFit D V σ ∧ Realized D V σ ∧ UnitRows D V := by
  obtain ⟨r,p,e⟩ := separateValues W
  have a := (full D σ (fun i S n => sub_pos.mp (g.pos i S n)) g.zero).mp h
  have b := a.scale p
  have f := Interval.rescale γ g p
  refine ⟨r,p,f,(full D σ (fun i S n => sub_pos.mp (f.pos i S n)) f.zero).mpr b,b,?_⟩
  have singleton (i) : 1 ≤ r * W {i} := by
    have pos : W ∅ < W {i} := sub_pos.mp (g.pos i ∅ (by simp))
    simpa [g.zero] using e _ _ pos
  refine ⟨singleton,?_,?_⟩
  · intro j S t u
    obtain ⟨i,hi⟩ := (D.legal _ _ _ u).1
    exact (singleton i).trans (mul_le_mul_of_nonneg_left
      (Adjust.mono g (Finset.singleton_subset_iff.mpr hi)) p.le)
  intro j S T t u x y lt
  obtain ⟨L,l,v⟩ := (shared D W σ).mp h
  apply e
  rw [← v j _ _ x,← v j _ _ y]
  exact (l j).1.2.1 (D.legal _ _ _ x).2.2.le (D.legal _ _ _ y).2.2.le lt

theorem unitRows_iff :
    (∃ V, Gain γ V ∧ FiniteFit D V σ ∧ UnitRows D V) ↔
      ∃ W, Gain γ W ∧ Realized D W σ := by
  constructor
  · rintro ⟨W,g,h,_⟩
    exact ⟨W,g,(full D σ (fun i S n => sub_pos.mp (g.pos i S n)) g.zero).mp h⟩
  rintro ⟨W,g,h⟩
  obtain ⟨_,_,f,k,_,t⟩ := scaleTest
    ((full D σ (fun i S n => sub_pos.mp (g.pos i S n)) g.zero).mpr h) g
  exact ⟨_,f,k,t⟩

end
end MSS.PL
#check MSS.PL.Realized.scale
#print axioms MSS.PL.Realized.scale
#check MSS.PL.scaleTest
#print axioms MSS.PL.scaleTest
#check MSS.PL.unitRows_iff
#print axioms MSS.PL.unitRows_iff
