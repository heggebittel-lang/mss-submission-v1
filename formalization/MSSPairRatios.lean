import MSSNormalization

/-! A single interaction between A and C realizes each admissible ratio.
The normalized valuation is a capacity and its expansion has no terms
of order three or higher. -/
namespace MSS.PL.Four
open Set
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι] (F : Four ι) (t : Times4)
variable {W : Finset ι → ℝ} {ρ γ : ℝ}

def OnePair (W : Finset ι → ℝ) :=
  ∃ d ≥ (0:ℝ), ∀ S, W S = (∑ i ∈ S, W {i}) - if F.A ∈ S ∧ F.C ∈ S then d else 0

def PairRatios (γ : ℝ) : Set ℝ :=
  {ρ | ∃ W, Gain γ W ∧ W Finset.univ = 1 ∧ F.OnePair W ∧
      Realized (F.data t) W (fun _ => -1) ∧ Marg W F.A {F.B,F.C} = ρ * W {F.A}}

theorem normalizePair (g : Gain γ W) (a : F.OnePair W)
    (h : Realized (F.data t) W (fun _ => -1))
    (e : Marg W F.A {F.B,F.C} = ρ * W {F.A}) : ρ ∈ F.PairRatios t γ := by
  have u : 0 < W {F.A} := by simpa [Marg,g.zero] using g.pos F.A ∅ (by simp)
  have v := u.trans_le (Adjust.mono g (Finset.subset_univ _))
  let k := (W Finset.univ)⁻¹
  have p : 0 < k := inv_pos.mpr v
  refine ⟨fun S => k * W S,Interval.rescale γ g p,inv_mul_cancel₀ v.ne',?_,h.scale p,?_⟩
  · obtain ⟨d,q,r⟩ := a
    refine ⟨k*d,mul_nonneg p.le q,fun S => ?_⟩
    change k * W S = (∑ i ∈ S, k * W {i}) - _
    rw [r S,mul_sub,Finset.mul_sum]
    split <;> simp
  · change k * W (insert F.A {F.B,F.C}) - k * W {F.B,F.C} = ρ * (k * W {F.A})
    rw [← mul_sub,← Marg,e,mul_left_comm]

omit [Fintype ι] in
theorem offerPair {r y : ℝ} (q p : ℝ) (h : y ≤ r) :
    F.OnePair (offer F.A F.B F.C q p r y) := by
  refine ⟨r-y,sub_nonneg.mpr h,fun S => ?_⟩
  have one (i) : offer F.A F.B F.C q p r y {i} = weight F.A F.B F.C i q p r y := by
    have v : ¬(F.A = i ∧ F.C = i) := fun a => F.t.ac (a.1.trans a.2.symm)
    simp [offer,v]
  simp only [one]
  rfl

theorem pairRatios (hu : γ ≤ 1) :
    F.PairRatios t γ = F.RatioSet t γ := by
  ext ρ
  constructor
  · rintro ⟨W,g,_,_,u,e⟩
    exact ⟨W,g,u,e⟩
  rw [F.ratios t hu]
  rintro ⟨hr,hr1,hl,he⟩
  let q := t.b-t.a
  let p := t.c-t.b
  let v := t.d-t.c
  have hq : 0 < q := sub_pos.mpr t.ab
  have hp : 0 < p := sub_pos.mpr t.bc
  have hv : 0 < v := sub_pos.mpr t.cd
  obtain ⟨y,h1,h2⟩ := exists_between (max_lt ((lt_div_iff₀ t.ha).mp he)
    (show q-v < q by linarith))
  obtain ⟨hy,hv'⟩ := max_lt_iff.mp h1
  let r := y / ρ
  have eq : ρ * r = y := mul_div_cancel₀ _ hr.ne'
  have ar : t.a < r := (lt_div_iff₀ hr).mpr (by linarith)
  have rp := t.ha.trans ar
  have gr : γ*r ≤ y := (mul_le_mul_of_nonneg_right hl rp.le).trans_eq eq
  have pair : Pair γ q p r y := by
    refine ⟨rp,(mul_pos hr t.ha).trans hy,by nlinarith,h2,gr,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ q+p-y by unfold q at *; linarith)]
  have g := offer_gain F.t hq hp hu pair
  obtain ⟨a,b,c,d⟩ := levels F.t q p r y
  refine F.normalizePair t g (F.offerPair q p pair.2.2.1) ((F.realized t g _).mpr ?_) ?_
  · unfold Ordered Secants MonotoneAt
    rw [a,b,c,d,add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left]
    change (0 < r ∧ r < r+q ∧ r+q < r+q+p ∧ r+q+p < r+q+p+(q-y)) ∧
      -1 * (r/t.a) ≤ -1 * (q/q) ∧ -1 * (q/q) ≤ -1 * (p/p) ∧
      -1 * (p/p) ≤ -1 * ((q-y)/v)
    rw [div_self hq.ne',div_self hp.ne']
    simp only [neg_one_mul,neg_le_neg_iff,le_refl,true_and]
    exact ⟨⟨rp,by linarith,by linarith,by unfold q at *; linarith⟩,
      (one_le_div t.ha).mpr ar.le,(div_le_one hv).mpr (by unfold q at *; linarith)⟩
  · rw [a,eq]
    simp [Marg,offer,Finset.sum_insert (show F.A ∉ ({F.B,F.C} : Finset ι) by simp [F.t.ab,F.t.ac]),
      F.t.ab,F.t.ac,weight]

theorem normalizedRange (hu : γ ≤ 1) :
    F.PairRatios t γ = {ρ | 0 < ρ ∧ ρ ≤ 1 ∧ γ ≤ ρ ∧ ρ < (t.b-t.a)/t.a} :=
  (F.pairRatios t hu).trans (F.ratios t hu)

end
end MSS.PL.Four
#check MSS.PL.Four.normalizePair
#print axioms MSS.PL.Four.normalizePair
#check MSS.PL.Four.pairRatios
#print axioms MSS.PL.Four.pairRatios
#check MSS.PL.Four.normalizedRange
#print axioms MSS.PL.Four.normalizedRange
