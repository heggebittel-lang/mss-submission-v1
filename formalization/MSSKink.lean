import MSSUnitCount
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace MSS.PL
open Filter Set Utility
open scoped Topology
noncomputable section

def Initial (f : ℝ → ℝ) (k : ℝ) :=
  ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 ≤ t → t ≤ b → f t = k*t

theorem rightSlope {f : ℝ → ℝ} {k : ℝ} (h : Initial f k) :
    HasDerivWithinAt f k (Ici 0) 0 := by
  obtain ⟨b,p,e⟩ := h
  have a : HasDerivAt (fun t : ℝ => k*t) k 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul k
  apply a.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with t l u
    exact e t l (le_of_lt u)
  exact e 0 le_rfl p.le

theorem calibrated {x d ρ : ℝ} (hx : 0 < x) (hd : 0 < d) (hp : 0 < ρ)
    {L : ℝ → ℝ} (loss : Loss L) (init : Initial L d) :
    ∃ u : ℝ → ℝ, Continuous u ∧ StrictMono u ∧ u 0 = 0 ∧ u 1 = x ∧
      (∀ t : ℝ, 0 ≤ t → u (-t) = -L t) ∧
      HasDerivWithinAt L d (Ici 0) 0 ∧ HasDerivWithinAt u (d/ρ) (Ici 0) 0 ∧
      d/(d/ρ) = ρ ∧ (ρ = 1 → HasDerivAt u d 0) := by
  let k := d/ρ
  have kp := div_pos hd hp
  let b := min (1/2 : ℝ) (x/(2*k))
  have bp : 0 < b := lt_min (by norm_num) (div_pos hx (by unfold k; positivity))
  have bl : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have bx : k*b < x := by
    have q : b*(2*k) ≤ x := (le_div_iff₀ (by unfold k; positivity : 0 < 2*k)).mp (min_le_right _ _)
    linarith
  let m := (x-k*b)/(1-b)
  have mp : 0 < m := div_pos (sub_pos.mpr bx) (sub_pos.mpr bl)
  let G := spliceAt b (fun t => k*t) (affinePiece b (k*b) m)
  have eq : k*b = affinePiece b (k*b) m b := by simp [affinePiece]
  have gc : Continuous G := spliceAt_continuous _ _ _ (by fun_prop) (affinePiece_continuous _ _ _) eq
  have gs : StrictMono G := spliceAt_strictMono _ _ _ (fun _ _ h => mul_lt_mul_of_pos_left h kp)
    (affinePiece_strictMono _ _ _ mp) eq
  have gz : G 0 = 0 := by simp [G,spliceAt,bp.le]
  have go : G 1 = x := by
    simp only [G,spliceAt,if_neg bl.not_ge]
    exact affinePiece_right _ _ _ _ bl
  obtain ⟨c,s,z,_,neg⟩ := component_spec hx loss
  let u := spliceAt 0 (component x L) G
  have un (t : ℝ) (p : 0 ≤ t) : u (-t) = -L t := by simp [u,spliceAt,neg_nonpos.mpr p,neg t p]
  have ui : ∀ t : ℝ, 0 ≤ t → t ≤ b → u t = k*t := by
    intro t l h
    rcases l.eq_or_lt with rfl|gt
    · simp [u,spliceAt,z]
    simp [u,spliceAt,gt.not_ge,G,h]
  refine ⟨u,spliceAt_continuous _ _ _ c gc (z.trans gz.symm),
    spliceAt_strictMono _ _ _ s gs (z.trans gz.symm),by simpa using ui 0 le_rfl bp.le,
    by simpa [u,spliceAt,not_le.mpr (zero_lt_one : (0:ℝ) < 1)] using go,un,rightSlope init,rightSlope ⟨b,bp,ui⟩,by field_simp,?_⟩
  intro one
  obtain ⟨a,ap,li⟩ := init
  have r : HasDerivAt (fun t : ℝ => d*t) d 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul d
  apply r.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr ap),gt_mem_nhds bp] with t l h
  change -a < t at l
  change t < b at h
  rcases le_total 0 t with p|p
  · simpa [k,one] using ui t p h.le
  have e := un (-t) (by linarith)
  rw [neg_neg,li (-t) (by linarith) (by linarith)] at e
  linarith

theorem initialLoss {σ : ℝ} {ps : List (ℝ × ℝ)} (h : Test σ ps) :
    ∃ L d, Loss L ∧ Fits L ps ∧ ConvexOn ℝ (Ici 0) (fun t => σ * L t) ∧ 0 < d ∧ Initial L d := by
  have p : 0 < start 0 0 ps := by
    cases ps with
    | nil => exact zero_lt_one
    | cons z _ => exact div_pos (sub_pos.mpr h.1.2.1) (sub_pos.mpr h.1.1)
  obtain ⟨c,m,z,v⟩ := interpolate_spec _ _ _ _ p h.1
  refine ⟨_,_,⟨c.continuousOn,m.strictMonoOn _,z,unbounded _ _ _ _ p h.1⟩,v,
    (envelope _ _ _ _ _ h.1 h.2).1.subset (subset_univ _) (convex_Ici _),p,?_⟩
  cases ps with
  | nil => exact ⟨1,zero_lt_one,by simp [interpolate,affinePiece]⟩
  | cons q _ =>
    refine ⟨q.1,h.1.1,?_⟩
    intro t _ l
    simp [interpolate,start,spliceAt,l,affinePiece]

theorem arbitraryKinks {ι : Type} [Fintype ι] [DecidableEq ι] (D : Report ι)
    (W : Finset ι → ℝ) (σ : ι → ℝ) (add : Gain 1 W) (fit : FiniteFit D W σ) :
    ∃ L, ∃ d : ι → ℝ, CurveFit D W σ L ∧ (∀ j, 0 < d j) ∧
    ∀ ρ : ι → ℝ, (∀ j, 0 < ρ j) → ∃ u : ι → ℝ → ℝ,
    (∀ j, Continuous (u j) ∧ StrictMono (u j) ∧ u j 0 = 0 ∧ u j 1 = W {j} ∧
      (∀ t : ℝ, 0 ≤ t → u j (-t) = -L j t) ∧
      HasDerivWithinAt (L j) (d j) (Ici 0) 0 ∧ HasDerivWithinAt (u j) (d j/ρ j) (Ici 0) 0 ∧
      d j/(d j/ρ j) = ρ j ∧ (ρ j = 1 → HasDerivAt (u j) (d j) 0)) ∧
    ∀ S j, j ∉ S → ∀ t : ℝ, 0 ≤ t → (∑ i, u i (trade S j t i)) = W S - L j t := by
  obtain ⟨Y,h,k⟩ := fit
  choose L d l f c dp ini using fun j => initialLoss (k j)
  refine ⟨L,d,⟨fun j => ⟨l j,c j⟩,?_⟩,dp,?_⟩
  · intro j S t e
    exact (f j (t,Y j t) (List.mem_map.mpr ⟨t,(D.cover j t).mpr ⟨S,e⟩,rfl⟩)).trans (h j S t e)
  intro ρ p
  obtain ⟨x,xp,w⟩ := (additive_iff W).mp add
  choose u spec using fun j => calibrated (xp j) (dp j) (p j) (l j) (ini j)
  refine ⟨u,fun j => ?_,?_⟩
  · rw [w,Finset.sum_singleton]
    exact spec j
  intro S j hj t ht
  have e (i : ι) : u i (trade S j t i) =
      (if i ∈ S then x i else 0) - (if i = j then L j t else 0) := by
    by_cases ij : i = j
    · subst i
      simpa [trade,hj] using (spec j).2.2.2.2.1 t ht
    by_cases hi : i ∈ S
    · simpa [trade,hi,ij] using (spec i).2.2.2.1
    simpa [trade,hi,ij] using (spec i).2.2.1
  simp only [e,Finset.sum_sub_distrib]
  rw [← Finset.sum_filter]
  simp [w,Finset.sum_ite_eq']
end
end MSS.PL
#check MSS.PL.arbitraryKinks
#print axioms MSS.PL.arbitraryKinks
#check MSS.PL.calibrated
#print axioms MSS.PL.calibrated
