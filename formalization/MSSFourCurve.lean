import MSSReportGrid
import MSSBundleOrder
import MSSUnitExact
import MSSTurnDesign

namespace MSS.Variation
open PL
noncomputable section

theorem plateauTurns (x y z : ℝ) : ν [x,y,y,z] ≤ 1 := by
  simp only [ν,signs,steps,edge,lt_self_iff_false,if_false]
  split_ifs <;> simp [count,cost]

theorem fourCurve {ι : Type} [DecidableEq ι] {A B C : ι} {γ a q p v : ℝ}
    (t : Trio A B C) (ha : 0 < a) (hq : 0 < q) (hp : 0 < p)
    (hv : 0 < v) (hg : 0 ≤ γ) (hu : γ ≤ 1) :
    ∃ (W : Finset ι → ℝ) (L : ℝ → ℝ), Gain γ W ∧ Loss L ∧
      L a = W {A} ∧ L (a+q) = W {A,B} ∧ L (a+q+p) = W {A,C} ∧
      L (a+q+p+v) = W {B,C} ∧ (∀ s, Grid 0 s → ν (slopes L 0 s) ≤ 1) ∧
      (q ≤ min (γ*a) v → MaxTurns L 1) := by
  obtain ⟨W,g,x,y,z,u,r⟩ := (four t ha hq hp hv hg hu).2.2
  let ps := [(a,W {A}),(a+q,W {A,B}),(a+q+p,W {A,C}),(a+q+p+v,W {B,C})]
  have h : strictPoints 0 0 ps :=
    ⟨ha,x,by linarith,y,by linarith,z,by linarith,u,trivial⟩
  let L := interpolate 0 0 1 ps
  obtain ⟨c,m,o,f⟩ := interpolate_spec 0 0 1 ps zero_lt_one h
  have f₁ : L a = W {A} := f (a,_) (by simp [ps])
  have f₂ : L (a+q) = W {A,B} := f (a+q,_) (by simp [ps])
  have f₃ : L (a+q+p) = W {A,C} := f (a+q+p,_) (by simp [ps])
  have f₄ : L (a+q+p+v) = W {B,C} := f (a+q+p+v,_) (by simp [ps])
  have f₀ : L 0 = 0 := o
  unfold Plateau at r
  have obs : slopes L 0 (ps.map Prod.fst) =
      [W {A}/a,(W {A,B}-W {A})/q,(W {A,B}-W {A})/q,(W {B,C}-W {A,C})/v] := by
    simp [ps,slopes,secant,f₀,f₁,f₂,f₃,f₄,r]
  have cap : MaxTurns L (ν (slopes L 0 (ps.map Prod.fst))) := exactTurns 1 ps zero_lt_one h
  rw [obs] at cap
  refine ⟨W,L,g,⟨c.continuousOn,m.strictMonoOn _,o,unbounded _ _ _ _ zero_lt_one h⟩,
    f₁,f₂,f₃,f₄,fun s l => (cap.1 s l).trans (plateauTurns _ _ _),?_⟩
  intro reject
  obtain ⟨l,k⟩ := forced_peak t ha hq hv (le_min_iff.mp reject).1 (le_min_iff.mp reject).2 g u
  have e : ν [W {A}/a,(W {A,B}-W {A})/q,(W {A,B}-W {A})/q,(W {B,C}-W {A,C})/v] = 1 := by
    simp [ν,signs,steps,edge,l,k,k.not_gt,count,cost]
  rw [e] at cap
  exact cap
end
end MSS.Variation
#check MSS.Variation.fourCurve
#print axioms MSS.Variation.fourCurve
