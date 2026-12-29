import MSSSections
open MeasureTheory Set
namespace MSS.Volume

def robust (γ e T : ℝ) : Set Quad :=
  {p | e < p.1 ∧ 2*e < p.2.1-p.1 ∧ 2*e < p.2.2.1-p.2.1 ∧
    2*e < p.2.2.2-p.2.2.1 ∧ p.2.2.2+e < T ∧
    p.2.1-p.1+2*e ≤ γ*(p.1-e) ∧ p.2.1-p.1+2*e ≤ p.2.2.2-p.2.2.1-2*e}

theorem robustVolume {γ T e : ℝ} (hg : 0 < γ) (he : 0 ≤ e) :
    let H := 2+1/γ
    let L := max (T-(12+4/γ)*e) 0
    volume (robust γ e T) = ENNReal.ofReal (L^4/(24*H)) := by
  intro H L
  have hp : 0 < H := by unfold H; positivity
  have hl : 0 ≤ L := le_max_right _ _
  let f : Quad → Quad := fun p => (p.2.1,p.2.1+(p.1+2*e),p.2.2)
  have mp : MeasurePreserving f volume volume :=
    firstPair ((measurePreserving_prod_add_swap (volume : Measure ℝ) volume).comp
      ((measurePreserving_add_right volume (2*e)).prod (MeasurePreserving.id _)))
  have ms : MeasurableSet (robust γ e T) := by unfold robust; measurability
  rw [← mp.measure_preimage ms.nullMeasurableSet,← Posted.slice hp L]
  have alg (x : ℝ) :
      T-e-(x+6*e)-(x+4*e)-(e+(x+4*e)/γ) = T-(12+4/γ)*e-H*x := by unfold H; ring
  apply bySlices (ms.preimage mp.measurable) (div_nonneg hl hp.le) _ (by fun_prop)
  · intro x hx
    have xp := hx.1
    have hx' : H*x < L := by linarith [(lt_div_iff₀ hp).mp hx.2]
    have hL : L = T-(12+4/γ)*e := max_eq_left (by
      rcases lt_max_iff.mp hx' with h|h
      · exact (mul_pos hp xp).le.trans h.le
      · exact False.elim ((mul_pos hp xp).not_ge h.le))
    have eq : Prod.mk x ⁻¹' (f ⁻¹' robust γ e T) =
        tail3 false (e+(x+4*e)/γ) (x+4*e) (x+6*e) (T-e) := by
      ext y
      simp only [mem_preimage,robust,f,mem_ofPred_eq,tail3,tail2,Bool.false_eq_true,if_false]
      have divp := div_pos (show 0 < x+4*e by linarith) hg
      have iff : e+(x+4*e)/γ ≤ y.1 ↔ x+4*e ≤ (y.1-e)*γ := by
        rw [← div_le_iff₀ hg]; constructor <;> intro <;> linarith
      rw [iff]
      constructor
      · rintro ⟨_,_,a,_,b,c,d⟩
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      · rintro ⟨a,b,c,d⟩
        have := iff.mpr a
        exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
    rw [eq,cube false _ _ _ _ (by linarith [alg x]),alg x,← hL]
    exact ⟨rfl,by have := sub_pos.mpr hx'; positivity⟩
  · intro x hx
    ext y
    simp only [mem_preimage,f,robust,mem_ofPred_eq,notMem_empty,iff_false]
    rintro ⟨_,p,a,_,b,c,d⟩
    have v : (x+4*e)/γ ≤ y.1-e := (div_le_iff₀ hg).mpr (by linarith)
    rcases hx with h|h
    · linarith
    · linarith [(div_le_iff₀ hp).mp h,alg x,show T-(12+4/γ)*e ≤ L from le_max_left _ _]

theorem corollary2 {γ e T : ℝ} (hg : 0 < γ) (he : 0 ≤ e) (ht : 0 < T) :
    (volume (robust γ e T)).toReal / (volume (omegaSet T)).toReal =
      1/(2+1/γ) * (max (1-(12+4/γ)*e/T) 0)^4 := by
  have hp : 0 < 2+1/γ := by positivity
  have r := Posted.robustShare hg ht e
  dsimp only at r
  rw [Posted.slice hp] at r
  rw [robustVolume hg he,denominator ht,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  exact r
variable {ι : Type} [DecidableEq ι] {A B C : ι}

def centers (A B C : ι) (γ e T : ℝ) : Set Quad :=
  {p | ∀ a b c d : ℝ, a ∈ Icc (p.1-e) (p.1+e) → b ∈ Icc (p.2.1-e) (p.2.1+e) →
    c ∈ Icc (p.2.2.1-e) (p.2.2.1+e) → d ∈ Icc (p.2.2.2-e) (p.2.2.2+e) →
    (a,b,c,d) ∈ omegaSet T ∧ Reject A B C γ a b c d}

theorem centers_eq (t : Trio A B C) {γ e T : ℝ} (hg : 0 ≤ γ) (hu : γ ≤ 1) (he : 0 ≤ e) :
    centers A B C γ e T = robust γ e T := by
  ext ⟨a,b,c,d⟩
  simp only [centers,robust,omegaSet,mem_ofPred_eq,mem_Icc]
  constructor
  · intro h
    have l (x : ℝ) : x-e ≤ x-e ∧ x-e ≤ x+e := ⟨le_rfl,by linarith⟩
    have u (x : ℝ) : x-e ≤ x+e ∧ x+e ≤ x+e := ⟨by linarith,le_rfl⟩
    obtain ⟨⟨p,_,q,r,_⟩,f⟩ := h _ _ _ _ (l a) (u b) (u c) (l d)
    obtain ⟨_,j,_,_,k⟩ := (h _ _ _ _ (u a) (l b) (l c) (u d)).1
    have middle := (h _ _ _ _ (l a) (u b) (l c) (u d)).1.2.2.1
    obtain ⟨v,w⟩ := (reject_iff t hg hu p (by linarith) q r).mp f
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨i,j,k,l,m,n,o⟩ x y z w ⟨x1,x2⟩ ⟨y1,y2⟩ ⟨z1,z2⟩ ⟨w1,w2⟩
    have p : 0 < x := by linarith
    have q : x < y := by linarith
    have r : y < z := by linarith
    have s : z < w := by linarith
    exact ⟨⟨p,q,r,s,by linarith⟩,(reject_iff t hg hu p q r s).mpr
      ⟨by linarith [mul_le_mul_of_nonneg_left x1 hg],by linarith⟩⟩

theorem fullCorollary2 (t : Trio A B C) {γ e T : ℝ} (hg : 0 < γ) (hu : γ ≤ 1)
    (he : 0 ≤ e) (ht : 0 < T) :
    (volume (centers A B C γ e T)).toReal / (volume (omegaSet T)).toReal =
      1/(2+1/γ) * (max (1-(12+4/γ)*e/T) 0)^4 := by
  rw [centers_eq t hg.le hu he]
  exact corollary2 hg he ht

end MSS.Volume
#check MSS.Volume.fullCorollary2
#print axioms MSS.Volume.fullCorollary2
#check MSS.Volume.robustVolume
#print axioms MSS.Volume.robustVolume
#check MSS.Volume.corollary2
#print axioms MSS.Volume.corollary2
