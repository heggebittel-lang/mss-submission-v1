import MSSSections
open MeasureTheory Set
namespace MSS.Volume
open Posted
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ T u w h k : ℝ}

def box (T u w h k : ℝ) : Set Quad :=
  {p | p ∈ omegaSet T ∧ u < p.1 ∧ p.2.1 < w ∧ p.2.2.1 < h ∧ k < p.2.2.2}

theorem boxShare (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k) (ht : k < T) :
    (volume (box T u w h k)).toReal / (volume (omegaSet T)).toReal = share T u w h k := by
  have ms : MeasurableSet (box T u w h k) := by simp [box,omegaSet]; measurability
  let f := fun p : Quad => (p.2.1,p.1,p.2.2)
  have mp : MeasurePreserving f volume volume := firstPair Measure.measurePreserving_swap
  have e : volume (f ⁻¹' box T u w h k) =
      ENNReal.ofReal (∫ b in u..w, (T-k)*((b-u)*(h-b))) := by
    apply bySlices (ms.preimage mp.measurable) hw.le _ (by fun_prop)
    · intro b hb
      have eq : Prod.mk b ⁻¹' (f ⁻¹' box T u w h k) =
          Ioo u b ×ˢ (Ioo b h ×ˢ Ioo k T) := by
        ext p
        simp [f,box,omegaSet]
        grind
      have a := sub_pos.mpr hb.1
      have c := sub_pos.mpr (hb.2.trans hh)
      have d := sub_pos.mpr ht
      refine ⟨?_,by positivity⟩
      rw [eq,Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,
        Real.volume_Ioo,Real.volume_Ioo,Real.volume_Ioo,← ENNReal.ofReal_mul c.le,
        ← ENNReal.ofReal_mul a.le]
      congr 1; ring
    · intro b hb
      ext p
      simp [f,box,omegaSet]
      grind
  have nn : 0 ≤ ∫ b in u..w, (T-k)*((b-u)*(h-b)) := by
    apply intervalIntegral.integral_nonneg hw.le
    intro b hb
    exact mul_nonneg (sub_nonneg.mpr ht.le) (mul_nonneg (sub_nonneg.mpr hb.1)
      (sub_nonneg.mpr (hb.2.trans hh.le)))
  have tp := (((hu.trans hw).trans hh).trans hk).trans ht
  rw [← mp.measure_preimage ms.nullMeasurableSet,e,ENNReal.toReal_ofReal nn,
    denominator tp,ENNReal.toReal_ofReal (by positivity),intervalIntegral.integral_const_mul]
  exact integratedShare T u w h k

def binary (A B C : ι) (γ T u w h k : ℝ) : Set Quad :=
  {p | p ∈ omegaSet T ∧ ∃ i j l m, Choice i p.1 u ∧ Choice j p.2.1 w ∧
    Choice l p.2.2.1 h ∧ Choice m p.2.2.2 k ∧ ¬ Null A B C γ u w h k i j l m}

theorem away (u w h k : ℝ) :
    ∀ᵐ p : Quad ∂volume, p.1 ≠ u ∧ p.2.1 ≠ w ∧ p.2.2.1 ≠ h ∧ p.2.2.2 ≠ k := by
  have n (a : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ a := by simp [ae_iff]
  have pair {X : Type} [MeasureSpace X] [SFinite (volume : Measure X)]
      (a : ℝ) {P : X → Prop} (e : ∀ᵐ x ∂volume, P x) :
      ∀ᵐ p : ℝ × X ∂volume, p.1 ≠ a ∧ P p.2 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae (n a)).and
      (Measure.quasiMeasurePreserving_snd.ae e)
  exact pair u (pair w (pair h (n k)))

theorem binaryShare (t : Trio A B C) (hg : 0 ≤ γ) (ho : γ ≤ 1) (hu : 0 < u)
    (hw : u < w) (hh : w < h) (hk : h < k) (ht : k < T) :
    (volume (binary A B C γ T u w h k)).toReal / (volume (omegaSet T)).toReal =
      if w-u ≤ k-h ∧ w-u ≤ γ*u then share T u w h k else 0 := by
  split
  next good =>
    have eq : volume (binary A B C γ T u w h k) = volume (box T u w h k) := by
      apply measure_congr
      filter_upwards [away u w h k] with p z
      apply propext
      constructor
      · rintro ⟨p0,i,j,l,m,a,b,c,d,n⟩
        exact ⟨p0,((detected t hu hw hh hk hg ho i j l m a b c d z.1 z.2.1 z.2.2.1 z.2.2.2).mp n).1⟩
      · rintro ⟨p0,a,b,c,d⟩
        exact ⟨p0,true,false,false,true,a.le,b.le,c.le,d.le,(target t hu hw hh hk hg ho).mpr good⟩
    rw [eq]; exact boxShare hu hw hh hk ht
  next bad =>
    have eq : binary A B C γ T u w h k = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨_,i,j,l,m,_,_,_,_,n⟩
      exact bad ((binary_iff t hu hw hh hk hg ho i j l m).mp n).2
    simp [eq]

end MSS.Volume
#check MSS.Volume.binaryShare
#print axioms MSS.Volume.binaryShare
