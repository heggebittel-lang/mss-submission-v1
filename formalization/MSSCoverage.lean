import MSSRobustVolume
import MSSBinaryVolume
open MeasureTheory Set
namespace MSS.Volume
open Posted
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ T : ℝ}

def shares (A B C : ι) (γ T : ℝ) : Set ℝ :=
  {v | ∃ u w h k : ℝ, 0 < u ∧ u < w ∧ w < h ∧ h < k ∧ k < T ∧
    (volume (binary A B C γ T u w h k)).toReal / (volume (omegaSet T)).toReal = v}

theorem proposition6 (t : Trio A B C) (hg : 0 < γ) (ho : γ ≤ 1) (ht : 0 < T) :
    IsGreatest (shares A B C γ T) (3/(16*(scale γ)^2)) := by
  constructor
  · have p := optimal hg ht
    dsimp only at p
    obtain ⟨a,b,c,d,e,f,g,r⟩ := p
    refine ⟨_,_,_,_,a,b,c,d,e,?_⟩
    rw [binaryShare t hg.le ho a b c d e,if_pos ⟨f,g⟩,r]
  · rintro _ ⟨u,w,h,k,a,b,c,d,e,rfl⟩
    rw [binaryShare t hg.le ho a b c d e]
    split
    next h => exact upper hg a b c d e h.1 h.2
    next => positivity

def coverage (A B C : ι) (γ T : ℝ) : Set ℝ :=
  {v | ∃ q ∈ shares A B C γ T,
    q / ((volume (centers A B C γ 0 T)).toReal / (volume (omegaSet T)).toReal) = v}

theorem bestCoverage (t : Trio A B C) (hg : 0 < γ) (ho : γ ≤ 1) (ht : 0 < T) :
    IsGreatest (coverage A B C γ T) ((3/(16*(scale γ)^2))/(1/(2+1/γ))) := by
  have e := fullCorollary2 t hg ho (le_refl 0) ht
  simp only [mul_zero,zero_div,sub_zero,max_eq_left zero_le_one,one_pow,mul_one] at e
  obtain ⟨a,b⟩ := proposition6 t hg ho ht
  constructor
  · exact ⟨_,a,by rw [e]⟩
  · rintro _ ⟨q,m,rfl⟩
    rw [e]
    exact div_le_div_of_nonneg_right (b m) (by positivity)

theorem table4 (t : Trio A B C) (ht : 0 < T) :
    IsGreatest (coverage A B C 1 T) (81/1024) ∧
    IsGreatest (coverage A B C (1/2) T) (27/484) := by
  rw [← Posted.table.1,← Posted.table.2]
  exact ⟨bestCoverage t zero_lt_one le_rfl ht,
    bestCoverage t (by norm_num) (by norm_num) ht⟩

end MSS.Volume
#check MSS.Volume.proposition6
#print axioms MSS.Volume.proposition6
#check MSS.Volume.bestCoverage
#print axioms MSS.Volume.bestCoverage
#check MSS.Volume.table4
#print axioms MSS.Volume.table4
