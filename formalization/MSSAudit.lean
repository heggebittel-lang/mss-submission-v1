import MSSEight
namespace MSS
variable {ι : Type} [DecidableEq ι] {A B C : ι} {γ a b c d : ℝ}

theorem prediction (t : Trio A B C) (hg : 0 ≤ γ) (hu : γ ≤ 1)
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) :
    (Fits A B C γ a (b-a) (c-b) (d-c) Up ∨ Fits A B C γ a (b-a) (c-b) (d-c) Down) ↔
    d < c+(b-a) ∨ γ*a < b-a := by
  obtain ⟨x,y,_⟩ := four t ha (sub_pos.mpr hb) (sub_pos.mpr hc) (sub_pos.mpr hd) hg hu
  rw [x,y,sub_lt_iff_lt_add,add_comm (b-a) c]

#check offer_gain
#check levels
#check key
#check realize
#check four
#check additive_iff
#check forced_peak
#check reject_iff
#check joint
#check sam
#check eight
#check prediction
#print axioms offer_gain
#print axioms levels
#print axioms key
#print axioms realize
#print axioms four
#print axioms additive_iff
#print axioms forced_peak
#print axioms reject_iff
#print axioms joint
#print axioms sam
#print axioms eight
#print axioms prediction
end MSS
