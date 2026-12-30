import MSSRawVolume

/-! Figure 2, the interval examples, and the numerical rows of Table 4.
All radii are in hours before conversion. Shares are Lebesgue fractions
in the original four threshold coordinates. -/
namespace MSS.Volume
open PL MeasureTheory
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι] (F : Four ι)
variable {γ e T : ℝ}

theorem breakpoint (h : 0 ≤ γ) :
    1/4 ≤ (2*γ-1)/(2+γ) ↔ 6/7 ≤ γ := by
  rw [le_div_iff₀ (by linarith : 0 < 2+γ)]
  constructor <;> intro p <;> linarith

def radius (γ e : ℝ) :=
  closedBox F γ (2-e) (2+e) (3-e) (3+e) (4-e) (4+e) (6-e) (6+e)

theorem figure2 (hp : 0 ≤ e) (hq : e < 1/2) :
    (radius F 1 e ↔ 60*e ≤ 15) ∧
    (radius F (3/4) e ↔ 60*e ≤ 120/11) ∧
    (radius F (6/7) e ↔ 60*e ≤ 15) ∧
    (radius F (1/2) e ↔ e = 0) := by
  have f (g : ℝ) (a : 0 ≤ g) (b : g ≤ 1) : radius F g e ↔
      1/2 ≤ g ∧ e ≤ min ((2*g-1)/(2+g)) (1/4) := samTolerance F a b hp hq
  rw [f 1 (by norm_num) le_rfl, f (3/4) (by norm_num) (by norm_num),
    f (6/7) (by norm_num) (by norm_num), f (1/2) (by norm_num) (by norm_num)]
  norm_num [min_def]
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> intro p <;> linarith

/-- At the adverse first two endpoints every ordered refinement of the
last two intervals still admits the concave model. -/
theorem refineLast (hg : 0 ≤ γ) (ho : γ ≤ 1) {a b : ℝ}
    (ha : 0 < a) (ab : a < b) (fail : γ*a < b-a)
    (c d : ℝ) (bc : b < c) (cd : c < d) :
    Fixed (F.data ⟨a,b,c,d,ha,ab,bc,cd⟩) γ (-1) :=
  (F.theorem4 ⟨a,b,c,d,ha,ab,bc,cd⟩ hg ho).2.1.mpr fail

theorem halfConcave (p : 0 < e) (q : e < 1/2) :
    ∃ r : Times4, (r.a,r.b,r.c,r.d) = (2-e,3+e,4,6) ∧ Fixed (F.data r) (1/2) (-1) := by
  have h : 0 < 2-e := by linarith
  have g : 2-e < 3+e := by linarith
  exact ⟨⟨_,_,_,_,h,g,by linarith,by norm_num⟩,rfl,
    refineLast F (by norm_num) (by norm_num) h g (by linarith) 4 6 (by linarith) (by norm_num)⟩

def measured (γ e T : ℝ) :=
  (volume (centersRaw F γ e T)).toReal / (volume (omegaSet T)).toReal

theorem sharesAt (ht : 0 < T) :
    measured F 1 0 T = 1/3 ∧ measured F (1/2) 0 T = 1/4 ∧
    measured F (1/2) (T/40) T = 1/64 := by
  unfold measured
  rw [rawCorollary2 F zero_lt_one le_rfl le_rfl ht,
    rawCorollary2 F (γ := 1/2) (by norm_num) (by norm_num) le_rfl ht,
    rawCorollary2 F (γ := 1/2) (by norm_num) (by norm_num) (show 0 ≤ T/40 by positivity) ht,
    show (12+4/(1/2))*(T/40)/T = 1/2 by field_simp; ring]
  norm_num [max_def]

def PriceRow (γ T u w h k z : ℝ) :=
  IsGreatest (rawShares F γ T) z ∧
  0 < u ∧ u < w ∧ w < h ∧ h < k ∧ k < T ∧
  w-u = k-h ∧ w-u = γ*u ∧
  (volume (revealed F γ T u w h k)).toReal / (volume (omegaSet T)).toReal = z

private theorem priceRow (hg : 0 < γ) (ho : γ ≤ 1) (ht : 0 < T)
    (x u w h k z : ℝ) (a : x = T/(2*Posted.scale γ)) (b : u = x/γ)
    (c : w = u+x) (d : k = 3*T/4) (i : h = k-x) (j : z = 3/(16*(Posted.scale γ)^2)) :
    PriceRow F γ T u w h k z := by
  rw [i,d,c,b,a,j]
  exact rawProposition6 F hg ho ht

theorem table4Prices (ht : 0 < T) :
    PriceRow F 1 T (3*T/16) (6*T/16) (9*T/16) (12*T/16) (27/1024) ∧
    PriceRow F (1/2) T (12*T/44) (18*T/44) (27*T/44) (33*T/44) (27/1936) ∧
    (27/1024) / measured F 1 0 T = 81/1024 ∧
    (27/1936) / measured F (1/2) 0 T = 27/484 := by
  obtain ⟨a,b,_⟩ := sharesAt F ht
  rw [a,b]
  refine ⟨?_,?_,by norm_num,by norm_num⟩
  · apply priceRow F zero_lt_one le_rfl ht (3*T/16) <;> norm_num [Posted.scale] <;> ring
  apply priceRow F (by norm_num) (by norm_num) ht (6*T/44) <;> norm_num [Posted.scale] <;> ring

end
end MSS.Volume
#check MSS.Volume.breakpoint
#print axioms MSS.Volume.breakpoint
#check MSS.Volume.figure2
#print axioms MSS.Volume.figure2
#check MSS.Volume.refineLast
#print axioms MSS.Volume.refineLast
#check MSS.Volume.halfConcave
#print axioms MSS.Volume.halfConcave
#check MSS.Volume.sharesAt
#print axioms MSS.Volume.sharesAt
#check MSS.Volume.table4Prices
#print axioms MSS.Volume.table4Prices
