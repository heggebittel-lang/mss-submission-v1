import MSSRawFour
import MSSDirectFour
import MSSCoverage

/-! Corollaries 1 and 2 and Proposition 6 with the full report and
utility tests inside the events whose volumes are measured. -/

namespace MSS.Volume
open PL Posted Binary MeasureTheory Set
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι] (F : Four ι)
variable {γ e T u w h k : ℝ}

def Rejects (γ a b c d : ℝ) := ∃ r : Times4,
  (r.a,r.b,r.c,r.d) = (a,b,c,d) ∧ Implemented (F.data r) γ False ∧ ¬ Implemented (F.data r) γ True

theorem rejects_iff (hg : 0 ≤ γ) (ho : γ ≤ 1) (a b c d : ℝ) :
    Rejects F γ a b c d ↔
      (0 < a ∧ a < b ∧ b < c ∧ c < d) ∧ Reject F.A F.B F.C γ a b c d := by
  constructor
  · rintro ⟨r,q,v⟩
    simp only [Prod.mk.injEq] at q
    obtain ⟨rfl,rfl,rfl,rfl⟩ := q
    exact ⟨⟨r.ha,r.ab,r.bc,r.cd⟩,(F.reject_model r hg ho).mpr v⟩
  rintro ⟨⟨p,x,y,z⟩,r⟩
  let t : Times4 := ⟨a,b,c,d,p,x,y,z⟩
  exact ⟨t,rfl,(F.reject_model t hg ho).mp r⟩

def closedBox (γ a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ) :=
  ∀ a ∈ Icc a₀ a₁, ∀ b ∈ Icc b₀ b₁, ∀ c ∈ Icc c₀ c₁, ∀ d ∈ Icc d₀ d₁,
    Rejects F γ a b c d

theorem corollary1 (hg : 0 ≤ γ) (ho : γ ≤ 1)
    {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ}
    (p : 0 < a₀) (aa : a₀ ≤ a₁) (ab : a₁ < b₀) (bb : b₀ ≤ b₁)
    (bc : b₁ < c₀) (cc : c₀ ≤ c₁) (cd : c₁ < d₀) (dd : d₀ ≤ d₁) :
    closedBox F γ a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ ↔ b₁-a₀ ≤ min (γ*a₀) (d₀-c₁) := by
  rw [le_min_iff,← joint F.t hg ho p aa ab bb bc cc cd dd]
  constructor
  · intro v a b c d l m n o q r s t
    exact ((rejects_iff F hg ho _ _ _ _).mp (v _ ⟨l,m⟩ _ ⟨n,o⟩ _ ⟨q,r⟩ _ ⟨s,t⟩)).2
  rintro v a ⟨l,m⟩ b ⟨n,o⟩ c ⟨q,r⟩ d ⟨s,t⟩
  exact (rejects_iff F hg ho _ _ _ _).mpr
    ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,v a b c d l m n o q r s t⟩

theorem samTolerance (hg : 0 ≤ γ) (ho : γ ≤ 1) (he : 0 ≤ e) (hp : e < 1/2) :
    closedBox F γ (2-e) (2+e) (3-e) (3+e) (4-e) (4+e) (6-e) (6+e) ↔
      1/2 ≤ γ ∧ e ≤ min ((2*γ-1)/(2+γ)) (1/4) := by
  rw [corollary1 F hg ho (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith),le_min_iff,
    show 3+e-(2-e) = 1+2*e by ring,show 6-e-(4+e) = 2-2*e by ring]
  exact tolerance hg he

def centersRaw (γ e T : ℝ) : Set Quad :=
  {p | ∀ a b c d : ℝ, a ∈ Icc (p.1-e) (p.1+e) → b ∈ Icc (p.2.1-e) (p.2.1+e) →
    c ∈ Icc (p.2.2.1-e) (p.2.2.1+e) → d ∈ Icc (p.2.2.2-e) (p.2.2.2+e) →
    d < T ∧ Rejects F γ a b c d}

theorem centersRaw_eq (hg : 0 ≤ γ) (ho : γ ≤ 1) (e T : ℝ) :
    centersRaw F γ e T = centers F.A F.B F.C γ e T := by
  ext p
  simp only [centersRaw,centers,mem_ofPred_eq,rejects_iff F hg ho,omegaSet]
  grind

theorem rawCorollary2 (hg : 0 < γ) (ho : γ ≤ 1) (he : 0 ≤ e) (ht : 0 < T) :
    (volume (centersRaw F γ e T)).toReal / (volume (omegaSet T)).toReal =
      1/(2+1/γ) * (max (1-(12+4/γ)*e/T) 0)^4 := by
  rw [centersRaw_eq F hg.le ho]
  exact fullCorollary2 F.t hg ho he ht

theorem positiveShare (hg : 0 < γ) (ho : γ ≤ 1) (he : 0 ≤ e) (ht : 0 < T) :
    0 < (volume (centersRaw F γ e T)).toReal / (volume (omegaSet T)).toReal ↔
      e/T < γ/(12*γ+4) := by
  rw [rawCorollary2 F hg ho he ht]
  have h : 0 < 1/(2+1/γ) := by positivity
  have eq : 0 < 1-(12+4/γ)*e/T ↔ e/T < γ/(12*γ+4) := by
    rw [sub_pos,div_lt_iff₀ ht,div_lt_iff₀ ht]
    field_simp
  rw [← eq]
  by_cases p : 0 < 1-(12+4/γ)*e/T
  · rw [max_eq_left p.le]
    exact iff_of_true (mul_pos h (pow_pos p _)) p
  simp [max_eq_right (le_of_not_gt p),p]


omit [Fintype ι] in
theorem answersAt (r : Times4) (pu : 0 < u) (pw : u < w) (ph : w < h) (pk : h < k)
    (i j l m : Bool) :
    (∀ q ∈ posted F u w h k i j l m, records (F.data r) false q) ↔
      Choice i r.a u ∧ Choice j r.b w ∧ Choice l r.c h ∧ Choice m r.d k := by
  have read (S t p y) (e : (F.data r).asks F.J S t) (pp : 0 < p) :
      records (F.data r) false ((F.J,S),p,y) ↔ Choice y t p := by
    have v : reply false y t p ↔ Choice y t p := by simp [reply,Choice,pp]
    constructor
    · rintro ⟨z,a,b⟩
      rw [← (F.data r).unique _ _ _ _ a e]
      simpa [reply,Choice,pp] using b
    exact fun b => ⟨_,e,v.mpr b⟩
  obtain ⟨a,b,c,d⟩ := F.answers r
  simp only [posted,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  rw [read {F.A} r.a u i ⟨rfl,by simp [Four.menu],a.symm⟩ pu,
    read {F.A,F.B} r.b w j ⟨rfl,by simp [Four.menu],b.symm⟩ (pu.trans pw),
    read {F.A,F.C} r.c h l ⟨rfl,by simp [Four.menu],c.symm⟩ ((pu.trans pw).trans ph),
    read {F.B,F.C} r.d k m ⟨rfl,by simp [Four.menu],d.symm⟩ (((pu.trans pw).trans ph).trans pk)]

/-- Weak replies are existential at price ties. The binary null compares
utility at the posted prices without an order restriction on its thresholds. -/
def revealed (γ T u w h k : ℝ) : Set Quad :=
  {p | ∃ r : Times4, (r.a,r.b,r.c,r.d) = p ∧ r.d < T ∧
    Implemented (F.data r) γ False ∧ ∃ i j l m,
      (∀ q ∈ posted F u w h k i j l m, records (F.data r) false q) ∧
      ¬ Direct (posted F u w h k i j l m) γ false either}

theorem revealed_eq (hg : 0 ≤ γ) (ho : γ ≤ 1) (pu : 0 < u) (pw : u < w)
    (ph : w < h) (pk : h < k) :
    revealed F γ T u w h k = binary F.A F.B F.C γ T u w h k := by
  ext p
  constructor
  · rintro ⟨r,rfl,b,_,i,j,l,m,a,n⟩
    obtain ⟨x,y,z,o⟩ := (answersAt F r pu pw ph pk i j l m).mp a
    exact ⟨⟨r.ha,r.ab,r.bc,r.cd,b⟩,i,j,l,m,x,y,z,o,fun e =>
      n ((directNull F pu pw ph pk hg ho i j l m false).mpr e)⟩
  rintro ⟨⟨v,b,c,d,e⟩,i,j,l,m,x,y,z,o,n⟩
  let r : Times4 := ⟨_,_,_,_,v,b,c,d⟩
  exact ⟨r,rfl,e,Variation.capFit (Variation.fourCap F r hg ho),i,j,l,m,
    (answersAt F r pu pw ph pk i j l m).mpr ⟨x,y,z,o⟩,fun g =>
      n ((directNull F pu pw ph pk hg ho i j l m false).mp g)⟩

def rawShares (γ T : ℝ) : Set ℝ :=
  {v | ∃ u w h k : ℝ, 0 < u ∧ u < w ∧ w < h ∧ h < k ∧ k < T ∧
    (volume (revealed F γ T u w h k)).toReal / (volume (omegaSet T)).toReal = v}

theorem rawShares_eq (hg : 0 ≤ γ) (ho : γ ≤ 1) :
    rawShares F γ T = shares F.A F.B F.C γ T := by
  ext v
  constructor <;> rintro ⟨u,w,h,k,a,b,c,d,e,rfl⟩ <;>
    exact ⟨u,w,h,k,a,b,c,d,e,by rw [revealed_eq F hg ho a b c d]⟩

theorem rawProposition6 (hg : 0 < γ) (ho : γ ≤ 1) (ht : 0 < T) :
    let x := T/(2*Posted.scale γ)
    let u := x/γ
    let w := u+x
    let k := 3*T/4
    let h := k-x
    IsGreatest (rawShares F γ T) (3/(16*(Posted.scale γ)^2)) ∧
    0 < u ∧ u < w ∧ w < h ∧ h < k ∧ k < T ∧ w-u = k-h ∧ w-u = γ*u ∧
    (volume (revealed F γ T u w h k)).toReal / (volume (omegaSet T)).toReal =
      3/(16*(Posted.scale γ)^2) := by
  intro x u w k h
  obtain ⟨a,b,c,d,e,f,g,r⟩ := Posted.optimal hg ht
  rw [rawShares_eq F hg.le ho]
  refine ⟨proposition6 F.t hg ho ht,a,b,c,d,e,?_,?_,?_⟩
  · dsimp [w,h]; ring
  · dsimp [w,u]; field_simp; ring
  rw [revealed_eq F hg.le ho a b c d,binaryShare F.t hg.le ho a b c d e,if_pos ⟨f,g⟩]
  exact r

end
end MSS.Volume
#check MSS.Volume.corollary1
#print axioms MSS.Volume.corollary1
#check MSS.Volume.samTolerance
#print axioms MSS.Volume.samTolerance
#check MSS.Volume.rawCorollary2
#print axioms MSS.Volume.rawCorollary2
#check MSS.Volume.positiveShare
#print axioms MSS.Volume.positiveShare
#check MSS.Volume.revealed_eq
#print axioms MSS.Volume.revealed_eq
#check MSS.Volume.rawProposition6
#print axioms MSS.Volume.rawProposition6
