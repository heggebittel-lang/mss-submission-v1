import JLoss
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}
set_option maxHeartbeats 900000

variable (F : Four ι) (r : Times4)

noncomputable def Ratio (x y z k : ℝ) := (y-x-(k-z))/x

def Range (g d : ℝ) (R : ℝ → ℝ → Prop) :=
  ∃ W L, Match F r g W L ∧ Ratio (L r.a) (L r.b) (L r.c) (L r.d) = d ∧
    R (W {F.B}) (W {F.A})

theorem build {d b : ℝ} (u : g ≤ 1) (p : 0 < d) (lo : g ≤ d)
    (lt : d < b) (ub : d ≤ 1+(1-g)*b) (R : ℝ → ℝ → Prop) (rB : R b 1) :
    Range F r g d R := by
  let ps : List (ℝ × ℝ) := [(r.a,1),(r.b,1+b),(r.c,2+b),(r.d,2+b+(b-d))]
  obtain ⟨L,h,f⟩ := curve (ps:=ps) (by
    simp [ps,strictPoints,r.ha,r.ab,r.bc,r.cd]; (repeat' constructor) <;> linarith)
  have A : L r.a = 1 := f (r.a,1) (by simp [ps])
  have B : L r.b = 1+b := f (r.b,1+b) (by simp [ps])
  have C : L r.c = 2+b := f (r.c,2+b) (by simp [ps])
  have D : L r.d = 2+b+(b-d) := f (r.d,2+b+(b-d)) (by simp [ps])
  obtain ⟨W,G,e,v⟩ := attain F.t u (x:=1) (y:=1+b) (z:=2+b) (k:=2+b+(b-d))
    zero_lt_one (by linarith) (by linarith) (by linarith)
    (by unfold Bounds; exact ⟨by linarith,by linarith,by linarith⟩)
  refine ⟨W,L,⟨G,h,by rw [A,B,C,D]; exact e⟩,?_,?_⟩
  · rw [A,B,C,D,Ratio,div_one]; ring
  rw [v,e.1,add_sub_cancel_left]
  exact rB

theorem limits {R : ℝ → ℝ → Prop} {d : ℝ} (lo : 0 ≤ g) (u : g ≤ 1)
    (H : Range F r g d R) :
    0 < d ∧ g ≤ d ∧ ∃ a b, 0 < a ∧ R b a ∧ d*a < b ∧ d*a ≤ a+(1-g)*b := by
  obtain ⟨W,L,⟨G,h,e⟩,eq,v⟩ := H
  obtain ⟨a,_,_,p⟩ := ordered r h
  obtain ⟨s,t,w⟩ := necessary F.t G lo e
  have b := (upper F.t G lo).1
  rw [e.1,e.2.1] at b
  rw [Ratio,div_eq_iff a.ne'] at eq
  rw [e.1] at v
  refine ⟨pos_of_mul_pos_left (by rw [← eq]; linarith : 0 < d * L r.a) a.le,
    (mul_le_mul_iff_left₀ a).mp (by linarith), L r.a,W {F.B},a,v,by linarith,?_⟩
  linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr u)]

theorem sharp {d : ℝ} (lo : 0 ≤ g) (u : g ≤ 1) :
    Range F r g d (fun _ _ => True) ↔ 0 < d ∧ g ≤ d ∧ (g = 1 → d = 1) := by
  constructor
  · intro h
    obtain ⟨p,l,a,b,ha,_,_,e⟩ := limits F r lo u h
    refine ⟨p,l,?_⟩
    intro e'
    subst g
    exact le_antisymm ((mul_le_mul_iff_left₀ ha).mp (by linarith)) l
  rintro ⟨p,l,c⟩
  by_cases eq : g = 1
  · exact build F r (b:=2) u p l (by linarith [c eq]) (by linarith [c eq]) _ trivial
  have h := sub_pos.mpr (lt_of_le_of_ne u eq)
  let b := max (d+1) ((d-1)/(1-g))
  have t : (d-1)/(1-g) ≤ b := le_max_right _ _
  exact build F r (b:=b) u p l (lt_of_lt_of_le (by linarith : d < d+1) (le_max_left _ _))
    (by linarith [(div_le_iff₀ h).mp t]) _ trivial

theorem capped {d M : ℝ} (lo : 0 ≤ g) (u : g ≤ 1) :
    Range F r g d (fun b a => b ≤ M*a) ↔
    0 < d ∧ g ≤ d ∧ d < M ∧ d ≤ 1+(1-g)*M := by
  constructor
  · intro h
    obtain ⟨p,l,a,b,ha,rB,lt,e⟩ := limits F r lo u h
    change b ≤ M*a at rB
    exact ⟨p,l,(mul_lt_mul_iff_left₀ ha).mp (lt.trans_le rB),
      (mul_le_mul_iff_left₀ ha).mp (by linarith [mul_le_mul_of_nonneg_left rB (sub_nonneg.mpr u)])⟩
  rintro ⟨p,l,lt,e⟩
  exact build F r u p l lt e _ (by simp)

theorem fifth_refusal {d : ℝ} (lo : 0 ≤ g) (u : g ≤ 1) :
    Range F r g d (fun b a => vote false false b a) ↔
    0 < d ∧ g ≤ d ∧ d < 1 := by
  have c := capped F r (M:=1) (d:=d) lo u
  simp only [one_mul] at c
  simp only [vote,Bool.false_eq_true,if_false]
  rw [c]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun ⟨p,l,v⟩ => ⟨p,l,v,by linarith⟩⟩
end MSS.JMP
