import JProjection
import JStrict
import MSSDirectFour
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}
set_option maxHeartbeats 900000

variable (F : Four ι) (r : Times4) {d : ℝ}

def BinaryRange (g d : ℝ) (s i j l m : Bool) :=
  ∃ (W : Finset ι → ℝ) (L : ι → ℝ → ℝ), Gain g W ∧ (∀ a, Loss (L a)) ∧
    Quoted (posted F r.a r.b r.c r.d i j l m) s W L ∧
    Ratio (L F.J r.a) (L F.J r.b) (L F.J r.c) (L F.J r.d) = d

def Allowed (g d : ℝ) (s : Bool) : Bool → Bool → Bool → Bool → Prop
  | true,false,false,true => 0 < d ∧ (if s then g < d else g ≤ d)
  | false,true,true,false => g = 1 → (if s then d < 1 else d ≤ 1)
  | false,false,false,true => -1 < d
  | _,_,_,_ => True

theorem binary_range (lo : 0 ≤ g) (u : g ≤ 1) (s i j l m : Bool) :
    BinaryRange F r g d s i j l m ↔ Allowed g d s i j l m := by
  constructor
  · rintro ⟨W,L,G,H,Q,E⟩
    have v := (four_votes F r.ha r.ab r.bc r.cd i j l m s W L).mp Q
    have R := (fixed_curve F r lo u (H F.J) s i j l m).mp ⟨W,G,v⟩
    obtain ⟨a,b,c,f⟩ := ordered r (H F.J)
    rw [Ratio,div_eq_iff a.ne'] at E
    cases i <;> cases j <;> cases l <;> cases m <;> simp only [Allowed] <;> try trivial
    · simp [Rule] at R
      apply (mul_lt_mul_iff_left₀ a).mp
      linarith
    · intro e
      subst g
      cases s <;> simp [Rule] at R ⊢
      · apply (mul_le_mul_iff_left₀ a).mp; linarith
      · apply (mul_lt_mul_iff_left₀ a).mp; linarith
    · cases s <;> simp [Rule] at R ⊢
      · exact ⟨(mul_lt_mul_iff_left₀ a).mp (by linarith [R.1]),
          (mul_le_mul_iff_left₀ a).mp (by linarith [R.2])⟩
      · exact ⟨(mul_lt_mul_iff_left₀ a).mp (by linarith [R.1]),
          (mul_lt_mul_iff_left₀ a).mp (by linarith [R.2])⟩
  intro H
  have big : ∃ b : ℝ, 0 < b ∧ d < b ∧ (g ≠ 1 → d < 1+(1-g)*b) := by
    by_cases e : g = 1
    · exact ⟨max 0 d + 1,by linarith [le_max_left (0:ℝ) d],by linarith [le_max_right (0:ℝ) d],
        fun h => (h e).elim⟩
    have p := sub_pos.mpr (lt_of_le_of_ne u e)
    let b := max (max 0 d) (d/(1-g)) + 1
    have v : max 0 d < b := by unfold b; linarith [le_max_left (max 0 d) (d/(1-g))]
    have q : d/(1-g) < b := by unfold b; linarith [le_max_right (max 0 d) (d/(1-g))]
    exact ⟨b,(le_max_left _ _).trans_lt v,(le_max_right _ _).trans_lt v,
      fun _ => by linarith [(div_lt_iff₀ p).mp q]⟩
  obtain ⟨b,p,db,ub⟩ := big
  let ps : List (ℝ × ℝ) := [(r.a,1),(r.b,1+b),(r.c,2+b),(r.d,2+b+(b-d))]
  obtain ⟨L,h,f⟩ := curve (ps:=ps) (by
    simp only [ps,strictPoints]
    exact ⟨r.ha,zero_lt_one,r.ab,by linarith,r.bc,by linarith,r.cd,by linarith,trivial⟩)
  have A : L r.a = 1 := f (r.a,1) (by simp [ps])
  have B : L r.b = 1+b := f (r.b,1+b) (by simp [ps])
  have C : L r.c = 2+b := f (r.c,2+b) (by simp [ps])
  have D : L r.d = 2+b+(b-d) := f (r.d,2+b+(b-d)) (by simp [ps])
  have V : Votes F.A F.B F.C g (L r.a) (L r.b) (L r.c) (L r.d) s i j l m := by
    rw [fixed_curve F r lo u h,A,B,C,D]
    cases i <;> cases j <;> cases l <;> cases m <;> simp only [Rule] <;> try trivial
    · simp [Allowed] at H; linarith
    · simp only [Allowed] at H
      by_cases e : g = 1
      · have v := H e
        cases s <;> simp at v ⊢ <;> nlinarith
      · cases s <;> simp <;> linarith [ub e]
    · cases s <;> simp [Allowed] at H ⊢ <;> constructor <;> linarith [H.1,H.2]
  obtain ⟨W,G,v⟩ := V
  refine ⟨W,fun _ => L,G,fun _ => h,(four_votes F r.ha r.ab r.bc r.cd i j l m s W (fun _ => L)).mpr v,?_⟩
  dsimp only
  rw [A,B,C,D,Ratio,div_one]
  ring

theorem only_pattern (lo : 0 ≤ g) (u : g ≤ 1) (s i j l m : Bool) :
    (∀ d, BinaryRange F r g d s i j l m → 0 < d) ↔
      i = true ∧ j = false ∧ l = false ∧ m = true := by
  simp only [binary_range F r lo u]
  constructor
  · intro v
    by_contra h
    have q := v (-1/4) (by
      cases i <;> cases j <;> cases l <;> cases m <;> cases s <;> simp [Allowed] at h ⊢ <;> norm_num)
    norm_num at q
  rintro ⟨rfl,rfl,rfl,rfl⟩ _ h
  exact h.1
end MSS.JMP
