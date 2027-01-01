import JExact
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}
set_option maxHeartbeats 900000

def Votes (A B C : ι) (g x y z k : ℝ) (s i j l m : Bool) :=
  ∃ W, Gain g W ∧ vote s i (W {A}) x ∧ vote s j (W {A,B}) y ∧
    vote s l (W {A,C}) z ∧ vote s m (W {B,C}) k

def Rule (g x y z k : ℝ) (s : Bool) : Bool → Bool → Bool → Bool → Prop
  | true,false,false,true => k-z < y-x ∧ (if s then g*x < y-x-(k-z) else g*x ≤ y-x-(k-z))
  | false,true,true,false => if s then g*(y-x) < x+(k-z) else g*(y-x) ≤ x+(k-z)
  | false,false,false,true => k < y+z
  | _,_,_,_ => True

theorem vnecessary (t : Trio A B C) (lo : 0 ≤ g) (s i j l m : Bool)
    (H : Votes A B C g x y z k s i j l m) : Rule g x y z k s i j l m := by
  obtain ⟨W,G,a,b,c,d⟩ := H
  obtain ⟨p,q⟩ := key t G
  have e := (upper t G lo).2
  have f := G.sub B ∅ {C} (by simp) (by simp [t.bc])
  have h := G.pos A {B} (by simp [t.ab])
  have v := G.pos A {C} (by simp [t.ac])
  simp [Marg,G.zero] at f h v
  cases i <;> cases j <;> cases l <;> cases m <;> simp only [Rule] <;> try trivial
  all_goals cases s <;> simp [vote] at a b c d ⊢ <;> (try constructor) <;> nlinarith

theorem add (t : Trio A B C) (u : g ≤ 1) {a b c : ℝ} (p : 0 < a) (q : 0 < b) (r : 0 < c) :
    ∃ W, Gain g W ∧ W {A} = a ∧ W {A,B} = a+b ∧ W {A,C} = a+c ∧ W {B,C} = b+c := by
  obtain ⟨W,G,e,_,f,h,i⟩ := make t u p q r (le_refl (0:ℝ)) p r (by nlinarith) (by nlinarith)
  exact ⟨W,G,e,f,by simpa using h,i⟩

theorem weak_build (t : Trio A B C) (u : g ≤ 1) (a : 0 < x) (b : x < y) (c : y < z) (d : z < k)
    (i j l m : Bool) (H : Rule g x y z k false i j l m) :
    Votes A B C g x y z k false i j l m := by
  let ε := min (x/4) ((y-x)/4)
  have ep : 0 < ε := lt_min (by linarith) (by linarith)
  have ex : ε ≤ x/4 := min_le_left _ _
  have ey : ε ≤ (y-x)/4 := min_le_right _ _
  cases i <;> cases j <;> cases l <;> cases m <;> simp [Rule] at H
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=ε) (c:=ε)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · let r := min (x/2) ((y+z-k)/4)
    have r0 : 0 < r := lt_min (by linarith) (by linarith)
    have rx : r ≤ x/2 := min_le_left _ _
    have re : r ≤ (y+z-k)/4 := min_le_right _ _
    obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=r) (b:=y-r) (c:=z-r)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=ε) (c:=z-x)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=ε) (c:=2*k)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=y-x) (c:=ε)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=2*k) (c:=ε)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · let v := max 0 (y-x-(k-z)-x)
    have v0 : 0 ≤ v := le_max_left _ _
    have ve : y-x-(k-z)-x ≤ v := le_max_right _ _
    have vl : v < y-x := max_lt (by linarith) (by linarith)
    have q : v ≤ (y-x)-g*(y-x) := max_le (by nlinarith) (by linarith)
    obtain ⟨W,G,B1,E1,A1,D1,C1⟩ := make (show Trio B A C from ⟨t.ab.symm,t.bc,t.ac⟩)
      u (a:=y-x) (c:=z-x) (by linarith) a (by linarith) v0 vl
      (by linarith) (by linarith) (by nlinarith)
    rw [Finset.pair_comm] at A1
    refine ⟨W,G,?_⟩
    simp [vote,E1,A1,C1,D1]; linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=2*k) (c:=2*k)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=ε) (c:=ε)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨h,v⟩ := H
    let r := min x (y-x-(k-z))
    have r0 : 0 < r := lt_min a (by linarith)
    have rx : r ≤ x := min_le_left _ _
    have re : r ≤ y-x-(k-z) := min_le_right _ _
    have q : g*x ≤ r := le_min (by nlinarith) v
    obtain ⟨W,G,A1,_,B1,C1,D1⟩ := make t u a (b:=k-z+r) (c:=z-r) (d:=x-r)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by nlinarith [show x < z-r by linarith])
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=ε) (c:=z-x)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=ε) (c:=2*k)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=y-x) (c:=ε)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=2*k) (c:=ε)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=y) (b:=ε) (c:=z-y)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
  · obtain ⟨W,G,A1,B1,C1,D1⟩ := add t u (a:=x) (b:=2*k) (c:=2*k)
      (by linarith) (by linarith) (by linarith)
    refine ⟨W,G,?_⟩
    simp [vote,A1,B1,C1,D1]; (repeat' constructor) <;> linarith
end MSS.JMP
