import JBase
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}
set_option maxHeartbeats 900000

def AtFour (A B C : ι) (W : Finset ι → ℝ) (x y z k : ℝ) :=
  W {A} = x ∧ W {A,B} = y ∧ W {A,C} = z ∧ W {B,C} = k

def Bounds (g x y z k : ℝ) :=
  k-z < y-x ∧ g*x ≤ y-x-(k-z) ∧ g*(y-x) ≤ x+(k-z)

theorem upper (t : Trio A B C) {W : Finset ι → ℝ} (h : Gain g W) (lo : 0 ≤ g) :
    W {A,B} - W {A} ≤ W {B} ∧
    g*(W {A,B}-W {A}) ≤ W {A} + (W {B,C}-W {A,C}) := by
  have b := h.sub B ∅ {A} (by simp) (by simp [t.ab.symm])
  have a := h.sub A ∅ {C} (by simp) (by simp [t.ac])
  have c := h.floor B {C} (by simp [t.bc])
  simp [Marg,h.zero] at a b c
  rw [Finset.pair_comm] at b
  have v : W {A,B} - W {A} ≤ W {B} := by linarith
  exact ⟨v,by linarith [mul_le_mul_of_nonneg_left v lo]⟩

theorem necessary (t : Trio A B C) {W : Finset ι → ℝ} (h : Gain g W) (lo : 0 ≤ g)
    (e : AtFour A B C W x y z k) : Bounds g x y z k := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := e
  exact ⟨(key t h).1,by linarith [(key t h).2],(upper t h lo).2⟩

theorem attain (t : Trio A B C) (u : g ≤ 1) (hx : 0 < x) (_xy : x < y)
    (yz : y < z) (zk : z < k) (h : Bounds g x y z k) :
    ∃ W, Gain g W ∧ AtFour A B C W x y z k ∧ W {B} = y-x := by
  obtain ⟨p,q,r⟩ := h
  by_cases l : y-x-(k-z) ≤ x
  · let d := x+(k-z)-(y-x)
    have cd : x < z-x+d := by unfold d; linarith
    obtain ⟨W,G,a,b,c,e,f⟩ := make (a:=x) (b:=y-x) (c:=z-x+d) (d:=d) t u
      hx (by linarith) (by linarith) (by unfold d; linarith)
      (by unfold d; linarith) (by linarith) (by unfold d; linarith)
      (by nlinarith [show g*x ≤ x-d by unfold d; linarith])
    exact ⟨W,G,⟨a,by linarith,by linarith,by unfold d at f; linarith⟩,b⟩
  · let d := y-x-(k-z)-x
    obtain ⟨W,G,a,b,c,e,f⟩ := make (a:=y-x) (b:=x) (c:=z-x) (d:=d)
      (show Trio B A C from ⟨t.ab.symm,t.bc,t.ac⟩) u
      (by linarith) hx (by linarith) (by unfold d; linarith)
      (by unfold d; linarith) (by unfold d; linarith) (by unfold d; linarith)
      (by unfold d; nlinarith)
    rw [Finset.pair_comm] at c
    exact ⟨W,G,⟨b,by linarith,by linarith,by unfold d at e; linarith⟩,a⟩
end MSS.JMP
