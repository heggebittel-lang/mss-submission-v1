import JBinary
import JLoss
namespace MSS.JMP
open PL Binary
variable {ι : Type} [DecidableEq ι] {A B C : ι} {g x y z k : ℝ}
set_option maxHeartbeats 900000

noncomputable def move (e v : ℝ) (i : Bool) := if i then v+e else v-e

theorem binary_iff (t : Trio A B C) (lo : 0 ≤ g) (u : g ≤ 1)
    (a : 0 < x) (b : x < y) (c : y < z) (d : z < k) (s i j l m : Bool) :
    Votes A B C g x y z k s i j l m ↔ Rule g x y z k s i j l m := by
  refine ⟨vnecessary t lo s i j l m,?_⟩
  cases s
  · exact weak_build t u a b c d i j l m
  intro H
  let f : ℝ → ℝ := fun v => if 0 < v then v else 1
  have fp (v : ℝ) : 0 < f v := by unfold f; split <;> linarith
  let p := y-x-(k-z)-g*x
  let q := x+(k-z)-g*(y-x)
  let r := y+z-k
  let e := min x (min (y-x) (min (z-y) (min (k-z) (min (f p) (min (f q) (f r)))))) / 8
  have ep : 0 < e := by
    unfold e
    apply div_pos _ (by norm_num)
    simp only [lt_min_iff]
    exact ⟨a,sub_pos.mpr b,sub_pos.mpr c,sub_pos.mpr d,fp _,fp _,fp _⟩
  have le : 8*e ≤ min x (min (y-x) (min (z-y) (min (k-z) (min (f p) (min (f q) (f r)))))) := by
    unfold e; linarith
  simp only [le_min_iff] at le
  obtain ⟨ea,eb,ec,ed,ee,ef,eg⟩ := le
  have sp (v : ℝ) (hv : 0 < v) (ev : 8*e ≤ f v) : 8*e ≤ v := by simpa [f,hv] using ev
  have R : Rule g (move e x i) (move e y j) (move e z l) (move e k m) false i j l m := by
    have hp : 0 < y-x-(k-z)-g*x → 8*e ≤ y-x-(k-z)-g*x := fun h => sp p h ee
    have hq : 0 < x+(k-z)-g*(y-x) → 8*e ≤ x+(k-z)-g*(y-x) := fun h => sp q h ef
    have hr : 0 < y+z-k → 8*e ≤ y+z-k := fun h => sp r h eg
    cases i <;> cases j <;> cases l <;> cases m <;> simp [Rule,move] at H ⊢
    · linarith [hr (by linarith)]
    · nlinarith [hq (by linarith)]
    · obtain ⟨v,w⟩ := H
      constructor <;> nlinarith [hp (by linarith)]
  obtain ⟨W,G,h1,h2,h3,h4⟩ := weak_build (x:=move e x i) (y:=move e y j) (z:=move e z l) (k:=move e k m) t u (by unfold move; split <;> linarith)
    (by unfold move; split_ifs <;> linarith) (by unfold move; split_ifs <;> linarith)
    (by unfold move; split_ifs <;> linarith) i j l m R
  have v (i : Bool) (a b : ℝ) (h : vote false i a (move e b i)) : vote true i a b := by
    cases i <;> simp [vote,move] at h ⊢ <;> linarith
  exact ⟨W,G,v _ _ _ h1,v _ _ _ h2,v _ _ _ h3,v _ _ _ h4⟩

theorem fixed_curve (F : Four ι) (r : Times4) (lo : 0 ≤ g) (u : g ≤ 1)
    {L : ℝ → ℝ} (h : Loss L) (s i j l m : Bool) :
    Votes F.A F.B F.C g (L r.a) (L r.b) (L r.c) (L r.d) s i j l m ↔
      Rule g (L r.a) (L r.b) (L r.c) (L r.d) s i j l m := by
  obtain ⟨a,b,c,d⟩ := ordered r h
  exact binary_iff F.t lo u a b c d s i j l m
end MSS.JMP
