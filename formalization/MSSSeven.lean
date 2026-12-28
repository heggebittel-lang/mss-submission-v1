import MSSRow
namespace MSS.Three
variable {d e f : Row} {x y z u v : ℝ}

private theorem insertThird (hu : 0 < u) (hv : 0 < v) (s : Same x y u v) (z : ℝ) :
    ∃ w, 0 < w ∧ Same y z v w ∧ Same z x w u := by
  rcases lt_trichotomy z x with l|l|l <;> rcases lt_trichotomy z y with r|r|r
  · refine ⟨min u v / 2,by linarith [lt_min hu hv],?_,?_⟩
    all_goals
      have := lt_min hu hv
      have a := min_le_left u v
      have b := min_le_right u v
      unfold Same; constructor <;> constructor <;> intro <;> linarith
  · have := s.2.mp (by linarith)
    exact ⟨v,hv,by unfold Same; constructor <;> constructor <;> intro <;> linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith⟩
  · have := s.2.mp (by linarith)
    exact ⟨(u+v)/2,by linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith⟩
  · have := s.1.mp (by linarith)
    exact ⟨u,hu,by unfold Same; constructor <;> constructor <;> intro <;> linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith⟩
  · have := s.tie (by linarith)
    exact ⟨u,hu,by unfold Same; constructor <;> constructor <;> intro <;> linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith⟩
  · have := s.2.mp (by linarith)
    exact ⟨u,hu,by unfold Same; constructor <;> constructor <;> intro <;> linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith⟩
  · have := s.1.mp (by linarith)
    exact ⟨(u+v)/2,by linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith⟩
  · have := s.1.mp (by linarith)
    exact ⟨v,hv,by unfold Same; constructor <;> constructor <;> intro <;> linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith⟩
  · exact ⟨u+v,by linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith,by unfold Same; constructor <;> constructor <;> intro <;> linarith⟩

def Solved (d e f : Row) :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ d.ok x y ∧ e.ok y z ∧ f.ok z x

theorem Solved.rot (h : Solved d e f) : Solved e f d := by
  obtain ⟨x,y,z,a,b,c,i,j,k⟩ := h
  exact ⟨y,z,x,b,c,a,j,k,i⟩

private theorem two (hd : d.full) (he : e.full) (budget : d.cost+e.cost+f.cost ≤ 7)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (a : d.order x y (x+y)) (b : e.order y z (y+z)) (c : f.order z x (z+x)) :
    Solved d e f := by
  have h₁ := d.count.mp hd
  have h₂ := e.count.mp he
  obtain ⟨u,v,_,i⟩ := proportional a hd hx hy he.1
  obtain ⟨w,z',_,j⟩ := proportional b he hy hz hd.2.1
  rw [mul_comm d.r e.l] at j
  exact ⟨_,_,_,u,v,z',i,j,Row.small f (by omega) hz hx c z' u⟩

private theorem one (hd : d.full) (he : ¬e.full) (hf : ¬f.full)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (a : d.order x y (x+y)) (b : e.order y z (y+z)) (c : f.order z x (z+x)) :
    Solved d e f := by
  obtain ⟨u,v,s,i⟩ := proportional a hd hx hy (show (0:ℝ) < 1 by linarith)
  obtain ⟨w,hw,m,n⟩ := insertThird u v s z
  exact ⟨_,_,w,u,v,hw,i,Row.short b he v hw (fun _ _ => m) hy hz,
    Row.short c hf hw u (fun _ _ => n) hz hx⟩

theorem seven (budget : d.cost+e.cost+f.cost ≤ 7)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (a : d.order x y (x+y)) (b : e.order y z (y+z)) (c : f.order z x (z+x)) :
    Solved d e f := by
  by_cases hd : d.full
  · by_cases he : e.full
    · exact two hd he budget hx hy hz a b c
    by_cases hf : f.full
    · exact (two hf hd (by omega) hz hx hy c a b).rot
    exact one hd he hf hx hy hz a b c
  by_cases he : e.full
  · by_cases hf : f.full
    · exact (two he hf (by omega) hy hz hx b c a).rot.rot
    exact (one he hf hd hy hz hx b c a).rot.rot
  by_cases hf : f.full
  · exact (one hf hd he hz hx hy c a b).rot
  exact ⟨x,y,z,hx,hy,hz,⟨a,fun h => (hd h).elim⟩,⟨b,fun h => (he h).elim⟩,
    ⟨c,fun h => (hf h).elim⟩⟩
end MSS.Three

