import MSSExact
import MSSReport
namespace MSS.Three
open PL Set
variable {P : Prop} {a b c x y z : ℝ}

def Good (P : Prop) (L : ℝ → ℝ) :=
  Loss L ∧ (P → ConvexOn ℝ (Ici 0) L ∨ ConcaveOn ℝ (Ici 0) L)

def Row.matchesAt (d : Row) (x y z : ℝ) (L : ℝ → ℝ) :=
  (0 < d.l → L d.l = x) ∧ (0 < d.r → L d.r = y) ∧ (0 < d.b → L d.b = z)

private theorem fromTest {ps : List (ℝ × ℝ)} {σ : ℝ}
    (s : P → σ = 1 ∨ σ = -1) (t : Test σ ps) :
    ∃ L, Good P L ∧ PL.Fits L ps := by
  obtain ⟨L,h,k,m⟩ := construct t
  exact ⟨L,⟨h,fun p => (directions L).mp ⟨σ,s p,m⟩⟩,k⟩

theorem triple (ha : 0 < a) (ab : a < b) (bc : b < c)
    (hx : 0 < x) (xy : x < y) (yz : y < z)
    (r : P → Mono3 (x/a) ((y-x)/(b-a)) ((z-y)/(c-b))) :
    ∃ L, Good P L ∧ L a = x ∧ L b = y ∧ L c = z := by
  suffices ∃ σ : ℝ, (P → σ = 1 ∨ σ = -1) ∧ Test σ [(a,x),(b,y),(c,z)] by
    obtain ⟨σ,m,n⟩ := this
    obtain ⟨L,h,v⟩ := fromTest m n
    exact ⟨L,h,v (a,x) (by simp),v (b,y) (by simp),v (c,z) (by simp)⟩
  by_cases p : P
  · rcases r p with u|u
    · exact ⟨1,fun _ => Or.inl rfl, by
        simp [Test,strictPoints,Run,start,ha,ab,bc,hx,xy,yz,u.1,u.2]⟩
    · exact ⟨-1,fun _ => Or.inr rfl, by
        simp [Test,strictPoints,Run,start,ha,ab,bc,hx,xy,yz,u.1,u.2]⟩
  exact ⟨0,fun k => (p k).elim,by simp [Test,strictPoints,Run,start,ha,ab,bc,hx,xy,yz]⟩

private theorem pairLoss (P : Prop) (ha : 0 < a) (ab : a < b)
    (hx : 0 < x) (xy : x < y) : ∃ L, Good P L ∧ L a = x ∧ L b = y := by
  suffices ∃ σ : ℝ, (P → σ = 1 ∨ σ = -1) ∧ Test σ [(a,x),(b,y)] by
    obtain ⟨σ,m,n⟩ := this
    obtain ⟨L,h,v⟩ := fromTest m n
    exact ⟨L,h,v (a,x) (by simp),v (b,y) (by simp)⟩
  rcases le_total (x/a) ((y-x)/(b-a)) with e|e
  · exact ⟨1,fun _ => Or.inl rfl, by simp [Test,strictPoints,Run,start,ha,ab,hx,xy,e]⟩
  exact ⟨-1,fun _ => Or.inr rfl, by simp [Test,strictPoints,Run,start,ha,ab,hx,xy,e]⟩

private theorem singleLoss (P : Prop) (ha : 0 < a) (hx : 0 < x) :
    ∃ L, Good P L ∧ L a = x := by
  obtain ⟨L,h,k,_⟩ := pairLoss P ha (show a < a+1 by linarith) hx (show x < x+1 by linarith)
  exact ⟨L,h,k⟩

theorem rowConstruct (d : Row) (hx : 0 < x) (hy : 0 < y) (xz : x < z) (yz : y < z)
    (o : d.order x y z) (s : P → d.shape x y z) :
    ∃ L, Good P L ∧ d.matchesAt x y z L := by
  have left (a : 0 < d.l) (c : 0 < d.b) := (o.2.1 a c).1.mpr xz
  have right (b : 0 < d.r) (c : 0 < d.b) := (o.2.2 b c).1.mpr yz
  by_cases a : 0 < d.l
  · by_cases b : 0 < d.r
    · have m := o.1 a b
      rcases lt_trichotomy d.l d.r with l|l|l
      · by_cases c : 0 < d.b
        · obtain ⟨L,h,i,j,k⟩ := triple a l (right b c) hx (m.1.mp l) yz
            (fun p => (s p ⟨a,b,c⟩).1 l)
          exact ⟨L,h,fun _ => i,fun _ => j,fun _ => k⟩
        obtain ⟨L,h,i,j⟩ := pairLoss P a l hx (m.1.mp l)
        exact ⟨L,h,fun _ => i,fun _ => j,fun k => (c k).elim⟩
      · have e := m.tie l
        by_cases c : 0 < d.b
        · obtain ⟨L,h,i,k⟩ := pairLoss P a (left a c) hx xz
          exact ⟨L,h,fun _ => i,fun _ => by rw [← l,i,e],fun _ => k⟩
        obtain ⟨L,h,i⟩ := singleLoss P a hx
        exact ⟨L,h,fun _ => i,fun _ => by rw [← l,i,e],fun k => (c k).elim⟩
      · by_cases c : 0 < d.b
        · obtain ⟨L,h,j,i,k⟩ := triple b l (left a c) hy (m.2.mp l) xz
            (fun p => (s p ⟨a,b,c⟩).2 l)
          exact ⟨L,h,fun _ => i,fun _ => j,fun _ => k⟩
        obtain ⟨L,h,j,i⟩ := pairLoss P b l hy (m.2.mp l)
        exact ⟨L,h,fun _ => i,fun _ => j,fun k => (c k).elim⟩
    by_cases c : 0 < d.b
    · obtain ⟨L,h,i,k⟩ := pairLoss P a (left a c) hx xz
      exact ⟨L,h,fun _ => i,fun j => (b j).elim,fun _ => k⟩
    obtain ⟨L,h,i⟩ := singleLoss P a hx
    exact ⟨L,h,fun _ => i,fun j => (b j).elim,fun k => (c k).elim⟩
  by_cases b : 0 < d.r
  · by_cases c : 0 < d.b
    · obtain ⟨L,h,j,k⟩ := pairLoss P b (right b c) hy yz
      exact ⟨L,h,fun i => (a i).elim,fun _ => j,fun _ => k⟩
    obtain ⟨L,h,j⟩ := singleLoss P b hy
    exact ⟨L,h,fun i => (a i).elim,fun _ => j,fun k => (c k).elim⟩
  by_cases c : 0 < d.b
  · obtain ⟨L,h,k⟩ := singleLoss P c (hx.trans xz)
    exact ⟨L,h,fun i => (a i).elim,fun j => (b j).elim,fun _ => k⟩
  obtain ⟨L,h,_⟩ := singleLoss P hx hx
  exact ⟨L,h,fun i => (a i).elim,fun j => (b j).elim,fun k => (c k).elim⟩
end MSS.Three

