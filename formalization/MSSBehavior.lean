import MSSRowCurve
namespace MSS.Three
open PL Set Utility
variable {P : Prop} {L : ℝ → ℝ} {x y z a b c : ℝ} {γ : ℝ}

private theorem rowSecants (h : Good P L) (p : P) (ha : 0 < a) (ab : a < b) (bc : b < c)
    (i : L a = x) (j : L b = y) (k : L c = z) :
    Mono3 (x/a) ((y-x)/(b-a)) ((z-y)/(c-b)) := by
  have hb := ha.trans ab
  have hc := hb.trans bc
  rcases h.2 p with m|m
  · have u := m.slope_mono_adjacent (le_refl (0:ℝ)) hb.le ha ab
    have v := m.slope_mono_adjacent ha.le hc.le ab bc
    left
    simpa [h.1.2.2.1,i,j,k] using And.intro u v
  · have u := m.slope_anti_adjacent (le_refl (0:ℝ)) hb.le ha ab
    have v := m.slope_anti_adjacent ha.le hc.le ab bc
    right
    simpa [h.1.2.2.1,i,j,k] using And.intro v u

theorem rowNecessary {d : Row} (xz : x < z) (yz : y < z) (h : Good P L) (r : d.matchesAt x y z L) :
    d.order x y z ∧ (P → d.shape x y z) := by
  have pair {s t u v : ℝ} (hs : 0 < s) (ht : 0 < t) (i : L s = u) (j : L t = v) :
      Same s t u v := by
    rw [← i,← j]
    exact ⟨(h.1.2.1.lt_iff_lt hs.le ht.le).symm,(h.1.2.1.lt_iff_lt ht.le hs.le).symm⟩
  have o : d.order x y z :=
    ⟨fun a b => pair a b (r.1 a) (r.2.1 b),fun a c => pair a c (r.1 a) (r.2.2 c),
      fun b c => pair b c (r.2.1 b) (r.2.2 c)⟩
  refine ⟨o,?_⟩
  rintro p ⟨a,b,c⟩
  constructor
  · intro l
    exact rowSecants h p a l ((o.2.2 b c).1.mpr yz) (r.1 a) (r.2.1 b) (r.2.2 c)
  · intro l
    exact rowSecants h p b l ((o.2.1 a c).1.mpr xz) (r.2.1 b) (r.1 a) (r.2.2 c)

def Behavior (D : Data) (γ : ℝ) (P : Prop) :=
  ∃ (W : Values) (L : Fin 3 → ℝ → ℝ) (u : (Fin 3 → ℝ) → ℝ),
    Gain γ W ∧ (∀ i, Good P (L i)) ∧
    Continuous u ∧ StrictMono u ∧ u 0 = 0 ∧
    (∀ S j, j ∉ S → ∀ t : ℝ, 0 ≤ t → u (trade S j t) = W S - L j t) ∧
    D.d.matchesAt (W {1}) (W {2}) (W {1,2}) (L 0) ∧
    D.e.matchesAt (W {2}) (W {0}) (W {0,2}) (L 1) ∧
    D.f.matchesAt (W {0}) (W {1}) (W {0,1}) (L 2)

theorem bridge (D : Data) (γ : ℝ) (P : Prop) :
    Behavior D γ P ↔ ∃ W, Gain γ W ∧ D.orders W ∧ (P → D.shapes W) := by
  constructor
  · rintro ⟨W,L,u,k,h,_,_,_,_,d,e,f⟩
    obtain ⟨a,b⟩ := bundle k 1 2 (by decide)
    obtain ⟨c,g⟩ := bundle k 0 2 (by decide)
    obtain ⟨i,j⟩ := bundle k 0 1 (by decide)
    have l := rowNecessary a b (h 0) d
    have m := rowNecessary g c (h 1) e
    have n := rowNecessary i j (h 2) f
    exact ⟨W,k,⟨l.1,m.1,n.1⟩,fun p => ⟨l.2 p,m.2 p,n.2 p⟩⟩
  · rintro ⟨W,k,⟨d,e,f⟩,s⟩
    obtain ⟨a,b⟩ := bundle k 1 2 (by decide)
    obtain ⟨c,g⟩ := bundle k 0 2 (by decide)
    obtain ⟨i,j⟩ := bundle k 0 1 (by decide)
    obtain ⟨L₀,h₀,v₀⟩ := rowConstruct D.d (unitPos k 1) (unitPos k 2) a b d (fun p => (s p).1)
    obtain ⟨L₁,h₁,v₁⟩ := rowConstruct D.e (unitPos k 2) (unitPos k 0) g c e (fun p => (s p).2.1)
    obtain ⟨L₂,h₂,v₂⟩ := rowConstruct D.f (unitPos k 0) (unitPos k 1) i j f (fun p => (s p).2.2)
    let L := fun j : Fin 3 => if j = 0 then L₀ else if j = 1 then L₁ else L₂
    have h (j) : Good P (L j) := by
      unfold L
      split
      · exact h₀
      split <;> assumption
    obtain ⟨u,ct,st,zero,T⟩ := implementation (W := W) (L := L)
      (fun i S hi => sub_pos.mp (k.pos i S hi)) k.zero
      (fun j => (h j).1.2.2.1) (fun j => (h j).1.1) (fun j => (h j).1.2.1)
    exact ⟨W,L,u,k,h,ct,st,zero,T,v₀,v₁,v₂⟩

theorem equivalence (D : Data) (γ : ℝ) :
    (Behavior D γ False ∧ ¬ Behavior D γ True) ↔ D.reject γ := by
  rw [bridge,bridge]
  simp [Data.reject]

theorem exactBehavior (hg : 0 < γ) (hu : γ ≤ 1) :
    IsLeast {q : ℕ | ∃ D : Data, D.cost = q ∧ Behavior D γ False ∧ ¬ Behavior D γ True} 8 := by
  simp_rw [equivalence]
  exact minimum hg hu

theorem openBehavior (hg : 0 < γ) (hu : γ ≤ 1) :
    ∀ a b c d e f g h : ℝ, Near a 1 → Near b (1+1/γ) → Near c (2+1/γ) →
      Near d 1 → Near e (3/2) → Near f (5/2) → Near g 1 → Near h 2 →
      let D := design a b c d e f g h
      D.cost = 8 ∧ Behavior D γ False ∧ ¬ Behavior D γ True := by
  obtain ⟨_,_,r⟩ := openEight hg hu
  intro a b c d e f g h ha hb hc hd he hf hi hj
  obtain ⟨q,_,v⟩ := r a b c d e f g h ha hb hc hd he hf hi hj
  exact ⟨q,(equivalence _ _).mpr v⟩
end MSS.Three
