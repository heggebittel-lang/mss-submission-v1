import MSSGlobal
namespace MSS.Variation
open Set
noncomputable section

def Uniform (b : Bool) (s : List ℝ) := ∀ d ∈ signs s, d = b

theorem countZero (b : Bool) (s : List Bool) :
    count (some b) s = 0 ↔ ∀ d ∈ s, d = b := by
  induction s with
  | nil => simp [count]
  | cons c s ih =>
    by_cases e : c = b
    · subst c; simp [count,cost,ih]
    simp [count,cost,e,Ne.symm e]

theorem turnsZero (s : List ℝ) : ν s = 0 ↔ ∃ b, Uniform b s := by
  unfold ν Uniform
  cases signs s with
  | nil => simp [count]
  | cons c l =>
    simp only [count,cost,zero_add,countZero,List.forall_mem_cons]
    exact ⟨fun h => ⟨c,rfl,h⟩,by rintro ⟨b,rfl,h⟩; exact h⟩

def before (b : Bool) (x y : ℝ) := if b then x ≤ y else y ≤ x

theorem uniformCons (b : Bool) (x y : ℝ) (s : List ℝ) :
    Uniform b (x::y::s) ↔ before b x y ∧ Uniform b (y::s) := by
  simp only [Uniform,signs,steps,List.forall_mem_append]
  apply and_congr_left
  intro _
  cases b <;> unfold edge <;> split_ifs <;> simp [before] <;> linarith

theorem uniformSub (L : ℝ → ℝ) {s t : List ℝ} (h : s.Sublist t) (g : Grid 0 t)
    (b : Bool) (u : Uniform b (slopes L 0 t)) : Uniform b (slopes L 0 s) := by
  cases s with
  | nil => simp [Uniform,signs,slopes]
  | cons x xs =>
    cases t with
    | nil => simp at h
    | cons y ys =>
      let a := secant L 0 x
      let c := secant L 0 y
      let p := if b then min a c - 1 else max a c + 1
      have f : edge p a = [b] ∧ edge p c = [b] := by
        have h₁ := min_le_left a c
        have h₂ := min_le_right a c
        have h₃ := le_max_left a c
        have h₄ := le_max_right a c
        cases b
        · have r : a < max a c + 1 := by linarith
          have s : c < max a c + 1 := by linarith
          simp [p,edge,r,s,r.not_gt,s.not_gt]
        · have r : min a c - 1 < a := by linarith
          have s : min a c - 1 < c := by linarith
          simp [p,edge,r,s]
      have v := coarse_prefix L h 0 [p] g
      change Uniform b (c :: slopes L y ys) at u
      change Uniform b (a :: slopes L x xs)
      change ν (p::a::slopes L x xs) ≤ ν (p::c::slopes L y ys) at v
      simp only [ν,signs,steps,f.1,f.2,List.cons_append,List.nil_append,count,cost,zero_add] at v
      exact (countZero b _).mp (Nat.eq_zero_of_le_zero
        (v.trans_eq ((countZero b _).mpr u)))

def All (L : ℝ → ℝ) (b : Bool) := ∀ s, Grid 0 s → Uniform b (slopes L 0 s)

theorem allUniform (L : ℝ → ℝ) (h : ∀ s, Grid 0 s → ν (slopes L 0 s) = 0) :
    All L true ∨ All L false := by
  by_contra! n
  unfold All at n
  push Not at n
  obtain ⟨⟨s,g,u⟩,⟨t,k,v⟩⟩ := n
  obtain ⟨r,p,a,b⟩ := commonGrid g k
  obtain ⟨d,e⟩ := (turnsZero _).mp (h r p)
  cases d
  · exact v (uniformSub L b p _ e)
  · exact u (uniformSub L a p _ e)

theorem allIff (L : ℝ → ℝ) (b : Bool) : All L b ↔
    ∀ x y z : ℝ, 0 ≤ x → x < y → y < z → before b (secant L x y) (secant L y z) := by
  constructor
  · intro h x y z p u v
    rcases p.eq_or_lt with rfl|l
    · exact ((uniformCons b _ _ _).mp (h [y,z] ⟨u,v,trivial⟩)).1
    have e := h [x,y,z] ⟨l,u,v,trivial⟩
    exact ((uniformCons b _ _ _).mp ((uniformCons b _ _ _).mp e).2).1
  · intro h
    have aux (s : List ℝ) (a : ℝ) (p : 0 ≤ a) (g : Grid a s) :
        Uniform b (slopes L a s) := by
      induction s generalizing a with
      | nil => simp [Uniform,slopes,signs]
      | cons x xs ih =>
        cases xs with
        | nil => simp [Uniform,slopes,signs,steps]
        | cons y ys =>
          exact (uniformCons b _ _ _).mpr ⟨h a x y p g.1 g.2.1,ih x (p.trans g.1.le) g.2⟩
    exact fun s g => aux s 0 le_rfl g

theorem zeroVariation (L : ℝ → ℝ) :
    (∀ s, Grid 0 s → ν (slopes L 0 s) = 0) ↔ ConvexOn ℝ (Ici 0) L ∨ ConcaveOn ℝ (Ici 0) L := by
  constructor
  · intro h
    rcases allUniform L h with p|p
    · exact Or.inl (convexOn_of_slope_mono_adjacent (convex_Ici _) (fun a _ u v =>
        (allIff L true).mp p _ _ _ a u v))
    exact Or.inr (concaveOn_of_slope_anti_adjacent (convex_Ici _) (fun a _ u v =>
      (allIff L false).mp p _ _ _ a u v))
  · intro h s g
    apply (turnsZero _).mpr
    rcases h with p|p
    · exact ⟨true,(allIff L true).mpr (fun x y z a u v =>
        p.slope_mono_adjacent a (a.trans (u.trans v).le) u v) s g⟩
    exact ⟨false,(allIff L false).mpr (fun x y z a u v =>
      p.slope_anti_adjacent a (a.trans (u.trans v).le) u v) s g⟩
end
end MSS.Variation
#check MSS.Variation.zeroVariation
#print axioms MSS.Variation.zeroVariation
