import MSSTurns
namespace MSS.Variation
open PL
noncomputable section

def anchored (τ A : ℝ) (s : List ℝ) := ν ((A-τ) :: A :: s)

theorem anchored_bound (τ A : ℝ) (ha : 0 < A) (ps : List (ℝ × ℝ))
    (h : strictPoints 0 0 ps) (s : List ℝ) (g : Grid 0 s) :
    anchored τ A (slopes (interpolate 0 0 A ps) 0 s) ≤
    anchored τ A (slopes (interpolate 0 0 A ps) 0 (ps.map Prod.fst)) := by
  let L := interpolate 0 0 A ps
  obtain ⟨u,gu,sub,obs⟩ := commonGrid g (grid_knots 0 0 ps h)
  have e := refinedProfile 0 0 A ps ha h u gu
    (fun p i => obs.subset (List.mem_map.mpr ⟨p,i,rfl⟩)) A
  have q := observedSteps 0 0 A ps ha h A (fun _ => rfl)
  have unpad := count_sub (erase ((A-τ) :: A :: slopes L 0 u) (tailSlope 0 0 A ps) []) none
  simp only [List.append_nil] at unpad
  refine (coarse_prefix L sub 0 [A-τ,A] gu).trans (unpad.trans ?_)
  simp only [anchored,ν,List.cons_append,signs,steps]
  unfold L
  rw [e,q]

theorem avgLine (τ A a x k : ℝ) (ps : List (ℝ × ℝ)) (h : strictPoints a x ps)
    (base : 0 ≤ τ*(x-A*a)) (pts : ∀ p ∈ ps, 0 ≤ τ*(p.2-A*p.1))
    (tail : 0 ≤ τ*(tailSlope a x k ps-A)) (t : ℝ) (ht : a ≤ t) :
    0 ≤ τ*(interpolate a x k ps t-A*t) := by
  induction ps generalizing a x k with
  | nil =>
    simp only [tailSlope] at tail
    simp only [interpolate,affinePiece]
    linarith [mul_nonneg tail (sub_nonneg.mpr ht)]
  | cons p ps ih =>
    have b := pts p (by simp)
    simp only [interpolate,spliceAt]
    split
    next le =>
      unfold affinePiece
      have pos := sub_pos.mpr h.1
      apply nonneg_of_mul_nonneg_left _ pos
      field_simp
      linarith [mul_nonneg base (sub_nonneg.mpr le),mul_nonneg b (sub_nonneg.mpr ht)]
    next gt => exact ih _ _ _ h.2.2 b (fun y m => pts y (by simp [m])) tail (le_of_not_ge gt)

theorem extendLast (a x k b y r : ℝ) (ps : List (ℝ × ℝ))
    (h : strictPoints a x (ps ++ [(b,y)])) (hr : 0 < r) :
    strictPoints a x (ps ++ [(b,y),(b+1,y+r)]) ∧
    tailSlope a x k (ps ++ [(b,y),(b+1,y+r)]) = r := by
  induction ps generalizing a x k with
  | nil => simp [strictPoints,tailSlope,h.1,h.2.1,hr]
  | cons p ps ih =>
    obtain ⟨m,n⟩ := ih p.1 p.2 ((p.2-x)/(p.1-a)) h.2.2
    exact ⟨⟨h.1,h.2.1,m⟩,n⟩

theorem lastEdge (p : List ℝ) (d r w : ℝ) (h : edge d r = edge d w) :
    ν (p ++ [d,r]) = ν (p ++ [d,w]) := by
  have aux (p : List ℝ) (a : ℝ) : steps a (p ++ [d,r]) = steps a (p ++ [d,w]) := by
    induction p generalizing a with
    | nil => simp [steps,h]
    | cons b t ih => simp [steps,ih]
  cases p with
  | nil => simp [ν,signs,steps,h]
  | cons b t => exact congrArg (count none) (aux t b)
def terminal (τ A d : ℝ) := if 0 < τ*(A-d) then A else d

theorem escapeTail (L : ℝ → ℝ) (τ A d b : ℝ)
    (h : 0 < τ*(A-d)) (v : ∀ t, b < t → 0 ≤ τ*(L t-A*t)) :
    ∃ t, b < t ∧ edge d A = edge d (secant L b t) := by
  let t := max b (τ*(L b-d*b)/(τ*(A-d))) + 1
  have hb : b < t := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have u : τ*(L b-d*b)/(τ*(A-d)) < t :=
    lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have e : 0 < τ*(secant L b t-d) := by
    unfold secant
    have p := sub_pos.mpr hb
    field_simp
    linarith [(div_lt_iff₀ h).mp u,v t hb]
  refine ⟨t,hb,?_⟩
  rcases mul_pos_iff.mp h with ⟨a,c⟩|⟨a,c⟩ <;>
    rcases mul_pos_iff.mp e with ⟨f,g⟩|⟨f,g⟩ <;>
    unfold edge <;> split_ifs <;> first | rfl | linarith
theorem dupLast (p : List ℝ) (d : ℝ) : ν (p ++ [d,d]) = ν (p ++ [d]) := by
  have aux (s : List ℝ) (a : ℝ) : steps a (s ++ [d,d]) = steps a (s ++ [d]) := by
    induction s generalizing a with
    | nil => simp [steps,edge]
    | cons b t ih => simp [steps,ih]
  cases p with
  | nil => simp [ν,signs,steps,edge]
  | cons b t => exact congrArg (count none) (aux t b)
theorem gridWith (τ A b y d : ℝ) (K : ℕ) (ps : List (ℝ × ℝ)) (p : List ℝ)
    (ha : 0 < A) (hd : 0 < d) (h : strictPoints 0 0 (ps ++ [(b,y)]))
    (P : (ℝ → ℝ) → Prop)
    (realize : ∀ l, strictPoints 0 0 l → P (interpolate 0 0 A l))
    (last : slopes (interpolate 0 0 A (ps ++ [(b,y)])) 0 (ps.map Prod.fst ++ [b]) = p ++ [d]) :
    (∃ L : ℝ → ℝ, P L ∧ L 0 = 0 ∧
      (∀ z ∈ ps ++ [(b,y)], L z.1 = z.2) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ τ*(L t-A*t)) ∧
      ∀ s, Grid 0 s → anchored τ A (slopes L 0 s) ≤ K) ↔
    (∀ z ∈ ps ++ [(b,y)], 0 ≤ τ*(z.2-A*z.1)) ∧ anchored τ A (p ++ [d,terminal τ A d]) ≤ K := by
  have grid := grid_knots _ _ _ h
  simp only [List.map_append,List.map_cons,List.map_nil] at grid
  have bp := (strictPoints_all_gt _ _ _ h (b,y) (by simp)).1
  have same (L : ℝ → ℝ) (z : L 0 = 0) (m : ∀ w ∈ ps ++ [(b,y)], L w.1 = w.2) :
      slopes L 0 (ps.map Prod.fst ++ [b]) = p ++ [d] := by
    obtain ⟨_,_,u,v⟩ := interpolate_spec _ _ _ _ ha h
    rw [← last]
    apply slopesSame _ _ _ _ (z.trans u.symm)
    intro t ht
    have mem : t ∈ (ps ++ [(b,y)]).map Prod.fst := by simpa using ht
    obtain ⟨w,i,rfl⟩ := List.mem_map.mp mem
    exact (m w i).trans (v w i).symm
  constructor
  · rintro ⟨L,_,z,m,a,c⟩
    constructor
    · intro w i
      rw [← m w i]
      exact a _ (strictPoints_all_gt _ _ _ h w i).1.le
    by_cases e : 0 < τ*(A-d)
    · obtain ⟨t,gt,eq⟩ := escapeTail L τ A d b e (fun t l => a t (le_trans bp.le l.le))
      have add (s : List ℝ) (x : ℝ) (g : Grid x (s ++ [b])) : Grid x (s ++ [b,t]) := by
        induction s generalizing x with
        | nil => exact ⟨g.1,gt,trivial⟩
        | cons w s ih => exact ⟨g.1,ih _ g.2⟩
      have f := c _ (add _ _ grid)
      rw [slopesAppend,same L z m,slopes,slopes,List.append_assoc] at f
      rw [terminal,if_pos e]
      exact le_trans (lastEdge ((A-τ) :: A :: p) d A _ eq).le f
    · have f := c _ grid
      rw [same L z m] at f
      rw [terminal,if_neg e]
      exact le_trans (dupLast ((A-τ) :: A :: p) d).le f
  · rintro ⟨m,c⟩
    let r := terminal τ A d
    have rp : 0 < r := by unfold r terminal; split <;> assumption
    have rt : 0 ≤ τ*(r-A) := by
      unfold r terminal
      split <;> linarith
    obtain ⟨h',tail⟩ := extendLast 0 0 A b y r ps h rp
    let L := interpolate 0 0 A (ps ++ [(b,y),(b+1,y+r)])
    obtain ⟨_,_,z,v⟩ := interpolate_spec _ _ _ _ ha h'
    have w : ∀ i ∈ ps ++ [(b,y)], L i.1 = i.2 := by
      intro i hi
      apply v
      simp at hi ⊢
      tauto
    refine ⟨L,realize _ h',z,w,?_,?_⟩
    · intro t ht
      apply avgLine _ _ _ _ _ _ h' (by simp) _ (by rw [tail]; exact rt) t ht
      intro i hi
      simp at hi
      rcases hi with f|rfl|rfl
      · exact m i (by simp [f])
      · exact m _ (by simp)
      · have u := m (b,y) (by simp)
        dsimp at u ⊢
        linarith
    · intro s g
      refine (anchored_bound τ A ha _ h' s g).trans ?_
      have sec : secant L b (b+1) = r := by
        have u : L (b+1) = y+r := v (b+1,y+r) (by simp)
        have j : L b = y := w (b,y) (by simp)
        simp [secant,u,j]
      simp only [List.map_append,List.map_cons,List.map_nil]
      change anchored τ A (slopes L 0 (ps.map Prod.fst ++ [b,b+1])) ≤ K
      rw [slopesAppend,same L z w,slopes,slopes,sec,List.append_assoc]
      exact c

theorem allGrid (τ A b y d : ℝ) (K : ℕ) (ps : List (ℝ × ℝ)) (p : List ℝ)
    (ha : 0 < A) (hd : 0 < d) (h : strictPoints 0 0 (ps ++ [(b,y)]))
    (last : slopes (interpolate 0 0 A (ps ++ [(b,y)])) 0 (ps.map Prod.fst ++ [b]) = p ++ [d]) :
    (∃ L : ℝ → ℝ, Continuous L ∧ StrictMono L ∧ L 0 = 0 ∧
      (∀ z ∈ ps ++ [(b,y)], L z.1 = z.2) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ τ*(L t-A*t)) ∧
      ∀ s, Grid 0 s → anchored τ A (slopes L 0 s) ≤ K) ↔
    (∀ z ∈ ps ++ [(b,y)], 0 ≤ τ*(z.2-A*z.1)) ∧ anchored τ A (p ++ [d,terminal τ A d]) ≤ K := by
  have hP (l) (hl : strictPoints 0 0 l) :
      Continuous (interpolate 0 0 A l) ∧ StrictMono (interpolate 0 0 A l) :=
    ⟨(interpolate_spec _ _ _ _ ha hl).1,(interpolate_spec _ _ _ _ ha hl).2.1⟩
  simpa only [and_assoc] using gridWith τ A b y d K ps p ha hd h
    (fun L => Continuous L ∧ StrictMono L) hP last

end
end MSS.Variation
#check MSS.Variation.allGrid
#print axioms MSS.Variation.allGrid

namespace MSS.Variation
open PL
noncomputable section

theorem freeGrid (A b y d : ℝ) (K : ℕ) (ps : List (ℝ × ℝ)) (p : List ℝ)
    (ha : 0 < A) (hd : 0 < d) (h : strictPoints 0 0 (ps ++ [(b,y)]))
    (last : slopes (interpolate 0 0 A (ps ++ [(b,y)])) 0 (ps.map Prod.fst ++ [b]) = p ++ [d]) :
    (∃ L : ℝ → ℝ, Continuous L ∧ StrictMono L ∧ L 0 = 0 ∧
      (∀ z ∈ ps ++ [(b,y)], L z.1 = z.2) ∧
      ∀ s, Grid 0 s → ν (A :: slopes L 0 s) ≤ K) ↔ ν (A :: (p ++ [d])) ≤ K := by
  have eq (s : List ℝ) : anchored 0 A s = ν (A :: s) := by
    simp [anchored,ν,signs,steps,edge]
  have z := allGrid 0 A b y d K ps p ha hd h last
  have e : ν (A :: (p ++ [d,d])) = ν (A :: (p ++ [d])) := dupLast (A :: p) d
  simpa [eq,terminal,e] using z

structure Row where
  A : ℝ
  b : ℝ
  y : ℝ
  d : ℝ
  ps : List (ℝ × ℝ)
  p : List ℝ
  ha : 0 < A
  hd : 0 < d
  h : strictPoints 0 0 (ps ++ [(b,y)])
  last : slopes (interpolate 0 0 A (ps ++ [(b,y)])) 0 (ps.map Prod.fst ++ [b]) = p ++ [d]

def finiteRow (r : Row) (τ : ℝ) (K : ℕ) :=
  (∀ z ∈ r.ps ++ [(r.b,r.y)], 0 ≤ τ*(z.2-r.A*z.1)) ∧
    anchored τ r.A (r.p ++ [r.d,terminal τ r.A r.d]) ≤ K

def curveRow (r : Row) (τ : ℝ) (K : ℕ) (L : ℝ → ℝ) :=
  Continuous L ∧ StrictMono L ∧ L 0 = 0 ∧
  (∀ z ∈ r.ps ++ [(r.b,r.y)], L z.1 = z.2) ∧
  (∀ t : ℝ, 0 ≤ t → 0 ≤ τ*(L t-r.A*t)) ∧
  ∀ s, Grid 0 s → anchored τ r.A (slopes L 0 s) ≤ K

theorem sharedGrid {W I : Type*} (rows : W → I → Row) (allowed : W → Prop)
    (start : ℝ → Prop) (K : ℕ) :
    (∃ w τ, allowed w ∧ start τ ∧ ∀ i, finiteRow (rows w i) τ K) ↔
    (∃ w τ, allowed w ∧ start τ ∧ ∃ L : I → ℝ → ℝ, ∀ i, curveRow (rows w i) τ K (L i)) := by
  have e (r : Row) (τ : ℝ) : (∃ L, curveRow r τ K L) ↔ finiteRow r τ K :=
    allGrid τ r.A r.b r.y r.d K r.ps r.p r.ha r.hd r.h r.last
  constructor
  · rintro ⟨w,t,a,b,f⟩
    choose L h using fun i => (e _ t).mpr (f i)
    exact ⟨w,t,a,b,L,h⟩
  · rintro ⟨w,t,a,b,L,h⟩
    exact ⟨w,t,a,b,fun i => (e _ t).mp ⟨L i,h i⟩⟩
end
end MSS.Variation
#check MSS.Variation.freeGrid
#print axioms MSS.Variation.freeGrid
#check MSS.Variation.sharedGrid
#print axioms MSS.Variation.sharedGrid

