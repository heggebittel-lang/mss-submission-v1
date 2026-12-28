import MSSProfile
namespace MSS.Variation
open PL
noncomputable section

theorem grid_knots (a x : ℝ) (ps : List (ℝ × ℝ)) (h : strictPoints a x ps) :
    Grid a (ps.map Prod.fst) := by
  induction ps generalizing a x with
  | nil => trivial
  | cons p ps ih => exact ⟨h.1,ih _ _ h.2.2⟩

private theorem firstSecant (a x k : ℝ) (b : ℝ × ℝ) (ps : List (ℝ × ℝ))
    (hp : 0 < k) (h : strictPoints a x (b::ps)) :
    secant (interpolate a x k (b::ps)) a b.1 = (b.2-x)/(b.1-a) := by
  obtain ⟨_,_,la,lv⟩ := interpolate_spec _ _ _ _ hp h
  unfold secant
  rw [la,lv b (by simp)]

theorem observedSteps (a x k : ℝ) (ps : List (ℝ × ℝ)) (hp : 0 < k)
    (h : strictPoints a x ps) (previous : ℝ) (init : ps = [] → previous = k) :
    steps previous (profile a x k ps) =
      steps previous (slopes (interpolate a x k ps) a (ps.map Prod.fst)) := by
  induction ps generalizing a x k previous with
  | nil =>
    have e := init rfl
    simp [profile,slopes,steps,edge,e]
  | cons b ps ih =>
    let d := (b.2-x)/(b.1-a)
    have dp : 0 < d := div_pos (sub_pos.mpr h.2.1) (sub_pos.mpr h.1)
    let L := interpolate a x k (b::ps)
    let M := interpolate b.1 b.2 d ps
    obtain ⟨_,_,_,lv⟩ := interpolate_spec a x k (b::ps) hp h
    obtain ⟨_,_,mb,mv⟩ := interpolate_spec b.1 b.2 d ps dp h.2.2
    have s := slopesSame L M b.1 (ps.map Prod.fst)
      ((lv b (by simp)).trans mb.symm) (by
        intro t ht
        obtain ⟨p,e,rfl⟩ := List.mem_map.mp ht
        exact (lv p (by simp [e])).trans (mv p e).symm)
    change steps previous (d :: profile b.1 b.2 d ps) =
      steps previous (secant L a b.1 :: slopes L b.1 (ps.map Prod.fst))
    rw [firstSecant a x k b ps hp h,s]
    simp only [steps]
    rw [ih b.1 b.2 d dp h.2.2 d (fun _ => rfl)]

private theorem steps_le (a : ℝ) (s : List ℝ) :
    ν s ≤ count none (steps a s) := by
  cases s with
  | nil => exact le_rfl
  | cons b s => exact count_sub (List.sublist_append_right _ _) none

theorem interpolant_bound (a x k : ℝ) (ps : List (ℝ × ℝ)) (hp : 0 < k)
    (h : strictPoints a x ps) (s : List ℝ) (g : Grid a s) :
    ν (slopes (interpolate a x k ps) a s) ≤
      ν (slopes (interpolate a x k ps) a (ps.map Prod.fst)) := by
  let L := interpolate a x k ps
  obtain ⟨u,gu,sub,obs⟩ := commonGrid g (grid_knots a x ps h)
  let v := start a x ps
  let previous := if ps = [] then k else v
  have e := refinedProfile a x k ps hp h u gu
    (fun p e => obs.subset (List.mem_map.mpr ⟨p,e,rfl⟩)) previous
  have q := observedSteps a x k ps hp h previous (fun e => if_pos e)
  have neutral : steps previous (slopes L a (ps.map Prod.fst)) =
      signs (slopes L a (ps.map Prod.fst)) := by
    cases ps with
    | nil => rfl
    | cons b ps =>
      change steps previous (secant L a b.1 :: slopes L b.1 (ps.map Prod.fst)) =
        signs (secant L a b.1 :: slopes L b.1 (ps.map Prod.fst))
      rw [firstSecant a x k b ps hp h]
      simp [previous,v,start,steps,signs,edge]
  have unpad := count_sub (erase (slopes L a u) (tailSlope a x k ps) []) none
  simp only [List.append_nil] at unpad
  refine (coarse L sub gu).trans (unpad.trans ((steps_le previous _).trans ?_))
  rw [e,q,neutral]
  exact le_rfl

def MaxTurns (L : ℝ → ℝ) (k : ℕ) :=
  (∀ s, Grid 0 s → ν (slopes L 0 s) ≤ k) ∧ ∃ s, Grid 0 s ∧ ν (slopes L 0 s) = k

theorem exactTurns (k : ℝ) (ps : List (ℝ × ℝ)) (hp : 0 < k) (h : strictPoints 0 0 ps) :
    MaxTurns (interpolate 0 0 k ps) (ν (slopes (interpolate 0 0 k ps) 0 (ps.map Prod.fst))) :=
  ⟨fun s g => interpolant_bound 0 0 k ps hp h s g,⟨_,grid_knots 0 0 ps h,rfl⟩⟩
end
end MSS.Variation
#check MSS.Variation.exactTurns
#print axioms MSS.Variation.exactTurns
