import MSSSignLink

/-! Ordered bundle questions and reports have the same distinct nodes.
Every physical trade contributes its own observation at that node. -/
namespace MSS.Link
open Kodd PL
noncomputable section
variable {n : ℕ} {D : Report (Fin n)} {B : List (BundleQuery n)}
variable {α : Row n ℝ} {Y : Fin n → ℝ → ℝ}

def Tracks (D : Report (Fin n)) (B : List (BundleQuery n)) :=
  ∀ j S t, D.asks j S t ↔ ∃ q ∈ B, q.target = j ∧ q.sources = S ∧ q.threshold = t

def query (D : Report (Fin n)) (x : D.support) : BundleQuery n :=
  let e := (D.mem _ _).mp x.property
  let p := D.legal _ _ _ e.choose_spec
  ⟨x.val.2,x.val.1,e.choose,p.1,p.2.1,p.2.2⟩

def queries (D : Report (Fin n)) := D.support.attach.toList.map (query D)

theorem records (D : Report (Fin n)) :
    Tracks D (queries D) ∧ (queries D).length = D.support.card ∧
    ((queries D).map fun q => (q.target,q.sources)).Nodup := by
  refine ⟨?_,by simp [queries],?_⟩
  · intro j S t
    constructor
    · intro h
      let x : D.support := ⟨(j,S),(D.mem _ _).mpr ⟨t,h⟩⟩
      refine ⟨query D x,List.mem_map.mpr ⟨x,by simp,rfl⟩,rfl,rfl,?_⟩
      exact D.unique j S _ _ ((D.mem _ _).mp x.property).choose_spec h
    rintro ⟨q,m,rfl,rfl,rfl⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact ((D.mem _ _).mp x.property).choose_spec
  rw [queries,List.map_map]
  exact (Finset.nodup_toList _).map (show Function.Injective
    (fun x : D.support => x.val) from Subtype.val_injective)

theorem orderedTimes {s : List ℝ} {x : ℝ} (y : ℝ → ℝ) :
    Times x (s.map (fun t => (t,y t))) ↔ increasingFrom x s := by
  induction s generalizing x with
  | nil => exact Iff.rfl
  | cons a s ih => simp [Times,increasingFrom,ih]

theorem Tracks.grid (h : Tracks D B) (j : Fin n) :
    D.nodes j = thresholdKeys B j := by
  have a := (orderedTimes _).mp (D.sorted j (fun _ => 0))
  have b := normalizedBundleData_ordered B _ (groupStar_mem B j)
  rw [groupStar_thresholds] at b
  apply ((increasingFrom_iff _ _).mp a).2.eq_of_mem_iff ((increasingFrom_iff _ _).mp b).2
  intro t
  rw [D.cover,thresholdKeys_mem]
  constructor
  · rintro ⟨S,e⟩
    obtain ⟨q,m,jq,_,tq⟩ := (h _ _ _).mp e
    exact ⟨q,List.mem_filter.mpr ⟨m,decide_eq_true jq⟩,tq⟩
  rintro ⟨q,m,eq⟩
  obtain ⟨p,l⟩ := List.mem_filter.mp m
  exact ⟨q.sources,(h _ _ _).mpr ⟨q,p,of_decide_eq_true l,rfl,eq⟩⟩

def points (D : Report (Fin n)) (Y : Fin n → ℝ → ℝ) (j : Fin n) :=
  (D.nodes j).map fun t => (t,Y j t)

def Exact (D : Report (Fin n)) (α : Row n ℝ) (Y : Fin n → ℝ → ℝ) :=
  ∀ j S t, D.asks j S t → Y j t = ∑ i ∈ S, α i

def Chart (D : Report (Fin n)) (α : Row n ℝ) (Y : Fin n → ℝ → ℝ) :=
  (∀ i, 0 < α i) ∧ Exact D α Y ∧ ∀ j, PL.strictPoints 0 0 (points D Y j)

theorem strict_iff {x y : ℝ} {ps : List (ℝ × ℝ)} :
    PL.strictPoints x y ps ↔ increasingFrom x (ps.map Prod.fst) ∧
      increasingFrom y (ps.map Prod.snd) := by
  induction ps generalizing x y with
  | nil => simp [PL.strictPoints,increasingFrom]
  | cons p ps ih =>
    simp only [PL.strictPoints,List.map_cons,increasingFrom,ih]
    tauto

theorem Tracks.rowValue (h : Tracks D B) (o : Exact D α Y) (j : Fin n)
    (k : Knot n ℝ) (hk : k ∈ (groupStar B j).knots) (c : Row n ℝ) (hc : c ∈ k.sources) :
    rowEval c α = Y j k.threshold := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hk
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp hc
  obtain ⟨r,a⟩ := List.mem_filter.mp m
  obtain ⟨v,b⟩ := List.mem_filter.mp r
  exact (rowEval_gainBundle q.sources α).trans (o j q.sources t
    ((h _ _ _).mpr ⟨q,v,of_decide_eq_true b,rfl,of_decide_eq_true a⟩)).symm

theorem Tracks.points_eq (h : Tracks D B) (o : Exact D α Y) (j : Fin n) :
    (groupStar B j).points α = points D Y j := by
  unfold points
  rw [h.grid,← groupStar_thresholds,Star.points,List.map_map]
  apply List.map_congr_left
  intro k m
  exact Prod.ext rfl (h.rowValue o _ _ m _
    (normalizedBundleData_reps _ _ (groupStar_mem _ _) _ m))

theorem Tracks.toBase (h : Tracks D B) (t : Chart D α Y) :
    base (normalizedBundleData B) α := by
  refine ⟨t.1,?_⟩
  intro st hs
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
  constructor
  · intro k m c u
    exact (h.rowValue t.2.1 j k m c u).trans
      (h.rowValue t.2.1 j k m _ (normalizedBundleData_reps _ _ hs k m)).symm
  rw [(star_grid_base_and_curvature _ α (h.points_eq t.2.1 j)).1]
  exact (strict_iff.mp (t.2.2 j)).2

theorem Tracks.toChart (h : Tracks D B) (b : base (normalizedBundleData B) α) :
    ∃ Y, Chart D α Y := by
  let Y := fun j t => rowEval (groupRepresentative B j t) α
  have o : Exact D α Y := by
    intro j S t e
    have m := (h.grid j) ▸ (D.cover j t).mpr ⟨S,e⟩
    obtain ⟨q,r,u,v,w⟩ := (h _ _ _).mp e
    have t1 : q ∈ targetQueries B j := List.mem_filter.mpr ⟨r,decide_eq_true u⟩
    have t2 : q ∈ queryBucket B j t := List.mem_filter.mpr ⟨t1,decide_eq_true w⟩
    have t3 : gainBundleRow S ∈ (groupKnot B j t).sources :=
      List.mem_map.mpr ⟨q,t2,congrArg gainBundleRow v⟩
    exact ((b.2 _ (groupStar_mem B j)).1 _ (List.mem_map.mpr ⟨t,m,rfl⟩) _ t3).symm.trans
      (rowEval_gainBundle S α)
  refine ⟨Y,b.1,o,fun j => strict_iff.mpr ⟨?_,?_⟩⟩
  · simpa [points,List.map_map,Function.comp_def] using
      (orderedTimes _).mp (D.sorted j (Y j))
  rw [← (star_grid_base_and_curvature _ α (h.points_eq o j)).1]
  exact (b.2 _ (groupStar_mem _ _)).2

theorem Tracks.base_iff (h : Tracks D B) (α : Row n ℝ) :
    base (normalizedBundleData B) α ↔ ∃ Y, Chart D α Y :=
  ⟨h.toChart,fun ⟨_,t⟩ => h.toBase t⟩

end
end MSS.Link
#check MSS.Link.records
#print axioms MSS.Link.records
#check MSS.Link.Tracks.grid
#print axioms MSS.Link.Tracks.grid
#check MSS.Link.Tracks.points_eq
#print axioms MSS.Link.Tracks.points_eq
#check MSS.Link.Tracks.base_iff
#print axioms MSS.Link.Tracks.base_iff
