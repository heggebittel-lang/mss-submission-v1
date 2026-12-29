import MSSZeroVariation
import MSSReportTurns
namespace MSS.Variation
open PL
noncomputable section

def checkRow (τ A : ℝ) (K : ℕ) (l : List (ℝ × ℝ)) :=
  strictPoints 0 0 l ∧ (l = [] ∨ ∃ (ps : List (ℝ × ℝ)) (b y d : ℝ) (p : List ℝ),
    l = ps ++ [(b,y)] ∧ 0 < d ∧
    slopes (interpolate 0 0 A l) 0 (l.map Prod.fst) = p ++ [d] ∧
    (∀ z ∈ l, 0 ≤ τ*(z.2-A*z.1)) ∧ anchored τ A (p ++ [d,terminal τ A d]) ≤ K)

def onAll (τ A : ℝ) (K : ℕ) (L : ℝ → ℝ) :=
  Loss L ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ τ*(L t-A*t)) ∧
    ∀ s, Grid 0 s → anchored τ A (slopes L 0 s) ≤ K

theorem finalSlope (L : ℝ → ℝ) (m : StrictMono L) (x b : ℝ) (s : List ℝ)
    (g : Grid x (s ++ [b])) : ∃ d p, 0 < d ∧ slopes L x (s ++ [b]) = p ++ [d] := by
  induction s generalizing x with
  | nil =>
    exact ⟨secant L x b,[],div_pos (sub_pos.mpr (m g.1)) (sub_pos.mpr g.1),rfl⟩
  | cons y s ih =>
    obtain ⟨d,p,u,v⟩ := ih y g.2
    exact ⟨d,secant L x y :: p,u,congrArg (List.cons (secant L x y)) v⟩

theorem rowGrid (τ A : ℝ) (K : ℕ) (l : List (ℝ × ℝ)) (ha : 0 < A) (sort : Times 0 l) :
    checkRow τ A K l ↔ ∃ L, onAll τ A K L ∧ PL.Fits L l := by
  have real (s) (h : strictPoints 0 0 s) : Loss (interpolate 0 0 A s) := by
    obtain ⟨c,m,z,_⟩ := interpolate_spec _ _ _ _ ha h
    exact ⟨c.continuousOn,m.strictMonoOn _,z,unbounded _ _ _ _ ha h⟩
  constructor
  · rintro ⟨h,rfl|⟨ps,b,y,d,p,rfl,hd,f,u,v⟩⟩
    · refine ⟨_,⟨real [] h,?_,?_⟩,by simp [PL.Fits]⟩
      · simp [interpolate,affinePiece]
      intro s g
      apply (anchored_bound τ A ha [] h s g).trans
      simp [anchored,slopes,ν,signs,steps,edge]
      split_ifs <;> simp [count,cost]
    · simp only [List.map_append,List.map_cons,List.map_nil] at f
      obtain ⟨L,a,_,m,r,w⟩ := (gridWith τ A b y d K ps p ha hd h Loss real f).mpr ⟨u,v⟩
      exact ⟨L,⟨a,r,w⟩,m⟩
  · rintro ⟨L,⟨a,r,w⟩,m⟩
    have h := strict_of_loss a 0 0 le_rfl a.2.2.1 l sort m
    refine ⟨h,?_⟩
    by_cases e : l = []
    · exact Or.inl e
    right
    have splitLast : ∃ ps z, l = ps ++ [z] := ⟨l.dropLast,l.getLast e,(List.dropLast_append_getLast e).symm⟩
    obtain ⟨ps,⟨b,y⟩,rfl⟩ := splitLast
    have g := grid_knots _ _ _ h
    simp only [List.map_append,List.map_cons,List.map_nil] at g
    obtain ⟨d,p,hd,f⟩ := finalSlope _ (interpolate_spec _ _ _ _ ha h).2.1 0 b _ g
    exact ⟨ps,b,y,d,p,rfl,hd,by simpa using f,
      (gridWith τ A b y d K ps p ha hd h Loss real f).mp ⟨L,a,a.2.2.1,m,r,w⟩⟩

theorem reportGrid {ι : Type} (D : Report ι) (W : Finset ι → ℝ)
    (pos : ∀ j, 0 < W {j}) (τ : ℝ) (K : ℕ) :
    (∃ Y : ι → ℝ → ℝ, (∀ j S t, D.asks j S t → Y j t = W S) ∧
      ∀ j, checkRow τ (W {j}) K ((D.nodes j).map fun t => (t,Y j t))) ↔
    (∃ L : ι → ℝ → ℝ, (∀ j S t, D.asks j S t → L j t = W S) ∧
      ∀ j, onAll τ (W {j}) K (L j)) := by
  constructor
  · rintro ⟨Y,v,k⟩
    choose L a m using fun j => (rowGrid _ _ _ _ (pos j) (D.sorted j (Y j))).mp (k j)
    refine ⟨L,?_,a⟩
    intro j S t e
    exact (m j (t,Y j t) (List.mem_map.mpr ⟨t,(D.cover j t).mpr ⟨S,e⟩,rfl⟩)).trans (v j S t e)
  · rintro ⟨L,v,a⟩
    refine ⟨L,v,fun j => (rowGrid _ _ _ _ (pos j) (D.sorted j (L j))).mpr ⟨L j,a j,?_⟩⟩
    intro z h
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
    rfl
end
end MSS.Variation
#check MSS.Variation.reportGrid
#print axioms MSS.Variation.reportGrid
