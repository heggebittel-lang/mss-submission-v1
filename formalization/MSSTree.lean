import MSSDirectVotes

/-! Finite adaptive designs. Each path records the offers actually made
and counts every quote, even when a trade is used more than once. -/

namespace MSS.Binary
open PL
variable {ι : Type}

inductive Tree (ι : Type) where
  | done
  | ask (trade : ι × Finset ι) (price : ℝ) (no yes : Tree ι)

def Tree.paths : Tree ι → List (Menu ι)
  | .done => [[]]
  | .ask u p a b =>
      a.paths.map (List.cons (u,p,false)) ++ b.paths.map (List.cons (u,p,true))

def schedule : List ((ι × Finset ι) × ℝ) → Tree ι
  | [] => .done
  | (u,p)::r => .ask u p (schedule r) (schedule r)

def offers (m : Menu ι) := m.map (fun q => (q.1,q.2.1))

theorem scheduled (m : Menu ι) : m ∈ (schedule (offers m)).paths := by
  induction m with
  | nil => simp [offers,schedule,Tree.paths]
  | cons q m ih =>
    rcases q with ⟨u,p,y⟩
    change (u,p,y)::m ∈ (schedule ((u,p)::offers m)).paths
    rw [schedule,Tree.paths,List.mem_append]
    cases y
    · exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

variable [DecidableEq ι] {s : Bool} {γ : ℝ} {H : Shape}

def pathCosts (ι : Type) [DecidableEq ι] (γ : ℝ) (s : Bool) (H : Shape) : Set ℕ :=
  {n | ∃ (T : Tree ι) (m : Menu ι), m ∈ T.paths ∧ m.length = n ∧
    Direct m γ s anyLoss ∧ ¬ Direct m γ false H}

theorem path_eq (ι : Type) [DecidableEq ι] (γ : ℝ) (s : Bool) (H : Shape) :
    pathCosts ι γ s H = directCosts ι γ s H := by
  ext n
  constructor
  · exact fun ⟨_,m,_,h⟩ => ⟨m,h⟩
  exact fun ⟨m,h⟩ => ⟨_,m,scheduled m,h⟩

variable [Fintype ι]

omit [Fintype ι] in
/-- Realized-path lower bound for every decision tree, using the
same price comparisons as the nonadaptive test. -/
theorem pathLower {T : Tree ι} {m : Menu ι} {n : ℕ} (p : m ∈ T.paths)
    (fit : Direct m γ s anyLoss) (rej : ¬ Direct m γ false H)
    (b : IsLeast (directCosts ι γ s H) n) : n ≤ m.length := by
  have h : m.length ∈ pathCosts ι γ s H := ⟨T,m,p,rfl,fit,rej⟩
  rw [path_eq] at h
  exact b.2 h

private theorem onePath (m : Menu ι) (s : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ((∃ η, Direct m η s anyLoss) → ∀ γ, 0 < γ → γ ≤ ε → Direct m γ s (signed (-1))) := by
  by_cases h : ∃ η, Direct m η s anyLoss
  · obtain ⟨η,k⟩ := h
    obtain ⟨D,_,u,a⟩ := direct_iff.mp k
    have c := Space.weaken ((implemented_iff _ _ _).mp ((model_any _ _).mp u))
    obtain ⟨ε,p,l,W,g,f⟩ := Space.endogenous D c
    refine ⟨ε,p,l,fun _ γ _ r => no_extra_quotes.mpr ⟨D,
      (model_signed D γ (-1)).mpr ⟨W,⟨g.zero,g.pos,g.sub,?_⟩,f⟩,a⟩⟩
    intro i S n
    have pos : 0 < W {i} := by simpa [Marg,g.zero] using g.pos i ∅ (by simp)
    exact (mul_le_mul_of_nonneg_right r pos.le).trans (g.floor i S n)
  exact ⟨1,zero_lt_one,le_rfl,fun f => (h f).elim⟩

theorem finitePaths (P : List (Menu ι)) (s : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m ∈ P, (∃ η, Direct m η s anyLoss) →
      ∀ γ, 0 < γ → γ ≤ ε → Direct m γ s (signed (-1)) := by
  induction P with
  | nil => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | cons m P ih =>
    obtain ⟨r,p,b,h⟩ := ih
    obtain ⟨d,u,_,l⟩ := onePath m s
    refine ⟨min d r,lt_min u p,(min_le_right _ _).trans b,?_⟩
    intro t a f γ g k
    rcases List.mem_cons.mp a with rfl|q
    · exact l f γ g (k.trans (min_le_left _ _))
    exact h _ q f γ g (k.trans (min_le_right _ _))

/-- A single floor works across all paths, all feasible response patterns
and both strict and weak conventions. The concave fits retain strict votes. -/
theorem treeFloor (T : Tree ι) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m ∈ T.paths, ∀ (s : Bool) (η : ℝ),
      Direct m η s anyLoss → ∀ γ, 0 < γ → γ ≤ ε →
      Direct m γ s (signed (-1)) ∧ Direct m γ false either := by
  obtain ⟨r,p,b,h⟩ := finitePaths T.paths false
  obtain ⟨d,u,_,l⟩ := finitePaths T.paths true
  refine ⟨min d r,lt_min u p,(min_le_right _ _).trans b,?_⟩
  intro m a s η f γ g k
  have yes : Direct m γ s (signed (-1)) := by
    cases s
    · exact h _ a ⟨_,f⟩ γ g (k.trans (min_le_right _ _))
    exact l _ a ⟨_,f⟩ γ g (k.trans (min_le_left _ _))
  refine ⟨yes,?_⟩
  obtain ⟨D,z,w⟩ := no_extra_quotes.mp yes
  have ok := Space.free_of_fixed (Or.inr rfl) ((model_signed _ _ _).mp z)
  refine no_extra_quotes.mpr ⟨D,(model_either _ _).mpr ok,?_⟩
  intro q e
  obtain ⟨t,y,v⟩ := w q e
  exact ⟨t,y,weak v⟩

theorem finiteListFloor (P : List ((ι × Finset ι) × ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m : Menu ι, offers m = P → ∀ (s : Bool) (η : ℝ),
      Direct m η s anyLoss → ∀ γ, 0 < γ → γ ≤ ε →
      Direct m γ s (signed (-1)) ∧ Direct m γ false either := by
  obtain ⟨ε,p,b,h⟩ := treeFloor (schedule P)
  exact ⟨ε,p,b,fun m e => h m (by rw [← e]; exact scheduled m)⟩

end MSS.Binary
#check MSS.Binary.path_eq
#print axioms MSS.Binary.path_eq
#check MSS.Binary.pathLower
#print axioms MSS.Binary.pathLower
#check MSS.Binary.treeFloor
#print axioms MSS.Binary.treeFloor
#check MSS.Binary.finiteListFloor
#print axioms MSS.Binary.finiteListFloor
