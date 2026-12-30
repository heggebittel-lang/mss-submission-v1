import MSSFreeOne
import Kodd.SharpSigns
import Mathlib.Tactic.FinCases

/-! A column-by-column certificate for a physical questionnaire
with distinct thresholds in each payment group. -/
namespace MSS.Tables
open Kodd MSS.Singleton
noncomputable section
variable {n : ℕ}
abbrev Columns (n : ℕ) := Fin n → List (CompensationArc n)

def support (C : Columns n) : Finset (CompensationArc n) :=
  Finset.univ.filter fun e => e ∈ C (arcTarget e)

@[simp] theorem mem_support (C : Columns n) (e : CompensationArc n) :
    e ∈ support C ↔ e ∈ C (arcTarget e) := by simp [support]

def Ordered (C : Columns n) (a : CompensationArc n → ℝ) :=
  (∀ j, ∀ e ∈ C j, arcTarget e = j) ∧ ∀ j, increasingFrom 0 ((C j).map a)

def grid (a : CompensationArc n → ℝ) (x : Row n ℝ) (es : List (CompensationArc n)) :=
  es.map (fun e => (a e,x (arcSource e)))

def ColumnTest (C : Columns n) (a : CompensationArc n → ℝ) (τ : Ori) (k : ℕ)
    (x : Row n ℝ) (j : Fin n) :=
  increasingFrom 0 ((C j).map (fun e => x (arcSource e))) ∧
    reversalAtMost τ k (differences (x j) (pointSlopes 0 0 (grid a x (C j))))

variable {C : Columns n} {a : CompensationArc n → ℝ}

theorem Ordered.positive (h : Ordered C a) : ∀ e ∈ support C, 0 < a e := by
  intro e he
  exact increasingFrom_all_lt _ _ (h.2 (arcTarget e)) _ (List.mem_map.mpr
    ⟨e,(mem_support _ _).mp he,rfl⟩)

theorem Ordered.columns (h : Ordered C a) (τ : Ori) (k : ℕ) (x : Row n ℝ) :
    fixedAt (singletonData (support C) a h.positive) τ k x ↔
      (∀ i, 0 < x i) ∧ ∀ j, ColumnTest C a τ k x j := by
  have cover (j e) : e ∈ C j ↔ e ∈ support C ∧ arcTarget e = j := by
    rw [mem_support]
    exact ⟨fun u => ⟨by rw [h.1 j e u]; exact u,h.1 j e u⟩,fun ⟨u,v⟩ => v ▸ u⟩
  have hi (e : CompensationArc n) (he : e ∈ support C) (f : CompensationArc n)
      (hf : f ∈ support C) (hj : arcTarget e = arcTarget f) (ht : a e = a f) : e = f :=
    List.inj_on_of_nodup_map (((increasingFrom_iff 0 _).mp (h.2 (arcTarget e))).2).nodup
      ((cover _ _).mpr ⟨he,rfl⟩) ((cover _ _).mpr ⟨hf,hj.symm⟩) ht
  have key (st : Star n ℝ) (hs : st ∈ (singletonData (support C) a h.positive).stars) :
      ColumnTest C a τ k x st.target ↔
        increasingFrom 0 (gainValues st x) ∧ reversalAtMost τ k (curvature st x) := by
    obtain ⟨v,w⟩ := star_grid_base_and_curvature st x
      (singleton_star_grid st hs (C st.target) (cover _) (h.2 _) x)
    rw [v,w]
    simp only [ColumnTest,grid,List.map_map,Function.comp_def]
  constructor
  · intro p
    refine ⟨p.1.1,fun j => ?_⟩
    have q := groupStar_mem (singletonQueries (support C) a h.positive) j
    exact (key _ q).mpr ⟨(p.1.2 _ q).2,p.2 _ q⟩
  rintro ⟨p,r⟩
  exact ⟨⟨p,fun st hs => ⟨singleton_star_no_ties st hs hi x,((key st hs).mp (r _)).1⟩⟩,
    fun st hs => ((key st hs).mp (r _)).2⟩

def allStarts (_ : Ori) := True

theorem exactCompletion {G : Columns n} (h : Ordered C a) (g : Ordered G a)
    (u : support G = Finset.univ) (P : Ori → Prop) (ok : P .plus) {d : ℕ} (hd : 0 < d)
    (m : IsLeast (localOrders (support C) a h.positive P) d)
    {x : Row n ℝ} (p : fixedAt (singletonData (support G) a g.positive) .plus 1 x) :
    IsLeast (localOrders (support G) a g.positive P) 1 ∧
    IsLeast (fullOrders (support C) a P) 1 := by
  have v := completion m
  rw [min_eq_right hd] at v
  refine ⟨⟨⟨.plus,ok,_,p⟩,?_⟩,v⟩
  rintro k ⟨τ,t,w⟩
  have z : completeFeasible a (fun e => g.positive e (by rw [u]; exact Finset.mem_univ _)) τ k := by
    have lift (E : Finset (CompensationArc n)) (ha : ∀ e ∈ E, 0 < a e)
        (eq : E = Finset.univ) (f : singletonFeasible E a ha τ k) :
        completeFeasible a (fun e => g.positive e (by rw [u]; exact Finset.mem_univ _)) τ k := by
      subst E
      exact f
    exact lift _ g.positive u w
  exact v.2 ⟨τ,t,a,_,fun _ _ => rfl,z⟩

end
end MSS.Tables
#check MSS.Tables.Ordered.columns
#print axioms MSS.Tables.Ordered.columns
#check MSS.Tables.exactCompletion
#print axioms MSS.Tables.exactCompletion
