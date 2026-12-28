import MSSGraph
namespace MSS.Unit
open Relation
variable {V : Type} [Fintype V] {G : Graph V}

def StrictPath (G : Graph V) (x y : V) :=
  ∃ a b, Reach G x a ∧ G.strict a b ∧ Reach G b y

theorem forceStrict {u : V → ℝ} (h : Fits G u) {x y : V} :
    (∀ v, Fits G v → v x < v y) ↔ StrictPath G x y := by
  refine ⟨?_,fun p _ hv => strictPath hv p⟩
  intro all
  by_contra n
  let H : Graph V := ⟨fun a b => G.weak a b ∨ (a = y ∧ b = x),G.strict,
    fun e => Or.inl (G.strict_weak e)⟩
  have path {a b : V} (p : Reach H a b) :
      Reach G a b ∨ (Reach G a y ∧ Reach G x b) := by
    induction p with
    | refl => exact Or.inl .refl
    | tail _ e ih =>
      rcases e with e|⟨rfl,rfl⟩
      · exact ih.imp (fun t => t.tail e) (fun t => ⟨t.1,t.2.tail e⟩)
      exact Or.inr ⟨ih.elim id And.left,.refl⟩
  have ok (a b : V) (e : H.strict a b) (p : Reach H b a) : False := by
    rcases path p with t|⟨l,r⟩
    · exact (h.2.2 a b e).not_ge (respects h t)
    exact n ⟨a,b,r,e,l⟩
  obtain ⟨v,hv⟩ := rank_fit H ok
  have g : Fits G v := ⟨hv.1,fun a b e => hv.2.1 a b (Or.inl e),hv.2.2⟩
  exact (all v g).not_ge (hv.2.1 y x (Or.inr ⟨rfl,rfl⟩))

omit [Fintype V] in
theorem forceEqual {u : V → ℝ} (h : Fits G u) {x y : V} :
    (∀ v, Fits G v → v x = v y) ↔ Reach G x y ∧ Reach G y x := by
  refine ⟨fun p => ⟨(forceWeak h).mp (fun v hv => (p v hv).le),
    (forceWeak h).mp (fun v hv => (p v hv).ge)⟩,?_⟩
  exact fun ⟨p,q⟩ _ hv => le_antisymm (respects hv p) (respects hv q)
end MSS.Unit

