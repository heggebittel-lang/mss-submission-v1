import MSSNextAudit
namespace MSS.Variation.Repeated
open PL

def MenuFit (L : ℝ → ℝ) (A b : ℝ) : List GapWidth → List ℝ → Prop
  | [], [] => True
  | (g,d)::s, x::xs =>
    0 < x ∧ L (b+g) = x ∧ L (b+g+d) = A+x ∧ MenuFit L A (b+g+d) s xs
  | _, _ => False

theorem menu_iff (L : ℝ → ℝ) (A b : ℝ) (s : List GapWidth) (h : Positive s)
    (loss : Loss L) (hb : 0 < b) :
    (∃ xs, MenuFit L A b s xs) ↔ increments L A b s := by
  induction s generalizing b with
  | nil => exact ⟨fun _ => trivial,fun _ => ⟨[],trivial⟩⟩
  | cons p s ih =>
    obtain ⟨g,d⟩ := p
    obtain ⟨hg,hd⟩ := h (g,d) (by simp)
    have nb : 0 < b+g+d := by linarith
    have k := ih (b+g+d) (fun p q => h p (by simp [q])) nb
    constructor
    · rintro ⟨_ | ⟨x,xs⟩,q⟩
      · exact q.elim
      obtain ⟨_,a,z,r⟩ := q
      exact ⟨by linarith,k.mp ⟨xs,r⟩⟩
    intro q
    obtain ⟨xs,r⟩ := k.mpr q.2
    have pos : 0 < b+g := by linarith
    have v : 0 < L (b+g) := by
      have e := loss.2.1 (le_refl (0:ℝ)) pos.le pos
      simpa [loss.2.2.1] using e
    exact ⟨L (b+g)::xs,v,rfl,by have eq := q.1; linarith,r⟩

def MenuBudgets (b : ℝ) (s : List GapWidth) : Set ℕ :=
  { k | ∃ (L : ℝ → ℝ) (A : ℝ) (xs : List ℝ), Loss L ∧ 0 < A ∧ L b = A ∧ MenuFit L A b s xs ∧
      ∀ t, Grid 0 t → ν (slopes L 0 t) ≤ k }

theorem menuMinimum (b : ℝ) (hb : 0 < b) (s : List GapWidth) (h : Positive s) :
    IsLeast (MenuBudgets b s) (ν (1/b :: s.map (fun p => 1/p.2))) := by
  have eq : MenuBudgets b s = Budgets b s := by
    ext k
    constructor
    · rintro ⟨L,A,xs,loss,pos,v,menu,cap⟩
      exact ⟨L,A,loss,pos,v,(menu_iff L A b s h loss hb).mp ⟨xs,menu⟩,cap⟩
    rintro ⟨L,A,loss,pos,v,inc,cap⟩
    obtain ⟨xs,menu⟩ := (menu_iff L A b s h loss hb).mpr inc
    exact ⟨L,A,xs,loss,pos,v,menu,cap⟩
  rw [eq]
  exact minimum b hb s h
end MSS.Variation.Repeated
#check MSS.Variation.Repeated.menuMinimum
#print axioms MSS.Variation.Repeated.menuMinimum

