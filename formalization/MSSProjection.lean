import MSSInterval
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! Closedness of the scalar projection of a finite system of affine
inequalities. Eliminating one unrestricted coordinate retains non-strict
inequalities, even when there are no lower or no upper bounds. -/

namespace MSS.Projection
open Set
noncomputable section
open scoped Classical

variable {α : Type}

def move (x : α → ℝ) (i : α) (z : ℝ) : α → ℝ :=
  fun j => if j = i then x j + z else x j

abbrev Expr (α : Type) := ℝ → (α → ℝ) → ℝ
abbrev Pred (α : Type) := ℝ → (α → ℝ) → Prop

def LinearIn (f : Expr α) :=
  (∀ x, Continuous (fun d => f d x)) ∧
  ∀ i, ∃ a : ℝ, ∀ d x z, f d (move x i z) = f d x + a*z

theorem constant (c : ℝ) : LinearIn (α := α) (fun _ _ => c) :=
  ⟨fun _ => continuous_const,fun _ => ⟨0,by simp⟩⟩

theorem parameter : LinearIn (α := α) (fun d _ => d) :=
  ⟨fun _ => continuous_id,fun _ => ⟨0,by simp⟩⟩

theorem coordinate (i : α) : LinearIn (fun _ x => x i) := by
  refine ⟨fun _ => continuous_const,fun j => ⟨if i = j then 1 else 0,?_⟩⟩
  intro d x z
  by_cases h : i = j <;> simp [move,h]

variable {f g : Expr α}

theorem LinearIn.sub (h : LinearIn f) (k : LinearIn g) :
    LinearIn (fun d x => f d x - g d x) := by
  refine ⟨fun x => (h.1 x).sub (k.1 x),fun i => ?_⟩
  obtain ⟨a,p⟩ := h.2 i
  obtain ⟨b,q⟩ := k.2 i
  exact ⟨a-b,fun d x z => by simp only [p,q]; ring⟩

theorem LinearIn.scale (h : LinearIn f) (a : ℝ) :
    LinearIn (fun d x => a * f d x) := by
  refine ⟨fun x => continuous_const.mul (h.1 x),fun i => ?_⟩
  obtain ⟨b,q⟩ := h.2 i
  exact ⟨a*b,fun d x z => by simp only [q]; ring⟩

theorem LinearIn.div (h : LinearIn f) (a : ℝ) :
    LinearIn (fun d x => f d x / a) := by
  refine ⟨fun x => (h.1 x).div_const a,fun i => ?_⟩
  obtain ⟨b,q⟩ := h.2 i
  exact ⟨b/a,fun d x z => by simp only [q]; ring⟩

/-- A conjunction of finitely many weak inequalities. -/
def System (P : Pred α) :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Expr α), (∀ i, LinearIn (f i)) ∧
    ∀ d x, P d x ↔ ∀ i, 0 ≤ f i d x

variable {P Q : Pred α}

theorem System.congr (h : System P) (e : ∀ d x, P d x ↔ Q d x) : System Q := by
  obtain ⟨I,m,f,l,k⟩ := h
  exact ⟨I,m,f,l,fun d x => (e d x).symm.trans (k d x)⟩

theorem always : System (α := α) (fun _ _ => True) :=
  ⟨Unit,inferInstance,fun _ => fun _ _ => 0,fun _ => constant 0,by simp⟩

theorem LinearIn.le (h : LinearIn f) (k : LinearIn g) :
    System (fun d x => f d x ≤ g d x) :=
  ⟨Unit,inferInstance,fun _ => fun d x => g d x - f d x,fun _ => k.sub h,by simp⟩

theorem System.and (h : System P) (k : System Q) :
    System (fun d x => P d x ∧ Q d x) := by
  obtain ⟨I,m,f,a,b⟩ := h
  obtain ⟨J,n,g,c,e⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim f g,?_,?_⟩
  · rintro (i|j)
    · exact a i
    exact c j
  intro d x
  simp [b,e,Sum.forall]

theorem LinearIn.eq (h : LinearIn f) (k : LinearIn g) :
    System (fun d x => f d x = g d x) :=
  ((h.le k).and (k.le h)).congr (fun _ _ => le_antisymm_iff.symm)

theorem all {I : Type} [Fintype I] {p : I → Pred α} (h : ∀ i, System (p i)) :
    System (fun d x => ∀ i, p i d x) := by
  unfold System at h
  choose J m f a b using h
  let : ∀ i, Fintype (J i) := m
  refine ⟨Σ i, J i,inferInstance,fun w => f w.1 w.2,fun w => a w.1 w.2,?_⟩
  intro d x
  simp [b,Sigma.forall]

theorem bounds {I J : Type} [Fintype I] [Fintype J] (lo : I → ℝ) (hi : J → ℝ) :
    (∃ z, (∀ i, lo i ≤ z) ∧ (∀ j, z ≤ hi j)) ↔ ∀ i j, lo i ≤ hi j := by
  constructor
  · exact fun ⟨_,p,q⟩ i j => (p i).trans (q j)
  intro h
  by_cases n : Nonempty I
  · obtain ⟨i,_,p⟩ := Finset.exists_max_image Finset.univ lo (by exact Finset.univ_nonempty)
    exact ⟨lo i,fun j => p j (Finset.mem_univ j),h i⟩
  by_cases m : Nonempty J
  · obtain ⟨j,_,p⟩ := Finset.exists_min_image Finset.univ hi (by exact Finset.univ_nonempty)
    exact ⟨hi j,fun i => (n ⟨i⟩).elim,fun i => p i (Finset.mem_univ i)⟩
  exact ⟨0,fun i => (n ⟨i⟩).elim,fun j => (m ⟨j⟩).elim⟩

theorem eliminate {I : Type} [Fintype I] (a b : I → ℝ) :
    (∃ z, ∀ i, 0 ≤ a i + b i*z) ↔
      (∀ i : {i // b i = 0}, 0 ≤ a i.val) ∧
      ∀ i : {i // 0 < b i}, ∀ j : {i // b i < 0},
        (0-a i.val)/b i.val ≤ (0-a j.val)/b j.val := by
  let lo := fun i : {i // 0 < b i} => (0-a i.val)/b i.val
  let hi := fun i : {i // b i < 0} => (0-a i.val)/b i.val
  rw [← bounds lo hi]
  constructor
  · rintro ⟨z,p⟩
    refine ⟨fun i => by simpa [i.property] using p i.val,z,fun i => ?_,fun j => ?_⟩
    · exact (div_le_iff₀ i.property).mpr (by linarith [p i.val])
    exact (le_div_iff_of_neg j.property).mpr (by linarith [p j.val])
  rintro ⟨e,z,p,q⟩
  refine ⟨z,fun i => ?_⟩
  rcases lt_trichotomy (b i) 0 with h|h|h
  · have r := (le_div_iff_of_neg h).mp (q ⟨i,h⟩)
    linarith
  · simpa [h] using e ⟨i,h⟩
  have r := (div_le_iff₀ h).mp (p ⟨i,h⟩)
  linarith

theorem System.project (h : System P) (j : α) :
    System (fun d x => ∃ z, P d (move x j z)) := by
  obtain ⟨I,m,f,l,e⟩ := h
  choose b r using fun i => (l i).2 j
  have zero : System (fun d x => ∀ i : {i // b i = 0}, 0 ≤ f i.val d x) :=
    all (fun i => (constant 0).le (l i.val))
  have pair : System (fun d x => ∀ i : {i // 0 < b i}, ∀ k : {i // b i < 0},
      (0-f i.val d x)/b i.val ≤ (0-f k.val d x)/b k.val) :=
    all (fun i => all (fun k => (((constant 0).sub (l i.val)).div _).le
      (((constant 0).sub (l k.val)).div _)))
  refine (zero.and pair).congr ?_
  intro d x
  rw [← eliminate (fun i => f i d x) b]
  simp only [e,r]


/-- Eliminate an arbitrary finite set of coordinates. -/
def Free (P : Pred α) (s : Finset α) : Pred α :=
  fun d x => ∃ y, P d y ∧ ∀ j, j ∉ s → y j = x j

theorem System.free (h : System P) (s : Finset α) : System (Free P s) := by
  induction s using Finset.induction_on with
  | empty =>
    refine h.congr ?_
    intro d x
    constructor
    · exact fun a => ⟨x,a,fun _ _ => rfl⟩
    rintro ⟨y,p,q⟩
    rwa [← show y = x from funext fun j => q j (by simp)]
  | @insert i s _ ih =>
    refine (ih.project i).congr ?_
    intro d x
    constructor
    · rintro ⟨z,y,p,q⟩
      refine ⟨y,p,fun j a => ?_⟩
      simp at a
      rw [q j a.2]
      simp [move,a.1]
    rintro ⟨y,p,q⟩
    refine ⟨y i-x i,y,p,fun j a => ?_⟩
    by_cases r : j = i
    · subst j; simp [move]
    simp [move,r,q j (by simp [r,a])]

theorem System.closed [Fintype α] (h : System P) :
    IsClosed {d | ∃ x, P d x} := by
  obtain ⟨I,_,f,l,e⟩ := h.free Finset.univ
  have eq : {d | ∃ x, P d x} = ⋂ i, {d | 0 ≤ f i d 0} := by
    ext d
    simpa [Free] using e d 0
  rw [eq]
  exact isClosed_iInter fun i => isClosed_le continuous_const ((l i).1 0)

end
end MSS.Projection
#check MSS.Projection.eliminate
#print axioms MSS.Projection.eliminate
#check MSS.Projection.System.closed
#print axioms MSS.Projection.System.closed
