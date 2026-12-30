import MSSBundleCurve
import MSSRawThree

namespace MSS.BundleCone
open PL

variable {ι : Type} {m : ℕ} {J : ι} {S : ℕ → Finset ι} {t : Fin m → ℝ}

def OrderData (J : ι) (S : ℕ → Finset ι) (t : Fin m → ℝ) (R : Report ι) :=
  ∀ j B x, R.asks j B x ↔ j = J ∧ ∃ i : Fin m, S (i.val+1) = B ∧ t i = x

def Attainable (S : ℕ → Finset ι) (m : ℕ) :=
  ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ ∀ i < m, 0 < delta S a i

theorem strictRange {f : ℕ → ℝ} (p : ∀ i < m, f i < f (i+1)) {a b : ℕ}
    (l : a < b) (u : b ≤ m) : f a < f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have z := p b (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|v
    · exact z
    exact (ih v (by omega)).trans z

theorem orderedLabels (S : ℕ → Finset ι) (s : S 0 = ∅) (base : Attainable S m) :
    (∀ i : Fin m, (S (i.val+1)).Nonempty) ∧ Function.Injective (fun i : Fin m => S (i.val+1)) := by
  obtain ⟨a,_,d⟩ := base
  have h (i : ℕ) (p : i < m) : bundleValue a (S i) < bundleValue a (S (i+1)) :=
    sub_pos.mp (d i p)
  have noneq (i j) (l : i < j) (u : j ≤ m) : S i ≠ S j := by
    have e := strictRange h l u
    intro q
    rw [q] at e
    exact lt_irrefl _ e
  constructor
  · intro i
    exact Finset.nonempty_iff_ne_empty.mpr (by rw [← s]; exact (noneq 0 _ (by omega) i.isLt).symm)
  intro i j eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with p|p|p
  · exact (noneq _ _ (Nat.succ_lt_succ p) j.isLt eq).elim
  · exact p
  exact (noneq _ _ (Nat.succ_lt_succ p) i.isLt eq.symm).elim

variable [DecidableEq ι] [Fintype ι]

theorem orderReport (J : ι) (S : ℕ → Finset ι) (s : S 0 = ∅) (base : Attainable S m)
    (legal : ∀ i : Fin m, J ∉ S (i.val+1)) (t : Fin m → ℝ) (p : ∀ i, 0 < width t i) :
    ∃ R, OrderData J S t R ∧ R.support.card = m := by
  have labels := orderedLabels S s base
  have incTime (i : ℕ) (h : i < m) : clock t i < clock t (i+1) :=
    sub_pos.mp ((clock_gap t i h).symm ▸ p ⟨i,h⟩)
  have pos (i : Fin m) : 0 < t i := by
    simpa [clock,stretch] using strictRange incTime (Nat.zero_lt_succ i.val) i.isLt
  let asks := fun j B x => j = J ∧ ∃ i : Fin m, S (i.val+1) = B ∧ t i = x
  have hl : ∀ j B x, asks j B x → B.Nonempty ∧ j ∉ B ∧ 0 < x := by
    rintro _ _ _ ⟨rfl,i,rfl,rfl⟩
    exact ⟨labels.1 i,legal i,pos i⟩
  have hu : ∀ j B x y, asks j B x → asks j B y → x = y := by
    rintro _ _ _ _ ⟨_,i,rfl,rfl⟩ ⟨_,j,q,rfl⟩
    exact congrArg t (labels.2 q).symm
  let R := ofAsks asks hl hu
  let f := fun i : Fin m => (J,S (i.val+1))
  have inj : Function.Injective f := fun _ _ h => labels.2 (congrArg Prod.snd h)
  have eq : R.support = Finset.univ.image f := by
    ext ⟨j,B⟩
    rw [Report.mem,Finset.mem_image]
    constructor
    · rintro ⟨_,rfl,i,rfl,rfl⟩
      exact ⟨i,Finset.mem_univ _,rfl⟩
    rintro ⟨i,_,q⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    exact ⟨_,rfl,i,rfl,rfl⟩
  exact ⟨R,fun _ _ _ => Iff.rfl,by rw [eq,Finset.card_image_of_injective _ inj]; simp⟩

theorem OrderData.fixed_iff {R : Report ι} (h : OrderData J S t R) (σ : ℝ) :
    Fixed R 1 σ ↔ Curve S t σ := by
  rw [fixed_curve]
  constructor
  · rintro ⟨W,L,g,l,o⟩
    obtain ⟨a,p,e⟩ := (additive_iff W).mp g
    refine ⟨a,p,L J,(l J).1,fun i => ?_,(l J).2⟩
    exact (o J _ _ ((h _ _ _).mpr ⟨rfl,i,rfl,rfl⟩)).trans (e _)
  rintro ⟨a,p,L,l,o,f⟩
  refine ⟨bundleValue a,fun _ => L,(additive_iff _).mpr ⟨a,p,fun _ => rfl⟩,fun _ => ⟨l,f⟩,?_⟩
  intro j B x q
  obtain ⟨_,i,rfl,rfl⟩ := (h _ _ _).mp q
  exact o i


theorem OrderData.consistent {R : Report ι} (h : OrderData J S t R) (s : S 0 = ∅)
    (base : Attainable S m) (p : ∀ i, 0 < width t i) : Implemented R 1 False := by
  obtain ⟨a,x,d⟩ := base
  have c : Curve S t 0 := (curve_iff S s t p 0).mpr ⟨a,x,d,by simp⟩
  obtain ⟨W,L,g,l,o⟩ := (fixed_curve R 1 0).mp ((h.fixed_iff 0).mpr c)
  exact (implemented_iff R 1 False).mpr ⟨W,L,g,fun j => ⟨(l j).1,fun q => q.elim⟩,o⟩

def Excludes (J : ι) (S : ℕ → Finset ι) (m : ℕ) (σ : ℝ) :=
  ∃ U : Set (Fin m → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ t ∈ U,
    (∀ i, 0 < width t i) ∧ ∃ R, OrderData J S t R ∧ R.support.card = m ∧
      Implemented R 1 False ∧ ¬ Fixed R 1 σ

theorem rawFailure (J : ι) (S : ℕ → Finset ι) (s : S 0 = ∅) (base : Attainable S m)
    (legal : ∀ i : Fin m, J ∉ S (i.val+1)) (σ : ℝ) (bad : OpenFailure S m σ) :
    Excludes J S m σ := by
  obtain ⟨U,o,n,b⟩ := bad
  refine ⟨U,o,n,fun t u => ?_⟩
  obtain ⟨p,h⟩ := b t u
  obtain ⟨R,k,c⟩ := orderReport J S s base legal t p
  exact ⟨p,R,k,c,k.consistent s base p,fun q => h ((k.fixed_iff σ).mp q)⟩

def AlwaysFits (J : ι) (S : ℕ → Finset ι) (m : ℕ) (σ : ℝ) :=
  ∀ t : Fin m → ℝ, (∀ i, 0 < width t i) →
    ∃ R, OrderData J S t R ∧ R.support.card = m ∧ Fixed R 1 σ

theorem proposition3 (J : ι) (S : ℕ → Finset ι) (s : S 0 = ∅) (base : Attainable S m)
    (legal : ∀ i : Fin m, J ∉ S (i.val+1)) :
    (AlwaysFits J S m 1 ↔ Fresh S m) ∧
    (AlwaysFits J S m (-1) ↔ Rays (m := m) (cone S)) ∧
    (¬ Fresh S m → Excludes J S m 1) ∧
    (¬ Rays (m := m) (cone S) → Excludes J S m (-1)) := by
  have eq (σ) : AlwaysFits J S m σ ↔
      ∀ t : Fin m → ℝ, (∀ i, 0 < width t i) → Curve S t σ := by
    constructor
    · intro g t p
      obtain ⟨_,h,_,f⟩ := g t p
      exact (h.fixed_iff σ).mp f
    intro g t p
    obtain ⟨R,h,c⟩ := orderReport J S s base legal t p
    exact ⟨R,h,c,(h.fixed_iff σ).mpr (g t p)⟩
  exact ⟨(eq 1).trans (everyConvex S s m),(eq (-1)).trans (everyConcave S s base),
    fun h => rawFailure J S s base legal 1 (failConvex S s h),
    fun h => rawFailure J S s base legal (-1) (failConcave S s h)⟩

end MSS.BundleCone
#check MSS.BundleCone.orderReport
#print axioms MSS.BundleCone.orderReport
#check MSS.BundleCone.OrderData.fixed_iff
#print axioms MSS.BundleCone.OrderData.fixed_iff
#check MSS.BundleCone.proposition3
#print axioms MSS.BundleCone.proposition3
