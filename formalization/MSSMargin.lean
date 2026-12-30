import MSSProjection

/-! A common margin for the strict differences in the endpoint test.
Times are data. The variables are the valuation and the heights. -/

namespace MSS.Interval
open PL Set
noncomputable section
variable {ι E : Type} [DecidableEq ι]

def Margins (δ : ℝ) (y : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | p :: ps => δ ≤ p.2-y ∧ Margins δ p.2 ps

def WeakGain (γ δ : ℝ) (W : Finset ι → ℝ) :=
  W ∅ = 0 ∧ (∀ i S, i ∉ S → δ ≤ Marg W i S) ∧
    (∀ i S T, S ⊆ T → i ∉ T → Marg W i T ≤ Marg W i S) ∧
    ∀ i T, i ∉ T → γ * W {i} ≤ Marg W i T

def WeakTest (σ δ : ℝ) (ps : List (ℝ × ℝ)) :=
  Margins δ 0 ps ∧ Run σ 0 0 (start 0 0 ps) ps

variable [Fintype ι]

def Constraints (D : Survey ι E) (γ : ℝ) (σ : ι → ℝ) (δ : ℝ)
    (W : Finset ι → ℝ) (Y : ι → ℝ → ℝ) :=
  WeakGain γ δ W ∧ W Finset.univ = 1 ∧
  (∀ j, Y j 0 = 0 ∧ WeakTest (σ j) δ ((D.grid j).map (fun t => (t,Y j t)))) ∧
  ∀ e, Y (D.pay e) (D.lo e) ≤ W (D.gift e) ∧ W (D.gift e) ≤ Y (D.pay e) (D.hi e)

def Program (D : Survey ι E) (γ : ℝ) (σ : ι → ℝ) : Set ℝ :=
  Icc 0 1 ∩ {δ | ∃ W Y, Constraints D γ σ δ W Y}

private theorem uniform {I : Type} [Fintype I] (P : I → ℝ → Prop)
    (h : ∀ i, ∃ b > (0:ℝ), ∀ d ≤ b, P i d) :
    ∃ b > (0:ℝ), ∀ d ≤ b, ∀ i, P i d := by
  classical
  suffices a : ∀ s : Finset I, ∃ b > (0:ℝ), ∀ d ≤ b, ∀ i ∈ s, P i d by
    simpa using a Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨b,p,k⟩ := h i
    obtain ⟨c,q,m⟩ := ih
    refine ⟨min b c,lt_min p q,?_⟩
    intro d e j r
    rcases Finset.mem_insert.mp r with rfl|r
    · exact k d (e.trans (min_le_left _ _))
    exact m d (e.trans (min_le_right _ _)) j r

theorem gainMargin {γ : ℝ} {W : Finset ι → ℝ} (g : Gain γ W) :
    ∃ b > (0:ℝ), ∀ d ≤ b, WeakGain γ d W := by
  obtain ⟨b,p,h⟩ := uniform (fun i d => ∀ S, i ∉ S → d ≤ Marg W i S)
    (fun i => uniform (fun S d => i ∉ S → d ≤ Marg W i S) (fun S => by
      by_cases n : i ∉ S
      · exact ⟨_,g.pos i S n,fun _ e _ => e⟩
      exact ⟨1,zero_lt_one,fun _ _ v => (n v).elim⟩))
  exact ⟨b,p,fun d r => ⟨g.zero,h d r,g.sub,g.floor⟩⟩

theorem heightMargin {x y : ℝ} {ps : List (ℝ × ℝ)} (p : strictPoints x y ps) :
    ∃ b > (0:ℝ), ∀ d ≤ b, Margins d y ps := by
  induction ps generalizing x y with
  | nil => exact ⟨1,zero_lt_one,fun _ _ => trivial⟩
  | cons a ps ih =>
    obtain ⟨b,q,h⟩ := ih p.2.2
    exact ⟨min (a.2-y) b,lt_min (sub_pos.mpr p.2.1) q,fun d e =>
      ⟨e.trans (min_le_left _ _),h d (e.trans (min_le_right _ _))⟩⟩

theorem strictMargin {x y d : ℝ} {ps : List (ℝ × ℝ)} (p : 0 < d) (s : Times x ps)
    (a : Margins d y ps) : strictPoints x y ps := by
  induction ps generalizing x y with
  | nil => trivial
  | cons z ps ih => exact ⟨s.1,sub_pos.mp (p.trans_le a.1),ih s.2 a.2⟩

variable (D : Survey ι E) (γ : ℝ) (σ : ι → ℝ)

theorem positiveMargin : System D γ σ ↔ ∃ δ ∈ Program D γ σ, 0 < δ := by
  constructor
  · rintro ⟨W,Y,g,c,h,o⟩
    obtain ⟨a,u,w⟩ := gainMargin g
    obtain ⟨b,v,q⟩ := uniform
      (fun j d => Margins d 0 ((D.grid j).map (fun t => (t,Y j t))))
      (fun j => heightMargin (h j).2.1)
    let d := min 1 (min a b)
    have p : 0 < d := lt_min zero_lt_one (lt_min u v)
    have n : d ≤ min a b := min_le_right _ _
    exact ⟨d,⟨⟨p.le,min_le_left _ _⟩,W,Y,w d (n.trans (min_le_left _ _)),c,
      fun j => ⟨(h j).1,q d (n.trans (min_le_right _ _)) j,(h j).2.2⟩,o⟩,p⟩
  rintro ⟨d,⟨_,W,Y,⟨z,g,k,b⟩,c,h,o⟩,p⟩
  exact ⟨W,Y,⟨z,fun i S n => p.trans_le (g i S n),k,b⟩,c,
    fun j => ⟨(h j).1,strictMargin p (D.sorted j (Y j)) (h j).2.1,(h j).2.2⟩,o⟩

end
end MSS.Interval
#check MSS.Interval.positiveMargin
#print axioms MSS.Interval.positiveMargin
