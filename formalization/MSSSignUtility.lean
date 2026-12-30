import MSSDirectFour
import MSSPreferences

/-! The sign restriction on the trade domain suffices, even though the
utility constructed by interpolation implements an exact difference. -/
namespace MSS.Binary
open PL Utility
noncomputable section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {γ u w h k : ℝ}

def SameSign (a b : ℝ) := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)

theorem SameSign.zero {a b : ℝ} (p : SameSign a b) : a = 0 ↔ b = 0 := by
  simp only [le_antisymm_iff,← not_lt,p.1,p.2]

theorem SameSign.votes {a v c : ℝ} (p : SameSign a (v-c)) (s y : Bool) :
    vote s y a 0 ↔ vote s y v c := by
  have x : 0 < a ↔ c < v := p.1.trans sub_pos
  have z : a < 0 ↔ v < c := p.2.trans sub_neg
  cases s <;> cases y <;> simp [vote,← not_lt,x,z]

def Reference (W : Finset ι → ℝ) (L : ι → ℝ → ℝ) (U : (ι → ℝ) → ℝ) :=
  Continuous U ∧ StrictMono U ∧ U 0 = 0 ∧
  ∀ S : Finset ι, S.Nonempty → ∀ j, j ∉ S → ∀ t : ℝ, 0 ≤ t →
    SameSign (U (trade S j t)) (W S-L j t)

theorem signExact (D : Report ι) (γ : ℝ) (H : Shape) :
    Model D γ H ↔
    ∃ W L U, Gain γ W ∧ (∀ j, Loss (L j) ∧ H (L j)) ∧ Reference W L U ∧
      ∀ j S t, D.asks j S t → U (trade S j t) = 0 := by
  constructor
  · rintro ⟨W,L,g,p,a⟩
    obtain ⟨U,c,i,z,r⟩ := implementation (W := W) (L := L)
      (fun j S n => sub_pos.mp (g.pos j S n)) g.zero
      (fun j => (p j).1.2.2.1) (fun j => (p j).1.1) (fun j => (p j).1.2.1)
    refine ⟨W,L,U,g,p,⟨c,i,z,fun S _ j n t u => by rw [r _ _ n t u]; exact ⟨Iff.rfl,Iff.rfl⟩⟩,?_⟩
    intro j S t e
    obtain ⟨_,n,l⟩ := D.legal _ _ _ e
    rw [r _ _ n _ l.le,a _ _ _ e,sub_self]
  rintro ⟨W,L,U,g,p,⟨_,_,_,r⟩,a⟩
  refine ⟨W,L,g,p,?_⟩
  intro j S t e
  obtain ⟨b,n,l⟩ := D.legal _ _ _ e
  exact (sub_eq_zero.mp ((r S b j n t l.le).zero.mp (a j S t e))).symm

theorem signVotes (m : Menu ι) (γ : ℝ) (s : Bool) (H : Shape) :
    Direct m γ s H ↔
    ∃ W L U, Gain γ W ∧ (∀ j, Loss (L j) ∧ H (L j)) ∧ Reference W L U ∧
      AtReference m s U := by
  constructor
  · intro h
    obtain ⟨W,L,U,g,p,c,i,z,r,q⟩ := (utilityVotes _ _ _ _).mp h
    exact ⟨W,L,U,g,p,⟨c,i,z,fun S _ j n t u => by rw [r _ _ n t u]; exact ⟨Iff.rfl,Iff.rfl⟩⟩,q⟩
  rintro ⟨W,L,U,g,p,⟨_,_,z,r⟩,a⟩
  refine ⟨W,L,g,p,?_⟩
  intro q e
  obtain ⟨b,n,l,v⟩ := a q e
  rw [z] at v
  exact ⟨b,n,l,((r _ b _ n _ l.le).votes _ _).mp v⟩

theorem singletonVotes (m : Menu ι) (u : ∀ q ∈ m, ∃ i, q.1.2 = {i})
    (b : Bool) (ho : γ ≤ 1) (h : Direct m γ b anyLoss) :
    Direct m γ b (signed 1) ∧ Direct m γ b (signed (-1)) ∧ Direct m γ b either := by
  obtain ⟨R,c,d,a⟩ := direct_iff.mp h
  have single : Space.Single R := by
    intro j S t e
    obtain ⟨q,k,f⟩ := List.mem_map.mp (c j S t e)
    obtain ⟨i,g⟩ := u q k
    exact ⟨i,(congrArg Prod.snd f).symm.trans g⟩
  have p := Space.weaken ((implemented_iff _ _ _).mp ((model_any _ _).mp d))
  obtain ⟨f,g,t⟩ := Space.singleBoth R single p ho
  exact ⟨direct_iff.mpr ⟨R,c,(model_signed _ _ _).mpr f,a⟩,
    direct_iff.mpr ⟨R,c,(model_signed _ _ _).mpr g,a⟩,
    direct_iff.mpr ⟨R,c,(model_either _ _).mpr t,a⟩⟩

theorem otherAdditive (F : Four ι) (hu : 0 < u) (hw : u < w) (hh : w < h) (hk : h < k)
    (i j l m : Bool) (ne : ¬ (i = true ∧ j = false ∧ l = false ∧ m = true)) :
    ∃ (W : Finset ι → ℝ) (L v : ι → ℝ → ℝ),
      (∀ γ : ℝ, γ ≤ 1 → Gain γ W) ∧ (∀ j, Loss (L j) ∧ either (L j)) ∧
      (∀ j, Continuous (v j) ∧ StrictMono (v j) ∧ v j 0 = 0 ∧ v j 1 = W {j} ∧
        ∀ t : ℝ, 0 ≤ t → v j (-t) = -L j t) ∧
      AtReference (posted F u w h k i j l m) true (fun z => ∑ j, v j (z j)) := by
  have d : Direct (posted F u w h k i j l m) 1 true either := by
    by_contra bad
    exact ne (((directFour F hu hw hh hk zero_le_one le_rfl i j l m true).2.mp bad).1)
  obtain ⟨W,L,g,p,a⟩ := d
  obtain ⟨v,b,f⟩ := additiveRealization g (L := L) (fun i => (p i).1)
  refine ⟨W,L,v,fun _ r => Adjust.relax g r,p,b,?_⟩
  intro q e
  obtain ⟨c,n,z,t⟩ := a q e
  refine ⟨c,n,z,?_⟩
  dsimp only
  rw [f _ _ n _ z.le,show (∑ j, v j ((0:ι → ℝ) j)) = 0 from
    Finset.sum_eq_zero fun j _ => (b j).2.2.1]
  exact (SameSign.votes ⟨Iff.rfl,Iff.rfl⟩ _ _).mpr t

end
end MSS.Binary
#check MSS.Binary.signExact
#print axioms MSS.Binary.signExact
#check MSS.Binary.signVotes
#print axioms MSS.Binary.signVotes
#check MSS.Binary.singletonVotes
#print axioms MSS.Binary.singletonVotes
#check MSS.Binary.otherAdditive
#print axioms MSS.Binary.otherAdditive
