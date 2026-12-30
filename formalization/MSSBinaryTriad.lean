import MSSEightWitness

/-! Appendix G.2. Both singletons have unit value and exactly the
same indifference threshold. The answers at the posted prices are strict. -/
namespace MSS.Binary
open PL Three
noncomputable section
variable {ι : Type} [DecidableEq ι] {γ δ : ℝ}

def threePrice (γ : ℝ) (yes : Bool) : ℝ := if yes then 1+γ/2 else 3

def threeMenu (G : Gifts ι) (γ : ℝ) (yes : Bool) : Menu ι :=
  [((G.J,{G.A}),1,yes),((G.J,{G.B}),1,yes),((G.J,{G.A,G.B}),threePrice γ yes,!yes)]

def unitGifts (S : Finset ι) := ∑ _i ∈ S, (1:ℝ)

def shiftedSingle (δ : ℝ) (yes : Bool) := if yes then 1+δ else 1-δ
def shiftedPair (γ δ : ℝ) (yes : Bool) := if yes then 1+γ/2-δ else 3+δ

theorem weakImpossible (G : Gifts ι) (hg : 0 < γ) (y : Bool) :
    ¬ Direct (threeMenu G γ y) γ false (signed (if y then -1 else 1)) := by
  rintro ⟨W,L,k,l,o⟩
  let p := threePrice γ y
  have i := (o ((G.J,{G.A}),1,y) (by simp [threeMenu])).2.2.2
  have j := (o ((G.J,{G.B}),1,y) (by simp [threeMenu])).2.2.2
  have u := (o ((G.J,{G.A,G.B}),p,!y) (by simp [threeMenu,p])).2.2.2
  have pos := (l G.J).1.2.1 (le_refl (0:ℝ)) (show (0:ℝ) ≤ 1 by norm_num)
    (show (0:ℝ) < 1 by norm_num)
  rw [(l G.J).1.2.2.1] at pos
  have pp : 1 < p := by unfold p threePrice; split <;> linarith
  have shape := (l G.J).2
  unfold signed at shape
  have sl := shape.slope_mono_adjacent (le_refl (0:ℝ))
    ((show (0:ℝ) ≤ 1 by norm_num).trans pp.le) (show (0:ℝ) < 1 by norm_num) pp
  simp only [(l G.J).1.2.2.1,mul_zero,sub_zero,div_one] at sl
  have bound := (le_div_iff₀ (sub_pos.mpr pp)).mp sl
  cases y with
  | false =>
    have sub := k.sub G.A ∅ {G.B} (by simp) (by simp [G.ab])
    simp [Marg,k.zero] at sub
    norm_num [p,threePrice,vote] at i j u bound
    linarith
  | true =>
    have floor := k.floor G.A {G.B} (by simp [G.ab])
    unfold Marg at floor
    simp [p,threePrice,vote] at i j u bound
    nlinarith [mul_le_mul_of_nonneg_left i hg.le]

theorem appendixG3 (G : Gifts ι) (hg : 0 < γ) (hu : γ ≤ 1)
    (a : 0 < δ) (b : δ < γ/4) (y : Bool) :
    Gain γ (unitGifts (ι := ι)) ∧
    (∃ L, Loss L ∧ L (shiftedSingle δ y) = 1 ∧ L (shiftedPair γ δ y) = 2 ∧
      Quoted (threeMenu G γ y) true unitGifts (fun _ => L)) ∧
    ¬ Direct (threeMenu G γ y) γ false (signed (if y then -1 else 1)) := by
  have g : Gain 1 (unitGifts (ι := ι)) :=
    (additive_iff _).mpr ⟨fun _ => 1,fun _ => zero_lt_one,fun _ => rfl⟩
  let x := shiftedSingle δ y
  let z := shiftedPair γ δ y
  let p := threePrice γ y
  have hx : 0 < x := by cases y <;> simp [x,shiftedSingle] <;> linarith
  have hz : x < z := by cases y <;> simp [x,z,shiftedSingle,shiftedPair] <;> linarith
  have hp : 0 < p := by
    cases y <;> simp [p,threePrice]
    linarith
  obtain ⟨L,l,e,f,_⟩ := triple (P := False) hx hz (lt_add_one z) (x := 1)
    (y := 2) (z := 3) (by norm_num) (by norm_num) (by norm_num) (fun h => h.elim)
  have v : vote true y 1 (L 1) :=
    (threshold_vote l.1 zero_lt_one hx e true y).mp
      (by cases y <;> simp [reply,x,shiftedSingle,a])
  have w : vote true (!y) 2 (L p) :=
    (threshold_vote l.1 hp (hx.trans hz) f true (!y)).mp
      (by
        cases y <;> simp [reply,p,threePrice,z,shiftedPair,a]
        linarith)
  refine ⟨g.lower hu,⟨L,l.1,e,f,?_⟩,weakImpossible G hg y⟩
  intro q h
  simp only [threeMenu,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨by simp,by simp [G.ja],zero_lt_one,by simpa [unitGifts] using v⟩
  · exact ⟨by simp,by simp [G.jb],zero_lt_one,by simpa [unitGifts] using v⟩
  exact ⟨by simp,by simp [G.ja,G.jb],hp,by simpa [unitGifts,G.ab,p] using w⟩

end
end MSS.Binary
#check MSS.Binary.weakImpossible
#print axioms MSS.Binary.weakImpossible
#check MSS.Binary.appendixG3
#print axioms MSS.Binary.appendixG3
