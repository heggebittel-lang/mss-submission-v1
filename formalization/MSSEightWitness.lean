import MSSDirectFour
import MSSShortRows

namespace MSS
open PL Three Binary
noncomputable section

theorem Gain.lower {ι : Type} [DecidableEq ι] {W : Finset ι → ℝ}
    {γ δ : ℝ} (g : Gain γ W) (h : δ ≤ γ) : Gain δ W := by
  refine ⟨g.zero,g.pos,g.sub,fun i S n => ?_⟩
  have a : 0 < W {i} := by simpa [Marg,g.zero] using g.pos i ∅ (by simp)
  exact (mul_le_mul_of_nonneg_right h a.le).trans (g.floor i S n)

namespace Three
def prizes (S : Finset (Fin 3)) := ∑ i ∈ S, (![1,2,4] : Fin 3 → ℝ) i

variable {γ a b c d e f g h : ℝ}

theorem prizesFit (hu : γ ≤ 1) (ha : 0 < a) (ab : a < b) (bc : b < c)
    (hd : 0 < d) (de : d < e) (ef : e < f) (hg : 0 < g) (gh : g < h) :
    Gain γ prizes ∧ ∃ L : Fin 3 → ℝ → ℝ, (∀ j, Loss (L j)) ∧
      ∀ j S t, (design a b c d e f g h).raw.asks j S t → L j t = prizes S := by
  have gain : Gain 1 prizes :=
    (additive_iff _).mpr ⟨![1,2,4],by intro i; fin_cases i <;> norm_num,fun _ => rfl⟩
  obtain ⟨X,lx,x1,x2,x3⟩ := triple (P := False) ha ab bc (x := 2) (y := 4) (z := 6)
    (by norm_num) (by norm_num) (by norm_num) (fun p => p.elim)
  obtain ⟨Y,ly,y1,y2,y3⟩ := triple (P := False) hd de ef (x := 1) (y := 4) (z := 5)
    (by norm_num) (by norm_num) (by norm_num) (fun p => p.elim)
  obtain ⟨Z,lz,z1,z2,_⟩ := triple (P := False) hg gh (lt_add_one h)
    (x := 1) (y := 2) (z := 3) (by norm_num) (by norm_num) (by norm_num) (fun p => p.elim)
  let L : Fin 3 → ℝ → ℝ := ![X,Y,Z]
  refine ⟨gain.lower hu,L,?_,((design a b c d e f g h).raw_spec.matches _ _).mpr ?_⟩
  · intro i
    fin_cases i
    · exact lx.1
    · exact ly.1
    exact lz.1
  have p1 : prizes {1,2} = 6 := by
    rw [prizes, Finset.sum_pair (by decide)]
    change (2:ℝ)+4 = 6
    norm_num
  have p0 : prizes {0,2} = 5 := by
    rw [prizes, Finset.sum_pair (by decide)]
    change (1:ℝ)+4 = 5
    norm_num
  have p (i) : prizes {i} = (![1,2,4] : Fin 3 → ℝ) i := Finset.sum_singleton _ _
  exact ⟨⟨fun _ => x1.trans (p 1).symm,fun _ => x2.trans (p 2).symm,fun _ => x3.trans p1.symm⟩,
    ⟨fun _ => y2.trans (p 2).symm,fun _ => y1.trans (p 0).symm,fun _ => y3.trans p0.symm⟩,
    fun _ => z1.trans (p 0).symm,fun _ => z2.trans (p 1).symm,fun v => (lt_irrefl _ v).elim⟩

theorem commonPrizes (hp : 0 < γ) (hu : γ ≤ 1) :
    Gain γ prizes ∧ ∀ a b c d e f g h : ℝ, Near a 1 → Near b (1+1/γ) → Near c (2+1/γ) →
      Near d 1 → Near e (3/2) → Near f (5/2) → Near g 1 → Near h 2 →
      let R := (design a b c d e f g h).raw
      R.support.card = 8 ∧ (∃ L : Fin 3 → ℝ → ℝ, (∀ j, Loss (L j)) ∧
        ∀ j S t, R.asks j S t → L j t = prizes S) ∧ ¬ Implemented R γ True := by
  have hh : 1 ≤ 1/γ := (one_le_div hp).mpr hu
  refine ⟨((additive_iff prizes).mpr
    ⟨![1,2,4],by intro i; fin_cases i <;> norm_num,fun _ => rfl⟩).lower hu,?_⟩
  intro a b c d e f g h p q r u v w x y
  obtain ⟨n,_,z⟩ := rawOpenEight hp hu a b c d e f g h p q r u v w x y
  refine ⟨n,?_,z⟩
  unfold Near at *
  exact (prizesFit (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g) (h := h)
    hu (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)).2

end Three

namespace Binary

def shifted8 (γ δ : ℝ) : Data :=
  design (1-δ) (1+1/γ+δ) (2+1/γ-δ) (1+δ) (3/2-δ) (5/2+δ) 1 2

/-- The entire interval of shifts includes the one-eighth shift in Appendix G. -/
theorem shiftedVotes {γ δ : ℝ} (hg : 0 < γ) (hu : γ ≤ 1) (a : 0 < δ) (b : δ < 1/4) :
    Gain γ prizes ∧ (∃ L : Fin 3 → ℝ → ℝ, (∀ j, Loss (L j)) ∧
      ∀ j S t, (shifted8 γ δ).raw.asks j S t → L j t = prizes S) ∧
    ∀ q ∈ (prices γ).map toTrade, records (shifted8 γ δ).raw true q := by
  have i := one_div_pos.mpr hg
  have v := prizesFit (a := 1-δ) (b := 1+1/γ+δ) (c := 2+1/γ-δ)
    (d := 1+δ) (e := 3/2-δ) (f := 5/2+δ) (g := 1) (h := 2)
    hu (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by norm_num)
  refine ⟨v.1,v.2,?_⟩
  intro q h
  obtain ⟨t,e,rfl⟩ := List.mem_map.mp h
  apply (records_iff (shifted8 γ δ).raw_spec true t).mpr
  have t0 : time (shifted8 γ δ) 0 = 1-δ := rfl
  have t1 : time (shifted8 γ δ) 1 = 1+1/γ+δ := rfl
  have t2 : time (shifted8 γ δ) 2 = 2+1/γ-δ := rfl
  have t3 : time (shifted8 γ δ) 3 = 3/2-δ := rfl
  have t4 : time (shifted8 γ δ) 4 = 1+δ := rfl
  have t5 : time (shifted8 γ δ) 5 = 5/2+δ := rfl
  have t6 : time (shifted8 γ δ) 6 = 1 := rfl
  have t7 : time (shifted8 γ δ) 7 = 2 := rfl
  have k := inv_pos.mpr hg
  simp only [prices,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [seen,reply,t0,t1,t2,t3,t4,t5,t6,t7] <;> repeat' first | constructor | linarith

theorem appendixG8 {γ : ℝ} (hg : 0 < γ) (hu : γ ≤ 1) :
    (∀ q ∈ (prices γ).map toTrade, records (shifted8 γ (1/8)).raw true q) ∧
    Direct ((prices γ).map toTrade) γ true anyLoss ∧
    ¬ Direct ((prices γ).map toTrade) γ false either := by
  obtain ⟨g,⟨L,l,a⟩,f⟩ := shiftedVotes hg hu (δ := 1/8) (by norm_num) (by norm_num)
  refine ⟨f,⟨prizes,L,g,fun j => ⟨l j,trivial⟩,record_votes l a f⟩,?_⟩
  intro p
  obtain ⟨R,u,b⟩ := no_extra_quotes.mp p
  have w := (encode_spec R).behavior γ True
  exact exclude8 hg hu ⟨_,w.mp ((model_either _ _).mp u),
    fun q h => (records_iff (encode_spec R) false q).mp (b _ (List.mem_map.mpr ⟨q,h,rfl⟩))⟩

end Binary
end
end MSS
#check MSS.Three.commonPrizes
#print axioms MSS.Three.commonPrizes
#check MSS.Binary.shiftedVotes
#print axioms MSS.Binary.shiftedVotes
#check MSS.Binary.appendixG8
#print axioms MSS.Binary.appendixG8
