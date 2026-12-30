import Kodd.OrderedLower
import Kodd.ZeroBudget

/-! Appendix H, zero order. Three legal trades always have a common
sign and linear loss rows. No feasibility assumption is needed. -/
namespace MSS.ThreeEdges
open Kodd Kodd.OrderedReport
noncomputable section
variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
abbrev Pair (n : ℕ) := Fin n × Fin n

def Certificate (E : Finset (Pair n)) (a : Pair n → F) :=
  ∃ (τ : Ori) (x l : Fin n → F), (∀ i, 0 < x i) ∧ (∀ j, 0 < l j) ∧
    (∀ e ∈ E, x e.1 = a e * l e.2) ∧ ∀ j, compatibleEntry (l j - x j) τ

variable {E : Finset (Pair n)} {a : Pair n → F}

private theorem rest {e f : Pair n} (c : E.card ≤ 3) (he : e ∈ E) (hf : f ∈ E)
    (ne : e ≠ f) {u v : Pair n} (hu : u ∈ E) (hv : v ∈ E)
    (u1 : u ≠ e) (u2 : u ≠ f) (v1 : v ≠ e) (v2 : v ≠ f) : u = v := by
  have l : ((E.erase e).erase f).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,hf⟩ : f ∈ E.erase e),
        Finset.card_erase_of_mem he]
    omega
  exact Finset.card_le_one_iff.mp l
    (Finset.mem_erase.mpr ⟨u2,Finset.mem_erase.mpr ⟨u1,hu⟩⟩)
    (Finset.mem_erase.mpr ⟨v2,Finset.mem_erase.mpr ⟨v1,hv⟩⟩)

/-- The ratios define one slope per payment good. All rows except at
most one have slope exactly equal to the anchor. -/
theorem fromRatios (p : ∀ e ∈ E, 0 < a e) (x : Fin n → F) (px : ∀ i, 0 < x i)
    (tie : ∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → x e.1/a e = x f.1/a f)
    (only : ∀ e ∈ E, ∀ f ∈ E, x e.1 ≠ a e*x e.2 → x f.1 ≠ a f*x f.2 → e.2 = f.2) :
    Certificate E a := by
  classical
  let arr (j : Fin n) := ∃ e ∈ E, e.2 = j
  let l (j) := if h : arr j then x h.choose.1 / a h.choose else x j
  have h (e) (m : e ∈ E) : l e.2 = x e.1 / a e := by
    have r : arr e.2 := ⟨e,m,rfl⟩
    rw [show l e.2 = _ from dif_pos r]
    exact tie _ r.choose_spec.1 _ m r.choose_spec.2
  have pos (j) : 0 < l j := by
    unfold l
    split
    · rename_i e
      exact div_pos (px _) (p _ e.choose_spec.1)
    exact px j
  have obs (e) (m : e ∈ E) : x e.1 = a e * l e.2 := by
    rw [h e m,mul_div_cancel₀ _ (p e m).ne']
  have changed (j) (d : l j ≠ x j) : ∃ e ∈ E, e.2 = j ∧ x e.1 ≠ a e*x e.2 := by
    have w : arr j := by by_contra b; exact d (dif_neg b)
    obtain ⟨e,m,rfl⟩ := w
    exact ⟨e,m,rfl,fun g => d (mul_left_cancel₀ (p e m).ne' ((obs e m).symm.trans g))⟩
  have zero (τ : Ori) (j) (u : l j = x j) : compatibleEntry (l j - x j) τ := by
    cases τ <;> simp [compatibleEntry,u]
  by_cases d : ∃ j, l j ≠ x j
  · obtain ⟨j,hj⟩ := d
    obtain ⟨e,m,rfl,ne⟩ := changed j hj
    refine ⟨chooseSign (l e.2-x e.2),x,l,px,pos,obs,?_⟩
    intro i
    by_cases u : l i = x i
    · exact zero _ i u
    obtain ⟨f,k,rfl,nf⟩ := changed i u
    rw [only f k e m nf ne]
    exact chooseSign_compatible _
  exact ⟨.plus,x,l,px,pos,obs,fun j => zero _ j (not_ne_iff.mp (fun u => d ⟨_,u⟩))⟩

theorem atMostThree (p : ∀ e ∈ E, 0 < a e) (legal : ∀ e ∈ E, e.1 ≠ e.2)
    (c : E.card ≤ 3) : Certificate E a := by
  classical
  by_cases double : ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ e.2 = f.2
  · obtain ⟨e,he,f,hf,ne,t⟩ := double
    let x (i : Fin n) := if (i,e.2) ∈ E then a (i,e.2) else 1
    have px (i) : 0 < x i := by
      unfold x
      split
      · exact p _ (by assumption)
      exact zero_lt_one
    have center : x e.2 = 1 := if_neg (fun m => legal _ m rfl)
    have unit (g : Pair n) (hg : g ∈ E) (v : g.2 = e.2) : x g.1 = a g*x g.2 := by
      rw [v,center,mul_one]
      unfold x
      rw [← v,Prod.mk.eta,if_pos hg]
    refine fromRatios p x px ?_ ?_
    · intro u hu v hv z
      by_cases eq : u.2 = e.2
      · rw [unit u hu eq,unit v hv (z.symm.trans eq),mul_comm (a u),mul_comm (a v),
          mul_div_cancel_right₀ _ (p u hu).ne',mul_div_cancel_right₀ _ (p v hv).ne',z]
      have avoid (w : Pair n) (q : w.2 = u.2) : w ≠ e ∧ w ≠ f :=
        ⟨fun b => eq (q.symm.trans (congrArg Prod.snd b)),
          fun b => eq (q.symm.trans ((congrArg Prod.snd b).trans t.symm))⟩
      rw [rest c he hf ne hu hv (avoid _ rfl).1 (avoid _ rfl).2 (avoid _ z.symm).1 (avoid _ z.symm).2]
    intro u hu v hv a1 a2
    have bad (w : Pair n) (m : w ∈ E) (d : x w.1 ≠ a w*x w.2) : w ≠ e ∧ w ≠ f :=
      ⟨fun r => d (unit w m (congrArg Prod.snd r)),
       fun r => d (unit w m ((congrArg Prod.snd r).trans t.symm))⟩
    exact congrArg Prod.snd (rest c he hf ne hu hv
      (bad u hu a1).1 (bad u hu a1).2 (bad v hv a2).1 (bad v hv a2).2)
  have inj (e) (he : e ∈ E) (f) (hf : f ∈ E) (z : e.2 = f.2) : e = f :=
    not_ne_iff.mp (fun d => double ⟨e,he,f,hf,d,z⟩)
  have tied (x : Fin n → F) (e) (he : e ∈ E) (f) (hf : f ∈ E) (z : e.2 = f.2) :
      x e.1/a e = x f.1/a f := by rw [inj e he f hf z]
  by_cases chain : ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧ f.1 ≠ e.2
  · obtain ⟨e,he,f,hf,ne,se⟩ := chain
    have te : f.2 ≠ e.2 := fun u => ne (inj e he f hf u.symm)
    let y := Function.update (fun _ : Fin n => (1:F)) f.2 (a f)⁻¹
    have py (j) : 0 < y j := by
      by_cases q : j = f.2
      · simpa [q,y] using inv_pos.mpr (p f hf)
      simp [y,q]
    let x := Function.update y e.2 (y e.1/a e)
    have px (j) : 0 < x j := by
      by_cases q : j = e.2
      · simpa [q,x] using div_pos (py e.1) (p e he)
      simpa [x,q] using py j
    have ue : x e.1 = a e*x e.2 := by
      simp [x,legal e he,mul_div_cancel₀ _ (p e he).ne']
    have uf : x f.1 = a f*x f.2 := by
      simp [x,se,te,y,legal f hf,mul_inv_cancel₀ (p f hf).ne']
    refine fromRatios p x px (tied x) ?_
    intro u hu v hv a1 a2
    exact congrArg Prod.snd (rest c he hf ne hu hv
      (by rintro rfl; contradiction) (by rintro rfl; contradiction)
      (by rintro rfl; contradiction) (by rintro rfl; contradiction))
  by_cases empty : E.Nonempty
  · obtain ⟨e,he⟩ := empty
    let x := Function.update (fun _ : Fin n => (1:F)) e.1 (a e)
    have px (j) : 0 < x j := by
      by_cases q : j = e.1
      · simpa [q,x] using p e he
      simp [x,q]
    have ok : x e.1 = a e*x e.2 := by simp [x,(legal e he).symm]
    refine fromRatios p x px (tied x) ?_
    intro u hu v hv a1 a2
    have target (w) (m : w ∈ E) (d : x w.1 ≠ a w*x w.2) : e.1 = w.2 :=
      not_ne_iff.mp (fun z => chain ⟨w,m,e,he,by rintro rfl; contradiction,z⟩)
    exact (target u hu a1).symm.trans (target v hv a2)
  exact fromRatios p (fun _ => 1) (fun _ => zero_lt_one) (tied (fun _ => 1))
    (fun u hu => (empty ⟨u,hu⟩).elim)

end
end MSS.ThreeEdges
#check MSS.ThreeEdges.atMostThree
#print axioms MSS.ThreeEdges.atMostThree
