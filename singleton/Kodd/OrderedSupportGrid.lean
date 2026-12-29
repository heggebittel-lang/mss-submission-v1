import Kodd.OrderedSupport
import Kodd.BehaviorStarGrids

set_option autoImplicit false

namespace Kodd.OrderedReport

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem Support.grid_points (S : Support n ι) (a : ι → ℝ) (ha : ∀ e, 0 < a e)
    (j : Fin n) (es : List ι) (hc : ∀ e, e ∈ es ↔ S.target e = j)
    (ho : increasingFrom 0 (es.map a)) (α : Row n ℝ) :
    (S.star a ha j).toStar.points α = es.map (fun e => (a e,α (S.source e))) := by
  let r (x y : ℝ × ℝ) := x.1 < y.1
  letI : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  letI : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have hl : ((S.star a ha j).toStar.points α).Pairwise r := by
    simpa only [Star.points,StarSpec.toStar,List.map_map,Function.comp_def,KnotClass.toKnot,
      List.pairwise_map,r] using (S.star a ha j).threshold_strict
  have hpo := ((increasingFrom_iff 0 _).mp ho).2
  have hr : (es.map (fun e => (a e,α (S.source e)))).Pairwise r := by
    simpa only [List.pairwise_map,r] using (List.pairwise_map.mp hpo)
  apply hl.eq_of_mem_iff hr
  simp only [Star.points,StarSpec.toStar,List.map_map,Function.comp_def,KnotClass.toKnot,rowEval_basis]
  intro p
  constructor
  · intro hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨e,he,het,her⟩ := (S.sources a ha j k hk _).mp k.rep_mem
    exact List.mem_map.mpr ⟨e,(hc e).mpr he,by rw [het,her]⟩
  · intro hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    have hj := (hc e).mp he
    obtain ⟨k,hk,hi,ht⟩ := S.observes a ha e
    rw [hj] at hk
    obtain ⟨f,hf,hft,hfs⟩ := (S.sources a ha j k hk _).mp k.rep_mem
    have hef := List.inj_on_of_nodup_map hpo.nodup ((hc f).mpr hf) he (hft.trans ht)
    subst f
    exact List.mem_map.mpr ⟨k,hk,by rw [ht,← hfs]⟩

theorem Support.grid_ties (S : Support n ι) (a : ι → ℝ) (ha : ∀ e, 0 < a e)
    (j : Fin n) (es : List ι) (hc : ∀ e, e ∈ es ↔ S.target e = j)
    (ho : increasingFrom 0 (es.map a)) (α : Row n ℝ) :
    ties (S.star a ha j).toStar α := by
  apply (exact_ties _ _).mpr
  intro k hk i hi
  obtain ⟨e,he,het,hes⟩ := (S.sources a ha j k hk i).mp hi
  obtain ⟨f,hf,hft,hfs⟩ := (S.sources a ha j k hk k.rep).mp k.rep_mem
  have hnd := ((increasingFrom_iff 0 _).mp ho).2.nodup
  have hef := List.inj_on_of_nodup_map hnd ((hc e).mpr he) ((hc f).mpr hf) (het.trans hft.symm)
  subst f
  exact congrArg α (hes.symm.trans hfs)

/-- A strictly threshold-ordered slot list describes the exact grid of the
    normalized star. This use of grids is confined to tie-free designs. -/
theorem Support.fixed_grid_iff (S : Support n ι) (a : ι → ℝ) (ha : ∀ e, 0 < a e)
    (arcs : Fin n → List ι) (hc : ∀ j e, e ∈ arcs j ↔ S.target e = j)
    (ho : ∀ j, increasingFrom 0 ((arcs j).map a)) (α : Row n ℝ) (τ : Ori) (K : ℕ) :
    fixedAt (S.normalize a ha).toData τ K α ↔
      (∀ i, 0 < α i) ∧ ∀ j, increasingFrom 0 ((arcs j).map (fun e => α (S.source e))) ∧
        reversalAtMost τ K (differences (α j) (pointSlopes 0 0
          ((arcs j).map (fun e => (a e,α (S.source e)))))) := by
  have hg (j : Fin n) := star_grid_base_and_curvature (S.star a ha j).toStar α
    (S.grid_points a ha j (arcs j) (hc j) (ho j) α)
  have hm (j : Fin n) : (S.star a ha j).toStar ∈ (S.normalize a ha).toData.stars :=
    List.mem_map.mpr ⟨_,S.star_mem a ha j,rfl⟩
  constructor
  · intro h
    refine ⟨h.1.1,fun j => ⟨?_,?_⟩⟩
    · have q := (h.1.2 _ (hm j)).2
      rw [(hg j).1] at q
      simpa only [List.map_map,Function.comp_def] using q
    · exact (hg j).2 ▸ h.2 _ (hm j)
  · rintro ⟨hp,h⟩
    refine ⟨⟨hp,?_⟩,?_⟩
    · intro st hs
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      refine ⟨S.grid_ties a ha j (arcs j) (hc j) (ho j) α,?_⟩
      rw [(hg j).1]
      simpa only [List.map_map,Function.comp_def] using (h j).1
    · intro st hs
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      exact (hg j).2.symm ▸ (h j).2

end Kodd.OrderedReport
