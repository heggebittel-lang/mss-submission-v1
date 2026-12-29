import MSSSingleton
open Kodd FinitePrecision
namespace MSS.Five
noncomputable section

def Good (L : ℝ → ℝ) (g : ℝ) :=
  Continuous L ∧ StrictMono L ∧ L 0 = 0 ∧
  ∃ τ : Ori, ConvexOn ℝ Set.univ (fun t => orientationWeight τ * L t) ∧
    ∀ t : ℝ, 0 ≤ t → orientationWeight τ * g * t ≤ orientationWeight τ * L t

theorem line (m g : ℝ) (h : 0 < m) : Good (fun t => m*t) g := by
  refine ⟨by fun_prop,fun _ _ e => mul_lt_mul_of_pos_left e h,mul_zero _,?_⟩
  obtain ⟨τ,c⟩ : ∃ τ : Ori, orientationWeight τ*g ≤ orientationWeight τ*m := by
    rcases le_total g m with l|l
    · exact ⟨.plus,by simpa [orientationWeight]⟩
    · exact ⟨.minus,by simpa [orientationWeight]⟩
  exact ⟨τ,by simpa [mul_assoc] using convex_affine (orientationWeight τ*m) 0,
    fun t ht => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right c ht⟩

theorem bend {u v x y : ℝ} (hu : 0 < u) (hv : u < v) (hx : 0 < x) (hy : x < y) :
    ∃ L : ℝ → ℝ, Good L (x/u) ∧ L u = x ∧ L v = y := by
  let m := x/u
  let k := (y-x)/(v-u)
  have mp : 0 < m := div_pos hx hu
  have kp : 0 < k := div_pos (by linarith) (by linarith)
  have mu : m*u = x := div_mul_cancel₀ _ hu.ne'
  have kv : k*(v-u) = y-x := div_mul_cancel₀ _ (by linarith)
  let L (t : ℝ) := if t ≤ u then m*t else x+k*(t-u)
  have mono : StrictMono L := by
    intro a b ab
    unfold L
    split_ifs <;> nlinarith
  obtain ⟨τ,c⟩ : ∃ τ : Ori, orientationWeight τ*m ≤ orientationWeight τ*k := by
    rcases le_total m k with l|l
    · exact ⟨.plus,by simpa [orientationWeight]⟩
    · exact ⟨.minus,by simpa [orientationWeight]⟩
  let w := orientationWeight τ
  change w*m ≤ w*k at c
  have e (t : ℝ) : w*L t = max (w*m*t+0) (w*k*t+(w*x-w*k*u)) := by
    unfold L
    rw [← mu]
    split
    next l =>
      rw [max_eq_left (by linarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr l)])]
      ring
    next l =>
      rw [max_eq_right (by linarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr (le_of_not_ge l))])]
      ring
  refine ⟨L,⟨?_,mono,by simp [L,hu.le],τ,?_,?_⟩,by simp [L,mu],by simp [L,hv.not_ge,kv]⟩
  · apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro t h
    change t = u at h
    simp [h,mu]
  · rw [show (fun t => orientationWeight τ * L t) = _ from funext e]
    exact convex_max (convex_affine _ _) (convex_affine _ _)
  · intro t _
    change w*m*t ≤ w*L t
    rw [e,add_zero]
    exact le_max_left _ _


variable {n : ℕ}
def Fit (S : Fin n → Finset (Fin n)) (a : Fin n → Fin n → ℝ) :=
  ∃ g : Fin n → ℝ, (∀ i, 0 < g i) ∧ ∀ j, ∃ L : ℝ → ℝ, Good L (g j) ∧ ∀ i ∈ S j, L (a j i) = g i

theorem small {s : Finset (Fin n)} {a g : Fin n → ℝ} (hg : ∀ i, 0 < g i)
    (ha : ∀ i ∈ s, 0 < a i) (h : s.card ≤ 1) (j : Fin n) :
    ∃ L : ℝ → ℝ, Good L (g j) ∧ ∀ i ∈ s, L (a i) = g i := by
  by_cases z : s.Nonempty
  · obtain ⟨i,m⟩ := z
    refine ⟨_,line (g i/a i) _ (div_pos (hg i) (ha i m)),?_⟩
    intro k e
    rw [Finset.card_le_one.mp h k e i m,div_mul_cancel₀ _ (ha i m).ne']
  · exact ⟨_,line 1 _ zero_lt_one,fun i m => (z ⟨i,m⟩).elim⟩

theorem pair {S : Fin n → Finset (Fin n)} {a : Fin n → Fin n → ℝ}
    (pos : ∀ j, ∀ i ∈ S j, 0 < a j i) (ns : ∀ j, j ∉ S j)
    (ord : ∀ j k, ∀ i ∈ S j ∩ S k, ∀ l ∈ S j ∩ S k, a j i < a j l ↔ a k i < a k l)
    (x y : Fin n) (hy : (S y).card ≤ 2)
    (rest : ∀ j, j ≠ x → j ≠ y → (S j).card ≤ 1) : Fit S a := by
  classical
  let T := S x ∩ S y
  have align : ∃ L : ℝ → ℝ, (∀ i ∈ T, L (a x i) = a y i) ∧
      ∀ b : ℝ, 0 < b → ∃ c : ℝ, 0 < c ∧ Good L c ∧ (x ∈ S y → c = b) := by
    by_cases h : ∃ i ∈ T, ∃ l ∈ T, a x i < a x l
    · obtain ⟨i,hi,l,hl,lt⟩ := h
      have ne : i ≠ l := by rintro rfl; exact lt_irrefl _ lt
      have eq : S y = {i,l} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset (Finset.mem_inter.mp hi).2
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hl).2)
        · simpa [ne] using hy
      have u := pos x i (Finset.mem_inter.mp hi).1
      have v := pos y i (Finset.mem_inter.mp hi).2
      obtain ⟨L,g,f,k⟩ := bend u lt v ((ord x y i hi l hl).mp lt)
      refine ⟨L,?_,fun b _ => ⟨_,div_pos v u,g,?_⟩⟩
      · intro j m
        have q := (Finset.mem_inter.mp m).2
        rw [eq] at q
        simp only [Finset.mem_insert,Finset.mem_singleton] at q
        rcases q with rfl|rfl <;> assumption
      · intro e
        rw [eq] at e
        exact (ns x ((Finset.insert_subset (Finset.mem_inter.mp hi).1
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hl).1)) e)).elim
    · have ex : ∃ m : ℝ, 0 < m ∧ ∀ i ∈ T, m*a x i = a y i := by
        by_cases z : T.Nonempty
        · obtain ⟨i,hi⟩ := z
          have u := pos x i (Finset.mem_inter.mp hi).1
          refine ⟨_,div_pos (pos y i (Finset.mem_inter.mp hi).2) u,?_⟩
          intro l hl
          have e : a x l = a x i := le_antisymm (le_of_not_gt fun r => h ⟨i,hi,l,hl,r⟩)
            (le_of_not_gt fun r => h ⟨l,hl,i,hi,r⟩)
          have f : a y l = a y i := le_antisymm
            (le_of_not_gt fun r => h ⟨i,hi,l,hl,(ord x y i hi l hl).mpr r⟩)
            (le_of_not_gt fun r => h ⟨l,hl,i,hi,(ord x y l hl i hi).mpr r⟩)
          rw [e,f,div_mul_cancel₀ _ u.ne']
        · exact ⟨1,zero_lt_one,fun i m => (z ⟨i,m⟩).elim⟩
      obtain ⟨m,p,r⟩ := ex
      exact ⟨_,r,fun b hb => ⟨b,hb,line m b p,fun _ => rfl⟩⟩
  obtain ⟨L,m,h⟩ := align
  obtain ⟨c,hc,g,e⟩ := h (if x ∈ S y then a y x else 1) (by split; exact pos _ _ ‹_›; exact zero_lt_one)
  let f (i : Fin n) := if i = x then c else if i ∈ S x then L (a x i) else if i ∈ S y then a y i else 1
  have fp (i) : 0 < f i := by
    unfold f
    split_ifs with _ hx hy
    · exact hc
    · exact g.2.2.1 ▸ g.2.1 (pos _ _ hx)
    · exact pos _ _ hy
    · exact zero_lt_one
  refine ⟨f,fp,?_⟩
  intro j
  by_cases u : j = x
  · subst j
    exact ⟨L,by simpa [f] using g,fun i hi => by
      have ne : i ≠ x := fun eq => ns x (eq ▸ hi)
      simp [f,ne,hi]⟩
  by_cases v : j = y
  · subst j
    refine ⟨_,line 1 _ zero_lt_one,?_⟩
    intro i hi
    by_cases q : i = x
    · subst i
      simpa [f,hi] using (e hi).symm
    by_cases r : i ∈ S x
    · simpa [f,q,r] using (m i (Finset.mem_inter.mpr ⟨r,hi⟩)).symm
    · simp [f,q,r,hi]
  exact small fp (pos j) (rest j u v) j

theorem five {S : Fin n → Finset (Fin n)} {a : Fin n → Fin n → ℝ}
    (pos : ∀ j, ∀ i ∈ S j, 0 < a j i) (ns : ∀ j, j ∉ S j)
    (ord : ∀ j k, ∀ i ∈ S j ∩ S k, ∀ l ∈ S j ∩ S k, a j i < a j l ↔ a k i < a k l)
    (two : ∀ x y, x ≠ y → (S x).card + (S y).card ≤ 5)
    (three : ∀ x y z, x ≠ y → z ≠ x → z ≠ y → (S x).card + (S y).card + (S z).card ≤ 5) :
    Fit S a := by
  classical
  by_cases ex : ∃ x, 1 < (S x).card
  · obtain ⟨x,hx⟩ := ex
    by_cases ey : ∃ y, y ≠ x ∧ 1 < (S y).card
    · obtain ⟨y,ne,hy⟩ := ey
      have r (z) (u : z ≠ x) (v : z ≠ y) : (S z).card ≤ 1 := by
        have := three x y z ne.symm u v
        omega
      have := two x y ne.symm
      by_cases h : (S y).card ≤ 2
      · exact pair pos ns ord x y h r
      · exact pair pos ns ord y x (by omega) (fun j u v => r j v u)
    · let g := fun i => if i ∈ S x then a x i else 1
      have p (i) : 0 < g i := by unfold g; split; exact pos _ _ ‹_›; exact zero_lt_one
      refine ⟨g,p,?_⟩
      intro j
      by_cases q : j = x
      · subst j
        exact ⟨_,line 1 _ zero_lt_one,fun i m => by simp [g,m]⟩
      exact small p (pos j) (le_of_not_gt fun h => ey ⟨j,q,h⟩) j
  exact ⟨fun _ => 1,fun _ => zero_lt_one,fun j =>
    small (g := fun _ => 1) (fun _ => zero_lt_one) (pos j) (le_of_not_gt fun h => ex ⟨j,h⟩) j⟩

theorem fiveRaw (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) (budget : E.card ≤ 5) {α : Row n ℝ}
    (h : base (singletonData E a ha) α) :
    ∃ g, freeAt (singletonData E a ha) 0 g := by
  classical
  let Q := singletonQueries E a ha
  obtain ⟨M,hM,m⟩ := shared_losses_exist _ α h (normalizedBundleData_ordered Q)
    (normalizedBundleData_unique Q)
  have obs := singleton_losses_values h M m
  let R (j : Fin n) := E.filter (fun e => arcTarget e = j)
  let S (j : Fin n) := (R j).image arcSource
  let t (j i : Fin n) := if p : i ≠ j then a ⟨(i,j),p⟩ else 1
  have mem (j i) (l : i ∈ S j) : ∃ p : i ≠ j, (⟨(i,j),p⟩ : CompensationArc n) ∈ E := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp l
    obtain ⟨f,rfl⟩ := Finset.mem_filter.mp he
    exact ⟨arc_nonself e,f⟩
  have val (j i) (l : i ∈ S j) : M j (t j i) = α i := by
    obtain ⟨p,u⟩ := mem j i l
    rw [show t j i = _ from dif_pos p]
    exact obs _ u
  have ds (x y) (ne : x ≠ y) : Disjoint (R x) (R y) := by
    apply Finset.disjoint_left.mpr
    intro e u v
    exact ne ((Finset.mem_filter.mp u).2.symm.trans (Finset.mem_filter.mp v).2)
  have sub (x) : R x ⊆ E := Finset.filter_subset _ _
  have sz (x) : (S x).card ≤ (R x).card := Finset.card_image_le
  have fit : Fit S t := by
    apply five
    · intro j i l
      obtain ⟨p,u⟩ := mem j i l
      unfold t
      rw [dif_pos p]
      exact ha _ u
    · intro j l
      exact (mem j j l).choose rfl
    · intro j k i hi l hl
      obtain ⟨u,v⟩ := Finset.mem_inter.mp hi
      obtain ⟨w,z⟩ := Finset.mem_inter.mp hl
      rw [← (hM j).2.1.lt_iff_lt,← (hM k).2.1.lt_iff_lt (a := t k i) (b := t k l),val j i u,val j l w,val k i v,val k l z]
    · intro x y ne
      have b := (Finset.card_le_card (Finset.union_subset (sub x) (sub y))).trans budget
      rw [Finset.card_union_of_disjoint (ds x y ne)] at b
      exact (Nat.add_le_add (sz x) (sz y)).trans b
    · intro x y z ne u v
      have b := (Finset.card_le_card (Finset.union_subset
        (Finset.union_subset (sub x) (sub y)) (sub z))).trans budget
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨ds x z u.symm,ds y z v.symm⟩),Finset.card_union_of_disjoint (ds x y ne)] at b
      exact (Nat.add_le_add (Nat.add_le_add (sz x) (sz y)) (sz z)).trans b
  obtain ⟨g,gp,l⟩ := fit
  choose L good hit using l
  have eq (e) (he : e ∈ E) : L (arcTarget e) (a e) = g (arcSource e) := by
    have c := hit (arcTarget e) (arcSource e)
      (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,rfl⟩,rfl⟩)
    unfold t at c
    rw [dif_pos (arc_nonself e)] at c
    exact c
  refine ⟨g,singleton_base_of_losses E a ha g gp L
    (fun j => ⟨(good j).1,(good j).2.1,(good j).2.2.1⟩) eq,?_⟩
  intro st hs
  have ho := normalizedBundleData_ordered Q st hs
  obtain ⟨_,_,z,τ,cv,low⟩ := good st.target
  refine ⟨τ,(zeroStar_iff_orientedRows τ g st ho).mpr ?_⟩
  have r := convex_sample_rows cv (s := orientationWeight τ*g st.target)
    (orderedFrom_of_increasingFrom ho) (fun x hx => by
      rw [z,mul_zero,sub_zero,sub_zero]
      exact low x (increasingFrom_all_lt 0 _ ho x hx).le)
  rw [z,mul_zero,List.map_map] at r
  convert r using 1
  apply List.map_congr_left
  intro k hk
  obtain ⟨e,he,hj,ht,hr⟩ := singletonData_source_of_rep E a ha st hs k hk
  change (k.threshold,orientationWeight τ*rowEval k.rep g) =
    (k.threshold,orientationWeight τ*L st.target k.threshold)
  rw [hr,rowEval_basis,ht,hj,eq e he]

theorem sixLower (E : Finset (CompensationArc n)) (a : CompensationArc n → ℝ)
    (ha : ∀ e ∈ E, 0 < a e) {k : ℕ} {α : Row n ℝ}
    (hi : freeAt (singletonData E a ha) k α)
    (lo : ¬ ∃ g, freeAt (singletonData E a ha) 0 g) : 6 ≤ E.card := by
  by_contra! h
  exact lo (fiveRaw E a ha (by omega) hi.1)
end
end MSS.Five
#check MSS.Five.sixLower
#print axioms MSS.Five.sixLower
#check MSS.Five.fiveRaw
#print axioms MSS.Five.fiveRaw
