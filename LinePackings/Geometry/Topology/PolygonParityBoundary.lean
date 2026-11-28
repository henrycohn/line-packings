module

public import LinePackings.Geometry.Topology.PolygonParityRegions
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Basic

/-! # Both parity regions have the whole simple polygon as frontier

At a regular interior point of an edge, small left and right horizontal
translates have opposite parity. Generic regular points are dense in each
entire closed edge, so the conclusion includes all vertices and marks.
The two regions are not yet asserted connected or homeomorphic to disks.
-/

public section

namespace LinePackings

open Filter Topology

theorem regular_polygon_edge_mem_closure_regions {n : ℕ} (v : Fin n → ℂ)
    (i : Fin n) {z : ℂ} (hheight : ∀ l, z.im ≠ (v l).im)
    (hdiag : (v i).im ≠ (v (finRotate n i)).im)
    (hz : z ∈ openSegment ℝ (v i) (v (finRotate n i)))
    (hother : ∀ l, l ≠ i → z ∉ segment ℝ (v l) (v (finRotate n l))) :
    z ∈ closure (polygonOddRegion v) ∧ z ∈ closure (polygonEvenRegion v) := by
  let a := v i
  let b := v (finRotate n i)
  have habs : rayAbscissa a b z.im = z.re :=
    rayAbscissa_eq_re_of_mem_segment hdiag (openSegment_subset_segment ℝ _ _ hz)
  have hy : z.im ∈ openSegment ℝ a.im b.im := by
    have hm := Set.mem_image_of_mem Complex.imLm.toAffineMap hz
    rw [image_openSegment] at hm
    exact hm
  have hfac : rayAbove a z+rayAbove b z = 1 := by
    rw [rayAbove_add]
    rcases lt_or_gt_of_ne hdiag with hh | hh
    · rw [openSegment_eq_Ioo hh] at hy
      exact ite_eq_left (Or.inl ⟨hy.1.le,hy.2⟩)
    · rw [openSegment_symm,openSegment_eq_Ioo hh] at hy
      exact ite_eq_left (Or.inr ⟨hy.1.le,hy.2⟩)
  let S := Finset.univ.erase i
  let K : ZMod 2 := ∑ l ∈ S, edgeRayParity (v l) (v (finRotate n l)) z
  have hevent : ∀ᶠ w in 𝓝 z, ∀ l ∈ S,
      w ∉ segment ℝ (v l) (v (finRotate n l)) ∧
      edgeRayParity (v l) (v (finRotate n l)) w =
        edgeRayParity (v l) (v (finRotate n l)) z := by
    apply (Finset.eventually_all S).mpr
    intro l hl
    have hznot := hother l (Finset.mem_erase.mp hl).1
    have hclosed : IsClosed (segment ℝ (v l) (v (finRotate n l))) := by
      rw [segment_eq_image_lineMap]
      apply IsCompact.isClosed
      apply isCompact_Icc.image
      change Continuous (fun t : ℝ => AffineMap.lineMap (v l) (v (finRotate n l)) t)
      simp only [AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hoff : ∀ᶠ w in 𝓝 z, w ∉ segment ℝ (v l) (v (finRotate n l)) :=
      hclosed.isOpen_compl.mem_nhds hznot
    exact hoff.and (edgeRayParity_eventually_eq (hheight l) (hheight _) hznot)
  have hL : Tendsto (fun t : ℝ => z-(t : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have hc : ContinuousAt (fun t : ℝ => z-(t : ℂ)) 0 :=
      (continuous_const.sub Complex.continuous_ofReal).continuousAt
    simpa only [Complex.ofReal_zero,sub_zero] using hc.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t : ℝ => z+(t : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have hc : ContinuousAt (fun t : ℝ => z+(t : ℂ)) 0 :=
      (continuous_const.add Complex.continuous_ofReal).continuousAt
    simpa only [Complex.ofReal_zero,add_zero] using hc.mono_left nhdsWithin_le_nhds
  have hsplit (w : ℂ) : polygonRayParity v w =
      (∑ l ∈ S, edgeRayParity (v l) (v (finRotate n l)) w)+edgeRayParity a b w :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hshift : ∀ᶠ t : ℝ in 𝓝[>] 0,
      z-(t : ℂ) ∉ ⋃ l, segment ℝ (v l) (v (finRotate n l)) ∧
      z+(t : ℂ) ∉ ⋃ l, segment ℝ (v l) (v (finRotate n l)) ∧
      polygonRayParity v (z-(t : ℂ)) = K+1 ∧ polygonRayParity v (z+(t : ℂ)) = K := by
    filter_upwards [hL.eventually hevent,hR.eventually hevent,
      self_mem_nhdsWithin] with t hl hr ht
    have htpos : 0 < t := ht
    have hfacL : rayAbove a (z-(t : ℂ))+rayAbove b (z-(t : ℂ)) = 1 := by
      simpa only [rayAbove,Complex.sub_im,Complex.ofReal_im,sub_zero] using hfac
    have hfacR : rayAbove a (z+(t : ℂ))+rayAbove b (z+(t : ℂ)) = 1 := by
      simpa only [rayAbove,Complex.add_im,Complex.ofReal_im,add_zero] using hfac
    have hedgeL : edgeRayParity a b (z-(t : ℂ)) = 1 := by
      rw [edgeRayParity,hfacL,one_mul,rayRight]
      simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,habs]
      exact ite_eq_left (sub_lt_self _ htpos)
    have hedgeR : edgeRayParity a b (z+(t : ℂ)) = 0 := by
      rw [edgeRayParity,hfacR,one_mul,rayRight]
      simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,habs]
      exact ite_eq_right (not_lt.mpr (le_add_of_nonneg_right htpos.le))
    have hnotL : z-(t : ℂ) ∉ segment ℝ a b := by
      intro hm
      have heq := rayAbscissa_eq_re_of_mem_segment (a := a) (b := b) hdiag hm
      simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,habs] at heq
      linarith only [htpos,heq]
    have hnotR : z+(t : ℂ) ∉ segment ℝ a b := by
      intro hm
      have heq := rayAbscissa_eq_re_of_mem_segment (a := a) (b := b) hdiag hm
      simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,habs] at heq
      linarith only [htpos,heq]
    refine ⟨?_,?_,?_,?_⟩
    · intro hm
      obtain ⟨l,hmem⟩ := Set.mem_iUnion.mp hm
      by_cases hli : l = i
      · subst l; exact hnotL hmem
      · exact (hl l (Finset.mem_erase.mpr ⟨hli,Finset.mem_univ l⟩)).1 hmem
    · intro hm
      obtain ⟨l,hmem⟩ := Set.mem_iUnion.mp hm
      by_cases hli : l = i
      · subst l; exact hnotR hmem
      · exact (hr l (Finset.mem_erase.mpr ⟨hli,Finset.mem_univ l⟩)).1 hmem
    · rw [hsplit,hedgeL]
      exact congrArg (·+1) (Finset.sum_congr rfl (fun l hlS => (hl l hlS).2))
    · rw [hsplit,hedgeR,add_zero]
      exact Finset.sum_congr rfl (fun l hlS => (hr l hlS).2)
  have hcl (k : ZMod 2) (hk : k = K ∨ k = K+1) :
      z ∈ closure {w | w ∉ ⋃ l, segment ℝ (v l) (v (finRotate n l)) ∧
        polygonRayParity v w = k} := by
    apply mem_closure_iff.mpr
    intro U hU hzU
    obtain ⟨t,ht,hlt,hrt⟩ := (hshift.and
      ((hL.eventually (hU.mem_nhds hzU)).and (hR.eventually (hU.mem_nhds hzU)))).exists
    rcases hk with hk | hk
    · exact ⟨z+(t : ℂ),hrt,ht.2.1,ht.2.2.2.trans hk.symm⟩
    · exact ⟨z-(t : ℂ),hlt,ht.1,ht.2.2.1.trans hk.symm⟩
  have hK : K = 0 ∨ K = 1 := by
    have hval := K.val_lt
    rcases (by omega : K.val = 0 ∨ K.val = 1) with h0 | h1
    · exact Or.inl ((ZMod.val_eq_zero _).mp h0)
    · exact Or.inr ((ZMod.val_eq_one (by decide) _).mp h1)
  rcases hK with hK | hK
  · exact ⟨hcl 1 (Or.inr (by rw [hK,zero_add])),hcl 0 (Or.inl hK.symm)⟩
  · exact ⟨hcl 1 (Or.inl hK.symm),hcl 0 (Or.inr (by rw [hK,zmod_two_add_self]))⟩

theorem segment_subset_closed_of_regular_points {n : ℕ} (v : Fin n → ℂ)
    {a b : ℂ} (hab : a.im ≠ b.im) {F : Set ℂ} (hF : IsClosed F)
    (hregular : ∀ z ∈ openSegment ℝ a b, (∀ l, z.im ≠ (v l).im) → z ∈ F) :
    segment ℝ a b ⊆ F := by
  let T : Set ℝ := Set.range (fun l => ((v l).im-a.im)/(b.im-a.im))
  have hD : Dense (Tᶜ : Set ℝ) := by
    simpa only [Set.compl_eq_univ_sdiff] using dense_univ.sdiff_finite (Set.finite_range _)
  have hI : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo 0 1 ∩ Tᶜ) := by
    rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  have hc : Continuous (fun t : ℝ => AffineMap.lineMap a b t) := by
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hpre : Set.Ioo 0 1 ∩ Tᶜ ⊆ (AffineMap.lineMap a b) ⁻¹' F := by
    rintro t ⟨ht,hnot⟩
    apply hregular _ (lineMap_mem_openSegment ℝ a b ht)
    intro l heq
    apply hnot
    refine ⟨l,?_⟩
    symm
    apply (eq_div_iff (sub_ne_zero.mpr hab.symm)).mpr
    rw [← heq]
    simp only [AffineMap.lineMap_apply_module,Complex.add_im,Complex.smul_im,smul_eq_mul]
    ring
  rw [segment_eq_image_lineMap]
  rintro z ⟨t,ht,rfl⟩
  exact closure_minimal hpre (hF.preimage hc) (hI ht)

theorem polygon_parity_frontiers {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℂ)
    (hgeneric : Function.Injective (fun i => (v i).im))
    (hsimple : ∀ i j, i ≠ j →
      Disjoint (openSegment ℝ (v i) (v (finRotate n i)))
        (segment ℝ (v j) (v (finRotate n j)))) :
    frontier (polygonOddRegion v) = (⋃ i, segment ℝ (v i) (v (finRotate n i))) ∧
      frontier (polygonEvenRegion v) = (⋃ i, segment ℝ (v i) (v (finRotate n i))) := by
  have ho := isOpen_polygonOddRegion hn v hgeneric
  have he := isOpen_polygonEvenRegion hn v hgeneric
  have hdis := polygonOddRegion_disjoint_even v
  have hupperO : frontier (polygonOddRegion v) ⊆ ⋃ i, segment ℝ (v i) (v (finRotate n i)) := by
    intro z hz
    by_contra hnot
    have hunion : z ∈ polygonOddRegion v ∪ polygonEvenRegion v := by
      rw [polygonOddRegion_union_even]
      exact hnot
    rcases hunion with hodd | heven
    · exact ((ho.frontier_eq ▸ hz).2) hodd
    · exact Set.disjoint_left.mp (Disjoint.frontier_left he hdis) hz heven
  have hupperE : frontier (polygonEvenRegion v) ⊆ ⋃ i, segment ℝ (v i) (v (finRotate n i)) := by
    intro z hz
    by_contra hnot
    have hunion : z ∈ polygonOddRegion v ∪ polygonEvenRegion v := by
      rw [polygonOddRegion_union_even]
      exact hnot
    rcases hunion with hodd | heven
    · exact Set.disjoint_left.mp (Disjoint.frontier_left ho hdis.symm) hz hodd
    · exact ((he.frontier_eq ▸ hz).2) heven
  have hlower : (⋃ i, segment ℝ (v i) (v (finRotate n i))) ⊆
      frontier (polygonOddRegion v) ∩ frontier (polygonEvenRegion v) := by
    apply Set.iUnion_subset
    intro i
    apply segment_subset_closed_of_regular_points v
      (hgeneric.ne (finRotate_ne_self_of_two_le (by omega) i).symm)
      (isClosed_frontier.inter isClosed_frontier)
    intro z hz hheight
    have hnot : z ∉ polygonOddRegion v ∧ z ∉ polygonEvenRegion v := by
      have hboundary : z ∈ ⋃ l, segment ℝ (v l) (v (finRotate n l)) :=
        Set.mem_iUnion.mpr ⟨i,openSegment_subset_segment ℝ _ _ hz⟩
      exact ⟨fun h => h.1 hboundary,fun h => h.1 hboundary⟩
    obtain ⟨hO,hE⟩ := regular_polygon_edge_mem_closure_regions v i hheight
      (hgeneric.ne (finRotate_ne_self_of_two_le (by omega) i).symm) hz
      (fun l hli => fun hmem => Set.disjoint_left.mp (hsimple i l hli.symm) hz hmem)
    rw [ho.frontier_eq,he.frontier_eq]
    exact ⟨⟨hO,hnot.1⟩,⟨hE,hnot.2⟩⟩
  exact ⟨Set.Subset.antisymm hupperO (fun _ hz => (hlower hz).1),
    Set.Subset.antisymm hupperE (fun _ hz => (hlower hz).2)⟩

end LinePackings
