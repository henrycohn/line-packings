module

public import LinePackings.Geometry.Convex.PlanarLocalSectors
public import LinePackings.Geometry.Convex.AffineCornerCoordinates
public import LinePackings.Geometry.StraightCornerCoordinates
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Arbitrarily small two-sided neighborhoods of an actual simple corner

The two incident segments either form an affine corner or meet straight
through the retained middle mark. In both cases the whole local complement
is exactly two disjoint open path-connected pieces inside the prescribed
neighborhood. No region or separation hypothesis is supplied.
-/

public section

namespace LinePackings

private theorem horizontal_segment_union {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    segment ℝ ((0,0) : ℝ × ℝ) (-s,0) ∪ segment ℝ (0,0) (t,0) =
      segment ℝ (-s,0) (t,0) := by
  rw [segment_symm ℝ ((0,0) : ℝ × ℝ) (-s,0),← Prod.image_mk_segment_left,
    ← Prod.image_mk_segment_left,← Prod.image_mk_segment_left,
    segment_eq_Icc (neg_nonpos.mpr hs.le),segment_eq_Icc ht.le,
    segment_eq_Icc (by linarith only [hs,ht] : -s ≤ t),
    ← Set.image_union,Set.Icc_union_Icc_eq_Icc (neg_nonpos.mpr hs.le) ht.le]

private theorem exists_local_sides_of_affine_models
    (A : ℂ ≃ᵃ[ℝ] ℝ × ℝ) (o : ℂ) (ho : A o = (0,0)) (C : Set ℂ)
    (R : ℝ) (hR : 0 < R)
    (hmodels : ∀ r : ℝ, 0 < r → r ≤ R → ∃ S T : Set (ℝ × ℝ),
      IsOpen S ∧ IsOpen T ∧ IsPathConnected S ∧ IsPathConnected T ∧
      Disjoint S T ∧ planeSquare r \ (A '' C) = S ∪ T)
    (N : Set ℂ) (hN : IsOpen N) (hoN : o ∈ N) :
    ∃ W S T : Set ℂ, IsOpen W ∧ o ∈ W ∧ W ⊆ N ∧
      IsOpen S ∧ IsOpen T ∧ IsPathConnected S ∧ IsPathConnected T ∧
      Disjoint S T ∧ W \ C = S ∪ T := by
  let H : ℂ ≃ₜ ℝ × ℝ :=
    { A.toEquiv with
      continuous_toFun := (AffineMap.continuous_linear_iff (f := A.toAffineMap)).mp
        A.linear.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := by
        change Continuous (A.symm : ℝ × ℝ → ℂ)
        exact (AffineMap.continuous_linear_iff (f := A.symm.toAffineMap)).mp
          A.symm.linear.toLinearMap.continuous_of_finiteDimensional }
  have hoH : H o = 0 := ho
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (H.isOpenMap N hN) 0 ⟨o,hoN,hoH⟩
  let r := min ε R
  have hr : 0 < r := lt_min hε hR
  obtain ⟨S,T,hS,hT,hSp,hTp,hdis,hcover⟩ := hmodels r hr (min_le_right _ _)
  have hpre (D : Set (ℝ × ℝ)) : H ⁻¹' D = H.symm '' D := by
    rw [H.symm.image_eq_preimage_symm,Homeomorph.symm_symm]
  refine ⟨H ⁻¹' planeSquare r,H ⁻¹' S,H ⁻¹' T,
    (isOpen_planeSquare r).preimage H.continuous,?_,?_,
    hS.preimage H.continuous,hT.preimage H.continuous,?_,?_,hdis.preimage H,?_⟩
  · change H o ∈ planeSquare r
    rw [hoH]
    exact zero_mem_planeSquare hr
  · intro z hz
    have hzball : H z ∈ Metric.ball 0 ε := Metric.ball_subset_ball (min_le_left ε R)
      (planeSquare_eq_ball r ▸ hz)
    obtain ⟨w,hw,hwz⟩ := hsub hzball
    exact H.injective hwz ▸ hw
  · rw [hpre]; exact hSp.image' H.symm.continuous.continuousOn
  · rw [hpre]; exact hTp.image' H.symm.continuous.continuousOn
  · have hC : H ⁻¹' (H '' C) = C := Set.preimage_image_eq C H.injective
    rw [← hC,← Set.preimage_sdiff]
    change H ⁻¹' (planeSquare r \ (A '' C)) = _
    rw [hcover,Set.preimage_union]

theorem exists_simple_corner_local_sides (a o b : ℂ)
    (ha : a ∉ segment ℝ o b) (hb : b ∉ segment ℝ o a)
    (N : Set ℂ) (hN : IsOpen N) (hoN : o ∈ N) :
    ∃ W S T : Set ℂ, IsOpen W ∧ o ∈ W ∧ W ⊆ N ∧
      IsOpen S ∧ IsOpen T ∧ IsPathConnected S ∧ IsPathConnected T ∧
      Disjoint S T ∧ W \ (segment ℝ o a ∪ segment ℝ o b) = S ∪ T := by
  by_cases hi : AffineIndependent ℝ ![a,o,b]
  · obtain ⟨A,hAo,hAa,hAb⟩ := exists_affine_corner_coordinates a o b hi
    apply exists_local_sides_of_affine_models A o hAo _ 1 zero_lt_one _ N hN hoN
    intro r hr hr1
    refine ⟨planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2},
      planeSquare r ∩ {z | z.1 < 0 ∨ z.2 < 0},?_⟩
    have hm : A '' (segment ℝ o a ∪ segment ℝ o b) =
        segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1) := by
      change A.toAffineMap '' _ = _
      rw [Set.image_union,image_segment,image_segment]
      change segment ℝ (A o) (A a) ∪ segment ℝ (A o) (A b) = _
      rw [hAo,hAa,hAb]
    rw [hm]
    exact planeSquare_corner_sides hr hr1
  · have hcol : Collinear ℝ ({a,o,b} : Set ℂ) := by
      rwa [affineIndependent_iff_not_collinear_set,not_not] at hi
    have hao : a ≠ o := by intro h; subst a; exact ha (left_mem_segment ℝ o b)
    have hbo : b ≠ o := by intro h; subst b; exact hb (left_mem_segment ℝ o a)
    have hab : a ≠ b := by intro h; subst b; exact ha (right_mem_segment ℝ o a)
    have ho : o ∈ openSegment ℝ a b := by
      rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
      · exact mem_openSegment_of_ne_left_right hao hbo h.mem_segment
      · exact False.elim (hb h.mem_segment)
      · exact False.elim (ha (segment_symm ℝ b o ▸ h.mem_segment))
    obtain ⟨A,s,t,hs,ht,hAo,hAa,hAb⟩ := exists_straight_corner_coordinates a o b hab ho
    apply exists_local_sides_of_affine_models A o hAo _ (min s t) (lt_min hs ht) _ N hN hoN
    intro r hr hrt
    refine ⟨planeSquare r ∩ {z | 0 < z.2},planeSquare r ∩ {z | z.2 < 0},?_⟩
    have hm : A '' (segment ℝ o a ∪ segment ℝ o b) = segment ℝ (-s,0) (t,0) := by
      change A.toAffineMap '' _ = _
      rw [Set.image_union,image_segment,image_segment]
      change segment ℝ (A o) (A a) ∪ segment ℝ (A o) (A b) = _
      rw [hAo,hAa,hAb]
      exact horizontal_segment_union hs ht
    rw [hm]
    exact planeSquare_line_sides hr (by simpa only [neg_neg] using hrt.trans (min_le_left s t))
      (hrt.trans (min_le_right s t))

end LinePackings
