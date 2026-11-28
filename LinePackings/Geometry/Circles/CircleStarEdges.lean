module

public import LinePackings.Geometry.PositivePairSectors
public import LinePackings.Geometry.NonnegativeRays
public import LinePackings.Geometry.Convex.ConvexBodyRadial
public import LinePackings.Geometry.Circles.CircleSupportingFaces
public import LinePackings.Geometry.UnitHeightIndependence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Strict edge sectors of a unit-circle hull surrounding the origin

Every actual exposed chord has a positive normalized support. Its endpoints
are independent and bound a strict short angular sector. Radial injectivity
and exposed-face extremality separate the entire positive sector from every
other edge cone and from every generator ray.
-/

public section

namespace LinePackings

theorem exists_circleStar_edge_geometry {K : Set ℂ} (hcard : 3 ≤ K.ncard)
    (hnorm : ∀ z ∈ K, ‖z‖ = 1) (hzero : (0 : ℂ) ∈ interior (convexHull ℝ K))
    {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q)
    (hedge : IsExposed ℝ (convexHull ℝ K) (segment ℝ p q)) :
    ∃ f : ℂ →L[ℝ] ℝ, f ≠ 0 ∧ (∀ z ∈ convexHull ℝ K, f z ≤ 1) ∧ f p = 1 ∧ f q = 1 ∧
      LinearIndependent ℝ ![p,q] ∧ -1 < inner ℝ p q ∧ inner ℝ p q < 1 ∧
      0 < Real.arccos (inner ℝ p q) ∧ Real.arccos (inner ℝ p q) < Real.pi := by
  have hcos : EuclideanGeometry.Cospherical K := ⟨0,1,by
    intro z hz
    rw [dist_zero_right]
    exact hnorm z hz⟩
  obtain ⟨f,hf,hbound,hface⟩ := exists_unit_height_exposer hzero hedge
    ⟨p,left_mem_segment ℝ p q⟩ (segment_ne_convexHull_of_cospherical hcos hcard hp hq)
  have hfp : f p = 1 := by have h := left_mem_segment ℝ p q; rw [hface] at h; exact h.2
  have hfq : f q = 1 := by have h := right_mem_segment ℝ p q; rw [hface] at h; exact h.2
  have hlo := inner_gt_neg_one_of_common_height (hnorm p hp) (hnorm q hq) f hfp hfq
  have hhi := (inner_lt_one_iff_real_of_norm_eq_one (hnorm p hp) (hnorm q hq)).mpr hpq
  exact ⟨f,hf,hbound,hfp,hfq,linearIndependent_pair_of_common_height hpq f.toLinearMap hfp hfq,
    hlo,hhi,Real.arccos_pos.mpr hhi,Real.arccos_lt_pi.mpr hlo⟩

theorem positiveSector_disjoint_distinct_edge_cone {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) (hnorm : ∀ z ∈ K, ‖z‖ = 1)
    (hzero : (0 : ℂ) ∈ interior (convexHull ℝ K))
    {p q r s : ℂ} (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K) (hs : s ∈ K) (hpq : p ≠ q)
    (hpqedge : IsExposed ℝ (convexHull ℝ K) (segment ℝ p q))
    (hrsedge : IsExposed ℝ (convexHull ℝ K) (segment ℝ r s))
    (hpairs : ({p,q} : Set ℂ) ≠ {r,s}) :
    Disjoint (positivePairSector p q) (PointedCone.hull ℝ ({r,s} : Set ℂ) : Set ℂ) := by
  have hcos : EuclideanGeometry.Cospherical K := ⟨0,1,by
    intro z hz
    rw [dist_zero_right]
    exact hnorm z hz⟩
  obtain ⟨_,_,_,_,_,hli,_,_,_,_⟩ := exists_circleStar_edge_geometry hcard hnorm hzero hp hq hpq hpqedge
  apply Set.disjoint_left.mpr
  intro x hxO hxC
  have hx0 : x ≠ 0 := fun h => zero_not_mem_positivePairSector Complex.finrank_real_complex hli (h ▸ hxO)
  obtain ⟨a,ha,y,hy,hax⟩ := mem_positivePairSector_iff_pos_smul_openSegment.mp hxO
  obtain ⟨b,hb,z,hz,hbx⟩ := (mem_coneHull_pair_of_ne_zero_iff_pos_smul_segment hx0).mp hxC
  have hyfront := exposed_proper_subset_frontier hpqedge
    (segment_ne_convexHull_of_cospherical hcos hcard hp hq) (openSegment_subset_segment ℝ p q hy)
  have hzfront := exposed_proper_subset_frontier hrsedge
    (segment_ne_convexHull_of_cospherical hcos hcard hr hs) hz
  have hny : NormedSpace.normalize y = NormedSpace.normalize x := by
    rw [← hax,NormedSpace.normalize_smul_of_pos ha]
  have hnz : NormedSpace.normalize z = NormedSpace.normalize x := by
    rw [← hbx,NormedSpace.normalize_smul_of_pos hb]
  have hyz : y = z := (normalize_injOn_convexBody_frontier (hK.isCompact_convexHull ℝ)
    (convex_convexHull ℝ K) hzero) hyfront hzfront (hny.trans hnz.symm)
  have hyseg : y ∈ segment ℝ r s := hyz.symm ▸ hz
  have hpseg := hrsedge.isExtreme.left_mem_of_mem_openSegment
    (subset_convexHull ℝ K hp) (subset_convexHull ℝ K hq) hyseg hy
  have hqseg := hrsedge.isExtreme.right_mem_of_mem_openSegment
    (subset_convexHull ℝ K hp) (subset_convexHull ℝ K hq) hyseg hy
  have hpair := cospherical_inter_segment hcos hr hs
  have hpends : p ∈ ({r,s} : Set ℂ) := hpair ▸ ⟨hp,hpseg⟩
  have hqends : q ∈ ({r,s} : Set ℂ) := hpair ▸ ⟨hq,hqseg⟩
  have hsub : ({p,q} : Set ℂ) ⊆ {r,s} := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨hpends,hqends⟩
  have hsmall : ({r,s} : Set ℂ).ncard ≤ 2 := by
    by_cases hrs : r = s
    · simp only [hrs,Set.pair_eq_singleton,Set.ncard_singleton]
      omega
    · rw [Set.ncard_pair hrs]
  apply hpairs
  apply Set.eq_of_subset_of_ncard_le hsub _ (Set.toFinite _)
  rwa [Set.ncard_pair hpq]

theorem positiveSector_disjoint_generator_rays {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) (hnorm : ∀ z ∈ K, ‖z‖ = 1)
    (hzero : (0 : ℂ) ∈ interior (convexHull ℝ K))
    {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) (hpq : p ≠ q)
    (hedge : IsExposed ℝ (convexHull ℝ K) (segment ℝ p q)) :
    Disjoint (positivePairSector p q) (nonnegativeRayUnion K) := by
  have hcos : EuclideanGeometry.Cospherical K := ⟨0,1,by
    intro z hz
    rw [dist_zero_right]
    exact hnorm z hz⟩
  apply Set.disjoint_left.mpr
  rintro x hx ⟨r,hr,t,ht,heq⟩
  have hrEdge : IsExposed ℝ (convexHull ℝ K) (segment ℝ r r) := by
    simpa only [segment_same] using isExposed_singleton_of_cospherical hcos hr
  have hpairs : ({p,q} : Set ℂ) ≠ {r,r} := by
    intro h
    have hcard := congrArg Set.ncard h
    simp only [Set.ncard_pair hpq,Set.pair_eq_singleton,Set.ncard_singleton] at hcard
    omega
  have hcone : x ∈ PointedCone.hull ℝ ({r,r} : Set ℂ) :=
    mem_coneHull_pair.mpr ⟨t,0,ht,le_rfl,by simpa only [zero_smul,add_zero] using heq⟩
  exact Set.disjoint_left.mp
    (positiveSector_disjoint_distinct_edge_cone hK hcard hnorm hzero hp hq hr hr hpq hedge hrEdge hpairs) hx hcone

end LinePackings
