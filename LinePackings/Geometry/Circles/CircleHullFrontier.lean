module

public import LinePackings.Geometry.Circles.CircleHullTranslations

/-! # Every point of a circle-hull frontier lies on a complete exposed chord

A supporting section has at most two active generators. A singleton
section is covered by an incident chord, using the independently proved
two-neighbor theorem. Translation returns the full frontier description
to the original circle hull, without a center-in-hull assumption.
-/

public section

namespace LinePackings

theorem mem_frontier_cospherical_convexHull_iff_chord {S : Set ℂ}
    (hfinite : S.Finite) (hcard : 3 ≤ S.ncard) (hcos : EuclideanGeometry.Cospherical S)
    (hzero : (0 : ℂ) ∈ interior (convexHull ℝ S)) (x : ℂ) :
    x ∈ frontier (convexHull ℝ S) ↔
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ IsExposed ℝ (convexHull ℝ S) (segment ℝ p q) ∧
        x ∈ segment ℝ p q := by
  constructor
  · intro hx
    obtain ⟨f,hf,hfx,hbound,_⟩ := exists_unit_height_support_at_frontier (convex_convexHull ℝ S) hzero hx
    have hxC : x ∈ convexHull ℝ S := (hfinite.isCompact_convexHull ℝ).isClosed.frontier_subset hx
    have hfS : ∀ z ∈ S, f z ≤ 1 := fun z hz => hbound z (subset_convexHull ℝ S hz)
    let I := {z ∈ S | f z = 1}
    have hIfinite : I.Finite := hfinite.subset (fun _ h => h.1)
    have hsection : {z ∈ convexHull ℝ S | f z = 1} = convexHull ℝ I :=
      supporting_section_eq_convexHull f hfS
    have hxI : x ∈ convexHull ℝ I := hsection ▸ ⟨hxC,hfx⟩
    have hle : I.ncard ≤ 2 := ncard_cospherical_level_le_two hfinite hcos f hf 1
    have hcases : I.ncard = 0 ∨ I.ncard = 1 ∨ I.ncard = 2 := by omega
    rcases hcases with h | h | h
    · rw [(Set.ncard_eq_zero hIfinite).mp h,convexHull_empty] at hxI
      exact False.elim hxI
    · obtain ⟨p,hI⟩ := Set.ncard_eq_one.mp h
      have hpI : p ∈ I := by rw [hI]; exact Set.mem_singleton p
      rw [hI,convexHull_singleton,Set.mem_singleton_iff] at hxI
      obtain ⟨q,_,hq,_,hpq,_,_,hchar⟩ :=
        exists_two_exposed_chord_neighbors_of_origin_interior hfinite hcard hcos hzero hpI.1
      have he := ((hchar q hq).mpr (Or.inl rfl)).2
      exact ⟨p,hpI.1,q,hq,hpq,he,hxI ▸ left_mem_segment ℝ p q⟩
    · obtain ⟨p,q,hpq,hI⟩ := Set.ncard_eq_two.mp h
      have hpI : p ∈ I := by rw [hI]; exact Set.mem_insert p _
      have hqI : q ∈ I := by rw [hI]; exact Set.mem_insert_of_mem _ (Set.mem_singleton q)
      have hface : {z ∈ convexHull ℝ S | f z = 1} = segment ℝ p q := by
        rw [hsection,hI,convexHull_pair]
      have he : IsExposed ℝ (convexHull ℝ S) (segment ℝ p q) := by
        rw [← hface]
        exact isExposed_supporting_section f hbound
      refine ⟨p,hpI.1,q,hqI.1,hpq,he,?_⟩
      rwa [hI,convexHull_pair] at hxI
  · rintro ⟨p,hp,q,hq,_,he,hx⟩
    exact exposed_proper_subset_frontier he (segment_ne_convexHull_of_cospherical hcos hcard hp hq) hx

theorem mem_circleHull_frontier_iff_chord {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) (x : ℂ) :
    x ∈ frontier (convexHull ℝ K) ↔
      ∃ p ∈ K, ∃ q ∈ K, p ≠ q ∧ IsExposed ℝ (convexHull ℝ K) (segment ℝ p q) ∧
        x ∈ segment ℝ p q := by
  have hcosK : EuclideanGeometry.Cospherical K := by
    refine ⟨0,r,?_⟩
    intro z hz
    rw [dist_zero_right]
    exact hnorm z hz
  constructor
  · intro hx
    obtain ⟨τ,hT,hTcard,hcos,hzero,hconv⟩ := exists_circleHull_origin_interior_model hK hcard hnorm
    have hfront : τ '' frontier (convexHull ℝ K) = frontier (convexHull ℝ (τ '' K)) := by
      rw [← hconv]
      exact τ.toHomeomorph.image_frontier _
    have hxT : τ x ∈ frontier (convexHull ℝ (τ '' K)) :=
      hfront ▸ Set.mem_image_of_mem τ hx
    obtain ⟨p',hp',q',hq',hpq',he,hseg⟩ :=
      (mem_frontier_cospherical_convexHull_iff_chord hT hTcard hcos hzero (τ x)).mp hxT
    obtain ⟨p,hp,rfl⟩ := hp'
    obtain ⟨q,hq,rfl⟩ := hq'
    have himage : τ '' segment ℝ p q = segment ℝ (τ p) (τ q) :=
      image_segment ℝ τ.toAffineEquiv.toAffineMap p q
    have heOriginal : IsExposed ℝ (convexHull ℝ K) (segment ℝ p q) := by
      apply (isExposed_affineIsometryEquiv_image_iff τ).mp
      rwa [hconv,himage]
    rw [← himage] at hseg
    obtain ⟨y,hy,heq⟩ := hseg
    exact ⟨p,hp,q,hq,fun h => hpq' (congrArg τ h),heOriginal,(τ.injective heq) ▸ hy⟩
  · rintro ⟨p,hp,q,hq,_,he,hx⟩
    exact exposed_proper_subset_frontier he (segment_ne_convexHull_of_cospherical hcosK hcard hp hq) hx

end LinePackings
