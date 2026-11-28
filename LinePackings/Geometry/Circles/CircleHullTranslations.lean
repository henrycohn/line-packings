module

public import LinePackings.Geometry.Circles.CircleHulls
public import LinePackings.Geometry.Circles.CircleChordNeighbors
public import LinePackings.Geometry.Convex.AffineExposedImages

/-! # Interior translations and the actual circle-hull chord neighbors

The translation is chosen from a proved interior point, not from the circle
center. Exact image equalities and inverse exposure transport return the
two-neighbor theorem on the original finite circle set.
-/

public section

namespace LinePackings

theorem exists_circleHull_origin_interior_model {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    ∃ τ : ℂ ≃ᵃⁱ[ℝ] ℂ, (τ '' K).Finite ∧ 3 ≤ (τ '' K).ncard ∧
      EuclideanGeometry.Cospherical (τ '' K) ∧
      (0 : ℂ) ∈ interior (convexHull ℝ (τ '' K)) ∧
      τ '' convexHull ℝ K = convexHull ℝ (τ '' K) := by
  obtain ⟨a,ha⟩ := circleHull_interior_nonempty hK hcard hnorm
  let τ : ℂ ≃ᵃⁱ[ℝ] ℂ := (AffineIsometryEquiv.vaddConst ℝ a).symm
  have hcos : EuclideanGeometry.Cospherical K := by
    refine ⟨0,r,?_⟩
    intro z hz
    rw [dist_zero_right]
    exact hnorm z hz
  have hconv : τ '' convexHull ℝ K = convexHull ℝ (τ '' K) :=
    τ.toAffineEquiv.toAffineMap.image_convexHull K
  refine ⟨τ,hK.image τ,?_,τ.isometry.cospherical hcos,?_,hconv⟩
  · rwa [Set.ncard_image_of_injective K τ.injective]
  · rw [← hconv]
    change (0 : ℂ) ∈ interior (τ.toHomeomorph '' convexHull ℝ K)
    rw [← τ.toHomeomorph.image_interior]
    refine ⟨a,ha,?_⟩
    change a-a = 0
    exact sub_self a

theorem isExposed_affineIsometryEquiv_image_iff {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (τ : E ≃ᵃⁱ[ℝ] V) {C T : Set E} :
    IsExposed ℝ (τ '' C) (τ '' T) ↔ IsExposed ℝ C T := by
  constructor
  · intro h
    have hh := isExposed_affineIsometry_image τ.symm.toAffineIsometry h
    change IsExposed ℝ (τ.symm '' (τ '' C)) (τ.symm '' (τ '' T)) at hh
    simpa only [Set.image_image,Function.comp_def,τ.symm_apply_apply,Set.image_id'] using hh
  · exact isExposed_affineIsometry_image τ.toAffineIsometry

theorem exists_two_circleHull_chord_neighbors {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) {p : ℂ} (hp : p ∈ K) :
    ∃ q s : ℂ, q ∈ K ∧ s ∈ K ∧ p ≠ q ∧ p ≠ s ∧ q ≠ s ∧
      ∀ w ∈ K, (p ≠ w ∧ IsExposed ℝ (convexHull ℝ K) (segment ℝ p w)) ↔ w = q ∨ w = s := by
  obtain ⟨τ,hT,hTcard,hcos,hzero,hconv⟩ := exists_circleHull_origin_interior_model hK hcard hnorm
  obtain ⟨q',s',hq',hs',hpq',hps',hqs',hchar⟩ :=
    exists_two_exposed_chord_neighbors_of_origin_interior hT hTcard hcos hzero
      (Set.mem_image_of_mem τ hp)
  obtain ⟨q,hq,rfl⟩ := hq'
  obtain ⟨s,hs,rfl⟩ := hs'
  have hpq : p ≠ q := fun h => hpq' (congrArg τ h)
  have hps : p ≠ s := fun h => hps' (congrArg τ h)
  have hqs : q ≠ s := fun h => hqs' (congrArg τ h)
  refine ⟨q,s,hq,hs,hpq,hps,hqs,?_⟩
  intro w hw
  have himage : τ '' segment ℝ p w = segment ℝ (τ p) (τ w) :=
    image_segment ℝ τ.toAffineEquiv.toAffineMap p w
  have hexposed : IsExposed ℝ (convexHull ℝ (τ '' K)) (segment ℝ (τ p) (τ w)) ↔
      IsExposed ℝ (convexHull ℝ K) (segment ℝ p w) := by
    rw [← hconv,← himage]
    exact isExposed_affineIsometryEquiv_image_iff τ
  have h := hchar (τ w) (Set.mem_image_of_mem τ hw)
  have hne : τ p ≠ τ w ↔ p ≠ w := not_congr τ.injective.eq_iff
  simpa only [hexposed,hne,τ.injective.eq_iff] using h

end LinePackings
