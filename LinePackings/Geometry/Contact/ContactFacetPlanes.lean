module

public import LinePackings.Geometry.Contact.ContactCoreFacets
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.NormNum

/-! # The whole affine plane of an actual facet

A normalized support is constant on the facet. Equal direction dimensions
identify its entire affine span with the full height-one plane, not merely
the facet's subset of that plane. Every point of this carrier is nonzero.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem affineSpan_contactCoreFacet_eq_height_one (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (f : Space 3 →L[ℝ] ℝ)
    (hheight : ∀ x ∈ F, f x = 1) :
    (affineSpan ℝ F : Set (Space 3)) = {x | f x = 1} := by
  obtain ⟨a,ha⟩ := hF.2.1
  let B : AffineSubspace ℝ (Space 3) := AffineSubspace.mk' a (LinearMap.ker f.toLinearMap)
  have hB (x : Space 3) : x ∈ B ↔ f x = 1 := by
    change f (x-a) = 0 ↔ f x = 1
    rw [map_sub,hheight a ha,sub_eq_zero]
  have hsub : affineSpan ℝ F ≤ B := affineSpan_le.mpr (fun x hx => (hB x).mpr (hheight x hx))
  have hdir : (affineSpan ℝ F).direction ≤ LinearMap.ker f.toLinearMap := by
    have h := AffineSubspace.direction_le hsub
    simpa only [B,AffineSubspace.direction_mk'] using h
  have hf : f.toLinearMap ≠ 0 := by
    intro hz
    have h := congrArg (fun g : Space 3 →ₗ[ℝ] ℝ => g a) hz
    change f a = 0 at h
    rw [hheight a ha] at h
    exact one_ne_zero h
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  norm_num only [Space,finrank_euclideanSpace,Fintype.card_fin] at hdim
  have heqdir : (affineSpan ℝ F).direction = B.direction := by
    change (affineSpan ℝ F).direction = (AffineSubspace.mk' a (LinearMap.ker f.toLinearMap)).direction
    rw [AffineSubspace.direction_mk']
    apply Submodule.eq_of_le_of_finrank_eq hdir
    rw [finrank_direction_contactCoreFacet P hc hstar hF]
    omega
  have heq : affineSpan ℝ F = B := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le heqdir
    ⟨a,subset_affineSpan ℝ F ha⟩ hsub
  rw [heq]
  exact Set.ext hB

theorem exists_contactCoreFacet_plane_normal (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ ν : Space 3, ν ≠ 0 ∧ (affineSpan ℝ F : Set (Space 3)) = {x | inner ℝ ν x = 1} ∧
      (∀ x ∈ contactCoreHull P, inner ℝ ν x ≤ 1) ∧
      F = {x ∈ contactCoreHull P | inner ℝ ν x = 1} := by
  obtain ⟨f,hf,hbound,hface⟩ := contactCoreFacet_support P hc hstar hF
  let ν := (InnerProductSpace.toDual ℝ (Space 3)).symm f
  have hrep (x : Space 3) : inner ℝ ν x = f x := InnerProductSpace.toDual_symm_apply
  have hν : ν ≠ 0 := by
    intro hz
    apply hf
    ext x
    have h := hrep x
    rw [hz,inner_zero_left] at h
    exact h.symm
  have hheight (x : Space 3) (hx : x ∈ F) : f x = 1 := by rw [hface] at hx; exact hx.2
  refine ⟨ν,hν,?_,?_,?_⟩
  · simpa only [hrep] using affineSpan_contactCoreFacet_eq_height_one P hc hstar hF f hheight
  · intro x hx
    rw [hrep]
    exact hbound x hx
  · simpa only [hrep] using hface

theorem affineSpan_contactCoreFacet_ne_zero (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) {x : Space 3}
    (hx : x ∈ affineSpan ℝ F) : x ≠ 0 := by
  obtain ⟨ν,_,hplane,_,_⟩ := exists_contactCoreFacet_plane_normal P hc hstar hF
  have hheight : inner ℝ ν x = 1 := by
    change x ∈ (affineSpan ℝ F : Set (Space 3)) at hx
    rwa [hplane] at hx
  intro hz
  simp only [hz,inner_zero_right,zero_ne_one] at hheight

end LinePackings
