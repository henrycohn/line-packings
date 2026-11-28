module

public import LinePackings.Geometry.Contact.ContactFacetPlanes
public import LinePackings.Geometry.PlaneNormalization
public import LinePackings.Geometry.Topology.OpenEmbeddingBoundaries
public import LinePackings.Geometry.Contact.ContactFacetRadial
public import Mathlib.Analysis.Convex.Intrinsic

/-! # Actual facet frontiers and interiors inside the unit sphere

The whole affine plane has a normalization open embedding. Its exact image
on the facet is closed by the previously proved compactness. Ordinary
topological transport therefore identifies the entire sphere-relative
frontier and interior with the corresponding intrinsic facet sets.
-/

public section

namespace LinePackings

private theorem lifted_normalization_image {X : Type*} (v : X → Space 3)
    (m : X → UnitSphere (Space 3)) (hvalue : ∀ x, (m x).val = NormedSpace.normalize (v x)) (T : Set X) :
    m '' T = {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' (v '' T)} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨v x,⟨x,hx,rfl⟩,(hvalue x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,heq⟩
    exact ⟨x,hx,Subtype.ext ((hvalue x).trans heq)⟩

private theorem val_image_lifted_normalization {X : Type*} (v : X → Space 3)
    (m : X → UnitSphere (Space 3)) (hvalue : ∀ x, (m x).val = NormedSpace.normalize (v x)) (T : Set X) :
    (Subtype.val : UnitSphere (Space 3) → Space 3) '' (m '' T) =
      NormedSpace.normalize '' (v '' T) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨v x,⟨x,hx,rfl⟩,(hvalue x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨m x,⟨x,hx,rfl⟩,hvalue x⟩

variable {N : ℕ}

theorem exists_openEmbedding_contactCoreFacet_plane (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ m : (affineSpan ℝ F) → UnitSphere (Space 3), Topology.IsOpenEmbedding m ∧
      (∀ x : affineSpan ℝ F, (m x).val = NormedSpace.normalize x.val) ∧
      m '' {x : affineSpan ℝ F | x.val ∈ F} =
        {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  obtain ⟨ν,hν,hplane,_,_⟩ := exists_contactCoreFacet_plane_normal P hc hstar hF
  obtain ⟨m,hm,hvalue,_⟩ := exists_openEmbedding_heightPlane_normalization (affineSpan ℝ F) ν hν hplane
  have hFimage : (Subtype.val : affineSpan ℝ F → Space 3) '' {x : affineSpan ℝ F | x.val ∈ F} = F := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,subset_affineSpan ℝ F hx⟩,hx,rfl⟩
  refine ⟨m,hm,hvalue,?_⟩
  have himage := lifted_normalization_image (fun x : affineSpan ℝ F => x.val) m hvalue
    {x : affineSpan ℝ F | x.val ∈ F}
  rwa [hFimage] at himage

theorem frontier_normalize_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    frontier {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} =
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' intrinsicFrontier ℝ F} := by
  obtain ⟨m,hm,hvalue,himage⟩ := exists_openEmbedding_contactCoreFacet_plane P hc hstar hF
  let C := {x : affineSpan ℝ F | x.val ∈ F}
  have hclosed : IsClosed (m '' C) := by
    rw [himage]
    exact (isCompact_normalize_contactCoreFacet P hc hstar hF).isClosed.preimage continuous_subtype_val
  have hfront := image_frontier_of_isOpenEmbedding hm hclosed
  rw [himage] at hfront
  have hraw := lifted_normalization_image (fun x : affineSpan ℝ F => x.val) m hvalue (frontier C)
  exact hfront.symm.trans hraw

theorem interior_normalize_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} =
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' intrinsicInterior ℝ F} := by
  obtain ⟨m,hm,hvalue,himage⟩ := exists_openEmbedding_contactCoreFacet_plane P hc hstar hF
  let C := {x : affineSpan ℝ F | x.val ∈ F}
  have hint := image_interior_of_isOpenEmbedding hm C
  rw [himage] at hint
  have hraw := lifted_normalization_image (fun x : affineSpan ℝ F => x.val) m hvalue (interior C)
  exact hint.symm.trans hraw

theorem val_image_frontier_normalize_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    (Subtype.val : UnitSphere (Space 3) → Space 3) ''
        frontier {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} =
      NormedSpace.normalize '' intrinsicFrontier ℝ F := by
  obtain ⟨m,hm,hvalue,himage⟩ := exists_openEmbedding_contactCoreFacet_plane P hc hstar hF
  let C := {x : affineSpan ℝ F | x.val ∈ F}
  have hclosed : IsClosed (m '' C) := by
    rw [himage]
    exact (isCompact_normalize_contactCoreFacet P hc hstar hF).isClosed.preimage continuous_subtype_val
  rw [← himage,← image_frontier_of_isOpenEmbedding hm hclosed]
  exact val_image_lifted_normalization (fun x : affineSpan ℝ F => x.val) m hvalue (frontier C)

theorem val_image_interior_normalize_contactCoreFacet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    (Subtype.val : UnitSphere (Space 3) → Space 3) ''
        interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} =
      NormedSpace.normalize '' intrinsicInterior ℝ F := by
  obtain ⟨m,hm,hvalue,himage⟩ := exists_openEmbedding_contactCoreFacet_plane P hc hstar hF
  let C := {x : affineSpan ℝ F | x.val ∈ F}
  rw [← himage,← image_interior_of_isOpenEmbedding hm C]
  exact val_image_lifted_normalization (fun x : affineSpan ℝ F => x.val) m hvalue (interior C)

end LinePackings
