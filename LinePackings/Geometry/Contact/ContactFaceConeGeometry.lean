module

public import LinePackings.Geometry.ReachableFacetBlockGeometry
public import LinePackings.Geometry.Contact.ContactFaceFacetReachability

/-! # The original contact face is the interior of a hemispherical cone section

The actual finite reachable decomposition supplies the seed and the whole
closure. The finite geometric induction then identifies its interior with
the existing connected component. No convexity or hemisphere is an input.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem exists_contactFace_cone_geometry (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    ∃ C : PointedCone ℝ (Space 3),
      {z : UnitSphere (Space 3) | z.val ∈ C} = closure (contactFace P x) ∧
      interior {z : UnitSphere (Space 3) | z.val ∈ C} = contactFace P x ∧
      ∃ a : UnitSphere (Space 3), ∀ z : UnitSphere (Space 3), z.val ∈ C → 0 < inner ℝ a.val z.val := by
  obtain ⟨F,_,hcl,hface⟩ := exists_contactFace_reachable_facet_decomposition P hc hstar x
  let R := {G : contactCoreFacets P | (facetComplementGraph P).Reachable F G}
  change closure (contactFace P x) = facetBlockSphere P R at hcl
  change contactFace P x = facetBlockSphere P R ∩ (sphereContactTrace P)ᶜ at hface
  obtain ⟨hconv,htrace,a,ha⟩ := reachable_facetBlock_geometry P hc hstar F
  change Convex ℝ (facetBlockCone P R) at hconv
  change interior (facetBlockSphere P R) ⊆ (sphereContactTrace P)ᶜ at htrace
  change ∀ z ∈ facetBlockSphere P R, 0 < inner ℝ a.val z.val at ha
  have hfaceSub : contactFace P x ⊆ facetBlockSphere P R := by
    rw [hface]
    exact Set.inter_subset_left
  have hint : interior (facetBlockSphere P R) = contactFace P x := by
    apply Set.Subset.antisymm
    · rw [hface]
      exact fun z hz => ⟨interior_subset hz,htrace hz⟩
    · exact interior_maximal hfaceSub (isOpen_contactFace P x)
  let C := PointedCone.hull ℝ (facetBlockCone P R)
  have hne : R.Nonempty := ⟨F,SimpleGraph.Reachable.rfl⟩
  have hCset : (C : Set (Space 3)) = facetBlockCone P R := coneHull_facetBlockCone P hne hconv
  have hsection : {z : UnitSphere (Space 3) | z.val ∈ C} = facetBlockSphere P R := by
    change (Subtype.val : UnitSphere (Space 3) → Space 3) ⁻¹' (C : Set (Space 3)) = _
    rw [hCset]
    exact facetBlockCone_unit_section P R
  refine ⟨C,hsection.trans hcl.symm,?_,a,?_⟩
  · rw [hsection]
    exact hint
  · intro z hz
    exact ha z ((Set.ext_iff.mp hsection z).mp hz)

theorem interior_closure_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    interior (closure (contactFace P x)) = contactFace P x := by
  obtain ⟨C,hsection,hint,_⟩ := exists_contactFace_cone_geometry P hc hstar x
  rw [← hsection]
  exact hint

theorem exists_hemisphere_closure_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    ∃ a : UnitSphere (Space 3), ∀ z ∈ closure (contactFace P x), 0 < inner ℝ a.val z.val := by
  obtain ⟨C,hsection,_,a,ha⟩ := exists_contactFace_cone_geometry P hc hstar x
  exact ⟨a,fun z hz => ha z ((Set.ext_iff.mp hsection z).mpr hz)⟩

end LinePackings
