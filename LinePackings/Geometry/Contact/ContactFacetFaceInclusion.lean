module

public import LinePackings.Geometry.Convex.FacetSphereComponents
public import LinePackings.Geometry.Contact.ContactFacetArcIncidence
public import LinePackings.Geometry.Contact.ContactFaces

/-! # Initial facet interiors lie in actual contact faces

Every contact arc belongs to the initial skeleton, including its endpoints.
Consequently an initial facet interior is absorbed by any actual contact
face that it meets. The base point of that contact face need not avoid the
larger initial skeleton.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem sphereContactTrace_subset_initialFacetSkeleton (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    sphereContactTrace P ⊆ initialFacetSkeleton P := by
  intro z hz
  obtain ⟨e,he⟩ := (mem_contactTrace P z.val).mp hz
  obtain ⟨F,G,hF,hG,hne,_,harc,_⟩ := exists_two_contactCoreFacet_arcs P hc hstar e
  have hzFG : z.val ∈ (NormedSpace.normalize '' F) ∩ (NormedSpace.normalize '' G) := harc.symm ▸ he
  have hfront := (sphere_normalize_contactCoreFacet_inter_subset_frontiers P hc hstar hF hG hne hzFG).1
  exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨hF,hfront⟩⟩

theorem compl_initialFacetSkeleton_subset_contactComplement (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    (initialFacetSkeleton P)ᶜ ⊆ (sphereContactTrace P)ᶜ :=
  Set.compl_subset_compl.mpr (sphereContactTrace_subset_initialFacetSkeleton P hc hstar)

theorem interior_sphere_normalize_contactCoreFacet_subset_contactComplement (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ⊆
      (sphereContactTrace P)ᶜ :=
  (interior_sphere_normalize_contactCoreFacet_subset_compl_skeleton P hc hstar hF).trans
    (compl_initialFacetSkeleton_subset_contactComplement P hc hstar)

theorem facetInterior_inter_contactFace_nonempty_iff (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (x : ContactFaceBase P) :
    ((interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) ∩
      contactFace P x).Nonempty ↔
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ⊆ contactFace P x := by
  constructor
  · rintro ⟨y,hy,hyface⟩
    calc
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} =
          connectedComponentIn (initialFacetSkeleton P)ᶜ y :=
        (connectedComponentIn_compl_initialFacetSkeleton P hc hstar hF hy).symm
      _ ⊆ connectedComponentIn (sphereContactTrace P)ᶜ y :=
        connectedComponentIn_mono y (compl_initialFacetSkeleton_subset_contactComplement P hc hstar)
      _ = contactFace P x := (connectedComponentIn_eq hyface).symm
  · intro hsub
    obtain ⟨y,hy⟩ := (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar hF).nonempty
    exact ⟨y,hy,hsub hy⟩

theorem normalize_contactCoreFacet_subset_closure_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (x : ContactFaceBase P)
    (hmeet : ((interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) ∩
      contactFace P x).Nonempty) :
    {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ⊆ closure (contactFace P x) := by
  rw [← closure_interior_sphere_normalize_contactCoreFacet P hc hstar hF]
  exact closure_mono ((facetInterior_inter_contactFace_nonempty_iff P hc hstar hF x).mp hmeet)

theorem exists_contactFace_contains_facet_interior (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    ∃ x : ContactFaceBase P,
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ⊆ contactFace P x ∧
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ⊆ closure (contactFace P x) := by
  obtain ⟨y,hy⟩ := (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar hF).nonempty
  let x : ContactFaceBase P :=
    ⟨y,interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar hF hy⟩
  have hmeet : ((interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) ∩
      contactFace P x).Nonempty := ⟨y,hy,contactFace_self_mem P x⟩
  exact ⟨x,(facetInterior_inter_contactFace_nonempty_iff P hc hstar hF x).mp hmeet,
    normalize_contactCoreFacet_subset_closure_contactFace P hc hstar hF x hmeet⟩

end LinePackings
