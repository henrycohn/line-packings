module

public import LinePackings.Geometry.Contact.ContactFacetFaceInclusion
public import Mathlib.Topology.Neighborhoods

/-! # Exact finite facet decompositions of actual contact-face closures

The assigned family consists literally of all initial facets whose sphere
interiors meet the existing contact face. It makes no choice of base facet
or merge order. The closed-facet union describes the ordinary closure in
the unit sphere; it is not an intrinsic metric completion.
-/

public section

namespace LinePackings

variable {N : ℕ}

/-- All actual initial facets whose sphere interiors meet the given contact face. -/
@[expose] def contactFaceFacets (P : LinePacking 3 N) (x : ContactFaceBase P) : Set (Set (Space 3)) :=
  {F | F ∈ contactCoreFacets P ∧
    ((interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) ∩ contactFace P x).Nonempty}

theorem mem_contactFaceFacets (P : LinePacking 3 N) (x : ContactFaceBase P) (F : Set (Space 3)) :
    F ∈ contactFaceFacets P x ↔ F ∈ contactCoreFacets P ∧
      ((interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) ∩ contactFace P x).Nonempty :=
  Iff.rfl

theorem contactFaceFacets_subset (P : LinePacking 3 N) (x : ContactFaceBase P) :
    contactFaceFacets P x ⊆ contactCoreFacets P := fun _ h => h.1

theorem contactFaceFacets_finite (P : LinePacking 3 N) (x : ContactFaceBase P) :
    (contactFaceFacets P x).Finite :=
  (contactCoreFacets_finite P).subset (contactFaceFacets_subset P x)

theorem contactFaceFacets_nonempty (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    (contactFaceFacets P x).Nonempty := by
  obtain ⟨y,hyface,hy⟩ := (dense_compl_initialFacetSkeleton P hc hstar).inter_open_nonempty
    (contactFace P x) (isOpen_contactFace P x) ⟨x.val,contactFace_self_mem P x⟩
  rw [compl_initialFacetSkeleton_eq_union_interiors P hc hstar] at hy
  obtain ⟨F,hy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨hF,hy⟩ := Set.mem_iUnion.mp hy
  exact ⟨F,hF,y,hy,hyface⟩

theorem mem_contactFaceFacets_iff_meets_facet (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    F ∈ contactFaceFacets P x ↔
      ({z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ∩ contactFace P x).Nonempty := by
  constructor
  · rintro ⟨_,z,hz,hface⟩
    exact ⟨z,interior_subset hz,hface⟩
  · rintro ⟨z,hz,hface⟩
    have hzcl : z ∈ closure (interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) := by
      rw [closure_interior_sphere_normalize_contactCoreFacet P hc hstar hF]
      exact hz
    obtain ⟨w,hwface,hw⟩ := (mem_closure_iff.mp hzcl) (contactFace P x) (isOpen_contactFace P x) hface
    exact ⟨hF,w,hw,hwface⟩

theorem mem_contactFaceFacets_iff_subset_closure (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {F : Set (Space 3)} (hF : F ∈ contactCoreFacets P) :
    F ∈ contactFaceFacets P x ↔
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} ⊆ closure (contactFace P x) := by
  constructor
  · intro h
    exact normalize_contactCoreFacet_subset_closure_contactFace P hc hstar hF x h.2
  · intro hsub
    obtain ⟨z,hz⟩ := (isPathConnected_interior_sphere_normalize_contactCoreFacet P hc hstar hF).nonempty
    exact ⟨hF,z,hz,closure_contactFace_inter_complement P x
      ⟨hsub (interior_subset hz),interior_sphere_normalize_contactCoreFacet_subset_contactComplement P hc hstar hF hz⟩⟩

theorem contactFace_inter_compl_skeleton_eq_union_facetInteriors (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    contactFace P x ∩ (initialFacetSkeleton P)ᶜ = ⋃ F ∈ contactFaceFacets P x,
      interior {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  ext y
  constructor
  · rintro ⟨hyface,hy⟩
    rw [compl_initialFacetSkeleton_eq_union_interiors P hc hstar] at hy
    obtain ⟨F,hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hF,hy⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨F,Set.mem_iUnion.mpr ⟨⟨hF,y,hy,hyface⟩,hy⟩⟩
  · intro hy
    obtain ⟨F,hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hF,hy⟩ := Set.mem_iUnion.mp hy
    exact ⟨(facetInterior_inter_contactFace_nonempty_iff P hc hstar hF.1 x).mp hF.2 hy,
      interior_sphere_normalize_contactCoreFacet_subset_compl_skeleton P hc hstar hF.1 hy⟩

theorem closure_contactFace_eq_union_facets (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    closure (contactFace P x) = ⋃ F ∈ contactFaceFacets P x,
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F} := by
  have hclosure : closure (contactFace P x) = closure (contactFace P x ∩ (initialFacetSkeleton P)ᶜ) := by
    apply Set.Subset.antisymm
    · exact closure_minimal
        ((dense_compl_initialFacetSkeleton P hc hstar).open_subset_closure_inter (isOpen_contactFace P x))
        isClosed_closure
    · exact closure_mono Set.inter_subset_left
  rw [hclosure,contactFace_inter_compl_skeleton_eq_union_facetInteriors P hc hstar x,
    (contactFaceFacets_finite P x).closure_biUnion]
  apply Set.iUnion_congr
  intro F
  apply Set.iUnion_congr
  intro hF
  exact closure_interior_sphere_normalize_contactCoreFacet P hc hstar hF.1

theorem contactFace_eq_closure_inter_complement (P : LinePacking 3 N) (x : ContactFaceBase P) :
    contactFace P x = closure (contactFace P x) ∩ (sphereContactTrace P)ᶜ :=
  Set.Subset.antisymm (fun _ hy => ⟨subset_closure hy,contactFace_subset_complement P x hy⟩)
    (closure_contactFace_inter_complement P x)

theorem contactFace_eq_union_facets_inter_complement (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    contactFace P x = (⋃ F ∈ contactFaceFacets P x,
      {z : UnitSphere (Space 3) | z.val ∈ NormedSpace.normalize '' F}) ∩ (sphereContactTrace P)ᶜ := by
  rw [← closure_contactFace_eq_union_facets P hc hstar x]
  exact contactFace_eq_closure_inter_complement P x

end LinePackings
