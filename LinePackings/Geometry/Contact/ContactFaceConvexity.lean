module

public import LinePackings.Geometry.Contact.ContactFaceConeGeometry
public import LinePackings.Geometry.Convex.ConeSectionSegments

/-! # Spherical convexity of the original contact faces and their closures

The entire short spherical segment is retained, including its endpoints.
The open-face statement uses ambient cone interiors, not an arbitrary disk
homeomorphism or a selected collection of boundary vertices.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem sphericalSegment_subset_closure_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {p q : UnitSphere (Space 3)} (hp : p ∈ closure (contactFace P x)) (hq : q ∈ closure (contactFace P x)) :
    sphericalSegment p.val q.val ⊆ (Subtype.val : UnitSphere (Space 3) → Space 3) '' closure (contactFace P x) := by
  obtain ⟨C,hsection,_,_⟩ := exists_contactFace_cone_geometry P hc hstar x
  have hpC : p.val ∈ C := (Set.ext_iff.mp hsection p).mpr hp
  have hqC : q.val ∈ C := (Set.ext_iff.mp hsection q).mpr hq
  intro z hz
  let w : UnitSphere (Space 3) := ⟨z,mem_sphere_zero_iff_norm.mpr hz.1⟩
  have hw : w ∈ closure (contactFace P x) :=
    (Set.ext_iff.mp hsection w).mp (sphericalSegment_subset_pointedCone C hpC hqC hz)
  exact ⟨w,hw,rfl⟩

theorem sphericalSegment_subset_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    {p q : UnitSphere (Space 3)} (hp : p ∈ contactFace P x) (hq : q ∈ contactFace P x) :
    sphericalSegment p.val q.val ⊆ (Subtype.val : UnitSphere (Space 3) → Space 3) '' contactFace P x := by
  obtain ⟨C,_,hint,_⟩ := exists_contactFace_cone_geometry P hc hstar x
  have hpC : p.val ∈ interior (C : Set (Space 3)) :=
    mem_interior_pointedCone_of_sphere_interior C ((Set.ext_iff.mp hint p).mpr hp)
  have hqC : q.val ∈ interior (C : Set (Space 3)) :=
    mem_interior_pointedCone_of_sphere_interior C ((Set.ext_iff.mp hint q).mpr hq)
  intro z hz
  let w : UnitSphere (Space 3) := ⟨z,mem_sphere_zero_iff_norm.mpr hz.1⟩
  have hwC : w ∈ interior {z : UnitSphere (Space 3) | z.val ∈ C} :=
    sphere_mem_interior_cone_section C (sphericalSegment_subset_interior_pointedCone C hpC hqC hz)
  exact ⟨w,(Set.ext_iff.mp hint w).mp hwC,rfl⟩

end LinePackings
