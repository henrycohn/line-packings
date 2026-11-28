module

public import LinePackings.Geometry.Spherical.SphereContactArcs
public import LinePackings.Geometry.Contact.ContactFaceFacets
public import LinePackings.Geometry.Contact.ContactFaceConvexity

/-! # One nonendpoint contact-arc point determines a whole boundary side

The original face decomposition supplies an assigned facet at the point.
Actual facet/arc incidence then retains the whole chord and its normalized
arc. Every point of that arc, including its endpoints, is on the frontier.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem frontier_contactFace_eq_closure_inter_trace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    frontier (contactFace P x) = closure (contactFace P x) ∩ sphereContactTrace P := by
  apply Set.Subset.antisymm
  · exact fun z hz => ⟨hz.1,frontier_contactFace_subset_trace P x hz⟩
  · rintro z ⟨hzcl,hztrace⟩
    exact ⟨hzcl,fun hz => contactFace_subset_complement P x (interior_subset hz) hztrace⟩

theorem mem_frontier_contactFace_iff_of_mem_trace (P : LinePacking 3 N) (x : ContactFaceBase P)
    {z : UnitSphere (Space 3)} (hz : z ∈ sphereContactTrace P) :
    z ∈ frontier (contactFace P x) ↔ z ∈ closure (contactFace P x) := by
  rw [frontier_contactFace_eq_closure_inter_trace]
  exact ⟨And.left,fun h => ⟨h,hz⟩⟩

theorem sphereContactArc_subset_frontier_of_subset_closure (P : LinePacking 3 N)
    (x : ContactFaceBase P) (e : ContactDart P)
    (hsub : sphereContactArc P e ⊆ closure (contactFace P x)) :
    sphereContactArc P e ⊆ frontier (contactFace P x) := by
  rw [frontier_contactFace_eq_closure_inter_trace]
  exact Set.subset_inter hsub (sphereContactArc_subset_trace P e)

theorem sphereContactArc_subset_frontier_of_nonendpoint_mem_closure (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (x : ContactFaceBase P) (e : ContactDart P) {z : UnitSphere (Space 3)}
    (hzarc : z ∈ sphereContactArc P e)
    (hzp : z.val ≠ liftedPoint P.val e.fst) (hzq : z.val ≠ liftedPoint P.val e.snd)
    (hzcl : z ∈ closure (contactFace P x)) : sphereContactArc P e ⊆ frontier (contactFace P x) := by
  rw [closure_contactFace_eq_union_facets P hc hstar x] at hzcl
  obtain ⟨F,hzcl⟩ := Set.mem_iUnion.mp hzcl
  obtain ⟨hF,hzF⟩ := Set.mem_iUnion.mp hzcl
  have hchord := (normalize_contactCoreFacet_mem_contactArc_iff P hc hstar e hF.1 hzarc hzp hzq).mp hzF
  have hsub : sphereContactArc P e ⊆ {w : UnitSphere (Space 3) | w.val ∈ NormedSpace.normalize '' F} := by
    intro w hw
    apply Set.image_mono hchord
    rw [normalize_contactChord P e]
    exact hw
  exact sphereContactArc_subset_frontier_of_subset_closure P x e
    (hsub.trans ((mem_contactFaceFacets_iff_subset_closure P hc hstar x hF.1).mp hF))

theorem sphereContactArc_subset_frontier_iff_endpoints (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (x : ContactFaceBase P) (e : ContactDart P) :
    sphereContactArc P e ⊆ frontier (contactFace P x) ↔
      liftedSpherePoint P e.fst ∈ frontier (contactFace P x) ∧
        liftedSpherePoint P e.snd ∈ frontier (contactFace P x) := by
  constructor
  · intro h
    exact ⟨h (fst_mem_sphereContactArc P e),h (snd_mem_sphereContactArc P e)⟩
  · rintro ⟨hp,hq⟩
    apply sphereContactArc_subset_frontier_of_subset_closure P x e
    intro z hz
    obtain ⟨w,hw,hwz⟩ := sphericalSegment_subset_closure_contactFace P hc hstar x hp.1 hq.1 hz
    exact (Subtype.ext hwz : w = z) ▸ hw

end LinePackings
