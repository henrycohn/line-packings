module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryGraph
public import LinePackings.Geometry.Contact.ContactFaceDisks
public import Mathlib.Analysis.Normed.Module.Connected

/-! # The complete induced boundary graph traces the entire face frontier

Nonendpoint points saturate their full contact arcs. At an endpoint, the
proved two-dart corner supplies an incident side. No finite side family or
nonempty boundary graph is assumed.
-/

public section

namespace LinePackings

variable {N : ℕ}

@[expose] def contactFaceBoundaryTrace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    Set (UnitSphere (Space 3)) :=
  {z | ∃ a b : contactFaceVertices P x, (contactFaceBoundaryGraph P x).Adj a b ∧
    z.val ∈ sphericalSegment (liftedPoint P.val a.val) (liftedPoint P.val b.val)}

theorem contactFaceBoundaryTrace_eq_frontier (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    contactFaceBoundaryTrace P x = frontier (contactFace P x) := by
  apply Set.Subset.antisymm
  · rintro z ⟨a,b,hab,hz⟩
    let e : ContactDart P := ⟨(a.val,b.val),hab⟩
    exact ((sphereContactArc_subset_frontier_iff_endpoints P hc hstar x e).mpr
      ⟨a.property,b.property⟩) hz
  · intro z hz
    have hztrace := frontier_contactFace_subset_trace P x hz
    obtain ⟨e,hze⟩ := (mem_contactTrace P z.val).mp hztrace
    have endpoint_trace (u : LiftedVertex N) (hu : liftedSpherePoint P u ∈ frontier (contactFace P x))
        (hzu : z = liftedSpherePoint P u) : z ∈ contactFaceBoundaryTrace P x := by
      let a : contactFaceVertices P x := ⟨u,hu⟩
      obtain ⟨b,hab⟩ := contactFaceBoundaryGraph_neighborSet_nonempty P hc hstar x a
      refine ⟨a,b,hab,?_⟩
      rw [hzu]
      exact left_mem_sphericalSegment (norm_liftedPoint P.property.1 u)
    by_cases hzp : z.val = liftedPoint P.val e.fst
    · have hzp' : z = liftedSpherePoint P e.fst := Subtype.ext hzp
      exact endpoint_trace e.fst (hzp' ▸ hz) hzp'
    by_cases hzq : z.val = liftedPoint P.val e.snd
    · have hzq' : z = liftedSpherePoint P e.snd := Subtype.ext hzq
      exact endpoint_trace e.snd (hzq' ▸ hz) hzq'
    have hside := sphereContactArc_subset_frontier_of_nonendpoint_mem_closure P hc hstar x e hze hzp hzq hz.1
    exact ⟨⟨e.fst,hside (fst_mem_sphereContactArc P e)⟩,
      ⟨e.snd,hside (snd_mem_sphereContactArc P e)⟩,e.adj,hze⟩

theorem isConnected_frontier_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    IsConnected (frontier (contactFace P x)) := by
  obtain ⟨g,hg,_,_,hfront⟩ := exists_contactFace_disk_chart P hc hstar x
  rw [← hfront]
  exact (isConnected_sphere (by norm_num only [Complex.rank_real_complex]) (0 : ℂ) zero_le_one).image
    g hg.continuous.continuousOn

theorem isConnected_contactFaceBoundaryTrace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    IsConnected (contactFaceBoundaryTrace P x) := by
  rw [contactFaceBoundaryTrace_eq_frontier P hc hstar x]
  exact isConnected_frontier_contactFace P hc hstar x

theorem contactFaceVertices_nonempty (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    (contactFaceVertices P x).Nonempty := by
  obtain ⟨z,a,_,_,_⟩ := (isConnected_contactFaceBoundaryTrace P hc hstar x).nonempty
  exact ⟨a.val,a.property⟩

end LinePackings
