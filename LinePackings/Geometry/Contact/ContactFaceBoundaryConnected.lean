module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryTrace

/-! # The complete finite contact-boundary graph is connected

Actual contact-arc intersections identify a shared lifted vertex. Finite
compact traces of distinct graph components would separate the entire
circle frontier, contradicting its proved connectedness.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactFaceBoundaryGraph_reachable_of_arcs_intersect (P : LinePacking 3 N)
    (x : ContactFaceBase P) {a b c d : contactFaceVertices P x}
    (hab : (contactFaceBoundaryGraph P x).Adj a b) (hcd : (contactFaceBoundaryGraph P x).Adj c d)
    {z : Space 3}
    (hz : z ∈ sphericalSegment (liftedPoint P.val a.val) (liftedPoint P.val b.val))
    (hz' : z ∈ sphericalSegment (liftedPoint P.val c.val) (liftedPoint P.val d.val)) :
    (contactFaceBoundaryGraph P x).Reachable a c := by
  have hab0 : (liftedContactGraph P.val).Adj a.val b.val := hab
  have hcd0 : (liftedContactGraph P.val).Adj c.val d.val := hcd
  have hmeet := (lifted_contact_arcs_meet_iff P.property.1 P.property.coherence_lt_one hab0 hcd0).mp ⟨z,hz,hz'⟩
  rcases hmeet with h | h | h | h
  · have heq : a = c := Subtype.ext h
    rw [heq]
  · have heq : a = d := Subtype.ext h
    rw [heq]
    exact hcd.reachable.symm
  · have heq : b = c := Subtype.ext h
    rw [← heq]
    exact hab.reachable
  · have heq : b = d := Subtype.ext h
    exact hab.reachable.trans (heq.symm ▸ hcd.reachable.symm)

theorem contactFaceBoundaryGraph_connected (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    (contactFaceBoundaryGraph P x).Connected := by
  classical
  let : Fintype (contactFaceVertices P x) := (contactFaceVertices_finite P x).fintype
  obtain ⟨z,hz⟩ := contactFaceVertices_nonempty P hc hstar x
  let v : contactFaceVertices P x := ⟨z,hz⟩
  let G := contactFaceBoundaryGraph P x
  have hseg (a b : contactFaceVertices P x) (hab : G.Adj a b) :
      IsCompact {z : UnitSphere (Space 3) | z.val ∈
        sphericalSegment (liftedPoint P.val a.val) (liftedPoint P.val b.val)} :=
    isCompact_sphereContactArc P ⟨(a.val,b.val),hab⟩
  apply (G.connected_iff_exists_forall_reachable).mpr
  refine ⟨v,?_⟩
  intro w
  by_contra hnot
  let A : Set (UnitSphere (Space 3)) := ⋃ a : contactFaceVertices P x, ⋃ b : contactFaceVertices P x, ⋃ (_ : G.Adj a b ∧ G.Reachable v a), {z : UnitSphere (Space 3) | z.val ∈ sphericalSegment (liftedPoint P.val a.val) (liftedPoint P.val b.val)}
  let B : Set (UnitSphere (Space 3)) := ⋃ a : contactFaceVertices P x, ⋃ b : contactFaceVertices P x, ⋃ (_ : G.Adj a b ∧ ¬ G.Reachable v a), {z : UnitSphere (Space 3) | z.val ∈ sphericalSegment (liftedPoint P.val a.val) (liftedPoint P.val b.val)}
  have hA : IsCompact A := isCompact_iUnion (fun a => isCompact_iUnion
    (fun b => isCompact_iUnion (fun h => hseg a b h.1)))
  have hB : IsCompact B := isCompact_iUnion (fun a => isCompact_iUnion
    (fun b => isCompact_iUnion (fun h => hseg a b h.1)))
  have hcover : contactFaceBoundaryTrace P x ⊆ A ∪ B := by
    rintro x ⟨a,b,hab,hx⟩
    by_cases hreach : G.Reachable v a
    · left
      exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨⟨hab,hreach⟩,hx⟩⟩⟩
    · right
      exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨⟨hab,hreach⟩,hx⟩⟩⟩
  have hneA : (contactFaceBoundaryTrace P x ∩ A).Nonempty := by
    obtain ⟨a,hva⟩ := contactFaceBoundaryGraph_neighborSet_nonempty P hc hstar x v
    refine ⟨liftedSpherePoint P v.val,⟨v,a,hva,left_mem_sphericalSegment (norm_liftedPoint P.property.1 v.val)⟩,?_⟩
    exact Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr
      ⟨⟨hva,SimpleGraph.Reachable.rfl⟩,left_mem_sphericalSegment (norm_liftedPoint P.property.1 v.val)⟩⟩⟩
  have hneB : (contactFaceBoundaryTrace P x ∩ B).Nonempty := by
    obtain ⟨a,hwa⟩ := contactFaceBoundaryGraph_neighborSet_nonempty P hc hstar x w
    refine ⟨liftedSpherePoint P w.val,⟨w,a,hwa,left_mem_sphericalSegment (norm_liftedPoint P.property.1 w.val)⟩,?_⟩
    exact Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr
      ⟨⟨hwa,hnot⟩,left_mem_sphericalSegment (norm_liftedPoint P.property.1 w.val)⟩⟩⟩
  obtain ⟨z,_,hxA,hxB⟩ := (isPreconnected_closed_iff.mp
    (isConnected_contactFaceBoundaryTrace P hc hstar x).isPreconnected) A B hA.isClosed hB.isClosed hcover hneA hneB
  simp only [A,Set.mem_iUnion] at hxA
  simp only [B,Set.mem_iUnion] at hxB
  obtain ⟨a,b,⟨hab,hva⟩,hxab⟩ := hxA
  obtain ⟨c,d,⟨hcd,hvc⟩,hxcd⟩ := hxB
  exact hvc (hva.trans (contactFaceBoundaryGraph_reachable_of_arcs_intersect P x hab hcd hxab hxcd))

end LinePackings
