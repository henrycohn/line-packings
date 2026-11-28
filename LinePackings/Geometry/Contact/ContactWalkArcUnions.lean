module

public import LinePackings.Geometry.Contact.ContactWalkDarts
public import LinePackings.Geometry.Contact.ContactArcParameters
public import LinePackings.Geometry.Contact.ContactFaces

/-! # The literal union of all closed contact edges of an actual walk

The empty walk has empty edge union. For a closed nonempty walk, all
original vertex marks are detected by its cyclic list of vertices.
-/

public section

namespace LinePackings

variable {N : ℕ}

@[expose] noncomputable def contactWalkArcUnion (P : LinePacking 3 N)
    {u v : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u v) :
    Set (UnitSphere (Space 3)) :=
  ⋃ i : Fin p.length, sphereContactArc P (contactWalkDart P p i)

theorem contactWalkArcUnion_subset_trace (P : LinePacking 3 N)
    {u v : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u v) :
    contactWalkArcUnion P p ⊆ sphereContactTrace P := by
  intro z hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  exact (mem_contactTrace P z.val).mpr ⟨contactWalkDart P p i,hi⟩

theorem isCompact_contactWalkArcUnion (P : LinePacking 3 N)
    {u v : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u v) :
    IsCompact (contactWalkArcUnion P p) := by
  unfold contactWalkArcUnion
  apply isCompact_iUnion
  intro i
  rw [← range_contactArcParam]
  exact isCompact_range (continuous_contactArcParam P (contactWalkDart P p i))

theorem isClosed_contactWalkArcUnion (P : LinePacking 3 N)
    {u v : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u v) :
    IsClosed (contactWalkArcUnion P p) := (isCompact_contactWalkArcUnion P p).isClosed

theorem liftedSpherePoint_mem_closedWalkArcUnion_iff (P : LinePacking 3 N)
    {u : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u u) (v : LiftedVertex N) :
    liftedSpherePoint P v ∈ contactWalkArcUnion P p ↔
      ∃ i : Fin p.length, p.getVert i.val = v := by
  constructor
  · intro hv
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
    rcases (liftedPoint_mem_contact_arc_iff P.property.1 P.property.coherence_lt_one
      (contactWalkDart P p i).adj v).mp hi with h | h
    · exact ⟨i,h.symm⟩
    · exact ⟨finRotate p.length i,(contactWalkDart_snd_finRotate P p i).symm.trans h.symm⟩
  · rintro ⟨i,rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [← contactWalkDart_fst P p i,← contactArcParam_zero]
    exact contactArcParam_mem P (contactWalkDart P p i) 0

theorem contactFace_subset_walkComplement_component (P : LinePacking 3 N)
    {u v : LiftedVertex N} (p : (liftedContactGraph P.val).Walk u v)
    (x : ContactFaceBase P) :
    contactFace P x ⊆ connectedComponentIn (contactWalkArcUnion P p)ᶜ x.val := by
  apply (isConnected_contactFace P x).2.subset_connectedComponentIn (contactFace_self_mem P x)
  intro z hz hwalk
  exact contactFace_subset_complement P x hz (contactWalkArcUnion_subset_trace P p hwalk)

end LinePackings
