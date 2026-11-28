module

public import LinePackings.Geometry.Contact.ContactTrace

/-! # Complete contact arcs on the actual unit-sphere carrier

The arc is the full spherical segment of an actual contact dart, including
both endpoints. Reversing the dart preserves the same underlying arc.
-/

public section

namespace LinePackings

variable {N : ℕ}

@[expose] def sphereContactArc (P : LinePacking 3 N) (e : ContactDart P) :
    Set (UnitSphere (Space 3)) :=
  {z | z.val ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)}

theorem mem_sphereContactArc (P : LinePacking 3 N) (e : ContactDart P) (z : UnitSphere (Space 3)) :
    z ∈ sphereContactArc P e ↔ z.val ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) :=
  Iff.rfl

theorem image_sphereContactArc (P : LinePacking 3 N) (e : ContactDart P) :
    Subtype.val '' sphereContactArc P e = sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  apply Set.Subset.antisymm
  · rintro z ⟨w,hw,rfl⟩
    exact hw
  · intro z hz
    exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr hz.1⟩,hz,rfl⟩

theorem sphereContactArc_subset_trace (P : LinePacking 3 N) (e : ContactDart P) :
    sphereContactArc P e ⊆ sphereContactTrace P :=
  fun z hz => (mem_contactTrace P z.val).mpr ⟨e,hz⟩

theorem isCompact_sphereContactArc (P : LinePacking 3 N) (e : ContactDart P) :
    IsCompact (sphereContactArc P e) :=
  (Metric.isClosed_sphere.isClosedEmbedding_subtypeVal).isCompact_preimage
    (isCompact_lifted_contact_arc P.property.1 e.adj)

theorem fst_mem_sphereContactArc (P : LinePacking 3 N) (e : ContactDart P) :
    liftedSpherePoint P e.fst ∈ sphereContactArc P e :=
  left_mem_sphericalSegment (norm_liftedPoint P.property.1 e.fst)

theorem snd_mem_sphereContactArc (P : LinePacking 3 N) (e : ContactDart P) :
    liftedSpherePoint P e.snd ∈ sphereContactArc P e :=
  right_mem_sphericalSegment (norm_liftedPoint P.property.1 e.snd)

theorem sphereContactArc_symm (P : LinePacking 3 N) (e : ContactDart P) :
    sphereContactArc P e.symm = sphereContactArc P e := by
  ext z
  change z.val ∈ sphericalSegment (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) ↔ _
  rw [sphericalSegment_comm]
  rfl

theorem sphereContactTrace_eq_union_arcs (P : LinePacking 3 N) :
    sphereContactTrace P = ⋃ e : ContactDart P, sphereContactArc P e := by
  ext z
  simp only [Set.mem_iUnion,mem_sphereContactTrace,mem_contactTrace,mem_sphereContactArc]

end LinePackings
