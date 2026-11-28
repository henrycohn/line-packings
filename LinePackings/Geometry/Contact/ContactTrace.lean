module

public import LinePackings.Optimality.LinePackingBounds
public import LinePackings.Geometry.Contact.LiftedContacts
public import LinePackings.Geometry.Spherical.UnitSphere
public import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Tactic.FunProp

/-! # The actual contact-core trace in the unit sphere

Only contact arcs are removed. Every nonisolated lifted vertex is already
an endpoint of an arc, while isolated packing points are not removed.
-/

@[expose] public section

namespace LinePackings

variable {N : ℕ}

abbrev ContactDart (P : LinePacking 3 N) := (liftedContactGraph P.val).Dart

noncomputable def liftedSpherePoint (P : LinePacking 3 N) (u : LiftedVertex N) :
    UnitSphere (Space 3) :=
  ⟨liftedPoint P.val u,by
    simpa only [mem_sphere_zero_iff_norm] using norm_liftedPoint P.property.1 u⟩

theorem liftedSpherePoint_val (P : LinePacking 3 N) (u : LiftedVertex N) :
    (liftedSpherePoint P u).val = liftedPoint P.val u := rfl

theorem liftedSpherePoint_antipode (P : LinePacking 3 N) (u : LiftedVertex N) :
    liftedSpherePoint P (liftedAntipode u) = unitSphereAntipode (liftedSpherePoint P u) := by
  apply Subtype.ext
  exact liftedPoint_antipode P.val u

noncomputable def contactDartAntipode (P : LinePacking 3 N) (e : ContactDart P) : ContactDart P :=
  ⟨(liftedAntipode e.fst,liftedAntipode e.snd),
    (liftedContactGraph_antipodal_iff P.val e.fst e.snd).mpr e.adj⟩

theorem contactDartAntipode_involutive (P : LinePacking 3 N) :
    Function.Involutive (contactDartAntipode P) := by
  intro e
  apply SimpleGraph.Dart.ext
  exact Prod.ext (liftedAntipode_involutive e.fst) (liftedAntipode_involutive e.snd)

noncomputable def contactTrace (P : LinePacking 3 N) : Set (Space 3) :=
  ⋃ e : ContactDart P, sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)

theorem mem_contactTrace (P : LinePacking 3 N) (x : Space 3) :
    x ∈ contactTrace P ↔ ∃ e : ContactDart P,
      x ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  simp only [contactTrace,Set.mem_iUnion]

theorem contactTrace_subset_sphere (P : LinePacking 3 N) :
    contactTrace P ⊆ Metric.sphere (0 : Space 3) 1 := by
  intro x hx
  obtain ⟨e,he⟩ := (mem_contactTrace P x).mp hx
  simpa only [mem_sphere_zero_iff_norm] using he.1

theorem isCompact_contactTrace (P : LinePacking 3 N) : IsCompact (contactTrace P) := by
  classical
  unfold contactTrace
  apply isCompact_iUnion
  intro e
  exact isCompact_lifted_contact_arc P.property.1 e.adj

theorem isClosed_contactTrace (P : LinePacking 3 N) : IsClosed (contactTrace P) :=
  (isCompact_contactTrace P).isClosed

theorem neg_mem_contactTrace_iff (P : LinePacking 3 N) (x : Space 3) :
    -x ∈ contactTrace P ↔ x ∈ contactTrace P := by
  have hmap {y : Space 3} (hy : y ∈ contactTrace P) : -y ∈ contactTrace P := by
    obtain ⟨e,he⟩ := (mem_contactTrace P y).mp hy
    apply (mem_contactTrace P (-y)).mpr
    refine ⟨contactDartAntipode P e,?_⟩
    change -y ∈ sphericalSegment (liftedPoint P.val (liftedAntipode e.fst))
      (liftedPoint P.val (liftedAntipode e.snd))
    rw [liftedPoint_antipode,liftedPoint_antipode,sphericalSegment_neg]
    exact ⟨y,he,rfl⟩
  exact ⟨fun h => by simpa only [neg_neg] using hmap h,fun h => hmap h⟩

noncomputable def sphereContactTrace (P : LinePacking 3 N) : Set (UnitSphere (Space 3)) :=
  Subtype.val ⁻¹' contactTrace P

theorem mem_sphereContactTrace (P : LinePacking 3 N) (x : UnitSphere (Space 3)) :
    x ∈ sphereContactTrace P ↔ x.val ∈ contactTrace P := Iff.rfl

theorem isCompact_sphereContactTrace (P : LinePacking 3 N) :
    IsCompact (sphereContactTrace P) :=
  (Metric.isClosed_sphere.isClosedEmbedding_subtypeVal).isCompact_preimage (isCompact_contactTrace P)

theorem isClosed_sphereContactTrace (P : LinePacking 3 N) : IsClosed (sphereContactTrace P) :=
  (isClosed_contactTrace P).preimage continuous_subtype_val

theorem isOpen_contactComplement (P : LinePacking 3 N) : IsOpen (sphereContactTrace P)ᶜ :=
  (isClosed_sphereContactTrace P).isOpen_compl

theorem antipode_mem_sphereContactTrace_iff (P : LinePacking 3 N) (x : UnitSphere (Space 3)) :
    unitSphereAntipode x ∈ sphereContactTrace P ↔ x ∈ sphereContactTrace P :=
  neg_mem_contactTrace_iff P x.val

theorem liftedSpherePoint_mem_trace_iff (P : LinePacking 3 N) (u : LiftedVertex N) :
    liftedSpherePoint P u ∈ sphereContactTrace P ↔ u ∈ (liftedContactGraph P.val).support := by
  rw [SimpleGraph.mem_support]
  change liftedPoint P.val u ∈ contactTrace P ↔ _
  constructor
  · intro h
    obtain ⟨e,he⟩ := (mem_contactTrace P _).mp h
    rcases (liftedPoint_mem_contact_arc_iff P.property.1 P.property.coherence_lt_one e.adj u).mp he with h | h
    · exact ⟨e.snd,h ▸ e.adj⟩
    · exact ⟨e.fst,h ▸ e.adj.symm⟩
  · rintro ⟨v,hv⟩
    exact (mem_contactTrace P _).mpr ⟨⟨(u,v),hv⟩,
      left_mem_sphericalSegment (norm_liftedPoint P.property.1 u)⟩

theorem isolated_liftedPoint_not_mem_trace (P : LinePacking 3 N) (u : LiftedVertex N)
    (hu : (liftedContactGraph P.val).IsIsolated u) :
    liftedSpherePoint P u ∉ sphereContactTrace P := by
  rw [liftedSpherePoint_mem_trace_iff]
  exact (SimpleGraph.notMem_support_iff_isIsolated _).mpr hu

end LinePackings
