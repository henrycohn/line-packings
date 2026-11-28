module

public import LinePackings.Geometry.Contact.ContactTrace
import Mathlib.Tactic.Linarith

/-! # Actual local incidence of the finite contact trace

Near a lifted vertex only its incident arcs occur. Near an edge-interior
point only that edge occurs. These are sphere-relative neighborhoods;
no face boundary simplicity or convexity is assumed.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

variable {N : ℕ}

private theorem common_start_mem (P : LinePacking 3 N) {u v w : LiftedVertex N}
    (huv : (liftedContactGraph P.val).Adj u v) (huw : (liftedContactGraph P.val).Adj u w)
    (hvw : v ≠ w) {z : Space 3}
    (hzv : z ∈ sphericalSegment (liftedPoint P.val u) (liftedPoint P.val v))
    (hzw : z ∈ sphericalSegment (liftedPoint P.val u) (liftedPoint P.val w)) :
    z = liftedPoint P.val u := by
  have h : z ∈ sphericalSegment (liftedPoint P.val u) (liftedPoint P.val v) ∩
      sphericalSegment (liftedPoint P.val u) (liftedPoint P.val w) := ⟨hzv,hzw⟩
  rw [lifted_contact_arcs_inter_eq_singleton P.property.1 P.property.coherence_lt_one huv huw hvw] at h
  exact h

theorem contact_arcs_inter_subset_endpoints (P : LinePacking 3 N) (e f : ContactDart P)
    (hne : f.edge ≠ e.edge) :
    sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ∩
      sphericalSegment (liftedPoint P.val f.fst) (liftedPoint P.val f.snd) ⊆
        {liftedPoint P.val e.fst,liftedPoint P.val e.snd} := by
  rintro z ⟨he,hf⟩
  change z = liftedPoint P.val e.fst ∨ z = liftedPoint P.val e.snd
  have hmeet := (lifted_contact_arcs_meet_iff P.property.1 P.property.coherence_lt_one
    e.adj f.adj).mp ⟨z,he,hf⟩
  have her : z ∈ sphericalSegment (liftedPoint P.val e.snd) (liftedPoint P.val e.fst) := by
    rwa [sphericalSegment_comm]
  have hfr : z ∈ sphericalSegment (liftedPoint P.val f.snd) (liftedPoint P.val f.fst) := by
    rwa [sphericalSegment_comm]
  rcases hmeet with h | h | h | h
  · have hn : e.snd ≠ f.snd := by
      intro hs
      exact hne ((SimpleGraph.dart_edge_eq_iff f e).mpr
        (Or.inl (SimpleGraph.Dart.ext f e (Prod.ext h.symm hs.symm))))
    exact Or.inl (common_start_mem P e.adj (by simpa only [h] using f.adj) hn he
      (by simpa only [h] using hf))
  · have hn : e.snd ≠ f.fst := by
      intro hs
      exact hne ((SimpleGraph.dart_edge_eq_iff f e).mpr
        (Or.inr (SimpleGraph.Dart.ext f e.symm (Prod.ext hs.symm h.symm))))
    exact Or.inl (common_start_mem P e.adj (by simpa only [h] using f.adj.symm) hn he
      (by simpa only [h] using hfr))
  · have hn : e.fst ≠ f.snd := by
      intro hs
      exact hne ((SimpleGraph.dart_edge_eq_iff f e).mpr
        (Or.inr (SimpleGraph.Dart.ext f e.symm (Prod.ext h.symm hs.symm))))
    exact Or.inr (common_start_mem P e.adj.symm (by simpa only [h] using f.adj) hn her
      (by simpa only [h] using hf))
  · have hn : e.fst ≠ f.fst := by
      intro hs
      exact hne ((SimpleGraph.dart_edge_eq_iff f e).mpr
        (Or.inl (SimpleGraph.Dart.ext f e (Prod.ext hs.symm h.symm))))
    exact Or.inr (common_start_mem P e.adj.symm (by simpa only [h] using f.adj.symm) hn her
      (by simpa only [h] using hfr))

theorem contact_arc_eq_of_edge_eq (P : LinePacking 3 N) (e f : ContactDart P)
    (h : f.edge = e.edge) :
    sphericalSegment (liftedPoint P.val f.fst) (liftedPoint P.val f.snd) =
      sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  rcases (SimpleGraph.dart_edge_eq_iff f e).mp h with h | h
  · rw [h]
  · rw [h]
    exact sphericalSegment_comm _ _

theorem eventually_trace_iff_at_vertex (P : LinePacking 3 N) (u : LiftedVertex N) :
    ∀ᶠ z in 𝓝 (liftedSpherePoint P u), z ∈ sphereContactTrace P ↔
      ∃ v : LiftedVertex N, (liftedContactGraph P.val).Adj u v ∧
        z.val ∈ sphericalSegment (liftedPoint P.val u) (liftedPoint P.val v) := by
  classical
  let A : Set (Space 3) := ⋃ e : ContactDart P, ⋃ (_h : e.fst ≠ u ∧ e.snd ≠ u),
    sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd)
  have hA : IsCompact A := by
    apply isCompact_iUnion
    intro e
    apply isCompact_iUnion
    intro _
    exact isCompact_lifted_contact_arc P.property.1 e.adj
  have hu : liftedPoint P.val u ∉ A := by
    intro h
    obtain ⟨e,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨he,hp⟩ := Set.mem_iUnion.mp h
    rcases (liftedPoint_mem_contact_arc_iff P.property.1 P.property.coherence_lt_one e.adj u).mp hp with h | h
    · exact he.1 h.symm
    · exact he.2 h.symm
  have hnear : ∀ᶠ z in 𝓝 (liftedSpherePoint P u), z.val ∉ A :=
    (continuous_subtype_val.continuousAt (x := liftedSpherePoint P u)).eventually
      (hA.isClosed.isOpen_compl.mem_nhds hu)
  filter_upwards [hnear] with z hz
  constructor
  · intro h
    obtain ⟨e,he⟩ := (mem_contactTrace P z.val).mp h
    by_cases hleft : e.fst = u
    · exact ⟨e.snd,by simpa only [hleft] using e.adj,by simpa only [hleft] using he⟩
    · by_cases hright : e.snd = u
      · refine ⟨e.fst,by simpa only [hright] using e.adj.symm,?_⟩
        rwa [sphericalSegment_comm,← hright]
      · exact (hz (Set.mem_iUnion.mpr ⟨e,Set.mem_iUnion.mpr ⟨⟨hleft,hright⟩,he⟩⟩)).elim
  · rintro ⟨v,hv,hz⟩
    exact (mem_contactTrace P z.val).mpr ⟨⟨(u,v),hv⟩,hz⟩

theorem eventually_trace_iff_at_edge (P : LinePacking 3 N) (e : ContactDart P)
    (z : UnitSphere (Space 3))
    (hz : z.val ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd))
    (hleft : z.val ≠ liftedPoint P.val e.fst) (hright : z.val ≠ liftedPoint P.val e.snd) :
    ∀ᶠ w in 𝓝 z, w ∈ sphereContactTrace P ↔
      w.val ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  classical
  let A : Set (Space 3) := ⋃ f : ContactDart P, ⋃ (_h : f.edge ≠ e.edge),
    sphericalSegment (liftedPoint P.val f.fst) (liftedPoint P.val f.snd)
  have hA : IsCompact A := by
    apply isCompact_iUnion
    intro f
    apply isCompact_iUnion
    intro _
    exact isCompact_lifted_contact_arc P.property.1 f.adj
  have hzA : z.val ∉ A := by
    intro h
    obtain ⟨f,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hf,hz'⟩ := Set.mem_iUnion.mp h
    rcases contact_arcs_inter_subset_endpoints P e f hf ⟨hz,hz'⟩ with h | h
    · exact hleft h
    · exact hright h
  have hnear : ∀ᶠ w in 𝓝 z, w.val ∉ A :=
    (continuous_subtype_val.continuousAt (x := z)).eventually
      (hA.isClosed.isOpen_compl.mem_nhds hzA)
  filter_upwards [hnear] with w hw
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (mem_contactTrace P w.val).mp h
    by_cases hedge : f.edge = e.edge
    · rwa [contact_arc_eq_of_edge_eq P e f hedge] at hf
    · exact (hw (Set.mem_iUnion.mpr ⟨f,Set.mem_iUnion.mpr ⟨hedge,hf⟩⟩)).elim
  · intro h
    exact (mem_contactTrace P w.val).mpr ⟨e,h⟩

end LinePackings
