module

public import LinePackings.Geometry.Contact.LiftedContacts
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Geometric traces of actual contact components

The trace is the union of the actual contact arcs reachable from a vertex.
It contains no arc when the starting vertex is isolated. For nonisolated
vertices the traces are nonempty compact sets, with distinct points; traces
of distinct graph components are disjoint. No identification with an
unproved topological graph realization is assumed.
-/

@[expose] public section

namespace LinePackings

noncomputable def liftedComponentTrace {d N : ℕ} (X : Configuration d N)
    (u : LiftedVertex N) : Set (Space d) :=
  ⋃ v, ⋃ w, ⋃ (_h : (liftedContactGraph X).Reachable u v ∧ (liftedContactGraph X).Adj v w),
    sphericalSegment (liftedPoint X v) (liftedPoint X w)

theorem mem_liftedComponentTrace {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} {x : Space d} :
    x ∈ liftedComponentTrace X u ↔
      ∃ v w, (liftedContactGraph X).Reachable u v ∧ (liftedContactGraph X).Adj v w ∧
        x ∈ sphericalSegment (liftedPoint X v) (liftedPoint X w) := by
  simp only [liftedComponentTrace, Set.mem_iUnion, exists_prop, and_assoc]

theorem contact_arc_subset_liftedComponentTrace {d N : ℕ} {X : Configuration d N}
    {u v w : LiftedVertex N} (huv : (liftedContactGraph X).Reachable u v)
    (hvw : (liftedContactGraph X).Adj v w) :
    sphericalSegment (liftedPoint X v) (liftedPoint X w) ⊆ liftedComponentTrace X u := by
  intro x hx
  exact mem_liftedComponentTrace.mpr ⟨v, w, huv, hvw, hx⟩

theorem norm_eq_one_of_mem_liftedComponentTrace {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} {x : Space d} (hx : x ∈ liftedComponentTrace X u) : ‖x‖ = 1 := by
  obtain ⟨v, w, _, _, hx⟩ := mem_liftedComponentTrace.mp hx
  exact hx.1

theorem isCompact_liftedComponentTrace {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (u : LiftedVertex N) :
    IsCompact (liftedComponentTrace X u) := by
  unfold liftedComponentTrace
  apply isCompact_iUnion
  intro v
  apply isCompact_iUnion
  intro w
  apply isCompact_iUnion
  intro h
  exact isCompact_lifted_contact_arc hunit h.2

theorem liftedPoint_mem_liftedComponentTrace {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u : LiftedVertex N}
    (hne : ∃ v, (liftedContactGraph X).Adj u v) :
    liftedPoint X u ∈ liftedComponentTrace X u := by
  obtain ⟨v, hv⟩ := hne
  exact contact_arc_subset_liftedComponentTrace (.refl u) hv
    (left_mem_sphericalSegment (norm_liftedPoint hunit u))

theorem liftedComponentTrace_nontrivial {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1) {u : LiftedVertex N}
    (hne : ∃ v, (liftedContactGraph X).Adj u v) :
    (liftedComponentTrace X u).Nontrivial := by
  obtain ⟨v, hv⟩ := hne
  have hinj := liftedPoint_injective (isLinePacking_of_coherence_lt_one X hunit hc)
  refine ⟨liftedPoint X u, ?_, liftedPoint X v, ?_, hinj.ne hv.1⟩
  · exact contact_arc_subset_liftedComponentTrace (.refl u) hv
      (left_mem_sphericalSegment (norm_liftedPoint hunit u))
  · exact contact_arc_subset_liftedComponentTrace (.refl u) hv
      (right_mem_sphericalSegment (norm_liftedPoint hunit v))

theorem liftedComponentTrace_eq_of_reachable {d N : ℕ} {X : Configuration d N}
    {u v : LiftedVertex N} (huv : (liftedContactGraph X).Reachable u v) :
    liftedComponentTrace X u = liftedComponentTrace X v := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨a, b, ha, hab, hx⟩ := mem_liftedComponentTrace.mp hx
    exact contact_arc_subset_liftedComponentTrace (huv.symm.trans ha) hab hx
  · intro x hx
    obtain ⟨a, b, ha, hab, hx⟩ := mem_liftedComponentTrace.mp hx
    exact contact_arc_subset_liftedComponentTrace (huv.trans ha) hab hx

theorem disjoint_liftedComponentTrace_of_not_reachable {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1)
    {u v : LiftedVertex N} (hnot : ¬ (liftedContactGraph X).Reachable u v) :
    Disjoint (liftedComponentTrace X u) (liftedComponentTrace X v) := by
  apply Set.disjoint_left.mpr
  intro x hxu hxv
  obtain ⟨a, b, ha, hab, hx⟩ := mem_liftedComponentTrace.mp hxu
  obtain ⟨r, s, hr, hrs, hy⟩ := mem_liftedComponentTrace.mp hxv
  have hmeet := (lifted_contact_arcs_meet_iff hunit hc hab hrs).mp ⟨x, hx, hy⟩
  rcases hmeet with rfl | rfl | rfl | rfl
  · exact hnot (ha.trans hr.symm)
  · exact hnot (ha.trans (hr.trans hrs.reachable).symm)
  · exact hnot ((ha.trans hab.reachable).trans hr.symm)
  · exact hnot ((ha.trans hab.reachable).trans (hr.trans hrs.reachable).symm)

/-- A lifted vertex in an edge trace is reachable and nonisolated. This
supplies both facts needed to apply its strict star inside that same trace. -/
theorem reachable_of_liftedPoint_mem_trace {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : coherence X < 1) {u v : LiftedVertex N}
    (hv : liftedPoint X v ∈ liftedComponentTrace X u) :
    (liftedContactGraph X).Reachable u v ∧ ∃ w, (liftedContactGraph X).Adj v w := by
  obtain ⟨a, b, ha, hab, hmem⟩ := mem_liftedComponentTrace.mp hv
  rcases (liftedPoint_mem_contact_arc_iff hunit hc hab v).mp hmem with rfl | rfl
  · exact ⟨ha, ⟨_, hab⟩⟩
  · exact ⟨ha.trans hab.reachable, ⟨_, hab.symm⟩⟩

end LinePackings
