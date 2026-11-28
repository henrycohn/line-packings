module

public import LinePackings.Geometry.Circles.CircleHullFrontier
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # The literal exposed-chord graph and its complete geometric trace

Vertices are all members of the given planar set. Distinct vertices are
adjacent exactly when their whole chord is exposed in the whole convex
hull. Finite circle data produce two neighbors at every vertex and identify
the entire trace with the entire planar frontier.
-/

public section

namespace LinePackings

@[expose] def exposedChordGraph (K : Set ℂ) : SimpleGraph K where
  Adj p q := p ≠ q ∧ IsExposed ℝ (convexHull ℝ K) (segment ℝ p.val q.val)
  symm := by
    constructor
    intro p q h
    refine ⟨Ne.symm h.1,?_⟩
    rw [segment_symm]
    exact h.2
  loopless := by
    constructor
    intro p h
    exact h.1 rfl

@[expose] def exposedChordTrace (K : Set ℂ) : Set ℂ :=
  {x | ∃ p q : K, (exposedChordGraph K).Adj p q ∧ x ∈ segment ℝ p.val q.val}

theorem exposedChordGraph_neighborSet_pair {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) (p : K) :
    ∃ q s : K, q ≠ s ∧ (exposedChordGraph K).neighborSet p = {q,s} := by
  obtain ⟨q,s,hq,hs,_,_,hqs,hchar⟩ := exists_two_circleHull_chord_neighbors hK hcard hnorm p.property
  let q' : K := ⟨q,hq⟩
  let s' : K := ⟨s,hs⟩
  refine ⟨q',s',fun h => hqs (congrArg Subtype.val h),?_⟩
  ext w
  change (p ≠ w ∧ IsExposed ℝ (convexHull ℝ K) (segment ℝ p.val w.val)) ↔ w = q' ∨ w = s'
  constructor
  · rintro ⟨hpw,he⟩
    have hne : p.val ≠ w.val := fun h => hpw (Subtype.ext h)
    rcases (hchar w.val w.property).mp ⟨hne,he⟩ with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (hw | hw)
    · have heq : w.val = q := congrArg Subtype.val hw
      have h := (hchar w.val w.property).mpr (Or.inl heq)
      exact ⟨fun h' => h.1 (congrArg Subtype.val h'),h.2⟩
    · have heq : w.val = s := congrArg Subtype.val hw
      have h := (hchar w.val w.property).mpr (Or.inr heq)
      exact ⟨fun h' => h.1 (congrArg Subtype.val h'),h.2⟩

theorem exposedChordGraph_neighborSet_nonempty {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) (p : K) :
    ((exposedChordGraph K).neighborSet p).Nonempty := by
  obtain ⟨q,s,_,heq⟩ := exposedChordGraph_neighborSet_pair hK hcard hnorm p
  rw [heq]
  exact ⟨q,Set.mem_insert q _⟩

theorem exposedChordGraph_isCycles {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    (exposedChordGraph K).IsCycles := by
  intro p _
  obtain ⟨q,s,hqs,heq⟩ := exposedChordGraph_neighborSet_pair hK hcard hnorm p
  rw [heq,Set.ncard_pair hqs]

theorem exposedChordTrace_eq_frontier {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    exposedChordTrace K = frontier (convexHull ℝ K) := by
  ext x
  rw [mem_circleHull_frontier_iff_chord hK hcard hnorm]
  constructor
  · rintro ⟨p,q,⟨hpq,he⟩,hx⟩
    exact ⟨p.val,p.property,q.val,q.property,fun h => hpq (Subtype.ext h),he,hx⟩
  · rintro ⟨p,hp,q,hq,hpq,he,hx⟩
    exact ⟨⟨p,hp⟩,⟨q,hq⟩,⟨fun h => hpq (congrArg Subtype.val h),he⟩,hx⟩

theorem isConnected_exposedChordTrace {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    IsConnected (exposedChordTrace K) := by
  rw [exposedChordTrace_eq_frontier hK hcard hnorm]
  exact isConnected_circleHull_frontier hK hcard hnorm

end LinePackings
