module

public import LinePackings.Geometry.BoundedPeelingLeaves
import LinePackings.Census.EightLongCycles

/-! # The terminal disk state of an actual eight-line packing

All labels still belong to the original eight lines. The raw state represents
the support of the signed contact graph and leaves the remaining labels as
isolates. Chart and history data stay in the proof of the producer.
-/

public section

namespace LinePackings

open scoped OnePoint

/-- The eight-line instance of the bounded geometric leaf. -/
abbrev EightPeelingLeaf (P : LinePacking 3 8) (cycle : ℕ) := BoundedPeelingLeaf P cycle 8

theorem EightPeelingLeaf.cycle_le_five {P : LinePacking 3 8} {cycle : ℕ}
    (leaf : EightPeelingLeaf P cycle) (hmax : cycle ≤ 8) : cycle ≤ 5 :=
  Census.eight_terminal_cycle_le_five hmax leaf.reachable leaf.terminal

theorem EightPeelingLeaf.exists_octagon {P : LinePacking 3 8} {cycle : ℕ}
    (leaf : EightPeelingLeaf P cycle) (h : cycle = 5) :
    ∃ x : ContactFaceBase P, (contactFaceVertices P x).ncard = 8 := by
  subst cycle
  obtain ⟨word, hmem, hlen⟩ := Census.eight_cycle_five_terminal_has_octagon leaf.reachable leaf.terminal
  obtain ⟨x, _, _, _, _, hcard, _⟩ := leaf.ordered_face word hmem
  exact ⟨x,hcard.symm.trans hlen⟩

theorem exists_eight_peeling_leaf_with_supplied_charts {cycle : ℕ} (P : LinePacking 3 8)
    (hc0 : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    type_of% (exists_bounded_peeling_leaf_with_supplied_charts (cycle := cycle) (cap := 8) P hc0 hstar (by decide) (contactFace_ncard_le_order P hc0 hstar)) :=
  exists_bounded_peeling_leaf_with_supplied_charts (cycle := cycle) (cap := 8) P hc0 hstar (by decide) (contactFace_ncard_le_order P hc0 hstar)

end LinePackings
