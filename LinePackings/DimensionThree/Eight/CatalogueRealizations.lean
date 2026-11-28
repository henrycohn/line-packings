module

public import LinePackings.DimensionThree.Eight.CounterexampleCycles
public import LinePackings.Geometry.BoundedCornerWeights
public import LinePackings.Census.EightCatalogueData
import LinePackings.Geometry.Contact.ContactGirth

/-! # Catalogue witnesses for the same selected eight-line packing -/

public section

namespace LinePackings

/-- The geometric corner-weight test applies exactly on the represented
support, with the weights computed from the stored words. -/
theorem EightPeelingLeaf.ten_lt_cornerWeight {P : LinePacking 3 8} {cycle : ℕ}
    (leaf : EightPeelingLeaf P cycle) (hstar : StrictContactStars P.val) {v : ℕ}
    (hv : v < leaf.state.nextVertex-cycle) : 10 < Census.cornerWeight cycle leaf.state v :=
  leaf.ten_lt_weight_of_half_lt (half_lt_coherence_of_seven_le (by decide) P.val P.property.1) hstar hv

theorem EightPeelingLeaf.realizes_catalogue_match {P : LinePacking 3 8} {cycle : ℕ}
    (leaf : EightPeelingLeaf P cycle) {w : Census.EightCatalogueWitness} {entry : Census.EightCatalogueCase}
    (hmatch : w.Matches entry cycle leaf.state) :
    RealizesSignedGraph (fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i))
      (coherence P.val) entry.pattern := by
  rw [leaf.congruent.coherence_eq]
  exact hmatch.2.2.1.realizes leaf.edge_sign

end LinePackings
