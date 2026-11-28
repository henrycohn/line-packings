module

public import LinePackings.Geometry.Peeling.SelectedPeeling
public import LinePackings.Census.CatalogueRotation
public import LinePackings.Optimality.LocalMinCongruence
import LinePackings.Optimality.LinePackingBounds

/-! # The competitive packing in catalogue labels -/

public section

namespace LinePackings
open Census

@[expose] def SelectedPeeling.inRotation {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) (w : RotationWitness N) : Configuration 3 N :=
  fun i => signValue (w.switches i) • s.leaf.indexed.val (w.permutation i)

theorem SelectedPeeling.rotation_facts {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {entry : CatalogueRotation N}
    (hm : w.Matches entry s.walk.length s.leaf.state) :
    let X := s.inRotation w
    IsLinePacking X ∧ coherence X = coherence s.packing.val ∧
    RealizesSignedGraph X (coherence X) entry.pattern ∧ StrictContactStars X ∧
    IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} X := by
  let X := s.inRotation w
  have hg : Congruent s.packing.val X := s.leaf.congruent.trans
    ((congruent_reindex _ _).trans (congruent_signs _ _ (fun i => signValue_unit (w.switches i))))
  have hY : Congruent s.leaf.indexed.val X :=
    (congruent_reindex _ _).trans (congruent_signs _ _ (fun i => signValue_unit (w.switches i)))
  have hi : IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} s.leaf.indexed.val := by
    rw [show s.leaf.indexed.val = _ from funext s.leaf.representative_eq]
    exact isLocalMinOn_coherence_signs_reindex s.packing.property.1 s.local_minimum s.leaf.permutation.symm _
      (fun i => signValue_unit (s.leaf.switches (s.leaf.permutation.symm i)))
  refine ⟨isLinePacking_of_coherence_lt_one X (hg.unit_norm s.packing.property.1)
    (hg.coherence_eq ▸ s.packing.property.coherence_lt_one), hg.coherence_eq.symm, ?_,
    strictContactStars_signs_reindex w.permutation _ (fun i => signValue_unit (w.switches i)) s.leaf.stars,
    isLocalMinOn_coherence_signs_reindex s.leaf.indexed.property.1 hi w.permutation _ (fun i => signValue_unit (w.switches i))⟩
  exact hY.coherence_eq ▸ hm.2.2.1.realizes s.leaf.edge_sign

end LinePackings
