module

public import LinePackings.DimensionThree.Eleven.RingTerminalRows
public import LinePackings.DimensionThree.Eleven.RhombiRealization
import LinePackings.DimensionThree.Eleven.CoherenceBound
import LinePackings.Optimality.LinePackingBounds
import Mathlib.Tactic.Linarith

/-! # Classification of the eleven-line terminal map

The checked cyclic stars in the exact terminal row give all eleven
vertex equations on the selected packing. The two-ring rigidity theorem
identifies its signed, relabeled realization with the coordinates of `elevenLines`.
-/

public section

namespace LinePackings.Certificates.Terminal.Eleven
open Census SphericalRhombus

/-- Every packing whose geometric disk matches this terminal map realizes the prescribed
sextic coherence and belongs to the corresponding congruence class. -/
theorem realization_of_match {cap k : ℕ} {r : ℝ} {P : LinePacking 3 11}
    (leaf : BoundedPeelingLeaf P k cap) (hr : IsRoot11 r) {w : RotationWitness 11}
    (hm : w.Matches rotation k leaf.state) :
    coherence P.val = r ∧ Congruent P.val (elevenLines r) := by
  let c := coherence P.val
  let X := rotationPacking leaf w
  let p := geometricPole X
  let y := innerPoint X
  let z := outerPoint X
  let Y : Configuration 3 11 := Fin.cons p (Fin.append y z)
  have hg : Congruent P.val Y := congruent_grouped (w := w) leaf
  have hY : coherence Y = c := hg.coherence_eq.symm
  have hI : c ∈ Set.Ioo (69/100 : ℝ) 1 :=
    ⟨eleven_coherence_gt_69_div_100 _ P.property.1, P.property.coherence_lt_one⟩
  have hpos : 0 < c := by linarith only [hI.1]
  have hs : StrictContactStars P.val := by
    have h := strictContactStars_signs_reindex leaf.permutation _
      (fun i => signValue_unit (leaf.switches i)) leaf.stars
    have he : (fun i => signValue (leaf.switches i) • leaf.indexed.val (leaf.permutation i)) = P.val := by
      funext i
      rw [leaf.representative_eq, Equiv.symm_apply_apply]
      rcases signValue_unit (leaf.switches i) with hi | hi <;>
        simp only [hi, one_smul, neg_one_smul, neg_neg]
    rwa [he] at h
  have hpacking := isLinePacking_of_coherence_lt_one Y (hg.unit_norm P.property.1)
    (hY.trans_lt hI.2)
  have contacts := ring_contacts leaf hm hpos
  suffices classified : c = r ∧ Congruent Y (elevenLines r) from
    ⟨classified.1, hg.trans classified.2⟩
  apply ElevenRhombi.realization_of_face_turns (P := p) (y := y) (z := z) hr hI hpacking hY.le
    (fun i => (contacts i).1) (fun i => (contacts i).2.1)
    (fun i => (contacts i).2.2.1) (fun i => (contacts i).2.2.2)
  · exact pole_turn_sum leaf hm hpos hs
  · intro i
    change turn c (y (i+4+1)) (z (i+4)) p + turn c (y i) p (z i) +
      turn c (y i) (z (i+4)) (z i) = _
    rw [add_assoc i 4 1, show (4+1 : Fin 5) = 0 from rfl, add_zero]
    exact inner_turn_sum leaf hm hpos hs i
  · intro i
    change turn c (z i) (y i) (y (i+1)) + turn c (z i) (y i) (-z (i+2)) +
      turn c (z (i+1+4)) (-z (i+1+2)) (y (i+1)) +
      turn c (-z (i+3+2)) (z (i+3)) (z (i+3+4)) = _
    have e14 : i+1+4 = i := (add_assoc i 1 4).trans (add_zero _)
    have e32 : i+3+2 = i := (add_assoc i 3 2).trans (add_zero _)
    have e12 : i+1+2 = i+3 := add_assoc i 1 2
    have e34 : i+3+4 = i+2 := add_assoc i 3 4
    rw [e14, e32, e12, e34, ← turn_neg c (-z i) (z (i+3)) (z (i+2)), neg_neg]
    exact outer_turn_sum leaf hm hpos hs i

end LinePackings.Certificates.Terminal.Eleven
