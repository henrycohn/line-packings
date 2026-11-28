module

public import LinePackings.Certificates.Terminal.ElevenData
public import LinePackings.Geometry.CompactCongruence
public import LinePackings.Geometry.Peeling.BoundedCatalogueSectors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # The vertex turns of the eleven-line terminal rotation

Switch the representatives so the three radial edge families are positive.
At each chosen lift, the signed neighbors below form its entire cyclic star.
The sector-sum theorem then gives the pole, inner-ring and outer-ring vertex
equations on the packing that produced the disk.
-/

@[expose] public section

namespace LinePackings.Certificates.Terminal.Eleven
open Census

private def poleLabel := lift pole false
private def innerLabel (i : Fin 5) := lift (innerVertex i) false
private def outerLabel (i : Fin 5) := lift (outerVertex i) false
private def oppositeOuter (i : Fin 5) := lift (outerVertex i) true

private def poleRow : RotationSector 11 := ⟨poleLabel, List.ofFn innerLabel, 1⟩
private def innerRow (i : Fin 5) : RotationSector 11 :=
  ⟨innerLabel i, [poleLabel,outerLabel i,outerLabel (i+4)], 1⟩
private def outerRow (i : Fin 5) : RotationSector 11 :=
  ⟨outerLabel i, [innerLabel i,innerLabel (i+1),oppositeOuter (i+3),oppositeOuter (i+2)], 1⟩

private theorem poleRow_valid : poleRow.Valid rotation := by decide +kernel
private theorem innerRow_valid : ∀ i, (innerRow i).Valid rotation := by decide +kernel
private theorem outerRow_valid : ∀ i, (outerRow i).Valid rotation := by decide +kernel

private noncomputable def point (X : Configuration 3 11) (v : Fin 22) : Space 3 :=
  liftedPoint X (decodeRotationVertex v)

noncomputable def geometricPole (X : Configuration 3 11) : Space 3 :=
  liftedPoint X (decodeRotationVertex (lift pole false))
noncomputable def innerPoint (X : Configuration 3 11) (i : Fin 5) : Space 3 :=
  liftedPoint X (decodeRotationVertex (lift (innerVertex i) false))
noncomputable def outerPoint (X : Configuration 3 11) (i : Fin 5) : Space 3 :=
  liftedPoint X (decodeRotationVertex (lift (outerVertex i) false))

private theorem point_opposite (X : Configuration 3 11) (i : Fin 5) :
    point X (oppositeOuter i) = -outerPoint X i := by
  have h := (by decide +kernel : ∀ j : Fin 5, decodeRotationVertex (N := 11) (oppositeOuter j) =
    liftedAntipode (decodeRotationVertex (N := 11) (outerLabel j))) i
  exact (congrArg (liftedPoint X) h).trans (liftedPoint_antipode X _)

/-- The spherical angle at `v` between two contacts. -/
noncomputable def turn (c : ℝ) (v a b : Space 3) : ℝ :=
  InnerProductGeometry.angle (a-c • v) (b-c • v)

theorem turn_comm (c : ℝ) (v a b : Space 3) : turn c v a b = turn c v b a :=
  InnerProductGeometry.angle_comm _ _

theorem turn_neg (c : ℝ) (v a b : Space 3) : turn c (-v) (-a) (-b) = turn c v a b := by
  simp only [turn, smul_neg, neg_sub_neg]
  rw [← neg_sub a (c • v), ← neg_sub b (c • v), InnerProductGeometry.angle_neg_neg]

/-- The packing after the signed relabeling in the disk-to-row match. -/
def rotationPacking {cap k : ℕ} {P : LinePacking 3 11} (leaf : BoundedPeelingLeaf P k cap)
    (w : RotationWitness 11) : Configuration 3 11 :=
  fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)

variable {cap k : ℕ} {P : LinePacking 3 11} (leaf : BoundedPeelingLeaf P k cap)
  {w : RotationWitness 11} (hm : w.Matches rotation k leaf.state)
  (hc : 0 < coherence P.val) (hs : StrictContactStars P.val)

include hm hc hs in
theorem pole_turn_sum :
    let X := rotationPacking leaf w
    ∑ i : Fin 5, turn (coherence P.val) (geometricPole X) (innerPoint X (i+1)) (innerPoint X i)
      = 2 * Real.pi := by
  have h := leaf.rotation_sector_angle_sum hc hs hm poleRow poleRow_valid
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
  fin_cases i <;> exact InnerProductGeometry.angle_comm _ _

include hm hc hs in
theorem inner_turn_sum (i : Fin 5) :
    let X := rotationPacking leaf w
    let c := coherence P.val
    let p := geometricPole X
    let y := innerPoint X
    let z := outerPoint X
    turn c (y i) (z (i+4)) p + turn c (y i) p (z i) + turn c (y i) (z (i+4)) (z i)
      = 2 * Real.pi := by
  let X := rotationPacking leaf w
  let c := coherence P.val
  let p := geometricPole X
  let y := innerPoint X
  let z := outerPoint X
  let angles : Fin 3 → ℝ := ![turn c (y i) p (z i), turn c (y i) (z (i+4)) (z i),
    turn c (y i) (z (i+4)) p]
  have source : (∑ j : Fin 3, rotationCornerAngle X c (innerLabel i) ((innerRow i).neighbors.get j)
      ((innerRow i).neighbors.get (finRotate 3 j))) = 2*Real.pi :=
    leaf.rotation_sector_angle_sum hc hs hm (innerRow i) (innerRow_valid i)
  have hsum : ∑ j, angles j = 2*Real.pi := by
    refine (Finset.sum_congr rfl (fun j _ => ?_)).trans source
    fin_cases j
    · rfl'
    · exact InnerProductGeometry.angle_comm _ _
    · rfl'
  have h := (Fin.sum_univ_three angles).symm.trans hsum
  change turn c (y i) p (z i) + turn c (y i) (z (i+4)) (z i) +
    turn c (y i) (z (i+4)) p = _ at h
  linarith only [h]

include hm hc hs in
theorem outer_turn_sum (i : Fin 5) :
    let X := rotationPacking leaf w
    let c := coherence P.val
    let y := innerPoint X
    let z := outerPoint X
    turn c (z i) (y i) (y (i+1)) + turn c (z i) (y i) (-z (i+2)) +
        turn c (z i) (-z (i+3)) (y (i+1)) + turn c (z i) (-z (i+3)) (-z (i+2))
      = 2 * Real.pi := by
  let X := rotationPacking leaf w
  let c := coherence P.val
  let y := innerPoint X
  let z := outerPoint X
  have h := leaf.rotation_sector_angle_sum hc hs hm (outerRow i) (outerRow_valid i)
  change (∑ j : Fin 4, rotationCornerAngle X c (outerLabel i) ((outerRow i).neighbors.get j)
    ((outerRow i).neighbors.get (finRotate 4 j))) = _ at h
  rw [Fin.sum_univ_four] at h
  change turn c (z i) (y i) (y (i+1)) + turn c (z i) (y (i+1)) (point X (oppositeOuter (i+3))) +
      turn c (z i) (point X (oppositeOuter (i+3))) (point X (oppositeOuter (i+2))) +
      turn c (z i) (point X (oppositeOuter (i+2))) (y i) = _ at h
  simp only [point_opposite] at h
  change turn c (z i) (y i) (y (i+1)) + turn c (z i) (y (i+1)) (-z (i+3)) +
      turn c (z i) (-z (i+3)) (-z (i+2)) + turn c (z i) (-z (i+2)) (y i) = _ at h
  rw [turn_comm c (z i) (y (i+1)), turn_comm c (z i) (-z (i+2))] at h
  linarith only [h]

include hm hc in
private theorem contact_eq {u v : Fin 22} (he : rotation.LiftedContact u v) :
    inner ℝ (point (rotationPacking leaf w) u) (point (rotationPacking leaf w) v) = coherence P.val := by
  have h := ((leaf.rotationLift_adj_iff hc hm (decodeRotationVertex u)
    (decodeRotationVertex v)).mpr he).2
  have hX : rotationPacking leaf w =
      (fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)) := rfl
  unfold point
  rw [hX]
  simpa only [leaf.liftedPoint_rotationLift] using h

include hm hc in
theorem ring_contacts (i : Fin 5) :
    let X := rotationPacking leaf w
    let c := coherence P.val
    let y := innerPoint X
    let z := outerPoint X
    inner ℝ (geometricPole X) (y i) = c ∧ inner ℝ (y i) (z i) = c ∧
      inner ℝ (y (i+1)) (z i) = c ∧ inner ℝ (z i) (z (i+2)) = -c := by
  have he := (by decide +kernel : ∀ j : Fin 5,
    rotation.LiftedContact poleLabel (innerLabel j) ∧
    rotation.LiftedContact (innerLabel j) (outerLabel j) ∧
    rotation.LiftedContact (innerLabel (j+1)) (outerLabel j) ∧
    rotation.LiftedContact (outerLabel j) (oppositeOuter (j+2))) i
  have hn := contact_eq leaf hm hc he.2.2.2
  rw [point_opposite, inner_neg_right] at hn
  exact ⟨contact_eq leaf hm hc he.1, contact_eq leaf hm hc he.2.1,
    contact_eq leaf hm hc he.2.2.1, neg_eq_iff_eq_neg.mp hn⟩

theorem congruent_grouped :
    let X := rotationPacking leaf w
    Congruent P.val (Fin.cons (geometricPole X) (Fin.append (innerPoint X) (outerPoint X))) := by
  let X := rotationPacking leaf w
  let ε (i : Fin 11) := signValue (flip (vertex i))
  have hX : Congruent P.val X := leaf.congruent.trans
    ((congruent_reindex _ w.permutation).trans
      (congruent_signs _ _ (fun i => signValue_unit (w.switches i))))
  have h (v : Fin 11) : point X (lift v false) = signValue (flip v) • X v := by
    have hdec := (by decide +kernel : ∀ j : Fin 11, decodeRotationVertex (lift j false) = (j, flip j)) v
    rw [point, hdec, liftedPoint, signValue]
    cases flip v <;> simp
  have grouped : Fin.cons (geometricPole X) (Fin.append (innerPoint X) (outerPoint X)) =
      (fun i : Fin 11 => ε i • X (vertex i)) := by
    funext i
    exact (show _ = point X (lift (vertex i) false) by fin_cases i <;> rfl).trans (h (vertex i))
  change Congruent P.val (Fin.cons (geometricPole X) (Fin.append (innerPoint X) (outerPoint X)))
  rw [grouped]
  exact hX.trans ((congruent_reindex X vertex).trans (congruent_signs _ ε (fun _ => signValue_unit _)))

end LinePackings.Certificates.Terminal.Eleven
