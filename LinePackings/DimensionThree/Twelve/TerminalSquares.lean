module

public import LinePackings.DimensionThree.Twelve.RhombusIncidence
import LinePackings.Geometry.Contact.ContactGirth
import Mathlib.Tactic.Linarith

/-! # Every realization of the twelve-line terminal contact map has square faces -/

public section

namespace LinePackings.Certificates.Terminal.Twelve

open Census

/-- A geometric leaf matching the terminal rotation has the
rhombicuboctahedral coherence. Each of its nine projective quadrilaterals
has the regular-square angle at both opposite pairs, and its diagonals
have a common Euclidean midpoint in the prescribed spherical lift. -/
theorem squares_of_match {P : LinePacking 3 12} {cycle cap : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hstar : StrictContactStars P.val)
    {w : RotationWitness 12} (hm : w.Matches rotation cycle leaf.state) :
    let X : Configuration 3 12 := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
    let c := coherence P.val
    c = coherence12 ∧ ∀ j, let x := quadPoints X j
      SphericalRhombus.corner x c 0 = SphericalRhombus.squareAngle c ∧
      SphericalRhombus.corner x c 1 = SphericalRhombus.squareAngle c ∧
      x 0 + x 2 = x 1 + x 3 := by
  let X : Configuration 3 12 := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
  let c := coherence P.val
  have hc : 1/2 < c := half_lt_coherence_of_seven_le (by decide) P.val P.property.1
  have hc0 : 0 < c := by linarith only [hc]
  have hc' : c < 1 := P.property.coherence_lt_one
  let lift (v : Fin 24) := leaf.rotationLift w (decodeRotationVertex v)
  have hpt v : point X v = liftedPoint P.val (lift v) :=
    (leaf.liftedPoint_rotationLift w (decodeRotationVertex v)).symm
  have hunit v : ‖point X v‖ = 1 := hpt v ▸ norm_liftedPoint P.property.1 (lift v)
  have hedge (a b : Fin 24) (hab : rotation.LiftedContact a b) :
      inner ℝ (point X a) (point X b) = c := by
    rw [hpt,hpt]
    exact ((leaf.rotationLift_adj_iff hc0 hm _ _).mpr hab).2
  have hinj : Function.Injective (point X) := by
    intro i j h
    rw [hpt,hpt] at h
    exact decodeRotationVertex_injective 12 (leaf.rotationLift_injective w ((liftedPoint_injective P.property) h))
  have ok : ∀ j, Function.Injective (quadWord j) ∧
      ∀ k : Fin 4, rotation.LiftedContact (quadWord j k) (quadWord j (k+1)) := by decide +kernel
  have hx (j) : SphericalRhombus.IsRhombus (quadPoints X j) c :=
    ⟨fun k => hunit _,fun k => hedge _ _ ((ok j).2 k),hinj.comp (ok j).1⟩
  have hvertex v : Real.arccos (c/(1+c)) +
      SphericalRhombus.vertexAngle (B v)
        (fun j => SphericalRhombus.corner (quadPoints X j) c 0)
        (fun j => SphericalRhombus.corner (quadPoints X j) c 1) = 2*Real.pi := by
    rw [← sum_star_angles X hc0 hc' hunit hedge hx v]
    have h := leaf.rotation_sector_angle_sum hc0 hstar hm (starRow v) (valid_star v)
    simp only [starRow,List.get_ofFn] at h
    change (∑ i : Fin 4, rotationCornerAngle X c (positiveLift v)
      (star v i) (star v (finRotate 4 i))) = 2*Real.pi at h
    simpa only [finRotate_apply] using h
  obtain ⟨hcoh,hsq⟩ := SphericalRhombus.squares_of_vertex_equations B R bsum rB rsum convex
    hc hc' (quadPoints X) hx hvertex
  exact ⟨hcoh,fun j => ⟨(hsq j).1,(hsq j).2,
    ((hx j).square_diagonals hc0 hc' (hsq j).1 (hsq j).2).2.2⟩⟩

end LinePackings.Certificates.Terminal.Twelve
