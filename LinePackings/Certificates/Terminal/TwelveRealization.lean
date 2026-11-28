module

public import LinePackings.Certificates.Terminal.GramRecovery
public import LinePackings.DimensionThree.Twelve.TerminalSquares
import LinePackings.DimensionThree.Twelve.LocalIsolation
import LinePackings.Congruence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global uniqueness on the twelve-line terminal rotation

Relabel the specified construction by the vertices of the construction. Its unit norms,
signed edge products, and nine square midpoints agree with those forced
on any realization of this rotation. These data determine its Gram matrix.
-/

public section
namespace LinePackings.Certificates.Terminal.Twelve
open Census TwelveIsolationData

private noncomputable def reference (i : Fin 12) : Space 3 :=
  signValue (frozenFlip i) • rhombicuboctahedralLines (frozenVertex i)

private theorem reference_congruent : Congruent rhombicuboctahedralLines reference :=
  (congruent_reindex rhombicuboctahedralLines frozenVertex).trans
    (congruent_signs _ _ (fun i => signValue_unit (frozenFlip i)))

private theorem reference_unit (i : Fin 12) : ‖reference i‖ = 1 := by
  rcases signValue_unit (frozenFlip i) with h | h <;>
    simp only [reference, h, one_smul, neg_one_smul, norm_neg, rhombicuboctahedralLines_unit]

private theorem frozen_edge (e : Fin 24) :
    (edgeSign e : ℝ) *
      inner ℝ (rhombicuboctahedralLines (edgeLeft e)) (rhombicuboctahedralLines (edgeRight e)) =
        coherence12 := by
  have h := TwelveStress.contact e
  rw [TwelveStress.raw_eq_scaled, TwelveStress.raw_eq_scaled, real_inner_smul_left,
    real_inner_smul_right, ← TwelveStress.scaled_coherence] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 TwelveStress.radius_pos.ne')
  calc
    _ = TwelveStress.sign e * (TwelveStress.radius * (TwelveStress.radius *
      inner ℝ (rhombicuboctahedralLines (edgeLeft e)) (rhombicuboctahedralLines (edgeRight e)))) := by
        unfold TwelveStress.sign
        ring
    _ = _ := h

private def intSign (b : Bool) : ℤ := if b then -1 else 1

private theorem reference_edge {i j : Fin 12} {s : Bool} (h : rotation.pattern i j = some s) :
    inner ℝ (reference i) (reference j) = signValue s * coherence12 := by
  have table : ∀ (i j : Fin 12) (s : Bool), rotation.pattern i j = some s → ∃ e : Fin 24,
      ((edgeLeft e = frozenVertex i ∧ edgeRight e = frozenVertex j) ∨
       (edgeLeft e = frozenVertex j ∧ edgeRight e = frozenVertex i)) ∧
      edgeSign e = intSign ((s.xor (frozenFlip i)).xor (frozenFlip j)) := by decide +kernel
  obtain ⟨e, orient, sign⟩ := table i j s h
  have hc := frozen_edge e
  have hi : (edgeSign e : ℝ) *
      inner ℝ (rhombicuboctahedralLines (frozenVertex i)) (rhombicuboctahedralLines (frozenVertex j)) =
      coherence12 := by
    rcases orient with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rwa [hl,hr] at hc
    · rw [hl,hr,real_inner_comm] at hc
      exact hc
  rw [sign] at hi
  simp only [reference, real_inner_smul_left, real_inner_smul_right]
  cases hi' : frozenFlip i <;> cases hj' : frozenFlip j <;> cases s <;>
    simp [signValue, intSign, hi', hj'] at hi ⊢ <;> linarith only [hi]

private def refCoord (A : Fin 12 → Fin 3 → ℤ) (w : Fin 24) (k : Fin 3) : ℤ :=
  let v : LiftedVertex 12 := decodeRotationVertex w
  intSign v.2 * intSign (frozenFlip v.1) * A (frozenVertex v.1) k

private theorem refCoord_cast (w : Fin 24) (k : Fin 3) :
    (TwelveStress.radius • point reference w) k =
      (refCoord points0 w k : ℝ) + (refCoord points1 w k : ℝ) * Real.sqrt 2 := by
  let v : LiftedVertex 12 := decodeRotationVertex w
  have hv : liftedPoint reference v = signValue v.2 • reference v.1 := by
    cases hb : v.2 <;> simp [liftedPoint, signValue, hb]
  have hc : TwelveStress.radius • point reference w = signValue v.2 •
      signValue (frozenFlip v.1) • TwelveStress.raw (frozenVertex v.1) := by
    change TwelveStress.radius • liftedPoint reference v = _
    rw [hv, reference, smul_comm TwelveStress.radius (signValue v.2),
      smul_comm TwelveStress.radius (signValue (frozenFlip v.1)), ← TwelveStress.raw_eq_scaled]
  have hc' := congrArg (fun z : Space 3 => z k) hc
  change _ = signValue v.2 * (signValue (frozenFlip v.1) *
    ((points0 (frozenVertex v.1) k : ℝ) + (points1 (frozenVertex v.1) k : ℝ) * Real.sqrt 2)) at hc'
  rw [hc']
  have cast (b : Bool) : (intSign b : ℝ) = signValue b := by cases b <;> norm_num [intSign,signValue]
  simp only [refCoord, Int.cast_mul, cast]
  dsimp only [v]
  ring

private theorem reference_midpoints (q : Fin 9) :
    quadPoints reference q 0 + quadPoints reference q 2 =
      quadPoints reference q 1 + quadPoints reference q 3 := by
  have h0 : ∀ j k, refCoord points0 (quadWord j 0) k + refCoord points0 (quadWord j 2) k =
                   refCoord points0 (quadWord j 1) k + refCoord points0 (quadWord j 3) k := by decide +kernel
  have h1 : ∀ j k, refCoord points1 (quadWord j 0) k + refCoord points1 (quadWord j 2) k =
                   refCoord points1 (quadWord j 1) k + refCoord points1 (quadWord j 3) k := by decide +kernel
  apply (smul_right_injective (Space 3) TwelveStress.radius_pos.ne')
  simp only [smul_add]
  ext k
  simp only [PiLp.add_apply, quadPoints, Function.comp_apply, refCoord_cast]
  have h₀ := congrArg (fun a : ℤ => (a : ℝ)) (h0 q k)
  have h₁ := congrArg (fun a : ℤ => (a : ℝ)) (h1 q k)
  simp only [Int.cast_add] at h₀ h₁
  linear_combination h₀ + Real.sqrt 2 * h₁

/-- Every packing whose selected disk has the terminal signed rotation is
congruent to the rhombicuboctahedral construction. -/
theorem congruent_of_match {P : LinePacking 3 12} {cycle cap : ℕ}
    (leaf : BoundedPeelingLeaf P cycle cap) (hstar : StrictContactStars P.val)
    {w : RotationWitness 12} (hm : w.Matches rotation cycle leaf.state) :
    Congruent P.val rhombicuboctahedralLines := by
  let X : Configuration 3 12 := fun i => signValue (w.switches i) • leaf.indexed.val (w.permutation i)
  have hX : Congruent leaf.indexed.val X := (congruent_reindex _ _).trans
    (congruent_signs _ _ (fun i => signValue_unit (w.switches i)))
  have hP := leaf.congruent.trans hX
  obtain ⟨hc, hq⟩ := squares_of_match leaf hstar hm
  have hgraph := hm.2.2.1.realizes leaf.edge_sign
  have hc' : coherence leaf.indexed.val = coherence12 := leaf.congruent.coherence_eq.symm.trans hc
  rw [hc'] at hgraph
  refine hP.trans ((congruent_of_inner_eq X reference ?_).trans reference_congruent.symm)
  apply gram_eq_of_square_midpoints
  · intro i
    simp only [real_inner_self_eq_norm_sq, hP.unit_norm P.property.1, reference_unit]
  · intro i j hij
    have hdiag : ∀ i, rotation.pattern i i = none := by decide +kernel
    have ne : i ≠ j := fun e => by subst j; simp [hdiag] at hij
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp hij
    have h := hgraph i j ne
    rw [hs] at h
    change SignedEntry (inner ℝ (X i) (X j)) coherence12 (some s) at h
    rw [reference_edge hs]
    cases s <;> simpa [signValue, SignedEntry] using h
  · exact fun j => (hq j).2.2
  · exact reference_midpoints

end LinePackings.Certificates.Terminal.Twelve
