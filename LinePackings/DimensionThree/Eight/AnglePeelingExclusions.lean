module

public import LinePackings.DimensionThree.Eight.CounterexampleCycles
public import LinePackings.DimensionThree.Eight.AngleCaseEight
public import LinePackings.DimensionThree.Eight.AnglePatchExclusions
public import LinePackings.Census.EightAngleCaseEightLeaf
import LinePackings.Geometry.CompactCongruence
import LinePackings.DimensionThree.Eight.CoherenceBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Angle graph exclusions under the checked census relabelling -/

public section

namespace LinePackings

private theorem contactMatrix_eq_of_realizes {d N : ℕ} {X : Configuration d N}
    {pattern : Fin N → Fin N → Option Bool} (hpositive : 0 < coherence X)
    (hreal : RealizesSignedGraph X (coherence X) pattern)
    (hdiag : ∀ i, pattern i i = none) : contactMatrix X = pattern := by
  funext i j
  by_cases hij : i = j
  · subst j
    exact (contactMatrix_diagonal X i).trans (hdiag i).symm
  · have hentry := hreal i j hij
    cases hs : pattern i j with
    | none =>
      rw [hs] at hentry
      change |gram X i j| < coherence X at hentry
      by_contra hcontact
      exact (ne_of_lt hentry) (mem_contactNeighbors.mp
        ((contactMatrix_ne_none_iff X i j).mp hcontact)).2
    | some b =>
      rw [hs] at hentry
      apply (contactMatrix_eq_some_iff X hpositive i j b).mpr
      exact ⟨hij, by cases b <;> exact hentry⟩

/-- The original angle cases with direct signed graph exclusions. -/
@[expose] def eightExcludedAngleIndex (i : Fin 6) : Fin 9 :=
  (![0,1,5,6,7,8] : Fin 6 → Fin 9) i

private theorem excluded_angle_pattern_diagonal : ∀ (i : Fin 6) (j : Fin 8),
    eightAngleContactPattern (eightExcludedAngleIndex i) j j = none := by
  decide +kernel

/-- A label outside the occupied support has a strict noncontact with every
other original line. -/
theorem EightPeelingLeaf.abs_inner_lt_of_inactive {P : LinePacking 3 8} {cycle : ℕ}
    (leaf : EightPeelingLeaf P cycle) {i j : Fin 8}
    (hi : leaf.state.nextVertex - cycle ≤ i.val) (hij : i ≠ j) :
    |inner ℝ (leaf.indexed.val i) (leaf.indexed.val j)| < coherence leaf.indexed.val := by
  apply lt_of_le_of_ne (abs_inner_le_coherence leaf.indexed.val hij)
  intro hcontact
  have hstar : (contactNeighbors leaf.indexed.val i).Nonempty :=
    ⟨j,mem_contactNeighbors.mpr ⟨hij.symm,hcontact⟩⟩
  exact (not_lt_of_ge hi) ((leaf.active_iff i).mp hstar)

/-- A checked signed match excludes the leaf regardless of the representatives
or the labels chosen by the geometric peeling. -/
theorem EightPeelingLeaf.angle_pattern_impossible {P : LinePacking 3 8} {cycle : ℕ}
    (leaf : EightPeelingLeaf P cycle) (i : Fin 6) (perm : Equiv.Perm (Fin 8))
    (switches : Fin 8 → Bool)
    (hmatch : Census.SignedGraphMatches leaf.state (eightAngleContactPattern (eightExcludedAngleIndex i))
      perm switches) : False := by
  let Y : Configuration 3 8 := fun j => signValue (switches j) • leaf.indexed.val (perm j)
  have hcong : Congruent leaf.indexed.val Y := (congruent_reindex _ perm).trans
    (congruent_signs _ _ (fun j => signValue_unit (switches j)))
  have hunit := hcong.unit_norm leaf.indexed.property.1
  have hY := isLinePacking_of_coherence_lt_one Y hunit
    (hcong.coherence_eq ▸ leaf.indexed.property.coherence_lt_one)
  have hstars : StrictContactStars Y := strictContactStars_signs_reindex perm _
    (fun j => signValue_unit (switches j)) leaf.stars
  have hreal : RealizesSignedGraph Y (coherence Y) (eightAngleContactPattern (eightExcludedAngleIndex i)) := by
    rw [← hcong.coherence_eq]
    exact hmatch.realizes leaf.edge_sign
  have hpositive : 0 < coherence Y := by linarith only [eight_coherence_gt_121_div_200 Y hunit]
  have hmatrix := contactMatrix_eq_of_realizes hpositive hreal (excluded_angle_pattern_diagonal i)
  fin_cases i
  · exact eight_angle_pattern_0_impossible ⟨Y,hY⟩ hstars hmatrix
  · exact eight_angle_pattern_1_impossible ⟨Y,hY⟩ hstars hmatrix
  · exact eight_angle_pattern_5_impossible ⟨Y,hY⟩ hstars hmatrix
  · exact eight_angle_pattern_6_impossible ⟨Y,hY⟩ hstars hmatrix
  · exact eight_angle_pattern_7_impossible ⟨Y,hY⟩ hstars hmatrix
  · exact eight_angle_case_eight_impossible Y hY hreal

/-- The archived cycle-four leaf is excluded on the actual packing which
produced the state. Its witness changes both the labels and the signs. -/
theorem EightPeelingLeaf.angle_case_eight_archived_impossible {P : LinePacking 3 8} {cycle : ℕ}
    (leaf : EightPeelingLeaf P cycle) (hstate : leaf.state = Census.eightAngleCaseEightLeaf) : False := by
  apply leaf.angle_pattern_impossible 5 Census.eightAngleCaseEightPermutation Census.eightAngleCaseEightSwitches
  rw [hstate]
  exact Census.eight_angle_case_eight_leaf_matches

theorem EightCounterexample.leaf_ne_archived_angle_case_eight {r : ℝ} (chosen : EightCounterexample r) :
    chosen.leaf.state ≠ Census.eightAngleCaseEightLeaf :=
  chosen.leaf.angle_case_eight_archived_impossible

end LinePackings
