module

public import LinePackings.DimensionThree.Five.IsolationPolynomial
public import LinePackings.DimensionThree.Five.Construction
public import LinePackings.Geometry.Gram.GramMinors
public import LinePackings.Geometry.CompactCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Relative openness of the five-line congruence class

The polynomial certificate is pulled back through the signed Gram entries.
All unit configurations in three dimensions satisfy its vanishing constraint.
The coherence bound puts every signed entry in the lower orthant. Finally,
signs and permutations transport the neighborhood to the whole congruence class.
-/

@[expose] public section

namespace LinePackings

open Filter
open scoped Topology

noncomputable section

def fiveSignedCoordinates (X : Configuration 3 5) : Fin 10 → ℝ :=
  ![-gram X 0 1, gram X 0 2, -gram X 0 3, gram X 0 4, gram X 1 2,
    -gram X 1 3, -gram X 1 4, -gram X 2 3, gram X 2 4, gram X 3 4]

theorem continuous_fiveSignedCoordinates : Continuous fiveSignedCoordinates := by
  apply continuous_pi
  intro i
  fin_cases i <;> unfold fiveSignedCoordinates <;> dsimp [gram, Matrix.gram_apply] <;> fun_prop

theorem fiveSignedMatrix_coordinates {X : Configuration 3 5} (hunit : ∀ i, ‖X i‖ = 1) :
    fiveSignedMatrix (fiveSignedCoordinates X) = gram X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fiveSignedMatrix, fiveSignedCoordinates, gram, Matrix.gram_apply, hunit] <;>
      exact real_inner_comm _ _

theorem fiveIsolationPolynomial_coordinates {X : Configuration 3 5}
    (hunit : ∀ i, ‖X i‖ = 1) : fiveIsolationPolynomial (fiveSignedCoordinates X) = 0 := by
  unfold fiveIsolationPolynomial
  rw [fiveSignedMatrix_coordinates hunit]
  have hm (i : Fin 5) : Census.minor4 (gram X) i i = 0 :=
    gram_submatrix_det_eq_zero (by decide : 3 < 4) X i.succAbove i.succAbove
  simp only [hm, Finset.sum_const_zero, neg_zero]

theorem fiveSignedCoordinates_le {X : Configuration 3 5} {c : ℝ}
    (hbound : coherence X ≤ c) : fiveSignedCoordinates X ≤ fun _ => c := by
  have hb (i j : Fin 5) (hij : i ≠ j) : |gram X i j| ≤ c :=
    (abs_inner_le_coherence X hij).trans hbound
  intro i
  fin_cases i <;> unfold fiveSignedCoordinates <;> dsimp
  all_goals first
    | exact (le_abs_self _).trans (hb _ _ (by decide))
    | exact (neg_le_abs _).trans (hb _ _ (by decide))

theorem fiveSignedCoordinates_of_gram_eq {X : Configuration 3 5}
    (hgram : gram X = gram fiveLines) :
    fiveSignedCoordinates X = fun _ => 1 / Real.sqrt 5 := by
  unfold fiveSignedCoordinates
  rw [hgram, fiveLines_gram]
  ext i
  fin_cases i <;> norm_num

/-- Local rigidity is first proved for the exact labelled Gram matrix. -/
theorem eventually_gram_eq_fiveLines {X : Configuration 3 5}
    (hgram : gram X = gram fiveLines) :
    ∀ᶠ Y in 𝓝 X, (∀ i, ‖Y i‖ = 1) → coherence Y ≤ 1 / Real.sqrt 5 →
      gram Y = gram fiveLines := by
  have hc : (0 : ℝ) < 1 / Real.sqrt 5 := by positivity
  have hs : 0 < Real.sqrt 5 := by positivity
  have hs2 : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hupper : (1 : ℝ) / Real.sqrt 5 < 3/5 := by
    apply (div_lt_iff₀ hs).mpr
    nlinarith
  have hevent := eventually_eq_of_fiveIsolationPolynomial hc hupper
  rw [← fiveSignedCoordinates_of_gram_eq hgram] at hevent
  have hpull := continuous_fiveSignedCoordinates.continuousAt.eventually hevent
  filter_upwards [hpull] with Y hY hunit hbound
  have hcoords : fiveSignedCoordinates Y = fiveSignedCoordinates X := by
    apply hY
    · rw [fiveSignedCoordinates_of_gram_eq hgram]
      exact fiveSignedCoordinates_le hbound
    · rw [fiveIsolationPolynomial_coordinates hunit,
        fiveSignedCoordinates_of_gram_eq hgram,
        ← fiveSignedCoordinates_of_gram_eq (rfl : gram fiveLines = gram fiveLines),
        fiveIsolationPolynomial_coordinates fiveLines_unit]
  rw [← fiveSignedMatrix_coordinates hunit, hcoords,
    fiveSignedCoordinates_of_gram_eq hgram]
  exact fiveLines_gram.symm

theorem eventually_congruent_fiveLines {X : Configuration 3 5} (hX : Congruent X fiveLines) :
    ∀ᶠ Y in 𝓝 X, (∀ i, ‖Y i‖ = 1) → coherence Y ≤ 1 / Real.sqrt 5 →
      Congruent Y fiveLines := by
  obtain ⟨e, ε, hε, hG⟩ := (gramMatches_gram_iff_congruent X fiveLines).mpr hX
  let T : Configuration 3 5 → Configuration 3 5 := fun Y i => ε i • Y (e i)
  have hT : Continuous T := by unfold T; fun_prop
  have hcong (Y : Configuration 3 5) : Congruent Y (T Y) :=
    (congruent_reindex Y e).trans (congruent_signs (Y ∘ e) ε hε)
  have hgram : gram (T X) = gram fiveLines := by
    ext i j
    change inner ℝ (ε i • X (e i)) (ε j • X (e j)) = gram fiveLines i j
    rw [real_inner_smul_left, real_inner_smul_right, hG i j]
    rcases hε i with hi | hi <;> rcases hε j with hj | hj <;>
      simp [hi, hj]
  have hevent := hT.continuousAt.eventually (eventually_gram_eq_fiveLines hgram)
  filter_upwards [hevent] with Y hY hunit hbound
  have hTY := hY ((hcong Y).unit_norm hunit)
    (by rwa [← (hcong Y).coherence_eq])
  apply (hcong Y).trans (congruent_of_inner_eq (T Y) fiveLines ?_)
  intro i j
  exact congrFun (congrFun hTY i) j

/-- The entire reference congruence class is relatively open in the competitive set. -/
theorem isOpen_competitive_congruent_fiveLines :
    IsOpen ((Subtype.val :
      {X : Configuration 3 5 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ 1 / Real.sqrt 5} →
        Configuration 3 5) ⁻¹' {X | Congruent X fiveLines}) := by
  rw [isOpen_iff_mem_nhds]
  intro X hX
  have hevent := continuous_subtype_val.continuousAt.eventually
    (eventually_congruent_fiveLines hX)
  filter_upwards [hevent] with Y hY
  exact hY Y.property.1 Y.property.2

end
end LinePackings
