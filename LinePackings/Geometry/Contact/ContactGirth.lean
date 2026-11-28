module

public import LinePackings.Geometry.Contact.NegativeContactCycles
public import LinePackings.Geometry.Frames.OrthoplexBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An unconditional four-edge antipodal-walk cutoff

For at least seven unit representatives in dimension three, the orthoplex
bound already puts coherence strictly above one half. Thus the four-edge
cutoff for actual lifted walks needs no unproved preliminary LP bound.
The stronger five-edge cutoff for all twelve-line candidates remains a
separate obligation.
-/

public section

namespace LinePackings

theorem half_lt_coherence_of_seven_le {N : ℕ} (hN : 7 ≤ N)
    (X : Configuration 3 N) (hunit : ∀ i, ‖X i‖ = 1) : 1/2 < coherence X := by
  have hs : 0 < Real.sqrt (3 : ℝ) := by positivity
  have hsq : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt (3 : ℝ) < 2 := by nlinarith only [hsq, hs]
  have hhalf : (1/2 : ℝ) < 1/Real.sqrt 3 :=
    (lt_div_iff₀ hs).mpr (by linarith only [hlt])
  exact hhalf.trans_le (orthoplex_bound_three hN X hunit)

theorem four_le_lifted_antipodal_walk_length_of_seven_le {N : ℕ} (hN : 7 ≤ N)
    {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1) {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) : 4 ≤ p.length :=
  four_le_length_lifted_antipodal_walk hunit (half_lt_coherence_of_seven_le hN X hunit) p

end LinePackings
