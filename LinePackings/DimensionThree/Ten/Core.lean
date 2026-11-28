module

public import LinePackings.Geometry.Spherical.SphericalCoordinates
public import LinePackings.DimensionThree.Ten.Parameters
public import LinePackings.Geometry.Circles.HexagonTrigonometry
public import LinePackings.Coherence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The fixed nine-line core of the ten-line family -/

public section

namespace LinePackings

theorem core10_hexagon (k : Fin 6) :
    core10 (Fin.castAdd 3 k) = vector3
      (radius10*Real.cos ((k : ℝ)*Real.pi/3))
      (radius10*Real.sin ((k : ℝ)*Real.pi/3)) latitude10 := by
  rw [core10, Fin.append_left]

theorem core10_equator (k : Fin 3) :
    core10 (Fin.natAdd 6 k) = vector3
      (Real.cos ((2*(k : ℝ)+1)*Real.pi/6))
      (Real.sin ((2*(k : ℝ)+1)*Real.pi/6)) 0 := by
  rw [core10, Fin.append_right]

theorem core10_unit (i : Fin 9) : ‖core10 i‖ = 1 := by
  refine Fin.addCases (m := 6) (n := 3) ?_ ?_ i
  · intro k
    rw [core10_hexagon]
    exact norm_latitude radius10_sq_add_latitude10_sq _
  · intro k
    rw [core10_equator]
    simpa only [one_mul] using norm_latitude (r := 1) (t := 0) (by norm_num)
      ((2*(k : ℝ)+1)*Real.pi/6)

@[expose] noncomputable def core10Coordinates : Configuration 3 9 :=
  ![vector3 radius10 0 latitude10,
    vector3 (radius10/2) coherence10 latitude10,
    vector3 (-radius10/2) coherence10 latitude10,
    vector3 (-radius10) 0 latitude10,
    vector3 (-radius10/2) (-coherence10) latitude10,
    vector3 (radius10/2) (-coherence10) latitude10,
    vector3 (Real.sqrt 3/2) (1/2) 0,
    vector3 0 1 0,
    vector3 (-Real.sqrt 3/2) (1/2) 0]

theorem core10_eq_coordinates : core10 = core10Coordinates := by
  funext i
  refine Fin.addCases (m := 6) (n := 3) ?_ ?_ i
  · intro k
    rw [core10_hexagon, hexagon_cos, hexagon_sin]
    fin_cases k <;> norm_num [core10Coordinates, ← mul_div_assoc, radius10_mul_sqrt_three, mul_neg, neg_div]
  · intro k
    rw [core10_equator, equator_three_cos, equator_three_sin]
    fin_cases k <;> norm_num [core10Coordinates]

@[expose] noncomputable def core10Gram : Fin 9 → Fin 9 → ℝ :=
  let c := coherence10
  let a := 3*c-2
  let b := 4*c-3
  !![1,c,a,b,a,c,c,0,-c;
     c,1,c,a,b,a,c,c,0;
     a,c,1,c,a,b,0,c,c;
     b,a,c,1,c,a,-c,0,c;
     a,b,a,c,1,c,-c,-c,0;
     c,a,b,a,c,1,0,-c,-c;
     c,c,0,-c,-c,0,1,1/2,-1/2;
     0,c,c,0,-c,-c,1/2,1,1/2;
     -c,0,c,c,0,-c,-1/2,1/2,1]

private theorem core10_inner_row0 (j : Fin 9) :
    inner ℝ (core10 0) (core10 j) = core10Gram 0 j := by
  rw [core10_eq_coordinates]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [latitude10_sq, radius10_sq, coherence10_quadratic,
      radius10_mul_sqrt_three, hs]

private theorem core10_inner_row1 (j : Fin 9) :
    inner ℝ (core10 1) (core10 j) = core10Gram 1 j := by
  rw [core10_eq_coordinates]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [latitude10_sq, radius10_sq, coherence10_quadratic,
      radius10_mul_sqrt_three, hs]

private theorem core10_inner_row2 (j : Fin 9) :
    inner ℝ (core10 2) (core10 j) = core10Gram 2 j := by
  rw [core10_eq_coordinates]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [latitude10_sq, radius10_sq, coherence10_quadratic,
      radius10_mul_sqrt_three, hs]

private theorem core10_inner_row3 (j : Fin 9) :
    inner ℝ (core10 3) (core10 j) = core10Gram 3 j := by
  rw [core10_eq_coordinates]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [latitude10_sq, radius10_sq, coherence10_quadratic,
      radius10_mul_sqrt_three, hs]

private theorem core10_inner_row4 (j : Fin 9) :
    inner ℝ (core10 4) (core10 j) = core10Gram 4 j := by
  rw [core10_eq_coordinates]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [latitude10_sq, radius10_sq, coherence10_quadratic,
      radius10_mul_sqrt_three, hs]

private theorem core10_inner_row5 (j : Fin 9) :
    inner ℝ (core10 5) (core10 j) = core10Gram 5 j := by
  rw [core10_eq_coordinates]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [latitude10_sq, radius10_sq, coherence10_quadratic,
      radius10_mul_sqrt_three, hs]

private theorem core10_inner_row6 (j : Fin 9) :
    inner ℝ (core10 6) (core10 j) = core10Gram 6 j := by
  rw [core10_eq_coordinates]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [latitude10_sq, radius10_sq, coherence10_quadratic,
      radius10_mul_sqrt_three, hs]

private theorem core10_inner_row7 (j : Fin 9) :
    inner ℝ (core10 7) (core10 j) = core10Gram 7 j := by
  rw [core10_eq_coordinates]
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K]

private theorem core10_inner_row8 (j : Fin 9) :
    inner ℝ (core10 8) (core10 j) = core10Gram 8 j := by
  rw [core10_eq_coordinates]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases j <;>
    norm_num [core10Coordinates, core10Gram, inner_vector3, -inner_self_eq_norm_sq_to_K] <;>
    nlinarith only [latitude10_sq, radius10_sq, coherence10_quadratic,
      radius10_mul_sqrt_three, hs]

theorem core10_inner (i j : Fin 9) :
    inner ℝ (core10 i) (core10 j) = core10Gram i j := by
  fin_cases i
  · exact core10_inner_row0 j
  · exact core10_inner_row1 j
  · exact core10_inner_row2 j
  · exact core10_inner_row3 j
  · exact core10_inner_row4 j
  · exact core10_inner_row5 j
  · exact core10_inner_row6 j
  · exact core10_inner_row7 j
  · exact core10_inner_row8 j

theorem core10_abs_inner_le {i j : Fin 9} (hij : i ≠ j) :
    |inner ℝ (core10 i) (core10 j)| ≤ coherence10 := by
  rw [core10_inner]
  have hc := coherence10_bounds
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num [core10Gram, abs_le]
    first | constructor <;> linarith only [hc.1, hc.2] | linarith only [hc.1, hc.2]

theorem core10_attaining_pair : inner ℝ (core10 0) (core10 1) = coherence10 := by
  rw [core10_inner]
  rfl

theorem coherence_core10 : coherence core10 = coherence10 := by
  have hc0 : 0 ≤ coherence10 := by linarith only [coherence10_bounds.1]
  apply le_antisymm
  · exact (coherence_le_iff _ hc0).mpr (fun _ _ hij => core10_abs_inner_le hij)
  · have h := abs_inner_le_coherence core10 (by decide : (0 : Fin 9) ≠ 1)
    rwa [core10_attaining_pair, abs_of_nonneg hc0] at h

theorem core10_isLinePacking : IsLinePacking core10 := by
  apply isLinePacking_of_coherence_lt_one _ core10_unit
  rw [coherence_core10]
  linarith only [coherence10_bounds.2]

end LinePackings
