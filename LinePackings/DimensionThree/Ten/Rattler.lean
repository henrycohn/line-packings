module

public import LinePackings.DimensionThree.Ten.Core
public import LinePackings.Geometry.HalfAngleSublevel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The complete admissible region for the tenth line

The latitude constraint is a half-angle quadratic. The equatorial endpoint
is excluded by an equatorial core line, and all equatorial constraints are
strict throughout the small closed component selected by `rattlerBoundary`.
-/

public section

namespace LinePackings

theorem core10_hexagon_polar_inner (k : Fin 6) (θ φ : ℝ) :
    inner ℝ (core10 (Fin.castAdd 3 k)) (polarVector θ φ) =
      radius10*Real.sin θ*Real.cos (φ-(k : ℝ)*Real.pi/3)+latitude10*Real.cos θ := by
  rw [core10_hexagon, inner_latitude_polar]

theorem core10_equator_polar_inner (k : Fin 3) (θ φ : ℝ) :
    inner ℝ (core10 (Fin.natAdd 6 k)) (polarVector θ φ) =
      Real.sin θ*Real.cos (φ-(2*(k : ℝ)+1)*Real.pi/6) := by
  rw [core10_equator]
  simpa only [one_mul, zero_mul, add_zero] using
    inner_latitude_polar 1 0 ((2*(k : ℝ)+1)*Real.pi/6) θ φ

theorem sector_latitude_coefficient {φ : ℝ} (hφ0 : 0 ≤ φ) (hφhi : φ ≤ Real.pi/6) :
    coherence10 ≤ radius10*Real.cos φ := by
  have h := mul_le_mul_of_nonneg_left (sector_cos_lower hφ0 hφhi) radius10_pos.le
  nlinarith only [h, radius10_mul_sqrt_three]

theorem rattlerBoundary_bounds {φ : ℝ} (hφ0 : 0 ≤ φ) (hφhi : φ ≤ Real.pi/6) :
    0 < rattlerBoundary φ ∧ rattlerBoundary φ < 1/6 ∧
      rattlerBoundary φ < Real.pi/2 := by
  have ht := latitude10_bounds
  have hc := coherence10_bounds
  have ht0 : 0 < latitude10 := by linarith only [ht.1]
  obtain ⟨hq0, hqbound, hq1, _⟩ := halfAngleRoot_properties ht0 ht.2
    (sector_latitude_coefficient hφ0 hφhi)
  have hden : 0 < coherence10+latitude10 := by linarith only [ht.1, hc.1]
  have hsmall : (coherence10-latitude10)/(coherence10+latitude10) < 1/12 := by
    apply (div_lt_iff₀ hden).mpr
    linarith only [hc.2, ht.1]
  have hatan := Real.arctan_le_self hq0.le
  have hpos := Real.arctan_pos.mpr hq0
  have hpi := Real.arctan_lt_arctan_iff.mpr hq1
  rw [Real.arctan_one] at hpi
  unfold rattlerBoundary
  dsimp only
  exact ⟨by linarith only [hpos], by linarith only [hatan, hqbound.trans_lt hsmall],
    by linarith only [hpi]⟩

theorem admissibleRattler_latitude {θ φ : ℝ} (h : AdmissibleRattler θ φ) :
    radius10*Real.cos φ*Real.sin θ+latitude10*Real.cos θ ≤ coherence10 := by
  have hb := rattlerBoundary_bounds h.1 h.2.1
  apply (latitude_sublevel_iff_halfAngle
    (by linarith only [latitude10_bounds.1]) latitude10_bounds.2
    (sector_latitude_coefficient h.1 h.2.1) h.2.2.1 (h.2.2.2.trans_lt hb.2.2)).mpr
  exact h.2.2.2

theorem admissibleRattler_sin {θ φ : ℝ} (h : AdmissibleRattler θ φ) :
    0 ≤ Real.sin θ ∧ Real.sin θ < coherence10 := by
  have hb := rattlerBoundary_bounds h.1 h.2.1
  constructor
  · exact Real.sin_nonneg_of_nonneg_of_le_pi h.2.2.1
      (by linarith only [h.2.2.2, hb.2.2, Real.pi_pos])
  · have hsin := Real.sin_le h.2.2.1
    linarith only [hsin, h.2.2.2, hb.2.1, coherence10_bounds.1]

theorem admissibleRattler_equator_strict {θ φ : ℝ} (h : AdmissibleRattler θ φ)
    (k : Fin 3) :
    |inner ℝ (core10 (Fin.natAdd 6 k)) (polarVector θ φ)| < coherence10 := by
  rw [core10_equator_polar_inner, abs_mul, abs_of_nonneg (admissibleRattler_sin h).1]
  calc
    _ ≤ Real.sin θ*1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
      (admissibleRattler_sin h).1
    _ < coherence10 := by simpa only [mul_one] using (admissibleRattler_sin h).2

theorem admissibleRattler_core_inner_le {θ φ : ℝ} (h : AdmissibleRattler θ φ)
    (i : Fin 9) : |inner ℝ (core10 i) (polarVector θ φ)| ≤ coherence10 := by
  refine Fin.addCases (m := 6) (n := 3) ?_ ?_ i
  · intro k
    rw [core10_hexagon_polar_inner]
    have hsin := (admissibleRattler_sin h).1
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith only [h.2.2.1, Real.pi_pos],
        (h.2.2.2.trans_lt (rattlerBoundary_bounds h.1 h.2.1).2.2).le⟩
    have ht0 : 0 ≤ latitude10 := by linarith only [latitude10_bounds.1]
    calc
      _ ≤ |radius10*Real.sin θ*Real.cos (φ-(k : ℝ)*Real.pi/3)|+
          |latitude10*Real.cos θ| := abs_add_le _ _
      _ = radius10*Real.sin θ*|Real.cos (φ-(k : ℝ)*Real.pi/3)|+
          latitude10*Real.cos θ := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg radius10_pos.le hsin),
          abs_of_nonneg (mul_nonneg ht0 hcos)]
      _ ≤ radius10*Real.sin θ*Real.cos φ+latitude10*Real.cos θ :=
        add_le_add (mul_le_mul_of_nonneg_left (hexagon_cos_abs_le h.1 h.2.1 k)
          (mul_nonneg radius10_pos.le hsin)) le_rfl
      _ = radius10*Real.cos φ*Real.sin θ+latitude10*Real.cos θ := by ring
      _ ≤ coherence10 := admissibleRattler_latitude h
  · intro k
    exact (admissibleRattler_equator_strict h k).le

/-- Exact feasible region within a northern-hemisphere symmetry sector. -/
theorem core10_polar_feasible_iff {θ φ : ℝ} (hφ0 : 0 ≤ φ) (hφhi : φ ≤ Real.pi/6)
    (hθ0 : 0 ≤ θ) (hθhi : θ ≤ Real.pi/2) :
    (∀ i : Fin 9, |inner ℝ (core10 i) (polarVector θ φ)| ≤ coherence10) ↔
      AdmissibleRattler θ φ := by
  constructor
  · intro h
    have hθlt : θ < Real.pi/2 := by
      rcases hθhi.lt_or_eq with hlt | heq
      · exact hlt
      · have he := h (Fin.natAdd 6 (0 : Fin 3))
        rw [core10_equator_polar_inner, heq, Real.sin_pi_div_two] at he
        norm_num at he
        have hco := sector_cos_lower
          (show 0 ≤ Real.pi/6-φ by linarith only [hφhi])
          (show Real.pi/6-φ ≤ Real.pi/6 by linarith only [hφ0])
        have hsym : Real.cos (φ-Real.pi/6) = Real.cos (Real.pi/6-φ) := by
          rw [show φ-Real.pi/6 = -(Real.pi/6-φ) by ring, Real.cos_neg]
        rw [hsym] at he
        have h := (le_abs_self (Real.cos (Real.pi/6-φ))).trans he
        have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
        have hs0 := Real.sqrt_nonneg (3 : ℝ)
        nlinarith only [hco, h, hs, hs0, coherence10_bounds.2]
    have hl := (le_abs_self _).trans (h (Fin.castAdd 3 (0 : Fin 6)))
    rw [core10_hexagon_polar_inner] at hl
    norm_num at hl
    have hlat : radius10*Real.cos φ*Real.sin θ+latitude10*Real.cos θ ≤ coherence10 := by
      nlinarith only [hl]
    refine ⟨hφ0, hφhi, hθ0, ?_⟩
    exact (latitude_sublevel_iff_halfAngle
      (by linarith only [latitude10_bounds.1]) latitude10_bounds.2
      (sector_latitude_coefficient hφ0 hφhi) hθ0 hθlt).mp hlat
  · exact admissibleRattler_core_inner_le

end LinePackings
