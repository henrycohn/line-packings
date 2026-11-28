module

public import LinePackings.DimensionThree.Ten.CoreInverseBounds
public import LinePackings.DimensionThree.Ten.CoreFrames
public import LinePackings.Geometry.InverseRowBounds
public import LinePackings.Geometry.LocalCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local isolation of the actual fixed ten-line core
The nine-vector source frame has closed coordinate tolerance `1/432`, with
`C=8`. Reference contacts need not persist. The tenth line is not isolated;
its entire closed feasible family is handled by TenSectorReduction.

-/

public section

namespace LinePackings.TenCoreIsolation

open Matrix TenCoreStress TenCoreInverseData TenCoreInverseBounds

private theorem coefficient_row_mulVec (v : RigidityRow 9 18 → ℝ)
    (i : RigidityColumn 9) (b : Bool) :
    (∑ k, (coefficient i b k:ℝ)*v k) = (direction b:ℝ)*(approxInverse *ᵥ v) i := by
  change (∑ k, (coefficient i b k:ℝ)*v k) = (direction b:ℝ)*∑ k, approxInverse i k*v k
  simp only [coefficient_cast, Finset.mul_sum, mul_assoc]

theorem framed_isolation (Q : Configuration 3 9)
    (hQ : ∀ i, ‖Q i‖ = 1) (hc : coherence Q ≤ coherence10)
    (hz0 : Q 0 1 = 0) (hz1 : Q 0 2 = 0) (hz2 : Q 1 2 = 0)
    (hclose : ∀ i k, |Q i k-core10Frame i k| ≤ (1/432:ℝ)) : Q = core10Frame := by
  let p := core10Frame
  let η := Q-p
  have hp : ∀ i, ‖p i‖ = 1 := (core10Frame_realization).1.1
  have hgram : gram p = core10OrderedGram := (core10Frame_realization).2.1
  have hcontact (e : Fin 18) : sign e*inner ℝ (p (edgeLeft e)) (p (edgeRight e)) = coherence10 := by
    have hentry : inner ℝ (p (edgeLeft e)) (p (edgeRight e)) = core10OrderedGram (edgeLeft e) (edgeRight e) :=
      congrArg (fun G => G (edgeLeft e) (edgeRight e)) hgram
    rw [hentry]
    exact contact e
  have hbound (e : Fin 18) : |inner ℝ (Q (edgeLeft e)) (Q (edgeRight e))| ≤ coherence10 :=
    (abs_inner_le_coherence Q (endpoints_ne e)).trans hc
  have hgauge (k : Fin 3) : flattenConfiguration η (frameGaugeIndex 0 1 k) = 0 := by
    fin_cases k <;> simp [η,p,flattenConfiguration,frameGaugeIndex,core10Frame_zero,core10Frame_one,
      vector3,hz0,hz1,hz2]
  have hrow (i : RigidityColumn 9) (b : Bool) :
      (direction b:ℝ)*(approxInverse *ᵥ (TenCoreFrameMatrix.matrix *ᵥ flattenConfiguration η)) i ≤
        ((8:ℝ)*(1023/1024))*displacementEnergy η := by
    rw [← coefficient_row_mulVec]
    let B : Matrix (RigidityColumn 9) (RigidityRow 9 18) ℝ := fun j k => (coefficient j b k:ℝ)
    change (B *ᵥ (frameRigidityMatrix (fun i k => p i k) edgeLeft edgeRight sign 0 1 *ᵥ
      flattenConfiguration η)) i ≤ _
    rw [frame_inverse_row_value p η edgeLeft edgeRight sign 0 1 B hgauge i]
    exact stress_displacement_row_le p Q hp hQ edgeLeft edgeRight sign (weight coherence10) coherence10
      sign_eq hcontact hbound (TenCoreStress.equilibrium p hgram)
      (fun j => (coefficient i b (.inl j):ℝ)) (fun e => (coefficient i b (.inr (.inl e)):ℝ))
      (shift i b:ℝ) ((8:ℝ)*(1023/1024)) (shifted_contact_nonneg i b) (actual_row_bound i b)
  have himage : ‖approxInverse *ᵥ (TenCoreFrameMatrix.matrix *ᵥ flattenConfiguration η)‖ ≤
      ((8:ℝ)*(1023/1024))*displacementEnergy η := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 8*(1023/1024)) (displacementEnergy_nonneg η))).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hp := hrow i false
    have hn := hrow i true
    simp only [direction, Bool.false_eq_true, ite_false, ite_true, Int.cast_neg,
      Int.cast_one, one_mul, neg_one_mul] at hp hn
    exact ⟨by linarith only [hn], hp⟩
  have hquad : ‖flattenConfiguration η‖ ≤ 8*displacementEnergy η := by
    have h := norm_le_of_inverse_image_bound (TenCoreFrameMatrix.matrix) approxInverse
      (flattenConfiguration η) (ε := 1/1024) (by norm_num) (by norm_num) (residual_bound) himage
    have heq : ((8:ℝ)*(1023/1024))*displacementEnergy η/(1-1/1024) =
        8*displacementEnergy η := by ring
    rwa [heq] at h
  have hzero : η = 0 := by
    apply displacement_zero_of_coordinate_bound (by norm_num : 0 < 9) η (by norm_num : (0:ℝ) < 8) hquad
    intro i k
    change |Q i k-core10Frame i k| ≤ 1/(6*(9:ℝ)*8)
    norm_num
    exact hclose i k
  exact sub_eq_zero.mp hzero

open Filter
open scoped Topology

theorem eventually_congruent_ordered :
    ∀ᶠ Y in 𝓝 core10OrderedLines, (∀ i, ‖Y i‖ = 1) → coherence Y ≤ coherence10 →
      Congruent Y core10OrderedLines := by
  have h := eventually_core10_frame_near (by norm_num : (0:ℝ) < 1/432)
  filter_upwards [h] with Y hY
  intro hunit hc
  obtain ⟨Z,hYZ,hZ,hcZ,hz0,hz1,hz2,hclose⟩ := hY hunit
  have heq := framed_isolation Z hZ (hcZ.trans_le hc) hz0 hz1 hz2 (fun i k => (hclose i k).le)
  have hcon : Congruent Y core10Frame := by simpa only [heq] using hYZ
  exact hcon.trans (congruent_seedNormalize core10SeededLines).symm

theorem eventually_congruent_core10 :
    ∀ᶠ Y in 𝓝 core10, (∀ i, ‖Y i‖ = 1) → coherence Y ≤ coherence10 → Congruent Y core10 := by
  have h := eventually_congruent_of_local eventually_congruent_ordered congruent_core10OrderedLines
  filter_upwards [h] with Y hY
  intro hunit hc
  exact (hY hunit hc).trans congruent_core10OrderedLines.symm

end LinePackings.TenCoreIsolation
