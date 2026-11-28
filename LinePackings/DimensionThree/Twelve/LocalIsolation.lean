module

public import LinePackings.DimensionThree.Twelve.Stress
public import LinePackings.Geometry.Frames.BestAlignmentThree
public import LinePackings.Arithmetic.ScaledConfigurations
public import LinePackings.Geometry.LocalCongruence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local isolation of the twelve rhombicuboctahedral lines

Every unit configuration of coherence at most the twelve-line value in an
explicit neighborhood is congruent to the specified construction. The proof
uses the positive stress, a kernel-checked rational matrix certificate, and
an actual best alignment; none of these is an extra hypothesis.
-/

public section

namespace LinePackings
namespace TwelveStress

open Matrix TwelveIsolationData

theorem inverse_bound (v : RigidityColumn 12 → ℝ) :
    ‖v‖ ≤ 4*‖rigidityMatrix (fun i k => raw i k) edgeLeft edgeRight sign *ᵥ v‖ := by
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have h := RationalMatrixCertificate.inverse_bound matrix0 matrix1 inverse
    (by norm_num : (0 : ℤ) < 1000000) inverse_rows residual_rows
    (x := Real.sqrt 2) (by nlinarith only [hs, hp]) (by nlinarith only [hs, hp]) v
  change ‖v‖ ≤ 4*‖rigidityMatrix
    (fun i k => (points0 i k : ℝ)+(points1 i k : ℝ)*Real.sqrt 2)
    edgeLeft edgeRight (fun e => (edgeSign e : ℝ)) *ᵥ v‖
  simpa only [matrix0, matrix1, ← rigidityMatrix_cast_affine] using h

theorem aligned_isolation (Q : Configuration 3 12)
    (hQ : ∀ i, ‖Q i‖ = radius)
    (hbound : ∀ i j, i ≠ j → |inner ℝ (Q i) (Q j)| ≤ 3+2*Real.sqrt 2)
    (hgauge : ∀ k : Fin 3,
      (rigidityMatrix (fun i l => raw i l) edgeLeft edgeRight sign *ᵥ
        flattenConfiguration (Q-raw)) (.inr (.inr k)) = 0)
    (hclose : displacementEnergy (Q-raw) < (1/9216 : ℝ)) : Q = raw := by
  let η := Q-raw
  let energy := displacementEnergy η
  have hE : 0 ≤ energy := displacementEnergy_nonneg η
  have hnorm (i : Fin 12) : inner ℝ (raw i) (η i) = -(‖η i‖^2)/2 := by
    apply inner_displacement_of_equal_norm
    simpa only [η, Pi.sub_apply, ← add_sub_assoc, add_sub_cancel_left, raw_norm] using hQ i
  let L : Fin 24 → ℝ := fun e => sign e*
    (inner ℝ (raw (edgeLeft e)) (η (edgeRight e))+
     inner ℝ (raw (edgeRight e)) (η (edgeLeft e)))
  let U : Fin 24 → ℝ := fun e => (‖η (edgeLeft e)‖^2+‖η (edgeRight e)‖^2)/2
  have hLU (e : Fin 24) : L e ≤ U e := by
    apply signed_contact_displacement_le (sign_eq e) (contact e)
    simpa only [η, Pi.sub_apply, ← add_sub_assoc, add_sub_cancel_left] using
      hbound (edgeLeft e) (edgeRight e) (endpoints_ne e)
  have hsum : (∑ e, weight e*(U e-L e)) = 4*energy := by
    have h := weighted_contact_slack_sum raw η edgeLeft edgeRight sign weight
      degree equilibrium hnorm
    convert h using 1
    dsimp [L, U, energy]
    ring
  have hL (e : Fin 24) : |L e| ≤ 4*energy := by
    apply abs_le_of_weighted_slack weight_ge_one (fun _ => by dsimp [U]; positivity) hLU
      (fun f => ?_) hsum.le e
    have hu := norm_sq_le_displacementEnergy η (edgeLeft f)
    have hv := norm_sq_le_displacementEnergy η (edgeRight f)
    dsimp [U]
    linarith only [hu, hv, hE]
  have hrows : ‖rigidityMatrix (fun i k => raw i k) edgeLeft edgeRight sign *ᵥ
      flattenConfiguration η‖ ≤ 4*energy := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4*energy)).mpr
    intro r
    rw [Real.norm_eq_abs]
    rcases r with i | e | k
    · rw [rigidityMatrix_norm_row, hnorm, abs_div, abs_neg,
        abs_of_nonneg (sq_nonneg _)]
      norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hi := norm_sq_le_displacementEnergy η i
      linarith only [hi, hE]
    · rw [rigidityMatrix_contact_row]
      exact hL e
    · rw [hgauge, abs_zero]
      positivity
  have hflat : ‖flattenConfiguration η‖ ≤ 16*energy := by
    have hi := inverse_bound (flattenConfiguration η)
    linarith only [hi, hrows]
  have henergy := displacementEnergy_le_flatten_norm_sq η
  norm_num only [Nat.cast_ofNat] at henergy
  have hsquare : ‖flattenConfiguration η‖^2 ≤ (16*energy)^2 := by
    nlinarith only [hflat, norm_nonneg (flattenConfiguration η), hE]
  have hzero : energy = 0 := by
    by_contra hn
    have hp : 0 < energy := lt_of_le_of_ne hE (Ne.symm hn)
    have hprod : energy*(1-9216*energy) > 0 := mul_pos hp (by linarith only [hclose])
    nlinarith only [hprod, henergy, hsquare]
  have hz : η = 0 := displacementEnergy_eq_zero_iff η |>.mp hzero
  exact sub_eq_zero.mp hz

theorem radius_sq_lt_nine : radius^2 < 9 := by
  rw [radius_sq]
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith only [hs, hp]

theorem scaled_coherence : radius^2*coherence12 = 3+2*Real.sqrt 2 := by
  rw [radius_sq]
  unfold coherence12
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith only [hs]

end TwelveStress

open TwelveStress in
theorem rhombicuboctahedral_local_isolation (X : Configuration 3 12)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ coherence12)
    (hclose : displacementEnergy (X-rhombicuboctahedralLines) < (1/100000 : ℝ)) :
    Congruent X rhombicuboctahedralLines := by
  have hraw : raw = radius • rhombicuboctahedralLines := funext raw_eq_scaled
  obtain ⟨Q, hQ, hdist, hmin⟩ := exists_best_alignment raw (radius • X)
  have hnorm : ∀ i, ‖(radius • X) i‖ = radius := by
    intro i
    simp only [Pi.smul_apply, norm_smul, hX, mul_one, Real.norm_eq_abs,
      abs_of_pos radius_pos]
  have hbound : ∀ i j, i ≠ j →
      |inner ℝ ((radius • X) i) ((radius • X) j)| ≤ 3+2*Real.sqrt 2 := by
    intro i j hij
    rw [Pi.smul_apply, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← pow_two, abs_mul, abs_of_nonneg (sq_nonneg _), ← scaled_coherence]
    exact mul_le_mul_of_nonneg_left ((abs_inner_le_coherence X hij).trans hc) (sq_nonneg _)
  have hsmall : displacementEnergy (Q-raw) < (1/9216 : ℝ) := by
    rw [hraw, ← smul_sub, displacementEnergy_smul] at hdist
    rw [← hraw] at hdist
    have hE := displacementEnergy_nonneg (X-rhombicuboctahedralLines)
    have hb := mul_le_mul_of_nonneg_right radius_sq_lt_nine.le hE
    nlinarith only [hdist, hb, hclose]
  have heq := aligned_isolation Q (hQ.symm.uniform_norm hnorm)
    (hQ.symm.uniform_inner_bound hbound)
    (best_alignment_gauge raw Q hmin TwelveIsolationData.edgeLeft
      TwelveIsolationData.edgeRight sign) hsmall
  apply (congruent_smul_iff X rhombicuboctahedralLines radius_pos.ne').mp
  rw [← hraw, ← heq]
  exact hQ.symm

open Filter
open scoped Topology

theorem eventually_congruent_rhombicuboctahedralLines {X : Configuration 3 12}
    (hX : Congruent X rhombicuboctahedralLines) :
    ∀ᶠ Y in 𝓝 X, (∀ i, ‖Y i‖ = 1) → coherence Y ≤ coherence12 →
      Congruent Y rhombicuboctahedralLines := by
  apply eventually_congruent_of_local (P := rhombicuboctahedralLines) ?_ hX
  have hcont : Continuous (fun Y : Configuration 3 12 =>
      displacementEnergy (Y-rhombicuboctahedralLines)) := by
    unfold displacementEnergy
    fun_prop
  have hnear : ∀ᶠ Y in 𝓝 rhombicuboctahedralLines,
      displacementEnergy (Y-rhombicuboctahedralLines) < (1/100000 : ℝ) :=
    (isOpen_lt hcont continuous_const).mem_nhds (by
      simp only [Set.mem_ofPred_eq, sub_self, (displacementEnergy_eq_zero_iff _).mpr rfl]
      norm_num)
  filter_upwards [hnear] with Y hY hunit hbound
  exact rhombicuboctahedral_local_isolation Y hunit hbound hY

theorem isOpen_competitive_congruent_rhombicuboctahedralLines :
    IsOpen ((Subtype.val :
      {X : Configuration 3 12 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ coherence12} →
        Configuration 3 12) ⁻¹' {X | Congruent X rhombicuboctahedralLines}) :=
  isOpen_competitive_congruent_of_local
    (eventually_congruent_rhombicuboctahedralLines (congruent_refl _))

theorem rhombicuboctahedral_isolation_of_coordinate_bound (X : Configuration 3 12)
    (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ coherence12)
    (hclose : ∀ i k, |X i k-rhombicuboctahedralLines i k| ≤ (1/3000 : ℝ)) :
    Congruent X rhombicuboctahedralLines := by
  apply rhombicuboctahedral_local_isolation X hX hc
  have hn : ‖flattenConfiguration (X-rhombicuboctahedralLines)‖ ≤ (1/3000 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/3000)).mpr
    intro j
    simpa only [Real.norm_eq_abs, flattenConfiguration, Pi.sub_apply, PiLp.sub_apply] using
      hclose j.1 j.2
  have he := displacementEnergy_le_flatten_norm_sq (X-rhombicuboctahedralLines)
  have hp := norm_nonneg (flattenConfiguration (X-rhombicuboctahedralLines))
  norm_num only [Nat.cast_ofNat] at he
  nlinarith only [hn, he, hp]

end LinePackings
