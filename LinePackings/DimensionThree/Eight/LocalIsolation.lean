module

public import LinePackings.DimensionThree.Eight.InverseBounds
public import LinePackings.DimensionThree.Eight.FrameNeighborhoods
public import LinePackings.Geometry.InverseRowBounds
public import LinePackings.Geometry.LocalCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eight-line fixed-frame isolation and relative openness

The radius `1/22416 = 1/(6·8·467)` applies in the three frame gauges.
Continuous normalization supplies an ambient neighborhood and
transports this result to the entire signed/permuted Gram congruence class.
-/

public section

namespace LinePackings

open Matrix EightStress EightInverseData EightInverseBounds

private theorem coefficient_row_mulVec (v : RigidityRow 8 14 → ℝ)
    (i : RigidityColumn 8) (b : Bool) :
    (∑ k, (coefficient i b k:ℝ)*v k) = (direction b:ℝ)*(approxInverse *ᵥ v) i := by
  change (∑ k, (coefficient i b k:ℝ)*v k) = (direction b:ℝ)*∑ k, approxInverse i k*v k
  simp only [coefficient_cast, Finset.mul_sum, mul_assoc]

theorem eight_framed_isolation (r : EightRoot) (Q : Configuration 3 8)
    (hQ : ∀ i, ‖Q i‖ = 1) (hc : coherence Q ≤ r.val)
    (hz0 : Q 0 1 = 0) (hz1 : Q 0 2 = 0) (hz2 : Q 1 2 = 0)
    (hclose : ∀ i k, |Q i k-eightFrame r i k| ≤ (1/22416:ℝ)) : Q = eightFrame r := by
  let p := eightFrame r
  let η := Q-p
  have hp : ∀ i, ‖p i‖ = 1 := (eightFrame_realization r).1.1
  have hgram : gram p = gram8 r.val := (eightFrame_realization r).2.1
  have hcontact (e : Fin 14) : sign e*inner ℝ (p (edgeLeft e)) (p (edgeRight e)) = r.val := by
    have hentry : inner ℝ (p (edgeLeft e)) (p (edgeRight e)) = gram8 r.val (edgeLeft e) (edgeRight e) :=
      congrArg (fun G => G (edgeLeft e) (edgeRight e)) hgram
    rw [hentry]
    exact contact r.val e
  have hbound (e : Fin 14) : |inner ℝ (Q (edgeLeft e)) (Q (edgeRight e))| ≤ r.val :=
    (abs_inner_le_coherence Q (endpoints_ne e)).trans hc
  have hgauge (k : Fin 3) : flattenConfiguration η (frameGaugeIndex 0 1 k) = 0 := by
    fin_cases k <;> simp [η,p,flattenConfiguration,frameGaugeIndex,eightFrame_zero,eightFrame_one,
      vector3,hz0,hz1,hz2]
  have hrow (i : RigidityColumn 8) (b : Bool) :
      (direction b:ℝ)*(approxInverse *ᵥ (EightFrameMatrix.matrix r *ᵥ flattenConfiguration η)) i ≤
        ((467:ℝ)*(1023/1024))*displacementEnergy η := by
    rw [← coefficient_row_mulVec]
    let B : Matrix (RigidityColumn 8) (RigidityRow 8 14) ℝ := fun j k => (coefficient j b k:ℝ)
    change (B *ᵥ (frameRigidityMatrix (fun i k => p i k) edgeLeft edgeRight sign 0 1 *ᵥ
      flattenConfiguration η)) i ≤ _
    rw [frame_inverse_row_value p η edgeLeft edgeRight sign 0 1 B hgauge i]
    exact stress_displacement_row_le p Q hp hQ edgeLeft edgeRight sign (weight r.val) r.val
      sign_eq hcontact hbound (EightStress.equilibrium r.property p hgram)
      (fun j => (coefficient i b (.inl j):ℝ)) (fun e => (coefficient i b (.inr (.inl e)):ℝ))
      (shift i b:ℝ) ((467:ℝ)*(1023/1024)) (shifted_contact_nonneg r i b) (actual_row_bound r i b)
  have himage : ‖approxInverse *ᵥ (EightFrameMatrix.matrix r *ᵥ flattenConfiguration η)‖ ≤
      ((467:ℝ)*(1023/1024))*displacementEnergy η := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 467*(1023/1024)) (displacementEnergy_nonneg η))).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hp := hrow i false
    have hn := hrow i true
    simp only [direction, Bool.false_eq_true, ite_false, ite_true, Int.cast_neg,
      Int.cast_one, one_mul, neg_one_mul] at hp hn
    exact ⟨by linarith only [hn], hp⟩
  have hquad : ‖flattenConfiguration η‖ ≤ 467*displacementEnergy η := by
    have h := norm_le_of_inverse_image_bound (EightFrameMatrix.matrix r) approxInverse
      (flattenConfiguration η) (ε := 1/1024) (by norm_num) (by norm_num) (residual_bound r) himage
    have heq : ((467:ℝ)*(1023/1024))*displacementEnergy η/(1-1/1024) =
        467*displacementEnergy η := by ring
    rwa [heq] at h
  have hzero : η = 0 := by
    apply displacement_zero_of_coordinate_bound (by norm_num : 0 < 8) η (by norm_num : (0:ℝ) < 467) hquad
    intro i k
    change |Q i k-eightFrame r i k| ≤ 1/(6*(8:ℝ)*467)
    norm_num
    exact hclose i k
  exact sub_eq_zero.mp hzero

open Filter
open scoped Topology

theorem eventually_congruent_eightFrame (r : EightRoot) :
    ∀ᶠ Y in 𝓝 (eightFrame r), (∀ i, ‖Y i‖ = 1) → coherence Y ≤ r.val →
      Congruent Y (eightFrame r) := by
  have h := eventually_eight_frame_near r (by norm_num : (0:ℝ) < 1/22416)
  filter_upwards [h] with Y hY
  intro hunit hc
  obtain ⟨Z,hYZ,hZ,hcZ,hz0,hz1,hz2,hclose⟩ := hY hunit
  have heq := eight_framed_isolation r Z hZ (hcZ.trans_le hc) hz0 hz1 hz2 (fun i k => (hclose i k).le)
  simpa only [heq] using hYZ

theorem isOpen_competitive_gram8 {c : ℝ} (hc : IsRoot8 c) :
    IsOpen ((Subtype.val : {X : Configuration 3 8 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} →
      Configuration 3 8) ⁻¹' {X | GramMatches X (gram8 c)}) := by
  let r : EightRoot := ⟨c,hc⟩
  have hset : {X : Configuration 3 8 | GramMatches X (gram8 c)} =
      {X | Congruent X (eightFrame r)} := by
    ext X
    exact gramMatches_eightFrame_iff r X
  rw [hset]
  exact isOpen_competitive_congruent_of_local (eventually_congruent_eightFrame r)

theorem isCompact_gram8_class {c : ℝ} (hc : IsRoot8 c) :
    IsCompact {X : Configuration 3 8 | GramMatches X (gram8 c)} := by
  let r : EightRoot := ⟨c,hc⟩
  have hset : {X : Configuration 3 8 | GramMatches X (gram8 c)} =
      {X | Congruent X (eightFrame r)} := by
    ext X
    exact gramMatches_eightFrame_iff r X
  rw [hset]
  exact isCompact_congruent _ (eightFrame_realization r).1.1

end LinePackings
