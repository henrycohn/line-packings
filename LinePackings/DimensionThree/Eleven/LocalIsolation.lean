module

public import LinePackings.DimensionThree.Eleven.InverseBounds
public import LinePackings.DimensionThree.Eleven.Frames
public import LinePackings.Geometry.InverseRowBounds
public import LinePackings.Geometry.LocalCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local isolation of the actual eleven-line construction
The closed source-frame radius is `1/396`, with `C=6`. All stress and inverse
premises are supplied internally. Contacts may be lost. Ambient transport
covers the entire signed/permuted class of the `elevenLines` construction.

-/

public section

namespace LinePackings.ElevenIsolation

open Matrix ElevenStress ElevenInverseData ElevenInverseBounds

private theorem coefficient_row_mulVec (v : RigidityRow 11 20 → ℝ)
    (i : RigidityColumn 11) (b : Bool) :
    (∑ k, (coefficient i b k:ℝ)*v k) = (direction b:ℝ)*(approxInverse *ᵥ v) i := by
  change (∑ k, (coefficient i b k:ℝ)*v k) = (direction b:ℝ)*∑ k, approxInverse i k*v k
  simp only [coefficient_cast, Finset.mul_sum, mul_assoc]

theorem framed_isolation (r : ElevenRoot) (Q : Configuration 3 11)
    (hQ : ∀ i, ‖Q i‖ = 1) (hc : coherence Q ≤ r.val)
    (hz0 : Q 0 1 = 0) (hz1 : Q 0 2 = 0) (hz2 : Q 1 2 = 0)
    (hclose : ∀ i k, |Q i k-elevenFrame r i k| ≤ (1/396:ℝ)) : Q = elevenFrame r := by
  let p := elevenFrame r
  let η := Q-p
  have hp : ∀ i, ‖p i‖ = 1 := (elevenFrame_realization r).1.1
  have hgram : gram p = elevenGram r.val := (elevenFrame_realization r).2.1
  have hcontact (e : Fin 20) : sign e*inner ℝ (p (edgeLeft e)) (p (edgeRight e)) = r.val := by
    have hentry : inner ℝ (p (edgeLeft e)) (p (edgeRight e)) = elevenGram r.val (edgeLeft e) (edgeRight e) :=
      congrArg (fun G => G (edgeLeft e) (edgeRight e)) hgram
    rw [hentry]
    exact contact r.property e
  have hbound (e : Fin 20) : |inner ℝ (Q (edgeLeft e)) (Q (edgeRight e))| ≤ r.val :=
    (abs_inner_le_coherence Q (endpoints_ne e)).trans hc
  have hgauge (k : Fin 3) : flattenConfiguration η (frameGaugeIndex 0 1 k) = 0 := by
    fin_cases k <;> simp [η,p,flattenConfiguration,frameGaugeIndex,elevenFrame_zero,elevenFrame_one,
      vector3,hz0,hz1,hz2]
  have hrow (i : RigidityColumn 11) (b : Bool) :
      (direction b:ℝ)*(approxInverse *ᵥ (ElevenFrameMatrix.matrix r *ᵥ flattenConfiguration η)) i ≤
        ((6:ℝ)*(1023/1024))*displacementEnergy η := by
    rw [← coefficient_row_mulVec]
    let B : Matrix (RigidityColumn 11) (RigidityRow 11 20) ℝ := fun j k => (coefficient j b k:ℝ)
    change (B *ᵥ (frameRigidityMatrix (fun i k => p i k) edgeLeft edgeRight sign 0 1 *ᵥ
      flattenConfiguration η)) i ≤ _
    rw [frame_inverse_row_value p η edgeLeft edgeRight sign 0 1 B hgauge i]
    exact stress_displacement_row_le p Q hp hQ edgeLeft edgeRight sign (weight r.val) r.val
      sign_eq hcontact hbound (ElevenStress.equilibrium r.property p hgram)
      (fun j => (coefficient i b (.inl j):ℝ)) (fun e => (coefficient i b (.inr (.inl e)):ℝ))
      (shift i b:ℝ) ((6:ℝ)*(1023/1024)) (shifted_contact_nonneg r i b) (actual_row_bound r i b)
  have himage : ‖approxInverse *ᵥ (ElevenFrameMatrix.matrix r *ᵥ flattenConfiguration η)‖ ≤
      ((6:ℝ)*(1023/1024))*displacementEnergy η := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 6*(1023/1024)) (displacementEnergy_nonneg η))).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hp := hrow i false
    have hn := hrow i true
    simp only [direction, Bool.false_eq_true, ite_false, ite_true, Int.cast_neg,
      Int.cast_one, one_mul, neg_one_mul] at hp hn
    exact ⟨by linarith only [hn], hp⟩
  have hquad : ‖flattenConfiguration η‖ ≤ 6*displacementEnergy η := by
    have h := norm_le_of_inverse_image_bound (ElevenFrameMatrix.matrix r) approxInverse
      (flattenConfiguration η) (ε := 1/1024) (by norm_num) (by norm_num) (residual_bound r) himage
    have heq : ((6:ℝ)*(1023/1024))*displacementEnergy η/(1-1/1024) =
        6*displacementEnergy η := by ring
    rwa [heq] at h
  have hzero : η = 0 := by
    apply displacement_zero_of_coordinate_bound (by norm_num : 0 < 11) η (by norm_num : (0:ℝ) < 6) hquad
    intro i k
    change |Q i k-elevenFrame r i k| ≤ 1/(6*(11:ℝ)*6)
    norm_num
    exact hclose i k
  exact sub_eq_zero.mp hzero

open Filter
open scoped Topology

theorem eventually_congruent_ordered (r : ElevenRoot) :
    ∀ᶠ Y in 𝓝 (elevenOrderedLines r.val), (∀ i, ‖Y i‖ = 1) → coherence Y ≤ r.val →
      Congruent Y (elevenOrderedLines r.val) := by
  have h := eventually_eleven_frame_near r (by norm_num : (0:ℝ) < 1/396)
  filter_upwards [h] with Y hY
  intro hunit hc
  obtain ⟨Z,hYZ,hZ,hcZ,hz0,hz1,hz2,hclose⟩ := hY hunit
  have heq := framed_isolation r Z hZ (hcZ.trans_le hc) hz0 hz1 hz2 (fun i k => (hclose i k).le)
  have hcon : Congruent Y (elevenFrame r) := by simpa only [heq] using hYZ
  exact hcon.trans (congruent_seedNormalize (elevenSeededLines r)).symm

theorem eventually_congruent_elevenLines (r : ElevenRoot) :
    ∀ᶠ Y in 𝓝 (elevenLines r.val), (∀ i, ‖Y i‖ = 1) → coherence Y ≤ r.val →
      Congruent Y (elevenLines r.val) := by
  have h := eventually_congruent_of_local (eventually_congruent_ordered r)
    (congruent_elevenOrderedLines r.val)
  filter_upwards [h] with Y hY
  intro hunit hc
  exact (hY hunit hc).trans (congruent_elevenOrderedLines r.val).symm

theorem isOpen_competitive {c : ℝ} (hc : IsRoot11 c) :
    IsOpen ((Subtype.val : {X : Configuration 3 11 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} →
      Configuration 3 11) ⁻¹' {X | Congruent X (elevenLines c)}) :=
  isOpen_competitive_congruent_of_local (eventually_congruent_elevenLines ⟨c,hc⟩)

theorem isCompact_class {c : ℝ} (hc : IsRoot11 c) :
    IsCompact {X : Configuration 3 11 | Congruent X (elevenLines c)} :=
  isCompact_congruent _ (elevenLines_unit hc)

end LinePackings.ElevenIsolation
