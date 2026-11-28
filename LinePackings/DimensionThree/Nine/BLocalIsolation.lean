module

public import LinePackings.DimensionThree.Nine.BInverseBounds
public import LinePackings.DimensionThree.Nine.FrameNeighborhoods
public import LinePackings.Geometry.InverseRowBounds
public import LinePackings.Geometry.LocalCongruence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual local isolation of nine-line form B
The closed fixed-frame source radius is `1/810`, with `C=15`.
All certificate premises are supplied internally; contacts may be lost.
-/

public section

namespace LinePackings.NineBIsolation

open Matrix NineBStress NineBInverseData NineBInverseBounds

private theorem coefficient_row_mulVec (v : RigidityRow 9 18 → ℝ)
    (i : RigidityColumn 9) (b : Bool) :
    (∑ k, (coefficient i b k:ℝ)*v k) = (direction b:ℝ)*(approxInverse *ᵥ v) i := by
  change (∑ k, (coefficient i b k:ℝ)*v k) = (direction b:ℝ)*∑ k, approxInverse i k*v k
  simp only [coefficient_cast, Finset.mul_sum, mul_assoc]

theorem framed_isolation (r : NineRoot) (Q : Configuration 3 9)
    (hQ : ∀ i, ‖Q i‖ = 1) (hc : coherence Q ≤ r.val)
    (hz0 : Q 0 1 = 0) (hz1 : Q 0 2 = 0) (hz2 : Q 1 2 = 0)
    (hclose : ∀ i k, |Q i k-nineFrame true r i k| ≤ (1/810:ℝ)) : Q = nineFrame true r := by
  let p := nineFrame true r
  let η := Q-p
  have hp : ∀ i, ‖p i‖ = 1 := (nineFrame_realization true r).1.1
  have hgram : gram p = nineGram true r.val := (nineFrame_realization true r).2.1
  have hcontact (e : Fin 18) : sign e*inner ℝ (p (edgeLeft e)) (p (edgeRight e)) = r.val := by
    have hentry : inner ℝ (p (edgeLeft e)) (p (edgeRight e)) = nineGram true r.val (edgeLeft e) (edgeRight e) :=
      congrArg (fun G => G (edgeLeft e) (edgeRight e)) hgram
    rw [hentry]
    exact contact r.val e
  have hbound (e : Fin 18) : |inner ℝ (Q (edgeLeft e)) (Q (edgeRight e))| ≤ r.val :=
    (abs_inner_le_coherence Q (endpoints_ne e)).trans hc
  have hgauge (k : Fin 3) : flattenConfiguration η (frameGaugeIndex 0 1 k) = 0 := by
    fin_cases k <;> simp [η,p,flattenConfiguration,frameGaugeIndex,nineFrame_zero,nineFrame_one,
      vector3,hz0,hz1,hz2]
  have hrow (i : RigidityColumn 9) (b : Bool) :
      (direction b:ℝ)*(approxInverse *ᵥ (NineBFrameMatrix.matrix r *ᵥ flattenConfiguration η)) i ≤
        ((15:ℝ)*(1023/1024))*displacementEnergy η := by
    rw [← coefficient_row_mulVec]
    let B : Matrix (RigidityColumn 9) (RigidityRow 9 18) ℝ := fun j k => (coefficient j b k:ℝ)
    change (B *ᵥ (frameRigidityMatrix (fun i k => p i k) edgeLeft edgeRight sign 0 1 *ᵥ
      flattenConfiguration η)) i ≤ _
    rw [frame_inverse_row_value p η edgeLeft edgeRight sign 0 1 B hgauge i]
    exact stress_displacement_row_le p Q hp hQ edgeLeft edgeRight sign (weight r.val) r.val
      sign_eq hcontact hbound (NineBStress.equilibrium r.property p hgram)
      (fun j => (coefficient i b (.inl j):ℝ)) (fun e => (coefficient i b (.inr (.inl e)):ℝ))
      (shift i b:ℝ) ((15:ℝ)*(1023/1024)) (shifted_contact_nonneg r i b) (actual_row_bound r i b)
  have himage : ‖approxInverse *ᵥ (NineBFrameMatrix.matrix r *ᵥ flattenConfiguration η)‖ ≤
      ((15:ℝ)*(1023/1024))*displacementEnergy η := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 15*(1023/1024)) (displacementEnergy_nonneg η))).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    have hp := hrow i false
    have hn := hrow i true
    simp only [direction, Bool.false_eq_true, ite_false, ite_true, Int.cast_neg,
      Int.cast_one, one_mul, neg_one_mul] at hp hn
    exact ⟨by linarith only [hn], hp⟩
  have hquad : ‖flattenConfiguration η‖ ≤ 15*displacementEnergy η := by
    have h := norm_le_of_inverse_image_bound (NineBFrameMatrix.matrix r) approxInverse
      (flattenConfiguration η) (ε := 1/1024) (by norm_num) (by norm_num) (residual_bound r) himage
    have heq : ((15:ℝ)*(1023/1024))*displacementEnergy η/(1-1/1024) =
        15*displacementEnergy η := by ring
    rwa [heq] at h
  have hzero : η = 0 := by
    apply displacement_zero_of_coordinate_bound (by norm_num : 0 < 9) η (by norm_num : (0:ℝ) < 15) hquad
    intro i k
    change |Q i k-nineFrame true r i k| ≤ 1/(6*(9:ℝ)*15)
    norm_num
    exact hclose i k
  exact sub_eq_zero.mp hzero

open Filter
open scoped Topology

theorem eventually_congruent_frame (r : NineRoot) :
    ∀ᶠ Y in 𝓝 (nineFrame true r), (∀ i, ‖Y i‖ = 1) → coherence Y ≤ r.val →
      Congruent Y (nineFrame true r) := by
  have h := eventually_nine_frame_near true r (by norm_num : (0:ℝ) < 1/810)
  filter_upwards [h] with Y hY
  intro hunit hc
  obtain ⟨Z,hYZ,hZ,hcZ,hz0,hz1,hz2,hclose⟩ := hY hunit
  have heq := framed_isolation r Z hZ (hcZ.trans_le hc) hz0 hz1 hz2 (fun i k => (hclose i k).le)
  simpa only [heq] using hYZ

theorem isOpen_competitive {c : ℝ} (hc : IsRoot9 c) :
    IsOpen ((Subtype.val : {X : Configuration 3 9 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} →
      Configuration 3 9) ⁻¹' {X | GramMatches X (nineGram true c)}) := by
  let r : NineRoot := ⟨c,hc⟩
  have hset : {X : Configuration 3 9 | GramMatches X (nineGram true c)} =
      {X | Congruent X (nineFrame true r)} := by
    ext X
    exact gramMatches_nineFrame_iff true r X
  rw [hset]
  exact isOpen_competitive_congruent_of_local (eventually_congruent_frame r)

theorem isCompact_class {c : ℝ} (hc : IsRoot9 c) :
    IsCompact {X : Configuration 3 9 | GramMatches X (nineGram true c)} := by
  let r : NineRoot := ⟨c,hc⟩
  have hset : {X : Configuration 3 9 | GramMatches X (nineGram true c)} =
      {X | Congruent X (nineFrame true r)} := by
    ext X
    exact gramMatches_nineFrame_iff true r X
  rw [hset]
  exact isCompact_congruent _ (nineFrame_realization true r).1.1

end LinePackings.NineBIsolation
