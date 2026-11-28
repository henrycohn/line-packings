module

public import LinePackings.DimensionThree.Eight.FrameEnclosures
public import LinePackings.Geometry.Frames.FrameRigidity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The actual eight-line fixed-frame derivative and its integer enclosures -/

@[expose] public section

namespace LinePackings.EightFrameMatrix

open EightStress EightFrameBounds

def scale : ℤ := 100000000

noncomputable def matrix (r : EightRoot) : Matrix (RigidityRow 8 14) (RigidityColumn 8) ℝ :=
  frameRigidityMatrix (fun i k => eightFrame r i k) edgeLeft edgeRight sign 0 1

def lower : Matrix (RigidityRow 8 14) (RigidityColumn 8) ℤ
  | .inl i, j => if j.1=i then pointLower i j.2 else 0
  | .inr (.inl e), j =>
    (if j.1=edgeLeft e then min (edgeSign e*pointLower (edgeRight e) j.2)
      (edgeSign e*pointUpper (edgeRight e) j.2) else 0)+
    (if j.1=edgeRight e then min (edgeSign e*pointLower (edgeLeft e) j.2)
      (edgeSign e*pointUpper (edgeLeft e) j.2) else 0)
  | .inr (.inr k), j => if j=frameGaugeIndex 0 1 k then scale else 0

def upper : Matrix (RigidityRow 8 14) (RigidityColumn 8) ℤ
  | .inl i, j => if j.1=i then pointUpper i j.2 else 0
  | .inr (.inl e), j =>
    (if j.1=edgeLeft e then max (edgeSign e*pointLower (edgeRight e) j.2)
      (edgeSign e*pointUpper (edgeRight e) j.2) else 0)+
    (if j.1=edgeRight e then max (edgeSign e*pointLower (edgeLeft e) j.2)
      (edgeSign e*pointUpper (edgeLeft e) j.2) else 0)
  | .inr (.inr k), j => if j=frameGaugeIndex 0 1 k then scale else 0

theorem scaled_point_bounds (r : EightRoot) (i : Fin 8) (k : Fin 3) :
    (pointLower i k:ℝ) ≤ (scale:ℝ)*eightFrame r i k ∧
      (scale:ℝ)*eightFrame r i k ≤ (pointUpper i k:ℝ) := by
  have h := point_mem r i k
  simp only [RationalBounds.Mem, pointInterval, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] at h
  have hp : (0:ℝ) < 100000000 := by norm_num
  simpa only [scale, Int.cast_ofNat, mul_comm] using
    And.intro ((div_le_iff₀ hp).mp h.1) ((le_div_iff₀ hp).mp h.2)

theorem entry_bounds (r : EightRoot) (i : RigidityRow 8 14) (j : RigidityColumn 8) :
    (lower i j:ℝ) ≤ (scale:ℝ)*matrix r i j ∧ (scale:ℝ)*matrix r i j ≤ (upper i j:ℝ) := by
  rcases i with i | e | k
  · simp only [lower, upper, matrix, frameRigidityMatrix, rigidityMatrix, Int.cast_ite, Int.cast_zero]
    split_ifs with h
    · exact scaled_point_bounds r i j.2
    · simp
  · have hu := RationalBounds.mul_constant_bounds (scaled_point_bounds r (edgeRight e) j.2).1
      (scaled_point_bounds r (edgeRight e) j.2).2 (edgeSign e:ℝ)
    have hv := RationalBounds.mul_constant_bounds (scaled_point_bounds r (edgeLeft e) j.2).1
      (scaled_point_bounds r (edgeLeft e) j.2).2 (edgeSign e:ℝ)
    simp only [lower, upper, matrix, frameRigidityMatrix, rigidityMatrix, sign,
      Int.cast_add, Int.cast_ite, Int.cast_min, Int.cast_max, Int.cast_mul, Int.cast_zero]
    split_ifs <;> constructor <;> nlinarith only [hu.1,hu.2,hv.1,hv.2]
  · simp only [lower, upper, matrix, frameRigidityMatrix, Int.cast_ite, Int.cast_zero]
    split_ifs <;> simp

end LinePackings.EightFrameMatrix
