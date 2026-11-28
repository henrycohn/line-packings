module

public import LinePackings.Geometry.Frames.FrameSupport
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Star.Real

/-! Reconstruction and the kernel relation of a codimension-one weighted frame. -/

public section
namespace LinePackings
open Matrix

/-- A weighted resolution of the identity reconstructs every vector from its
inner products with the frame. -/
theorem weighted_frame_reconstruct {d N : ℕ} (X : Configuration d N) (a : Fin N → ℝ)
    (hframe : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0)
    (v : Space d) : (∑ i, (a i * inner ℝ (X i) v) • X i) = v := by
  classical
  ext p
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  calc
    (∑ i, a i * (∑ q, v q * X i q) * X i p) =
        ∑ i, ∑ q, (a i * X i p * X i q) * v q := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ q, (∑ i, a i * X i p * X i q) * v q := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = v p := by simp only [hframe, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]

/-- The frame's inner products separate ambient vectors. -/
theorem weighted_frame_ext {d N : ℕ} (X : Configuration d N) (a : Fin N → ℝ)
    (hframe : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0)
    {v w : Space d} (h : ∀ i, inner ℝ (X i) v = inner ℝ (X i) w) : v = w := by
  rw [← weighted_frame_reconstruct X a hframe v, ← weighted_frame_reconstruct X a hframe w]
  simp only [h]

/-- The unit Gram-complement vector gives the actual linear relation among the
weighted frame columns. No kernel relation is assumed as extra input. -/
theorem weighted_frame_complement_relation {d N : ℕ} (X : Configuration d N)
    (a : Fin N → ℝ) (z : Space N) (hz : ‖z‖ = 1)
    (hgram : ∀ i j, Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) + z i * z j =
        if i = j then 1 else 0) :
    (∑ i, (z i * Real.sqrt (a i)) • X i) = 0 := by
  classical
  let A : Matrix (Fin d) (Fin N) ℝ := fun p i => Real.sqrt (a i) * X i p
  have hentry (i j) : (Aᴴ * A) i j = (if i = j then 1 else 0) - z i * z j := by
    calc
      (Aᴴ * A) i j = Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) := by
        change (∑ p, (Real.sqrt (a i) * X i p) * (Real.sqrt (a j) * X j p)) = _
        simp only [ PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = _ := eq_sub_of_add_eq (hgram i j)
  have hnorm : (∑ i, (z i)^2) = 1 := by
    calc
      (∑ i, (z i)^2) = inner ℝ z z := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
  have hker : (Aᴴ * A) *ᵥ (fun i => z i) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hentry, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      mul_assoc, ← pow_two, ← Finset.mul_sum, hnorm, mul_one, sub_self, Pi.zero_apply]
  have hAz := (Matrix.conjTranspose_mul_self_mulVec_eq_zero A (fun i => z i)).mp hker
  ext p
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply]
  have hp := congrFun hAz p
  change (∑ i, (Real.sqrt (a i) * X i p) * z i) = 0 at hp
  calc
    (∑ i, (z i * Real.sqrt (a i)) * X i p) =
        ∑ i, (Real.sqrt (a i) * X i p) * z i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := hp

end LinePackings
