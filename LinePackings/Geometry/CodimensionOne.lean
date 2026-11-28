module

public import LinePackings.Geometry.Gram.GramCongruence
public import LinePackings.DimensionThree.Elementary
import Mathlib.Tactic.Ring

/-! One-dimensional Gram complements of weighted frames. -/

public section
namespace LinePackings

/-- The Gram complement of d orthonormal rows in dimension d+1 is an outer
product of one unit vector. The proof extends the row isometry to the ambient
space and uses its last coordinate. -/
theorem exists_unit_gram_complement {d : ℕ} (B : Configuration (d + 1) d)
    (hB : Orthonormal ℝ B) :
    ∃ z : Space (d + 1), ‖z‖ = 1 ∧ ∀ i j,
      (∑ p, B p i * B p j) + z i * z j = if i = j then 1 else 0 := by
  let hdim : d ≤ d + 1 := Nat.le_succ d
  let E : Configuration (d + 1) d := coordinateAxes hdim
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_of_gram_eq B E
    (fun i j => (orthonormal_iff_ite.mp hB i j).trans
      (orthonormal_iff_ite.mp (coordinateAxes_orthonormal hdim) i j).symm)
  let z : Space (d + 1) := U.symm (EuclideanSpace.single (Fin.last d) 1)
  have hz : ‖z‖ = 1 := by
    simp only [z, LinearIsometryEquiv.norm_map, PiLp.norm_single, norm_one]
  have hcoord (p : Fin d) (v : Space (d + 1)) :
      U v p.castSucc = inner ℝ (B p) v := by
    calc
      U v p.castSucc = inner ℝ (EuclideanSpace.single p.castSucc 1) (U v) := by
        simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
      _ = inner ℝ (U (B p)) (U v) := by
        rw [hU]
        rfl
      _ = inner ℝ (B p) v := U.inner_map_map _ _
  have hlast (v : Space (d + 1)) : U v (Fin.last d) = inner ℝ z v := by
    calc
      U v (Fin.last d) = inner ℝ (EuclideanSpace.single (Fin.last d) 1) (U v) := by
        simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
      _ = inner ℝ (U z) (U v) := by simp only [z, U.apply_symm_apply]
      _ = inner ℝ z v := U.inner_map_map _ _
  refine ⟨z, hz, fun i j => ?_⟩
  have h := U.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc] at h
  simp only [RCLike.inner_apply, conj_trivial, hcoord, hlast,
    EuclideanSpace.inner_single_right, one_mul, PiLp.single_apply] at h
  simpa only [mul_comm, eq_comm] using h

/-- A positive weighted frame with one more vector than ambient dimension has
one-dimensional Gram complement. The diagonal identity gives each weight. -/
theorem weighted_frame_gram_complement {d : ℕ} (X : Configuration d (d + 1))
    (hX : ∀ i, ‖X i‖ = 1) (a : Fin (d + 1) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hframe : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0) :
    ∃ z : Space (d + 1), ‖z‖ = 1 ∧
      (∀ i, a i = 1 - (z i)^2) ∧ ∀ i j,
      Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) + z i * z j =
        if i = j then 1 else 0 := by
  classical
  let B : Configuration (d + 1) d := fun p =>
    WithLp.toLp 2 (fun i => Real.sqrt (a i) * X i p)
  have hB : Orthonormal ℝ B := by
    apply orthonormal_iff_ite.mpr
    intro p q
    rw [PiLp.inner_apply]
    simp only [B, RCLike.inner_apply, conj_trivial]
    calc
      ∑ i, (Real.sqrt (a i) * X i q) * (Real.sqrt (a i) * X i p) =
          ∑ i, a i * X i p * X i q := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show (Real.sqrt (a i) * X i q) * (Real.sqrt (a i) * X i p) =
          (Real.sqrt (a i))^2 * X i p * X i q by ring, Real.sq_sqrt (ha i)]
      _ = if p = q then 1 else 0 := hframe p q
  obtain ⟨z, hz, hgram⟩ := exists_unit_gram_complement B hB
  have hG (i j) :
      Real.sqrt (a i) * Real.sqrt (a j) * inner ℝ (X i) (X j) + z i * z j =
        if i = j then 1 else 0 := by
    rw [← hgram i j]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, B,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  refine ⟨z, hz, ?_, hG⟩
  intro i
  have h := hG i i
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hX i, one_pow, mul_one,
    Real.mul_self_sqrt (ha i)] at h
  exact eq_sub_of_add_eq (by simpa only [pow_two] using h)

end LinePackings
