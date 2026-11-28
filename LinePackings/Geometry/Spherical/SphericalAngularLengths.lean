module

public import LinePackings.Geometry.Spherical.SphericalSegments
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! # Angular lengths of finite spherical paths

The lengths are literal sums of Mathlib's unoriented angles. Subdividing a
short spherical segment preserves its length. A finite path bounds the angle
between its endpoints, and a spherical triangle has perimeter at most `2π`.
-/

public section

namespace LinePackings

open InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum of angular lengths of all edges, including the closing edge. -/
@[expose] noncomputable def cyclicAngularLength {n : ℕ} (v : Fin n → E) : ℝ :=
  ∑ i, angle (v i) (v (finRotate n i))

/-- The angular length of a path with `n` edges and `n + 1` vertices. -/
@[expose] noncomputable def angularPathLength {n : ℕ} (v : Fin (n + 1) → E) : ℝ :=
  ∑ i : Fin n, angle (v i.castSucc) (v i.succ)

theorem cyclicAngularLength_nonneg {n : ℕ} (v : Fin n → E) :
    0 ≤ cyclicAngularLength v :=
  Finset.sum_nonneg fun i _ => angle_nonneg (v i) (v (finRotate n i))

theorem angularPathLength_nonneg {n : ℕ} (v : Fin (n + 1) → E) :
    0 ≤ angularPathLength v :=
  Finset.sum_nonneg fun i _ => angle_nonneg (v i.castSucc) (v i.succ)

theorem angle_eq_arccos_inner_of_norm_eq_one {p q : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    angle p q = Real.arccos (inner ℝ p q) := by
  rw [angle, hp, hq, one_mul, div_one]

theorem angle_add_angle_eq_of_mem_sphericalSegment {p q z : E}
    (hz : z ∈ sphericalSegment p q) :
    angle p z + angle z q = angle p q := by
  obtain ⟨hn, a, b, ha, hb, heq⟩ := hz
  have hzne : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  apply (angle_eq_angle_add_add_angle_add_of_mem_span hzne ?_).symm
  rw [Submodule.mem_span_pair]
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, heq.symm⟩

theorem angularPathLength_succ {n : ℕ} (v : Fin (n + 2) → E) :
    angularPathLength v = angularPathLength (fun i => v i.castSucc) +
      angle (v (Fin.last n).castSucc) (v (Fin.last (n + 1))) := by
  unfold angularPathLength
  rw [Fin.sum_univ_castSucc]
  rfl

theorem angle_le_angularPathLength {n : ℕ} (v : Fin (n + 1) → E)
    (hfirst : v 0 ≠ 0) :
    angle (v 0) (v (Fin.last n)) ≤ angularPathLength v := by
  induction n with
  | zero =>
      simpa only [Fin.fin_one_eq_zero, angle_self hfirst, angularPathLength,
        Finset.univ_eq_empty, Finset.sum_empty] using (le_refl (0 : ℝ))
  | succ n ih =>
      have hprev : angle (v 0) (v (Fin.last n).castSucc) ≤
          angularPathLength (fun i => v i.castSucc) :=
        ih (fun i => v i.castSucc) hfirst
      have htri := angle_le_angle_add_angle (v 0) (v (Fin.last n).castSucc)
        (v (Fin.last (n + 1)))
      rw [angularPathLength_succ]
      exact htri.trans (add_le_add hprev le_rfl)

theorem angle_triangle_perimeter_le_two_pi (p q r : E) :
    angle p q + angle q r + angle r p ≤ 2 * Real.pi := by
  have h := angle_le_angle_add_angle p (-r) q
  rw [angle_neg_right, angle_neg_left, angle_comm p r, angle_comm r q] at h
  linarith only [h]

theorem cyclicAngularLength_eq_card_mul_arccos {n : ℕ} (v : Fin n → E) {c : ℝ}
    (hnorm : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ i, inner ℝ (v i) (v (finRotate n i)) = c) :
    cyclicAngularLength v = n * Real.arccos c := by
  unfold cyclicAngularLength
  simp_rw [angle_eq_arccos_inner_of_norm_eq_one (hnorm _) (hnorm _), hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end LinePackings
