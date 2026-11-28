module

public import LinePackings.Certificates.Geometry.Coordinates
public import LinePackings.Certificates.Map.GramMotionStatement
public import LinePackings.Geometry.Contact.SimultaneousContactMotion
import Mathlib.Tactic.Ring

/-! # A certified motion of the contact map decreases geometric coherence -/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

private theorem motion_side (x y u : Space 3) (s c : ℝ) :
    dot3 (fun k => s * y k - c * x k) u.ofLp =
      s * inner ℝ u y - c * inner ℝ x u := by
  change dot3 (s • y - c • x).ofLp u.ofLp = _
  rw [dot3_eq_inner, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm y u]

/-- The velocity table is allowed to address only the nonisolated core. We
project its ambient velocities onto the unit spheres. Every contact has a
signed dart, so the normalized motion decreases the maximum. -/
theorem not_hasMotion_of_isLocalMinOn {N t : ℕ} {X : Configuration 3 N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 0 < coherence X)
    (hmin : IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} X)
    (hdarts : ∀ i j : Fin N, i ≠ j → |inner ℝ (X i) (X j)| = coherence X →
      ∃ d, Dart t d ∧ d / 24 = i.val ∧ hd d = j.val ∧
        inner ℝ (X i) (X j) = sgnR d * coherence X) :
    ¬ HasMotion t (coherence X) (mapCoordinates X) := by
  rintro ⟨u, hdecrease⟩
  let W (i : Fin N) : Space 3 := WithLp.toLp 2 (u i.val)
  let U (i : Fin N) := W i - inner ℝ (X i) (W i) • X i
  have hperp i : inner ℝ (X i) (U i) = 0 := by
    simp only [U, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hunit, one_pow, mul_one, sub_self]
  refine not_isLocalMinOn_coherence_of_strict_contact_derivatives hunit hc U hperp ?_ hmin
  intro i j hij hcontact
  obtain ⟨d, hdart, hi, hj, hdot⟩ := hdarts i j hij hcontact
  have h := hdecrease d hdart
  rw [hi, hj, mapCoordinates_fin, mapCoordinates_fin] at h
  change dot3 (fun k => sgnR d * X j k - coherence X * X i k) (W i).ofLp +
    dot3 (fun k => sgnR d * X i k - coherence X * X j k) (W j).ofLp < 0 at h
  rw [motion_side, motion_side, real_inner_comm (X i) (W j)] at h
  have heq : inner ℝ (X i) (X j) * (inner ℝ (U i) (X j) + inner ℝ (X i) (U j)) =
      coherence X * (sgnR d * inner ℝ (W i) (X j) - coherence X * inner ℝ (X i) (W i) +
        (sgnR d * inner ℝ (X i) (W j) - coherence X * inner ℝ (X j) (W j))) := by
    simp only [U, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hdot]
    unfold sgnR
    split <;> ring
  exact heq ▸ mul_neg_of_pos_of_neg hc h

end LinePackings.Certificates
