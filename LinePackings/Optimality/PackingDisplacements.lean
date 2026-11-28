module

public import LinePackings.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact displacement estimates for positive-stress isolation

Equal norms give the norm linearization exactly. Packing constraints give
one-sided contact linearizations with quadratic errors. Positive weighted
slacks turn a bound on their sum into an individual two-sided bound.
-/

@[expose] public section

namespace LinePackings

noncomputable def displacementEnergy {d N : ℕ} (η : Configuration d N) : ℝ :=
  ∑ i, ‖η i‖^2

theorem displacementEnergy_nonneg {d N : ℕ} (η : Configuration d N) :
    0 ≤ displacementEnergy η := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem norm_sq_le_displacementEnergy {d N : ℕ} (η : Configuration d N) (i : Fin N) :
    ‖η i‖^2 ≤ displacementEnergy η := by
  change ‖η i‖^2 ≤ ∑ j, ‖η j‖^2
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖η j‖) (Finset.mem_univ i)

theorem displacementEnergy_eq_zero_iff {d N : ℕ} (η : Configuration d N) :
    displacementEnergy η = 0 ↔ η = 0 := by
  constructor
  · intro h
    funext i
    apply norm_eq_zero.mp
    have hi := norm_sq_le_displacementEnergy η i
    rw [h] at hi
    nlinarith only [hi, norm_nonneg (η i)]
  · rintro rfl
    simp only [displacementEnergy, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]

theorem inner_displacement_of_equal_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p η : E} (h : ‖p+η‖ = ‖p‖) :
    inner ℝ p η = -(‖η‖^2)/2 := by
  have hs := congrArg (fun x : ℝ => x^2) h
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_comm p η, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hs
  linarith only [hs]

theorem signed_contact_displacement_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p q η ζ : E} {s c : ℝ}
    (hs : s = 1 ∨ s = -1) (href : s*inner ℝ p q = c)
    (hbound : |inner ℝ (p+η) (q+ζ)| ≤ c) :
    s*(inner ℝ p ζ+inner ℝ q η) ≤ (‖η‖^2+‖ζ‖^2)/2 := by
  have hnew : s*inner ℝ (p+η) (q+ζ) ≤ c := by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using (le_abs_self _).trans hbound
    · simpa only [neg_one_mul] using (neg_le_abs _).trans hbound
  have herror : -(s*inner ℝ η ζ) ≤ |inner ℝ η ζ| := by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using neg_le_abs (inner ℝ η ζ)
    · simpa only [neg_one_mul, neg_neg] using le_abs_self (inner ℝ η ζ)
  have hcauchy := abs_real_inner_le_norm η ζ
  have hsquare := sq_nonneg (‖η‖-‖ζ‖)
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm q η] at hnew
  nlinarith only [hnew, href, herror, hcauchy, hsquare]

/-- This is the finite positive-slack argument, independent of the geometric representation. -/
theorem abs_le_of_weighted_slack {ι : Type*} [Fintype ι] {w L U : ι → ℝ} {B : ℝ}
    (hw : ∀ i, 1 ≤ w i) (hU : ∀ i, 0 ≤ U i) (hLU : ∀ i, L i ≤ U i)
    (hupper : ∀ i, U i ≤ B) (hsum : ∑ i, w i*(U i-L i) ≤ B) (i : ι) :
    |L i| ≤ B := by
  have hnonneg (j : ι) : 0 ≤ w j*(U j-L j) :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (hw j)) (sub_nonneg.mpr (hLU j))
  have hterm : w i*(U i-L i) ≤ B :=
    (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans hsum
  have hgap : U i-L i ≤ w i*(U i-L i) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hw i)) (sub_nonneg.mpr (hLU i))]
  rw [abs_le]
  exact ⟨by linarith only [hterm, hgap, hU i], (hLU i).trans (hupper i)⟩

end LinePackings
