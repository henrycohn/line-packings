module

public import LinePackings.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rank and equality consequences of a weighted resolution of the identity. -/

public section
namespace LinePackings
open Matrix

variable {κ : Type*} [Fintype κ] {d : ℕ}

/-- A positive dependence among centered rank-one projectors rescales to a
positive weighted resolution of the identity, with weights summing to d. -/
theorem positive_weights_of_centered_relation [Nonempty κ] (hd : 0 < d)
    (X : κ → Space d) (w : κ → ℝ) (hw : ∀ i, 0 < w i)
    (hrel : ∀ p q, ∑ i, (X i p * X i q - if p = q then 1 / (d : ℝ) else 0) * w i = 0) :
    ∃ a : κ → ℝ, (∀ i, 0 < a i) ∧ (∑ i, a i) = d ∧
      ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0 := by
  let W := ∑ i, w i
  have hW : 0 < W := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let a : κ → ℝ := fun i => (d : ℝ) / W * w i
  refine ⟨a, fun i => mul_pos (div_pos hd' hW) (hw i), ?_, ?_⟩
  · change (∑ i, (d : ℝ) / W * w i) = d
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hW.ne'
  · intro p q
    have ht : (∑ i, (X i p * X i q) * w i) =
        (if p = q then 1 / (d : ℝ) else 0) * W := by
      have hr := hrel p q
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hr
      exact sub_eq_zero.mp hr
    calc
      (∑ i, a i * X i p * X i q) =
          (d : ℝ) / W * (∑ i, (X i p * X i q) * w i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [a]
        ring
      _ = (d : ℝ) / W * ((if p = q then 1 / (d : ℝ) else 0) * W) := by rw [ht]
      _ = if p = q then 1 else 0 := by
        by_cases hp : p = q
        · simp only [hp, ite_true]
          field_simp [hW.ne', hd'.ne']
        · simp only [hp, ite_false, zero_mul, mul_zero]

private theorem weightedFrame_matrix_identity (X : κ → Space d) (a : κ → ℝ)
    (h : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0) :
    (Matrix.of fun p i => X i p) *
      (Matrix.of fun i p => a i * X i p) = 1 := by
  ext p q
  change (∑ i, X i p * (a i * X i q)) = if p = q then 1 else 0
  rw [← h p q]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A weighted resolution of the d-dimensional identity needs at least d vectors. -/
theorem weightedFrame_card_le (X : κ → Space d) (a : κ → ℝ)
    (h : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0) :
    d ≤ Fintype.card κ := by
  let A : Matrix (Fin d) κ ℝ := fun p i => X i p
  let B : Matrix κ (Fin d) ℝ := fun i p => a i * X i p
  have hAB : A * B = 1 := weightedFrame_matrix_identity X a h
  calc
    d = (1 : Matrix (Fin d) (Fin d) ℝ).rank := by simp only [Matrix.rank_one, Fintype.card_fin]
    _ = (A * B).rank := by rw [hAB]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card κ := A.rank_le_card_width

/-- With exactly d unit vectors, a weighted resolution of the identity is an
orthonormal basis and all its weights are one. No positivity premise is needed. -/
theorem weightedFrame_orthonormal_of_card_eq (X : κ → Space d) (a : κ → ℝ)
    (hX : ∀ i, ‖X i‖ = 1)
    (h : ∀ p q, ∑ i, a i * X i p * X i q = if p = q then 1 else 0)
    (hc : Fintype.card κ = d) : (∀ i, a i = 1) ∧ Orthonormal ℝ X := by
  classical
  let A : Matrix (Fin d) κ ℝ := fun p i => X i p
  let B : Matrix κ (Fin d) ℝ := fun i p => a i * X i p
  have hAB : A * B = 1 := weightedFrame_matrix_identity X a h
  have hBA : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin d) κ ℝ
    (by simpa only [Fintype.card_fin] using hc.symm)).mp hAB
  have hij (i j : κ) : a i * inner ℝ (X i) (X j) = if i = j then 1 else 0 := by
    have he := congrFun (congrFun hBA i) j
    change (∑ p, (a i * X i p) * X j p) = if i = j then 1 else 0 at he
    rw [← he]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have ha (i : κ) : a i = 1 := by
    have he := hij i i
    simpa only [ite_true, real_inner_self_eq_norm_sq, hX, one_pow, mul_one] using he
  refine ⟨ha, hX, ?_⟩
  intro i j hne
  have he := hij i j
  simpa only [ha, one_mul, ite_eq_right hne] using he

end LinePackings
