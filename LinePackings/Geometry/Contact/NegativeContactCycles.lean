module

public import LinePackings.Geometry.Contact.LiftedContacts
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith

/-!
# Short negative contact cycles

A negative projective walk lifts to a walk from a vertex to its antipode.
Three edges force `c ≤ 1/2`; four edges force `c² ≤ 1/2`. These bounds follow
from squared norms and Cauchy--Schwarz, without an angle convention or a
simple-cycle hypothesis. Thus repeated vertices are covered as well.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem negative_contact_triangle_bound {p q r : E} {c : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : inner ℝ p q = c) (hqr : inner ℝ q r = c)
    (hrp : inner ℝ r p = -c) : c ≤ 1/2 := by
  have hqp : inner ℝ q p = c := (real_inner_comm _ _).trans hpq
  have hpr : inner ℝ p r = -c := (real_inner_comm _ _).trans hrp
  have hrq : inner ℝ r q = c := (real_inner_comm _ _).trans hqr
  have h : 0 ≤ inner ℝ (p-q+r) (p-q+r) := real_inner_self_nonneg
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, hp, hq, hr, one_pow,
    hpq, hqr, hrp, hqp, hpr, hrq] at h
  linarith

theorem negative_contact_quadrilateral_sq_bound {p q r s : E} {c : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (hpq : inner ℝ p q = c) (hqr : inner ℝ q r = c)
    (hrs : inner ℝ r s = c) (hsp : inner ℝ s p = -c) : c^2 ≤ 1/2 := by
  have hplus := real_inner_mul_inner_self_le q (p+r)
  have hminus := real_inner_mul_inner_self_le s (r-p)
  have hqp : inner ℝ q p = c := (real_inner_comm _ _).trans hpq
  have hsr : inner ℝ s r = c := (real_inner_comm _ _).trans hrs
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq, hp, hq, hr, hs, one_pow, one_mul,
    real_inner_comm r p, hqp, hqr, hsr, hsp] at hplus hminus
  nlinarith only [hplus, hminus]

theorem lifted_contact_two_step_not_antipode {d N : ℕ} {X : Configuration d N}
    (hc : 0 < coherence X) {u v : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) :
    ¬ (liftedContactGraph X).Adj v (liftedAntipode u) := by
  intro h
  have hv := h.2
  rw [liftedPoint_antipode, inner_neg_right, real_inner_comm, huv.2] at hv
  linarith

theorem lifted_contact_three_step_bound {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u v w : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) (hvw : (liftedContactGraph X).Adj v w)
    (hwu : (liftedContactGraph X).Adj w (liftedAntipode u)) :
    coherence X ≤ 1/2 := by
  apply negative_contact_triangle_bound (norm_liftedPoint hunit u)
    (norm_liftedPoint hunit v) (norm_liftedPoint hunit w) huv.2 hvw.2
  have h := hwu.2
  rw [liftedPoint_antipode, inner_neg_right] at h
  linarith

theorem lifted_contact_four_step_sq_bound {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) {u v w z : LiftedVertex N}
    (huv : (liftedContactGraph X).Adj u v) (hvw : (liftedContactGraph X).Adj v w)
    (hwz : (liftedContactGraph X).Adj w z)
    (hzu : (liftedContactGraph X).Adj z (liftedAntipode u)) :
    coherence X ^ 2 ≤ 1/2 := by
  apply negative_contact_quadrilateral_sq_bound (norm_liftedPoint hunit u)
    (norm_liftedPoint hunit v) (norm_liftedPoint hunit w) (norm_liftedPoint hunit z)
    huv.2 hvw.2 hwz.2
  have h := hzu.2
  rw [liftedPoint_antipode, inner_neg_right] at h
  linarith

/-- This is the length-four negative-girth filter used for the larger cases. -/
theorem four_le_length_lifted_antipodal_walk {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 1/2 < coherence X) {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) : 4 ≤ p.length := by
  by_contra h
  have hcpos : 0 < coherence X := by linarith
  have hlen : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 ∨ p.length = 3 := by omega
  rcases hlen with hlen | hlen | hlen | hlen
  · exact liftedAntipode_ne u (SimpleGraph.Walk.eq_of_length_eq_zero hlen).symm
  · exact liftedContactGraph_not_adj_antipode hunit u
      (SimpleGraph.Walk.adj_of_length_eq_one hlen)
  · have h0 := p.adj_getVert_succ (show 0 < p.length by omega)
    have h1 := p.adj_getVert_succ (show 1 < p.length by omega)
    simp only [SimpleGraph.Walk.getVert_zero] at h0
    rw [p.getVert_of_length_le (by omega : p.length ≤ 2)] at h1
    exact lifted_contact_two_step_not_antipode hcpos h0 h1
  · have h0 := p.adj_getVert_succ (show 0 < p.length by omega)
    have h1 := p.adj_getVert_succ (show 1 < p.length by omega)
    have h2 := p.adj_getVert_succ (show 2 < p.length by omega)
    simp only [SimpleGraph.Walk.getVert_zero] at h0
    rw [p.getVert_of_length_le (by omega : p.length ≤ 3)] at h2
    exact (not_le_of_gt hc) (lifted_contact_three_step_bound hunit h0 h1 h2)

/-- Above `1/√2`, every negative contact walk has at least five edges. -/
theorem five_le_length_lifted_antipodal_walk {d N : ℕ} {X : Configuration d N}
    (hunit : ∀ i, ‖X i‖ = 1) (hc : 1/2 < coherence X ^ 2) {u : LiftedVertex N}
    (p : (liftedContactGraph X).Walk u (liftedAntipode u)) : 5 ≤ p.length := by
  have hc' : 1/2 < coherence X := by
    have hnonneg := coherence_nonneg X
    by_contra! h
    nlinarith only [hc, hnonneg, h]
  have hfour := four_le_length_lifted_antipodal_walk hunit hc' p
  by_contra h
  have hlen : p.length = 4 := by omega
  have h0 := p.adj_getVert_succ (show 0 < p.length by omega)
  have h1 := p.adj_getVert_succ (show 1 < p.length by omega)
  have h2 := p.adj_getVert_succ (show 2 < p.length by omega)
  have h3 := p.adj_getVert_succ (show 3 < p.length by omega)
  simp only [SimpleGraph.Walk.getVert_zero] at h0
  rw [p.getVert_of_length_le (by omega : p.length ≤ 4)] at h3
  exact (not_le_of_gt hc) (lifted_contact_four_step_sq_bound hunit h0 h1 h2 h3)

end LinePackings
