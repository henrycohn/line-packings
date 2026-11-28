module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Isolation by positive divided differences

A scalar constraint whose divided differences are positive at a point
isolates that point among coordinatewise smaller solutions. This algebraic
form of the positive-gradient argument needs only continuity, not calculus.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

/-- A positive factorization detects equality in the lower coordinate orthant. -/
theorem eq_of_positive_factorization {ι : Type*} [Fintype ι]
    {x p q : ι → ℝ} (hq : ∀ i, 0 < q i) (hx : x ≤ p)
    (hzero : ∑ i, (x i - p i) * q i = 0) : x = p := by
  have hnonpos (i : ι) (_ : i ∈ Finset.univ) : (x i - p i) * q i ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx i)) (hq i).le
  have heq := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hzero
  funext i
  exact sub_eq_zero.mp ((mul_eq_zero.mp (heq i (Finset.mem_univ i))).resolve_right
    (ne_of_gt (hq i)))

/-- Continuous positive divided differences give local isolation on a level set. -/
theorem eventually_eq_of_positive_factorization {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (p : ι → ℝ) (q : ι → (ι → ℝ) → ℝ)
    (hcont : ∀ i, ContinuousAt (q i) p) (hpos : ∀ i, 0 < q i p)
    (hfactor : ∀ x, f x - f p = ∑ i, (x i - p i) * q i x) :
    ∀ᶠ x in 𝓝 p, x ≤ p → f x = f p → x = p := by
  have hevent : ∀ᶠ x in 𝓝 p, ∀ i, 0 < q i x :=
    eventually_all.mpr fun i => (hcont i).eventually (lt_mem_nhds (hpos i))
  filter_upwards [hevent] with x hx hxp hvalue
  apply eq_of_positive_factorization hx hxp
  rw [← hfactor, hvalue, sub_self]

end LinePackings
