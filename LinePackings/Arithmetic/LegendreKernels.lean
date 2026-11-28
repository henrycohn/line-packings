module

public import LinePackings.Basic
public import LinePackings.Arithmetic.LegendrePolynomials
public import LinePackings.Arithmetic.PowerKernels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite algebraic certificates for spherical Legendre kernels

The first two real coordinates form a complex number. Its power kernels
remain positive at the poles, where that number is zero. A finite scalar
addition identity with nonnegative coefficients then proves the weighted
Legendre kernel inequality. Concrete degree modules supply that identity;
it is not an assumption of the eventual packing bounds.
-/

@[expose] public section

namespace LinePackings

noncomputable def horizontalComplex (x : Space 3) : ℂ := ⟨x 0, x 1⟩

theorem horizontalComplex_inner (x y : Space 3) :
    inner ℝ (horizontalComplex x) (horizontalComplex y) =
      inner ℝ x y - x 2*y 2 := by
  simp [horizontalComplex, Complex.inner, Complex.mul_re, PiLp.inner_apply,
    RCLike.inner_apply, Fin.sum_univ_succ]
  ring

theorem horizontalComplex_normSq {x : Space 3} (hx : ‖x‖ = 1) :
    Complex.normSq (horizontalComplex x) = 1-(x 2)^2 := by
  have h : 1 = (x 0)^2+(x 1)^2+(x 2)^2 := by
    simpa [hx, Fin.sum_univ_succ, add_assoc] using EuclideanSpace.real_norm_sq_eq x
  change x 0*x 0+x 1*x 1 = 1-(x 2)^2
  nlinarith only [h]

theorem sum_weighted_sphericalPower_nonneg {ι : Type*} [Fintype ι]
    (X : ι → Space 3) (hX : ∀ i, ‖X i‖ = 1) (b : ι → ℝ) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, b i*b j * realPowerPolynomial n
      (inner ℝ (X i) (X j) - X i 2*X j 2) ((1-(X i 2)^2)*(1-(X j 2)^2)) := by
  have h := sum_weighted_realPowerPolynomial_nonneg (fun i => horizontalComplex (X i)) b n
  simpa only [horizontalComplex_inner, horizontalComplex_normSq (hX _)] using h

/-- A generic certificate consumer. Concrete kernel theorems prove `hadd`
and the coefficient signs internally, then apply this lemma. -/
theorem sum_weighted_legendre_nonneg_of_addition {k : ℕ}
    (D : Fin (k+1) → ℝ → ℝ) (c : Fin (k+1) → ℝ) (hc : ∀ m, 0 ≤ c m)
    (hadd : ∀ a b s : ℝ, legendreValue k (s+a*b) =
      ∑ m : Fin (k+1), c m*D m a*D m b*
        realPowerPolynomial m.val s ((1-a^2)*(1-b^2)))
    {ι : Type*} [Fintype ι] (X : ι → Space 3) (hX : ∀ i, ‖X i‖ = 1) (b : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, b i*b j*legendreValue k (inner ℝ (X i) (X j)) := by
  let K (m : Fin (k+1)) (i j : ι) :=
    (b i*D m (X i 2))*(b j*D m (X j 2))*realPowerPolynomial m.val
      (inner ℝ (X i) (X j)-X i 2*X j 2) ((1-(X i 2)^2)*(1-(X j 2)^2))
  have heq : (∑ i, ∑ j, b i*b j*legendreValue k (inner ℝ (X i) (X j))) =
      ∑ m : Fin (k+1), c m*(∑ i, ∑ j, K m i j) := by
    calc
      _ = ∑ i, ∑ j, ∑ m : Fin (k+1), c m*K m i j := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        have h := hadd (X i 2) (X j 2) (inner ℝ (X i) (X j)-X i 2*X j 2)
        rw [sub_add_cancel] at h
        rw [h, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        dsimp only [K]
        ring
      _ = ∑ i, ∑ m : Fin (k+1), ∑ j, c m*K m i j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ m : Fin (k+1), ∑ i, ∑ j, c m*K m i j := Finset.sum_comm
      _ = _ := by simp only [Finset.mul_sum]
  rw [heq]
  apply Finset.sum_nonneg
  intro m hm
  apply mul_nonneg (hc m)
  exact sum_weighted_sphericalPower_nonneg X hX (fun i => b i*D m (X i 2)) m.val

end LinePackings
