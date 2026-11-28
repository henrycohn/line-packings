module

public import LinePackings.Arithmetic.PolynomialCertificates
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Checking polynomial signs by finite Bernstein coefficient tests

The binomial factors are absorbed into the supplied coefficients. An exact
identity on the affine parameter and nonpositive coefficients suffice on
the entire closed interval. The executable checker forms each subinterval's
coefficients by homogenizing Horner's rule and checks the upper endpoint separately.
-/

@[expose] public section

namespace LinePackings

theorem nonpos_of_bernstein_identity {d : ℕ} (p : ℝ → ℝ) (l u : ℝ) (hlu : l < u)
    (c : Fin (d+1) → ℝ) (hc : ∀ i, c i ≤ 0)
    (heq : ∀ t : ℝ, p (l+(u-l)*t) =
      ∑ i : Fin (d+1), c i*t^i.val*(1-t)^(d-i.val))
    {y : ℝ} (hyl : l ≤ y) (hyu : y ≤ u) : p y ≤ 0 := by
  let t := (y-l)/(u-l)
  have hpos : 0 < u-l := sub_pos.mpr hlu
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyl) hpos.le
  have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hyu l)
  have hyt : l+(u-l)*t = y := by
    dsimp only [t]
    field_simp
    ring
  rw [← hyt, heq]
  apply Finset.sum_nonpos
  intro i hi
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (hc i) (pow_nonneg ht0 _))
    (pow_nonneg (sub_nonneg.mpr ht1) _)

namespace BernsteinBounds

open PolynomialCertificate

/-- The numerator of the polynomial after the change of variable
`y = (l + u*x)/(1+x)`, together with the power of `1+x` clearing its denominator.
The clearing power is `p.length`, so the numerator gives the degree-elevated
Bernstein coefficients including their binomial factors. -/
def homogenize (l u : ℚ) : List ℚ → List ℚ × List ℚ
  | [] => ([],[1])
  | a :: p =>
    let (num, den) := homogenize l u p
    let next := mul [1,1] den
    (add (mul [a] next) (mul [l,u] num), next)

private theorem homogenize_value (l u : ℚ) (x y : ℝ)
    (hy : l + x*u = (1+x)*y) (p : List ℚ) :
    value (homogenize l u p).1 x = (1+x)^p.length * value p y ∧
    value (homogenize l u p).2 x = (1+x)^p.length := by
  induction p with
  | nil => simp [homogenize]
  | cons a p ih =>
    simp only [homogenize,value_add,value_mul,value_cons,value_nil,Rat.cast_one,
      mul_zero,add_zero,mul_one,List.length_cons,pow_succ,ih.1,ih.2,hy]
    constructor <;> ring

def atRat (u : ℚ) (p : List ℚ) : ℚ := p.foldr (fun a z => a + u*z) 0

private theorem value_atRat (u : ℚ) (p : List ℚ) : value p (u : ℝ) = atRat u p := by
  induction p with
  | nil => simp [atRat]
  | cons a p ih => simp only [value_cons,ih,atRat,List.foldr_cons,Rat.cast_add,Rat.cast_mul]

private theorem nonpos_of_coefficients (p : List ℚ) (hp : p.all (· ≤ 0) = true)
    {x : ℝ} (hx : 0 ≤ x) : value p x ≤ 0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    rw [value_cons]
    exact add_nonpos (Rat.cast_nonpos.mpr hp.1) (mul_nonpos_of_nonneg_of_nonpos hx (ih hp.2))

def piece (p : List ℚ) (l u : ℚ) : Bool :=
  ((homogenize l u p).1.all (· ≤ 0)) && decide (atRat u p ≤ 0)

private theorem piece_nonpos {p : List ℚ} {l u : ℚ} (h : piece p l u = true)
    {y : ℝ} (hl : (l : ℝ) ≤ y) (hu : y ≤ (u : ℝ)) : value p y ≤ 0 := by
  obtain ⟨hcoef,hend⟩ := Bool.and_eq_true_iff.mp h
  rcases hu.eq_or_lt with rfl | hu
  · rw [value_atRat]
    exact Rat.cast_nonpos.mpr (of_decide_eq_true hend)
  · let x := (y-l)/(u-y)
    have hd := sub_pos.mpr hu
    have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) hd.le
    have hy : l + x*u = (1+x)*y := by
      dsimp only [x]
      field_simp
      ring
    have hsign := nonpos_of_coefficients _ hcoef hx
    rw [(homogenize_value l u x y hy p).1] at hsign
    exact nonpos_of_mul_nonpos_right hsign (pow_pos (by linarith only [hx] : 0 < 1+x) _)

/-- Try the coefficient test on the whole interval, bisecting only failed pieces. -/
def check (p : List ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, l, u => piece p l u
  | n+1, l, u => piece p l u ||
    (let m := (l+u)/2; check p n l m && check p n m u)

theorem nonpos_of_check (p : List ℚ) (n : ℕ) {l u : ℚ} (h : check p n l u = true)
    {y : ℝ} (hl : (l : ℝ) ≤ y) (hu : y ≤ (u : ℝ)) : value p y ≤ 0 := by
  induction n generalizing l u with
  | zero => exact piece_nonpos h hl hu
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact piece_nonpos h hl hu
    · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rcases le_total y (((l+u)/2 : ℚ) : ℝ) with hm | hm
      · exact ih h₁ hl hm
      · exact ih h₂ hm hu

end BernsteinBounds

end LinePackings
