module

public import LinePackings.DimensionThree.Eleven.Gram
public import LinePackings.DimensionThree.Eleven.AlgebraicValues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polynomial Gram coefficients for the actual eleven-line construction -/

public section

namespace LinePackings

open PolynomialCertificate ElevenPolynomialData

private def evenCoefficients : Matrix (Fin 5) (Fin 5) (List ℚ) :=
  let q := mul [1/4] (add (parameters 0) [-1])
  let v := mul [1/4] (add [1] (parameters 0))
  !![[1],q,neg v,neg v,q; q,[1],q,neg v,neg v; neg v,q,[1],q,neg v;
    neg v,neg v,q,[1],q; q,neg v,neg v,q,[1]]

private def oddCoefficients : Matrix (Fin 5) (Fin 5) (List ℚ) :=
  let q := mul [1/4] (add (parameters 0) [-1])
  let v := mul [1/4] (add [1] (parameters 0))
  !![v,neg q,[-1],neg q,v; v,v,neg q,[-1],neg q; neg q,v,v,neg q,[-1];
    [-1],neg q,v,v,neg q; neg q,[-1],neg q,v,v]

private theorem even_values {c : ℝ} (hc : IsRoot11 c) (i j : Fin 5) :
    value (evenCoefficients i j) c = pentagonEvenCosines i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [evenCoefficients,pentagonEvenCosines,value_cons,value_nil,
      ← sqrt_five_eq_eleven_value hc] <;> ring

private theorem odd_values {c : ℝ} (hc : IsRoot11 c) (i j : Fin 5) :
    value (oddCoefficients i j) c = pentagonOddCosines i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [oddCoefficients,pentagonOddCosines,value_cons,value_nil,
      ← sqrt_five_eq_eleven_value hc] <;> ring

private def naturalExpressions : Matrix (Fin 11) (Fin 11) (List ℚ) :=
  let a := parameters 1
  let H := parameters 2
  let x := [0,1]
  Fin.cons (Fin.cons [1] (Fin.append (fun _ : Fin 5 => a) (fun _ : Fin 5 => x)))
    (Fin.append
      (fun i : Fin 5 => Fin.cons a (Fin.append
        (fun j : Fin 5 => add (pow a 2) (mul (add [1] (neg (pow a 2))) (evenCoefficients i j)))
        (fun j : Fin 5 => add (mul a x) (mul H (oddCoefficients i j)))))
      (fun i : Fin 5 => Fin.cons x (Fin.append
        (fun j : Fin 5 => add (mul a x) (mul H (oddCoefficients j i)))
        (fun j : Fin 5 => add (pow x 2) (mul (add [1] (neg (pow x 2))) (evenCoefficients i j))))))

private theorem natural_values {c : ℝ} (hc : IsRoot11 c) (i j : Fin 11) :
    value (naturalExpressions i j) c = elevenNaturalGram c i j := by
  have ha := elevenLatitude_bounds hc
  have hb := root11_bounds hc
  have hr := Real.sq_sqrt (show 0 ≤ 1-(elevenLatitude c)^2 by nlinarith only [ha.1,ha.2])
  have hR := Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith only [hb.1,hb.2])
  simp only [sub_eq_add_neg] at hr hR
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [naturalExpressions,elevenNaturalGram,Fin.cons_zero,value_singleton,Rat.cast_one]
    · refine Fin.addCases (m := 5) (n := 5) ?_ ?_ j
      · intro k
        simp only [naturalExpressions,elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,
          Fin.append_left,← elevenLatitude_eq_value hc]
      · intro k
        simp only [naturalExpressions,elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,
          Fin.append_right,value_variable]
  · refine Fin.addCases (m := 5) (n := 5) ?_ ?_ i
    · intro k
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [naturalExpressions,elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,
          Fin.append_left,← elevenLatitude_eq_value hc]
      · refine Fin.addCases (m := 5) (n := 5) ?_ ?_ j
        · intro l
          simp only [naturalExpressions,elevenNaturalGram,Fin.cons_succ,Fin.append_left,
            value_add,value_mul,value_pow,value_neg,value_singleton,Rat.cast_one,
            ← elevenLatitude_eq_value hc,even_values hc,hr,sub_eq_add_neg]
        · intro l
          simp only [naturalExpressions,elevenNaturalGram,Fin.cons_succ,Fin.append_left,
            Fin.append_right,value_add,value_mul,value_variable,← elevenLatitude_eq_value hc,
            ← eleven_radii_product_eq_value hc,odd_values hc]
    · intro k
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [naturalExpressions,elevenNaturalGram,Fin.cons_zero,Fin.cons_succ,
          Fin.append_right,value_variable]
      · refine Fin.addCases (m := 5) (n := 5) ?_ ?_ j
        · intro l
          simp only [naturalExpressions,elevenNaturalGram,Fin.cons_succ,Fin.append_left,
            Fin.append_right,value_add,value_mul,value_variable,← elevenLatitude_eq_value hc,
            ← eleven_radii_product_eq_value hc,odd_values hc]
        · intro l
          simp only [naturalExpressions,elevenNaturalGram,Fin.cons_succ,Fin.append_right,
            value_add,value_mul,value_pow,value_neg,value_variable,value_singleton,
            Rat.cast_one,even_values hc,hR,sub_eq_add_neg]

private def signCoefficients (i : Fin 11) : List ℚ :=
  if i = 7 ∨ i = 8 then [-1] else [1]

private theorem sign_value (c : ℝ) (i : Fin 11) :
    value (signCoefficients i) c = elevenSigns i := by
  fin_cases i <;> norm_num [signCoefficients,elevenSigns]

private def gramExpressions (i j : Fin 11) : List ℚ :=
  mul (signCoefficients i) (mul (signCoefficients j)
    (naturalExpressions (elevenOrder i) (elevenOrder j)))

private theorem expression_values {c : ℝ} (hc : IsRoot11 c) (i j : Fin 11) :
    value (gramExpressions i j) c = elevenGram c i j := by
  simp only [gramExpressions,value_mul,sign_value,natural_values hc,elevenGram]
  ring

private theorem gram_checks : ∀ i j : Fin 11,
    isZero (add (add (gramExpressions i j) (neg (gramCoefficients i j)))
      (neg (mul rootPolynomial (gramQuotients i j)))) = true := by decide +kernel

theorem elevenGram_eq_value {c : ℝ} (hc : IsRoot11 c) (i j : Fin 11) :
    elevenGram c i j = value (gramCoefficients i j) c := by
  have h := value_eq_zero_of_certificate
    (add (gramExpressions i j) (neg (gramCoefficients i j))) rootPolynomial
    (gramQuotients i j) c (gram_checks i j) (by rw [value_eleven_rootPolynomial]; exact hc.2.2)
  simpa only [value_add,value_neg,expression_values hc,add_neg_eq_zero] using h

end LinePackings
