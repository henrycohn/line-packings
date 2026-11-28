module

public import LinePackings.Arithmetic.AlgebraicParameters
public import LinePackings.Geometry.Gram.GramRealization
public import LinePackings.Geometry.Gram.GramThree
public import LinePackings.Arithmetic.PolynomialCertificates
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact feasibility of the eight-line Gram matrix

The rational functions in `gram8` are reduced modulo its defining polynomial.
All coefficient identities and interval bounds below are checked by Lean's
kernel. The quotient tables are witnesses for literal polynomial identities;
no assertion by the program that generated them is used as a premise.
-/

public section

namespace LinePackings

open Matrix PolynomialCertificate

private def minimalPolynomial : List ℚ := [1, 5, -8, -80, -78, 146, -80, -584, 677, 1537]

namespace EightPolynomialData

/-- Literal reduced parameter coefficients used by the construction certificate. -/
@[expose] def coefficients : Fin 8 → List ℚ :=
  ![[2545/384, 1003/64, -20719/192, -52643/192, 29201/96, 47987/192, -308681/192, 50021/64, 1271099/384],
    [127/128, -1/32, -125/32, 145/32, -251/64, 89/32, -69/32, 215/32, -1537/128],
    [-435/32, -2413/64, 12755/64, 38579/64, -32641/64, -50847/64, 214049/64, -37927/64, -511821/64],
    [-551/32, -603/16, 7963/32, 10401/16, -18899/32, -12117/16, 116601/32, -13777/16, -142941/16],
    [-845/384, -359/32, 3715/96, 19685/96, -6143/192, -46475/96, 94835/96, 14985/32, -1200397/384],
    [861/64, 1125/32, -3161/16, -18735/32, 15827/32, 25511/32, -53465/16, 21635/32, 499525/64],
    [17/128, 225/64, -361/64, -819/64, 23/2, 3/64, -327/64, -4913/64, 23055/128],
    [261/128, 249/64, -1359/64, -3239/64, -155/32, 8547/64, -13873/64, -24309/64, 158311/128]]

end EightPolynomialData

open EightPolynomialData

private def numerators : Fin 8 → List ℚ :=
  ![[-43, -98, 196, 498, -57],
    [1, 1, -4],
    [-1, -2, 6, 10, -13],
    [0, -3, -7, 11, 31],
    [15, 29, -186, -582, 419, 1537],
    [31, 75, -284, -1020, -51, 1537],
    [0, 3, 2, -9],
    [1, 3, -5, -7, 16]]

private def denominators : Fin 8 → List ℚ :=
  ![[31, 62, 96, 914, 1537],
    [1, 1],
    [0, 2, 8, 6],
    [1, 5, 7, 3],
    [-16, -32, 248, 520],
    [-6, 50, 310, 350],
    [1, 2, 1],
    [1, 3, 3, 1]]

private def parameterQuotients : Fin 8 → List ℚ :=
  ![[95407/384, -31685/128, 165375/128, 1271099/384],
    [-1/128],
    [1, -483/16, -999/32],
    [-551/32, -555/16, -279/16],
    [485/24, 959/8, -50765/48],
    [-3575/32, 15125/16, 56875/32],
    [17/128, 15/128],
    [133/128, 29/16, 103/128]]

private theorem value_minimalPolynomial (c : ℝ) :
    value minimalPolynomial c = polynomial8 c := by
  norm_num [minimalPolynomial, value_cons, polynomial8]
  ring

private theorem parameter_certificate (i : Fin 8) :
    isZero (add (add (mul (denominators i) (coefficients i)) (neg (numerators i)))
      (neg (mul minimalPolynomial (parameterQuotients i)))) = true := by
  fin_cases i <;> decide +kernel

private theorem parameter_equation {c : ℝ} (hc : IsRoot8 c) (i : Fin 8) :
    value (denominators i) c * value (coefficients i) c = value (numerators i) c := by
  have h := value_eq_zero_of_certificate
    (add (mul (denominators i) (coefficients i)) (neg (numerators i)))
    minimalPolynomial (parameterQuotients i) c (parameter_certificate i)
    (by rw [value_minimalPolynomial]; exact hc.2.2)
  simpa only [value_add, value_mul, value_neg, add_neg_eq_zero] using h

private theorem denominators_positive {c : ℝ} (hc : IsRoot8 c) (i : Fin 8) :
    0 < value (denominators i) c := by
  have hb := (value_mem_interval (denominators i) (647588/1000000) (647589/1000000)
    c (by norm_num) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [hc.1]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact hc.2.1.le)).1
  have hpos : 0 < (interval (denominators i) (647588/1000000) (647589/1000000)).1 := by
    fin_cases i <;> decide +kernel
  exact lt_of_lt_of_le (by exact_mod_cast hpos) hb

private theorem parameter_ratio {c : ℝ} (hc : IsRoot8 c) (i : Fin 8) :
    value (numerators i) c / value (denominators i) c = value (coefficients i) c := by
  apply (div_eq_iff (denominators_positive hc i).ne').mpr
  simpa only [mul_comm] using (parameter_equation hc i).symm

private theorem parameter_abs_bound {c : ℝ} (hc : IsRoot8 c) (i : Fin 8) :
    |value (coefficients i) c| < 61/100 := by
  have hb := value_mem_interval (coefficients i) (647588/1000000) (647589/1000000)
    c (by norm_num) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [hc.1]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact hc.2.1.le)
  have hlo : -(61/100 : ℚ) < (interval (coefficients i) (647588/1000000) (647589/1000000)).1 := by
    fin_cases i <;> decide +kernel
  have hhi : (interval (coefficients i) (647588/1000000) (647589/1000000)).2 < (61/100 : ℚ) := by
    fin_cases i <;> decide +kernel
  rw [abs_lt]
  constructor
  · apply lt_of_lt_of_le _ hb.1
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).mpr hlo
  · apply lt_of_le_of_lt hb.2
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hhi

private theorem parameter_zero_bounds {c : ℝ} (hc : IsRoot8 c) :
    0 < value (coefficients 0) c ∧ value (coefficients 0) c < 17/100 := by
  have hb := value_mem_interval (coefficients 0) (647588/1000000) (647589/1000000)
    c (by norm_num) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [hc.1]) (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; exact hc.2.1.le)
  have hlo : 0 < (interval (coefficients 0) (647588/1000000) (647589/1000000)).1 := by decide +kernel
  have hhi : (interval (coefficients 0) (647588/1000000) (647589/1000000)).2 < (17/100 : ℚ) := by decide +kernel
  constructor
  · apply lt_of_lt_of_le _ hb.1
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).mpr hlo
  · apply lt_of_le_of_lt hb.2
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hhi

namespace EightPolynomialData

/-- The literal polynomial table; `gram8_eq_value` relates it to the root-dependent Gram matrix. -/
@[expose] def gramCoefficients : Fin 8 → Fin 8 → List ℚ :=
  let a := coefficients 0
  let b := coefficients 1
  let d := coefficients 2
  let e := coefficients 3
  let f := coefficients 4
  let h := coefficients 5
  let j := coefficients 6
  let k := coefficients 7
  let t := [0,1]
  !![[1],a,a,t,t,t,neg t,neg d;
     a,[1],neg t,t,neg t,d,a,neg t;
     a,neg t,[1],neg t,t,t,f,neg j;
     t,t,neg t,[1],b,neg b,neg t,b;
     t,neg t,t,b,[1],e,h,k;
     t,d,t,neg b,e,[1],j,neg t;
     neg t,a,f,neg t,h,j,[1],neg t;
     neg d,neg t,neg j,b,k,neg t,neg t,[1]]

end EightPolynomialData

private theorem parameter_formula_0 {c : ℝ} (hc : IsRoot8 c) :
    -(57*c^4-498*c^3-196*c^2+98*c+43)/(1537*c^4+914*c^3+96*c^2+62*c+31) = value (coefficients 0) c := by
  rw [← parameter_ratio hc 0]
  apply congrArg₂ (fun a b : ℝ => a / b) <;>
    norm_num only [numerators, denominators, value_cons, value_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, zero_mul, add_zero] <;> ring

private theorem parameter_formula_1 {c : ℝ} (hc : IsRoot8 c) :
    -fan2 c = value (coefficients 1) c := by
  rw [← parameter_ratio hc 1]
  unfold fan2
  rw [← neg_div]
  apply congrArg₂ (fun a b : ℝ => a / b) <;>
    norm_num only [numerators, denominators, value_cons, value_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, zero_mul, add_zero] <;> ring

private theorem parameter_formula_2 {c : ℝ} (hc : IsRoot8 c) :
    -(c-1)*(13*c^3+3*c^2-3*c-1)/(2*c*(c+1)*(3*c+1)) = value (coefficients 2) c := by
  rw [← parameter_ratio hc 2]
  apply congrArg₂ (fun a b : ℝ => a / b) <;>
    norm_num only [numerators, denominators, value_cons, value_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, zero_mul, add_zero] <;> ring

private theorem parameter_formula_3 {c : ℝ} (hc : IsRoot8 c) :
    c*(31*c^3+11*c^2-7*c-3)/((c+1)^2*(3*c+1)) = value (coefficients 3) c := by
  rw [← parameter_ratio hc 3]
  apply congrArg₂ (fun a b : ℝ => a / b) <;>
    norm_num only [numerators, denominators, value_cons, value_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, zero_mul, add_zero] <;> ring

private theorem parameter_formula_4 {c : ℝ} (hc : IsRoot8 c) :
    (1537*c^5+419*c^4-582*c^3-186*c^2+29*c+15)/(8*(65*c^3+31*c^2-4*c-2)) = value (coefficients 4) c := by
  rw [← parameter_ratio hc 4]
  apply congrArg₂ (fun a b : ℝ => a / b) <;>
    norm_num only [numerators, denominators, value_cons, value_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, zero_mul, add_zero] <;> ring

private theorem parameter_formula_5 {c : ℝ} (hc : IsRoot8 c) :
    (1537*c^5-51*c^4-1020*c^3-284*c^2+75*c+31)/(2*(5*c+3)*(35*c^2+10*c-1)) = value (coefficients 5) c := by
  rw [← parameter_ratio hc 5]
  apply congrArg₂ (fun a b : ℝ => a / b) <;>
    norm_num only [numerators, denominators, value_cons, value_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, zero_mul, add_zero] <;> ring

private theorem parameter_formula_6 {c : ℝ} (hc : IsRoot8 c) :
    -fan3 c = value (coefficients 6) c := by
  rw [← parameter_ratio hc 6]
  unfold fan3
  rw [← neg_div]
  apply congrArg₂ (fun a b : ℝ => a / b) <;>
    norm_num only [numerators, denominators, value_cons, value_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, zero_mul, add_zero] <;> ring

private theorem parameter_formula_7 {c : ℝ} (hc : IsRoot8 c) :
    fan4 c = value (coefficients 7) c := by
  rw [← parameter_ratio hc 7]
  simp only [fan4]
  apply congrArg₂ (fun a b : ℝ => a / b) <;>
    norm_num only [numerators, denominators, value_cons, value_nil,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
      Rat.cast_neg, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one, zero_mul, add_zero] <;> ring

private theorem gram_coefficient_row0 {c : ℝ} (hc : IsRoot8 c) (j : Fin 8) :
    gram8 c 0 j = value (gramCoefficients 0 j) c := by
  simp only [gram8, parameter_formula_0 hc, parameter_formula_1 hc, parameter_formula_2 hc, parameter_formula_3 hc, parameter_formula_4 hc, parameter_formula_5 hc, parameter_formula_6 hc, parameter_formula_7 hc]
  fin_cases j <;>
    norm_num only [gramCoefficients, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      value_singleton, value_variable, value_neg, Rat.cast_one]

private theorem gram_coefficient_row1 {c : ℝ} (hc : IsRoot8 c) (j : Fin 8) :
    gram8 c 1 j = value (gramCoefficients 1 j) c := by
  simp only [gram8, parameter_formula_0 hc, parameter_formula_1 hc, parameter_formula_2 hc, parameter_formula_3 hc, parameter_formula_4 hc, parameter_formula_5 hc, parameter_formula_6 hc, parameter_formula_7 hc]
  fin_cases j <;>
    norm_num only [gramCoefficients, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      value_singleton, value_variable, value_neg, Rat.cast_one]

private theorem gram_coefficient_row2 {c : ℝ} (hc : IsRoot8 c) (j : Fin 8) :
    gram8 c 2 j = value (gramCoefficients 2 j) c := by
  simp only [gram8, parameter_formula_0 hc, parameter_formula_1 hc, parameter_formula_2 hc, parameter_formula_3 hc, parameter_formula_4 hc, parameter_formula_5 hc, parameter_formula_6 hc, parameter_formula_7 hc]
  fin_cases j <;>
    norm_num only [gramCoefficients, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      value_singleton, value_variable, value_neg, Rat.cast_one]

private theorem gram_coefficient_row3 {c : ℝ} (hc : IsRoot8 c) (j : Fin 8) :
    gram8 c 3 j = value (gramCoefficients 3 j) c := by
  simp only [gram8, parameter_formula_0 hc, parameter_formula_1 hc, parameter_formula_2 hc, parameter_formula_3 hc, parameter_formula_4 hc, parameter_formula_5 hc, parameter_formula_6 hc, parameter_formula_7 hc]
  fin_cases j <;>
    norm_num only [gramCoefficients, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      value_singleton, value_variable, value_neg, Rat.cast_one]

private theorem gram_coefficient_row4 {c : ℝ} (hc : IsRoot8 c) (j : Fin 8) :
    gram8 c 4 j = value (gramCoefficients 4 j) c := by
  simp only [gram8, parameter_formula_0 hc, parameter_formula_1 hc, parameter_formula_2 hc, parameter_formula_3 hc, parameter_formula_4 hc, parameter_formula_5 hc, parameter_formula_6 hc, parameter_formula_7 hc]
  fin_cases j <;>
    norm_num only [gramCoefficients, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      value_singleton, value_variable, value_neg, Rat.cast_one]

private theorem gram_coefficient_row5 {c : ℝ} (hc : IsRoot8 c) (j : Fin 8) :
    gram8 c 5 j = value (gramCoefficients 5 j) c := by
  simp only [gram8, parameter_formula_0 hc, parameter_formula_1 hc, parameter_formula_2 hc, parameter_formula_3 hc, parameter_formula_4 hc, parameter_formula_5 hc, parameter_formula_6 hc, parameter_formula_7 hc]
  fin_cases j <;>
    norm_num only [gramCoefficients, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      value_singleton, value_variable, value_neg, Rat.cast_one]

private theorem gram_coefficient_row6 {c : ℝ} (hc : IsRoot8 c) (j : Fin 8) :
    gram8 c 6 j = value (gramCoefficients 6 j) c := by
  simp only [gram8, parameter_formula_0 hc, parameter_formula_1 hc, parameter_formula_2 hc, parameter_formula_3 hc, parameter_formula_4 hc, parameter_formula_5 hc, parameter_formula_6 hc, parameter_formula_7 hc]
  fin_cases j <;>
    norm_num only [gramCoefficients, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      value_singleton, value_variable, value_neg, Rat.cast_one]

private theorem gram_coefficient_row7 {c : ℝ} (hc : IsRoot8 c) (j : Fin 8) :
    gram8 c 7 j = value (gramCoefficients 7 j) c := by
  simp only [gram8, parameter_formula_0 hc, parameter_formula_1 hc, parameter_formula_2 hc, parameter_formula_3 hc, parameter_formula_4 hc, parameter_formula_5 hc, parameter_formula_6 hc, parameter_formula_7 hc]
  fin_cases j <;>
    norm_num only [gramCoefficients, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val,
      value_singleton, value_variable, value_neg, Rat.cast_one]

private theorem gram_coefficient_formula {c : ℝ} (hc : IsRoot8 c) :
    gram8 c = fun i j => value (gramCoefficients i j) c := by
  ext i j
  fin_cases i
  · exact gram_coefficient_row0 hc j
  · exact gram_coefficient_row1 hc j
  · exact gram_coefficient_row2 hc j
  · exact gram_coefficient_row3 hc j
  · exact gram_coefficient_row4 hc j
  · exact gram_coefficient_row5 hc j
  · exact gram_coefficient_row6 hc j
  · exact gram_coefficient_row7 hc j

theorem gram8_eq_value {c : ℝ} (hc : IsRoot8 c) (i j : Fin 8) :
    gram8 c i j = value (EightPolynomialData.gramCoefficients i j) c :=
  congrFun (congrFun (gram_coefficient_formula hc) i) j

private def determinantCoefficients : List ℚ :=
  mul (add [1] [0,1]) (add (add [1] (neg [0,1])) (neg (mul [2] (pow (coefficients 0) 2))))

private def adjugateCoefficients : Matrix (Fin 3) (Fin 3) (List ℚ) :=
  let a := coefficients 0
  let t := [0,1]
  let m := neg (mul a (add [1] t))
  let b := add [1] (neg (pow a 2))
  let d := add t (pow a 2)
  !![add [1] (neg (pow t 2)),m,m; m,b,d; m,d,b]

private def sumThree (p : Fin 3 → List ℚ) : List ℚ := add (add (p 0) (p 1)) (p 2)

private def factorResidual (i j : Fin 8) : List ℚ :=
  add (mul determinantCoefficients (gramCoefficients i j))
    (neg (sumThree (fun k => sumThree (fun l =>
      mul (gramCoefficients (Fin.castLE (by decide : 3 ≤ 8) k) i)
        (mul (adjugateCoefficients k l) (gramCoefficients (Fin.castLE (by decide : 3 ≤ 8) l) j))))))

private def factorQuotients : Matrix (Fin 8) (Fin 8) (List ℚ) :=
  !![[],
       [],
       [],
       [],
       [],
       [],
       [],
       [];
     [],
       [],
       [],
       [],
       [],
       [],
       [],
       [];
     [],
       [],
       [],
       [],
       [],
       [],
       [],
       [];
     [],
       [],
       [],
       [-6403297/73728, -79565/1152, 65482519/36864, 31470535/36864, -44409323/6144, 224607899/36864, 511752433/36864, -1120097627/36864, -984421931/73728, 1051198873/36864],
       [-813218719/9437184, -155272783/2359296, 691200907/393216, 1755450863/2359296, -16792075555/2359296, 17029916321/2359296, 16303285853/1179648, -81299378329/2359296, -11887594387/1572864, 102988015483/2359296, -37943928277/1179648, -26337285433/786432, 20435647769/262144, -31646966093/2359296, -184922603225/1179648, 63581643079/786432, 1615692667801/9437184],
       [813218719/9437184, -710679953/589824, -24296342443/4718592, 5291565785/131072, 530097763795/4718592, -29910600479/65536, -1437845880685/1572864, 1007737946615/393216, 2329361130853/2359296, -2666238051377/196608, 38048539455967/4718592, 44762609733307/1179648, -197536240011931/4718592, -18366234878149/589824, 57801514610235/524288, -14334807532609/1179648, -1077667009423267/9437184],
       [0, 1388707271/1572864, 2630687041/1179648, -138068896231/4718592, -89674766009/1179648, 508335513619/1572864, 858248306299/1179648, -8552968145171/4718592, -1328836966411/1179648, 49222009615039/4718592, -5943582644065/1179648, -146342796158837/4718592, 12318638062771/393216, 43641541017937/1572864, -11443311802275/131072, 11610278007653/1572864, 108251408742667/1179648],
       [-813218719/9437184, -648828683/9437184, 20293848409/9437184, -4829179/1048576, -15912659763/1048576, 197670646985/9437184, 138566720783/3145728, -1104804790159/9437184, 18689782163/9437184, 2507073455455/9437184, -279961785991/3145728, -1812095451763/3145728, 1586417490055/9437184, 11058087781667/9437184, -15816210187313/9437184, -8796329210245/9437184, 1615692667801/589824];
     [],
       [],
       [],
       [-813218719/9437184, -155272783/2359296, 691200907/393216, 1755450863/2359296, -16792075555/2359296, 17029916321/2359296, 16303285853/1179648, -81299378329/2359296, -11887594387/1572864, 102988015483/2359296, -37943928277/1179648, -26337285433/786432, 20435647769/262144, -31646966093/2359296, -184922603225/1179648, 63581643079/786432, 1615692667801/9437184],
       [-6403297/73728, -79565/1152, 65482519/36864, 31470535/36864, -44409323/6144, 224607899/36864, 511752433/36864, -1120097627/36864, -984421931/73728, 1051198873/36864],
       [3528216647/2359296, 13101032137/2359296, -68575169213/1572864, -441995649899/2359296, 1614725761253/4718592, 1479225261067/786432, -1639431200993/1572864, -13920043747787/2359296, 61444360080277/4718592, 4686387527947/262144, -92396538889783/1572864, -74582406066409/2359296, 566470887479903/4718592, -46398562695919/786432, -1016123356101185/4718592, 367507602960031/2359296, 379687776933235/1572864],
       [-1837746239/1572864, -7423727605/1572864, 40235528455/1179648, 752767774157/4718592, -157242860353/589824, -2539616867561/1572864, 983596135465/1179648, 24554652267073/4718592, -26197603717025/2359296, -73767664917245/4718592, 59395861848929/1179648, 125774036934919/4718592, -10116660031139/98304, 79972258092701/1572864, 71815638844325/393216, -207364900756423/1572864, -958105752005993/4718592],
       [-185695613/1048576, -4763345315/9437184, 14568021091/3145728, 138600107461/9437184, -283165937539/9437184, -1225415133775/9437184, 54859243285/1048576, 449759221953/1048576, -812054365689/1048576, -16634176704041/9437184, 39836005754971/9437184, 12304689540325/3145728, -96995147347601/9437184, 9340287202505/3145728, 60806940156629/3145728, -111035611281277/9437184, -95325867400259/4718592];
     [],
       [],
       [],
       [813218719/9437184, -710679953/589824, -24296342443/4718592, 5291565785/131072, 530097763795/4718592, -29910600479/65536, -1437845880685/1572864, 1007737946615/393216, 2329361130853/2359296, -2666238051377/196608, 38048539455967/4718592, 44762609733307/1179648, -197536240011931/4718592, -18366234878149/589824, 57801514610235/524288, -14334807532609/1179648, -1077667009423267/9437184],
       [3528216647/2359296, 13101032137/2359296, -68575169213/1572864, -441995649899/2359296, 1614725761253/4718592, 1479225261067/786432, -1639431200993/1572864, -13920043747787/2359296, 61444360080277/4718592, 4686387527947/262144, -92396538889783/1572864, -74582406066409/2359296, 566470887479903/4718592, -46398562695919/786432, -1016123356101185/4718592, 367507602960031/2359296, 379687776933235/1572864],
       [1184598741769/150994944, 3297126365095/75497472, -195249323691587/603979776, -1274658615219487/603979776, 439152747105883/100663296, 1271505320342511/33554432, -4889310103997477/201326592, -65334669771049777/201326592, 7399627291908223/37748736, 123336778308058855/75497472, -805304945967149515/301989888, -2032245390037734743/301989888, 829602748800175517/50331648, 751591626928809103/50331648, -19156920338395689299/301989888, 3510999608110254089/301989888, 26215057547211598607/150994944, -301829123703249419/2097152, -160857656441084486119/603979776, 238140640232499945677/603979776, 3927630439831454097/33554432, -189440644965952784329/301989888, 5506429636558682477/67108864, 30596981166283297977/67108864],
       [-1568166737743/301989888, -18027585484105/603979776, 132454671305189/603979776, 450909743729719/301989888, -12419185797873/4194304, -1863858977974501/67108864, 8723663181679109/603979776, 37059498654124955/150994944, -16294049378518213/150994944, -42497983840858873/33554432, 554064737100986437/301989888, 91771973195476121/16777216, -101657865925148043/8388608, -4027498393041814681/301989888, 14718745324502004281/301989888, -11673668744575351/3145728, -41946510400606923679/301989888, 63016413154940593291/603979776, 133833994928936679665/603979776, -92354535238528432625/301989888, -2747796929312582639/25165824, 302212776556126688639/603979776, -34249757017997423575/603979776, -6156149363786729623/16777216],
       [-262533610625/201326592, -2556850510433/402653184, 467008125605/12582912, 267797404006147/1207959552, -20117552650547/67108864, -3145930125219593/1207959552, 39473237699425/33554432, 16262640600127225/1207959552, -4698141962381779/301989888, -3501952177094767/67108864, 8103484985350583/75497472, 90414636530386567/603979776, -117358217816979143/301989888, -132334028769658913/603979776, 53411237604963289/50331648, 16696217237193371/201326592, -1660942129468750391/603979776, 490396134801027265/1207959552, 434902245538890641/75497472, -470379331063075225/134217728, -4229628169694559815/603979776, 12888007248072637819/1207959552, 331123284770793379/100663296, -1378242394877626035/134217728];
     [],
       [],
       [],
       [0, 1388707271/1572864, 2630687041/1179648, -138068896231/4718592, -89674766009/1179648, 508335513619/1572864, 858248306299/1179648, -8552968145171/4718592, -1328836966411/1179648, 49222009615039/4718592, -5943582644065/1179648, -146342796158837/4718592, 12318638062771/393216, 43641541017937/1572864, -11443311802275/131072, 11610278007653/1572864, 108251408742667/1179648],
       [-1837746239/1572864, -7423727605/1572864, 40235528455/1179648, 752767774157/4718592, -157242860353/589824, -2539616867561/1572864, 983596135465/1179648, 24554652267073/4718592, -26197603717025/2359296, -73767664917245/4718592, 59395861848929/1179648, 125774036934919/4718592, -10116660031139/98304, 79972258092701/1572864, 71815638844325/393216, -207364900756423/1572864, -958105752005993/4718592],
       [-1568166737743/301989888, -18027585484105/603979776, 132454671305189/603979776, 450909743729719/301989888, -12419185797873/4194304, -1863858977974501/67108864, 8723663181679109/603979776, 37059498654124955/150994944, -16294049378518213/150994944, -42497983840858873/33554432, 554064737100986437/301989888, 91771973195476121/16777216, -101657865925148043/8388608, -4027498393041814681/301989888, 14718745324502004281/301989888, -11673668744575351/3145728, -41946510400606923679/301989888, 63016413154940593291/603979776, 133833994928936679665/603979776, -92354535238528432625/301989888, -2747796929312582639/25165824, 302212776556126688639/603979776, -34249757017997423575/603979776, -6156149363786729623/16777216],
       [661905985267/201326592, 11968746211265/603979776, -43874971344145/301989888, -104773930428671/100663296, 400205585843575/201326592, 12216891572236477/603979776, -17013659966207/2097152, -13957979872185613/75497472, 5126528785993931/100663296, 294600839417966825/301989888, -187365936595295723/150994944, -221798970019913357/50331648, 2669431856584820129/301989888, 3522420842759983993/301989888, -2812582252868902273/75497472, -34551078456063313/25165824, 66895214604581751397/603979776, -45127152188448562195/603979776, -55475247775371071585/301989888, 71450981779844805187/301989888, 60225930681621766745/603979776, -240923800087880825647/603979776, 2878696726774755439/75497472, 11147621820911104993/37748736],
       [543657830885/1207959552, 139229045759/67108864, -16593242133065/1207959552, -11837513987299/150994944, 156326909416807/1207959552, 643155307281815/603979776, -216696387379105/402653184, -2090547010963427/301989888, 3151404500001937/603979776, 9035678685279991/301989888, -30169926931782181/603979776, -3938049194943653/37748736, 138682197713258431/603979776, 67156490888395571/301989888, -426169527397218907/603979776, -30536327140368421/150994944, 2449041726685797257/1207959552, -30355158960305303/201326592, -1857512372642027839/402653184, 378577959134150203/150994944, 2348732398851323609/402653184, -1687192231672102751/201326592, -3451688490822464023/1207959552, 831912076187395895/100663296];
     [],
       [],
       [],
       [-813218719/9437184, -648828683/9437184, 20293848409/9437184, -4829179/1048576, -15912659763/1048576, 197670646985/9437184, 138566720783/3145728, -1104804790159/9437184, 18689782163/9437184, 2507073455455/9437184, -279961785991/3145728, -1812095451763/3145728, 1586417490055/9437184, 11058087781667/9437184, -15816210187313/9437184, -8796329210245/9437184, 1615692667801/589824],
       [-185695613/1048576, -4763345315/9437184, 14568021091/3145728, 138600107461/9437184, -283165937539/9437184, -1225415133775/9437184, 54859243285/1048576, 449759221953/1048576, -812054365689/1048576, -16634176704041/9437184, 39836005754971/9437184, 12304689540325/3145728, -96995147347601/9437184, 9340287202505/3145728, 60806940156629/3145728, -111035611281277/9437184, -95325867400259/4718592],
       [-262533610625/201326592, -2556850510433/402653184, 467008125605/12582912, 267797404006147/1207959552, -20117552650547/67108864, -3145930125219593/1207959552, 39473237699425/33554432, 16262640600127225/1207959552, -4698141962381779/301989888, -3501952177094767/67108864, 8103484985350583/75497472, 90414636530386567/603979776, -117358217816979143/301989888, -132334028769658913/603979776, 53411237604963289/50331648, 16696217237193371/201326592, -1660942129468750391/603979776, 490396134801027265/1207959552, 434902245538890641/75497472, -470379331063075225/134217728, -4229628169694559815/603979776, 12888007248072637819/1207959552, 331123284770793379/100663296, -1378242394877626035/134217728],
       [543657830885/1207959552, 139229045759/67108864, -16593242133065/1207959552, -11837513987299/150994944, 156326909416807/1207959552, 643155307281815/603979776, -216696387379105/402653184, -2090547010963427/301989888, 3151404500001937/603979776, 9035678685279991/301989888, -30169926931782181/603979776, -3938049194943653/37748736, 138682197713258431/603979776, 67156490888395571/301989888, -426169527397218907/603979776, -30536327140368421/150994944, 2449041726685797257/1207959552, -30355158960305303/201326592, -1857512372642027839/402653184, 378577959134150203/150994944, 2348732398851323609/402653184, -1687192231672102751/201326592, -3451688490822464023/1207959552, 831912076187395895/100663296],
       [-712247661055/2415919104, -2374303219325/2415919104, 13264826057393/2415919104, 42090749853307/2415919104, -64308790765921/2415919104, -10769981779131/268435456, 34886357072879/268435456, -299133187804067/2415919104, -457267601997163/1207959552, 532887273604127/1207959552, 220220222825653/1207959552, -1762548013252985/1207959552, 386900167327669/402653184, 3581713635793967/402653184, -3957745359354371/402653184, -15890270879396179/1207959552, 90470854662077573/2415919104, 14513400447199951/2415919104, -20841788103192979/268435456, -45293521946163385/2415919104, 405133582704142195/2415919104, -252455776482211607/2415919104, -152842269874541335/805306368, 62082990760253425/268435456]]

private theorem factor_certificate_row0 (j : Fin 8) :
    isZero (add (factorResidual 0 j) (neg (mul minimalPolynomial (factorQuotients 0 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem factor_certificate_row1 (j : Fin 8) :
    isZero (add (factorResidual 1 j) (neg (mul minimalPolynomial (factorQuotients 1 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem factor_certificate_row2 (j : Fin 8) :
    isZero (add (factorResidual 2 j) (neg (mul minimalPolynomial (factorQuotients 2 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem factor_certificate_row3 (j : Fin 8) :
    isZero (add (factorResidual 3 j) (neg (mul minimalPolynomial (factorQuotients 3 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem factor_certificate_row4 (j : Fin 8) :
    isZero (add (factorResidual 4 j) (neg (mul minimalPolynomial (factorQuotients 4 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem factor_certificate_row5 (j : Fin 8) :
    isZero (add (factorResidual 5 j) (neg (mul minimalPolynomial (factorQuotients 5 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem factor_certificate_row6 (j : Fin 8) :
    isZero (add (factorResidual 6 j) (neg (mul minimalPolynomial (factorQuotients 6 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem factor_certificate_row7 (j : Fin 8) :
    isZero (add (factorResidual 7 j) (neg (mul minimalPolynomial (factorQuotients 7 j)))) = true := by
  fin_cases j <;> decide +kernel

private theorem factor_certificate (i j : Fin 8) :
    isZero (add (factorResidual i j) (neg (mul minimalPolynomial (factorQuotients i j)))) = true := by
  fin_cases i
  · exact factor_certificate_row0 j
  · exact factor_certificate_row1 j
  · exact factor_certificate_row2 j
  · exact factor_certificate_row3 j
  · exact factor_certificate_row4 j
  · exact factor_certificate_row5 j
  · exact factor_certificate_row6 j
  · exact factor_certificate_row7 j


private noncomputable def eightBlock (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := value (coefficients 0) c
  !![1,a,a; a,1,-c; a,-c,1]

private def eightRows (G : Matrix (Fin 8) (Fin 8) ℝ) : Matrix (Fin 3) (Fin 8) ℝ :=
  G.submatrix (Fin.castLE (by decide : 3 ≤ 8)) id

private theorem eight_block_posDef {c : ℝ} (hc : IsRoot8 c) : (eightBlock c).PosDef := by
  obtain ⟨ha, ha1⟩ := parameter_zero_bounds hc
  have hc0 : 0 < c := by linarith only [hc.1]
  have hc1 : c < 13/20 := by linarith only [hc.2.1]
  have ha2 : value (coefficients 0) c ^ 2 < (17/100 : ℝ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha1) (by linarith : 0 < 17/100 + value (coefficients 0) c)]
  apply posDef_three_unit_diagonal
  · nlinarith only [ha2]
  · have hprod : 0 < (1+c)*(1-c-2*value (coefficients 0) c ^ 2) :=
      mul_pos (by linarith only [hc0]) (by nlinarith only [hc1, ha2])
    nlinarith only [hprod]

private theorem value_determinantCoefficients (c : ℝ) :
    value determinantCoefficients c = (eightBlock c).det := by
  simp only [determinantCoefficients, value_add, value_mul, value_neg, value_pow,
    value_singleton, value_variable]
  norm_num [eightBlock, det_fin_three]
  ring

private theorem value_adjugateCoefficients (c : ℝ) (i j : Fin 3) :
    value (adjugateCoefficients i j) c = (eightBlock c).adjugate i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [adjugateCoefficients, eightBlock, adjugate_fin_three,
      value_add, value_mul, value_neg, value_pow, value_singleton, value_variable] <;> ring

private theorem value_sumThree (p : Fin 3 → List ℚ) (c : ℝ) :
    value (sumThree p) c = ∑ i, value (p i) c := by
  norm_num [sumThree, Fin.sum_univ_succ]
  ring

private theorem eight_factor {c : ℝ} (hc : IsRoot8 c) :
    (eightBlock c).det • gram8 c =
      (eightRows (gram8 c))ᵀ * (eightBlock c).adjugate * eightRows (gram8 c) := by
  have hentry (i j : Fin 8) : value (gramCoefficients i j) c = gram8 c i j :=
    (congrArg (fun M => M i j) (gram_coefficient_formula hc)).symm
  ext i j
  have hz := value_eq_zero_of_certificate (factorResidual i j) minimalPolynomial
    (factorQuotients i j) c (factor_certificate i j)
    (by rw [value_minimalPolynomial]; exact hc.2.2)
  simp only [factorResidual, value_add, value_mul, value_neg, value_sumThree,
    value_determinantCoefficients, value_adjugateCoefficients, hentry] at hz
  apply eq_of_sub_eq_zero
  convert hz using 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    eightRows, Matrix.submatrix_apply, id_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  ring

private theorem gram_diagonal (c : ℝ) (i : Fin 8) : gram8 c i i = 1 := by
  fin_cases i <;> rfl

private def entryAlternatives : Fin 9 → List ℚ :=
  ![coefficients 0, coefficients 1, coefficients 2, coefficients 3,
    coefficients 4, coefficients 5, coefficients 6, coefficients 7, [0,1]]

private theorem gram_entry_alternative : ∀ i j : Fin 8, i ≠ j →
    ∃ k : Fin 9, gramCoefficients i j = entryAlternatives k ∨
      gramCoefficients i j = neg (entryAlternatives k) := by decide +kernel

private theorem alternative_shape : ∀ k : Fin 9,
    (∃ i : Fin 8, entryAlternatives k = coefficients i) ∨ entryAlternatives k = [0,1] := by
  decide +kernel

private theorem gram_bound {c : ℝ} (hc : IsRoot8 c) (i j : Fin 8) (hij : i ≠ j) :
    |gram8 c i j| ≤ c := by
  have hp (k : Fin 8) : |value (coefficients k) c| ≤ c :=
    (parameter_abs_bound hc k).le.trans (by linarith only [hc.1])
  have ha (k : Fin 9) : |value (entryAlternatives k) c| ≤ c := by
    rcases alternative_shape k with ⟨l, hl⟩ | hl
    · rw [hl]
      exact hp l
    · rw [hl, value_variable, abs_of_nonneg (by linarith only [hc.1] : 0 ≤ c)]
  rw [gram_coefficient_formula hc]
  change |value (gramCoefficients i j) c| ≤ c
  obtain ⟨k, hk | hk⟩ := gram_entry_alternative i j hij
  · rw [hk]
    exact ha k
  · rw [hk, value_neg, abs_neg]
    exact ha k

/-- The prescribed eight-line Gram matrix is attained by an actual packing in
three-dimensional Euclidean space, with the exact stated coherence. -/
theorem exists_eightLines {c : ℝ} (hc : IsRoot8 c) :
    ∃ A : Configuration 3 8, IsLinePacking A ∧ gram A = gram8 c ∧ coherence A = c := by
  obtain ⟨A, hA⟩ := exists_configuration_gram_of_adjugate_block (eightBlock c)
    (eight_block_posDef hc) (eightRows (gram8 c)) (gram8 c) (eight_factor hc)
  have hc0 : 0 ≤ c := by linarith only [hc.1]
  have hc1 : c < 1 := by linarith only [hc.2.1]
  have hattain : ∃ i j : Fin 8, i ≠ j ∧ |gram8 c i j| = c := by
    refine ⟨0, 3, by decide, ?_⟩
    change |c| = c
    exact abs_of_nonneg hc0
  obtain ⟨hpacking, hcoherence⟩ := packing_and_coherence_of_gram A hA hc0 hc1
    (gram_diagonal c) (gram_bound hc) hattain
  exact ⟨A, hpacking, hA, hcoherence⟩

end LinePackings
