module

public import LinePackings.DimensionThree.Eight.Frames
public import LinePackings.Arithmetic.RationalBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Certified coordinates of the actual eight-line positive frame

The bounds for the frame coordinates follow from Gram polynomials, two
square roots, and two coordinate divisions.
-/

@[expose] public section

namespace LinePackings.EightFrameBounds

open PolynomialCertificate RationalBounds

def gramLower : Matrix (Fin 3) (Fin 8) ℚ :=
  !![1, 5008100173/31250000000, 5008100173/31250000000, 323794489367/500000000000, 323794489367/500000000000, 323794489367/500000000000, -129517795747/200000000000, -3237215599/31250000000;
     5008100173/31250000000, 1, -129517795747/200000000000, 323794489367/500000000000, -129517795747/200000000000, 103590897657/1000000000000, 5008100173/31250000000, -129517795747/200000000000;
     5008100173/31250000000, -129517795747/200000000000, 1, -129517795747/200000000000, 323794489367/500000000000, 323794489367/500000000000, 111416586037/500000000000, -62125731503/500000000000]

def gramUpper : Matrix (Fin 3) (Fin 8) ℚ :=
  !![1, 160259206259/1000000000000, 160259206259/1000000000000, 129517795747/200000000000, 129517795747/200000000000, 129517795747/200000000000, -323794489367/500000000000, -103590897657/1000000000000;
     160259206259/1000000000000, 1, -323794489367/500000000000, 129517795747/200000000000, -323794489367/500000000000, 3237215599/31250000000, 160259206259/1000000000000, -323794489367/500000000000;
     160259206259/1000000000000, -323794489367/500000000000, 1, -323794489367/500000000000, 129517795747/200000000000, 129517795747/200000000000, 111416586277/500000000000, -124251462979/1000000000000]

private theorem gram_lower_check (i : Fin 3) (j : Fin 8) :
    gramLower i j ≤ (interval (EightPolynomialData.gramCoefficients (eightSeedIndex i) j) (323794489367/500000000000) (129517795747/200000000000)).1 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem gram_upper_check (i : Fin 3) (j : Fin 8) :
    (interval (EightPolynomialData.gramCoefficients (eightSeedIndex i) j) (323794489367/500000000000) (129517795747/200000000000)).2 ≤ gramUpper i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem gram_mem (r : EightRoot) (i : Fin 3) (j : Fin 8) :
    Mem (gramLower i j, gramUpper i j) (gram8 r.val (eightSeedIndex i) j) := by
  rw [gram8_eq_value r.property]
  have h := value_mem_interval (EightPolynomialData.gramCoefficients (eightSeedIndex i) j)
    (323794489367/500000000000) (129517795747/200000000000) r.val (by norm_num)
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root8_narrow r.property).1])
    (by norm_num only [Rat.cast_div, Rat.cast_ofNat]; linarith only [(root8_narrow r.property).2])
  exact ⟨(Rat.cast_le.mpr (gram_lower_check i j)).trans h.1,
    h.2.trans (Rat.cast_le.mpr (gram_upper_check i j))⟩

def seedIntervals : Fin 4 → ℚ × ℚ := ![(5008100173/31250000000, 160259206259/1000000000000), (987074965141/1000000000000, 987074965259/1000000000000), (-85261000393/125000000000, -27283520113/40000000000), (356746738869/500000000000, 11148335597/15625000000)]

theorem seed_bounds (r : EightRoot) :
    Mem (seedIntervals 0) (eightSeedGram r).a ∧ Mem (seedIntervals 1) (eightSeedGram r).q ∧
    Mem (seedIntervals 2) (eightSeedGram r).h ∧ Mem (seedIntervals 3) (eightSeedGram r).t := by
  let g := eightSeedGram r
  have hone : Mem (1,1) (1:ℝ) := by norm_num [Mem]
  have ha : Mem (5008100173/31250000000, 160259206259/1000000000000) (g.a) := by
    convert gram_mem r 0 1 using 1 <;> rfl
  have hb : Mem (5008100173/31250000000, 160259206259/1000000000000) (g.b) := by
    convert gram_mem r 0 1 using 1 <;> rfl
  have hc : Mem (-129517795747/200000000000, -323794489367/500000000000) (g.c) := by
    convert gram_mem r 1 2 using 1 <;> rfl
  have n0 : Mem (25683012959/1000000000000, 25683013191/1000000000000) ((g.a)*(g.a)) :=
    RationalBounds.mul ha ha (by decide +kernel) (by decide +kernel)
  have n1 : Mem (974316986809/1000000000000, 974316987041/1000000000000) (((1:ℝ))-((g.a)*(g.a))) :=
    RationalBounds.sub hone n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (987074965141/1000000000000, 987074965259/1000000000000) (Real.sqrt (((1:ℝ))-((g.a)*(g.a)))) :=
    RationalBounds.sqrt n1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq : Mem (987074965141/1000000000000, 987074965259/1000000000000) (g.q) := by
    simpa only [SeedGram.q, pow_two] using n2
  have n3 : Mem (25683012959/1000000000000, 25683013191/1000000000000) ((g.a)*(g.b)) :=
    RationalBounds.mul ha hb (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-336635995963/500000000000, -673271991693/1000000000000) ((g.c)-((g.a)*(g.b))) :=
    RationalBounds.sub hc n3 (by decide +kernel) (by decide +kernel)
  have n5 : Mem (253273569687/250000000000, 101309427887/100000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-85261000393/125000000000, -27283520113/40000000000) (((g.c)-((g.a)*(g.b)))*(1/(g.q))) :=
    RationalBounds.mul n4 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-85261000393/125000000000, -27283520113/40000000000) (((g.c)-((g.a)*(g.b)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n6
  have hh : Mem (-85261000393/125000000000, -27283520113/40000000000) (g.h) := by
    simpa only [SeedGram.h] using n7
  have n8 : Mem (25683012959/1000000000000, 25683013191/1000000000000) ((g.b)*(g.b)) :=
    RationalBounds.mul hb hb (by decide +kernel) (by decide +kernel)
  have n9 : Mem (465244043597/1000000000000, 465244044033/1000000000000) ((g.h)*(g.h)) :=
    RationalBounds.mul hh hh (by decide +kernel) (by decide +kernel)
  have n10 : Mem (974316986809/1000000000000, 974316987041/1000000000000) (((1:ℝ))-((g.b)*(g.b))) :=
    RationalBounds.sub hone n8 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (63634117847/125000000000, 127268235861/250000000000) ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h))) :=
    RationalBounds.sub n10 n9 (by decide +kernel) (by decide +kernel)
  have n12 : Mem (356746738869/500000000000, 11148335597/15625000000) (Real.sqrt ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h)))) :=
    RationalBounds.sqrt n11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht : Mem (356746738869/500000000000, 11148335597/15625000000) (g.t) := by
    simpa only [SeedGram.t, pow_two] using n12
  exact ⟨ha, hq, hh, ht⟩

def pointLower : Matrix (Fin 8) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     16025920, 98707496, 0;
     16025920, -68208801, 71349347;
     64758897, 55092764, -52640978;
     64758897, -76120974, 3447102;
     64758897, -19371, 76198981;
     -64758898, 26749873, 71349347;
     -10359090, -63924992, -76198982]

def pointUpper : Matrix (Fin 8) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     16025921, 98707497, 0;
     16025921, -68208800, 71349348;
     64758898, 55092765, -52640977;
     64758898, -76120973, 3447103;
     64758898, -19369, 76198982;
     -64758897, 26749874, 71349349;
     -10359089, -63924991, -76198981]

def pointInterval (i : Fin 8) (k : Fin 3) : ℚ × ℚ :=
  ((pointLower i k : ℚ)/100000000, (pointUpper i k : ℚ)/100000000)

private theorem point0 (r : EightRoot) :
    Mem (pointInterval 0 0) (eightFrame r 0 0) ∧
    Mem (pointInterval 0 1) (eightFrame r 0 1) ∧
    Mem (pointInterval 0 2) (eightFrame r 0 2) := by
  rw [eightFrame_zero]
  norm_num [Mem, pointInterval, pointLower, pointUpper, vector3]

private theorem point1 (r : EightRoot) :
    Mem (pointInterval 1 0) (eightFrame r 1 0) ∧
    Mem (pointInterval 1 1) (eightFrame r 1 1) ∧
    Mem (pointInterval 1 2) (eightFrame r 1 2) := by
  let g := eightSeedGram r
  obtain ⟨ha, hq, hh, ht⟩ := seed_bounds r
  have hb : Mem (seedIntervals 0) g.b := ha
  rw [eightFrame_one]
  refine ⟨RationalBounds.weaken ha (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hq (by decide +kernel) (by decide +kernel), ?_⟩
  norm_num [Mem, pointInterval, pointLower, pointUpper, vector3]

private theorem point2 (r : EightRoot) :
    Mem (pointInterval 2 0) (eightFrame r 2 0) ∧
    Mem (pointInterval 2 1) (eightFrame r 2 1) ∧
    Mem (pointInterval 2 2) (eightFrame r 2 2) := by
  let g := eightSeedGram r
  obtain ⟨ha, hq, hh, ht⟩ := seed_bounds r
  have hb : Mem (seedIntervals 0) g.b := ha
  rw [eightFrame_two]
  exact ⟨RationalBounds.weaken hb (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hh (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken ht (by decide +kernel) (by decide +kernel)⟩

private theorem point3 (r : EightRoot) :
    Mem (pointInterval 3 0) (eightFrame r 3 0) ∧
    Mem (pointInterval 3 1) (eightFrame r 3 1) ∧
    Mem (pointInterval 3 2) (eightFrame r 3 2) := by
  let g := eightSeedGram r
  obtain ⟨ha, hq, hh, ht⟩ := seed_bounds r
  have hb : Mem (seedIntervals 0) g.b := ha
  have hx := gram_mem r 0 3
  have hg1 := gram_mem r 1 3
  have hg2 := gram_mem r 2 3
  have n0 : Mem (20756419049/200000000000, 20756419143/200000000000) ((g.a)*(gram8 r.val 0 3)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (543806883019/1000000000000, 54380688349/100000000000) ((gram8 r.val 1 3)-((g.a)*(gram8 r.val 0 3))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (253273569687/250000000000, 101309427887/100000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (55092764193/100000000000, 275463821237/500000000000) (((gram8 r.val 1 3)-((g.a)*(gram8 r.val 0 3)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (55092764193/100000000000, 275463821237/500000000000) (((gram8 r.val 1 3)-((g.a)*(gram8 r.val 0 3)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (20756419049/200000000000, 20756419143/200000000000) ((g.b)*(gram8 r.val 0 3)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-15027421489/20000000000, -751371073979/1000000000000) ((gram8 r.val 2 3)-((g.b)*(gram8 r.val 0 3))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-93945283883/250000000000, -75156226997/200000000000) ((g.h)*(((gram8 r.val 1 3)-((g.a)*(gram8 r.val 0 3)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-75117987893/200000000000, -375589938447/1000000000000) (((gram8 r.val 2 3)-((g.b)*(gram8 r.val 0 3)))-((g.h)*(((gram8 r.val 1 3)-((g.a)*(gram8 r.val 0 3)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1401554506863/1000000000000, 1401554507787/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-526409772737/1000000000000, -263204885481/500000000000) ((((gram8 r.val 2 3)-((g.b)*(gram8 r.val 0 3)))-((g.h)*(((gram8 r.val 1 3)-((g.a)*(gram8 r.val 0 3)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-526409772737/1000000000000, -263204885481/500000000000) ((((gram8 r.val 2 3)-((g.b)*(gram8 r.val 0 3)))-((g.h)*(((gram8 r.val 1 3)-((g.a)*(gram8 r.val 0 3)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [eightFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point4 (r : EightRoot) :
    Mem (pointInterval 4 0) (eightFrame r 4 0) ∧
    Mem (pointInterval 4 1) (eightFrame r 4 1) ∧
    Mem (pointInterval 4 2) (eightFrame r 4 2) := by
  let g := eightSeedGram r
  obtain ⟨ha, hq, hh, ht⟩ := seed_bounds r
  have hb : Mem (seedIntervals 0) g.b := ha
  have hx := gram_mem r 0 4
  have hg1 := gram_mem r 1 4
  have hg2 := gram_mem r 2 4
  have n0 : Mem (20756419049/200000000000, 20756419143/200000000000) ((g.a)*(gram8 r.val 0 4)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-15027421489/20000000000, -751371073979/1000000000000) ((gram8 r.val 1 4)-((g.a)*(gram8 r.val 0 4))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (253273569687/250000000000, 101309427887/100000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-380604868417/500000000000, -95151217033/125000000000) (((gram8 r.val 1 4)-((g.a)*(gram8 r.val 0 4)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-380604868417/500000000000, -95151217033/125000000000) (((gram8 r.val 1 4)-((g.a)*(gram8 r.val 0 4)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (20756419049/200000000000, 20756419143/200000000000) ((g.b)*(gram8 r.val 0 4)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (543806883019/1000000000000, 54380688349/100000000000) ((gram8 r.val 2 4)-((g.b)*(gram8 r.val 0 4))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (519212028739/1000000000000, 519212029371/1000000000000) ((g.h)*(((gram8 r.val 1 4)-((g.a)*(gram8 r.val 0 4)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (1537178353/62500000000, 24594854751/1000000000000) (((gram8 r.val 2 4)-((g.b)*(gram8 r.val 0 4)))-((g.h)*(((gram8 r.val 1 4)-((g.a)*(gram8 r.val 0 4)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1401554506863/1000000000000, 1401554507787/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (1378841119/40000000000, 6894205909/200000000000) ((((gram8 r.val 2 4)-((g.b)*(gram8 r.val 0 4)))-((g.h)*(((gram8 r.val 1 4)-((g.a)*(gram8 r.val 0 4)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (1378841119/40000000000, 6894205909/200000000000) ((((gram8 r.val 2 4)-((g.b)*(gram8 r.val 0 4)))-((g.h)*(((gram8 r.val 1 4)-((g.a)*(gram8 r.val 0 4)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [eightFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point5 (r : EightRoot) :
    Mem (pointInterval 5 0) (eightFrame r 5 0) ∧
    Mem (pointInterval 5 1) (eightFrame r 5 1) ∧
    Mem (pointInterval 5 2) (eightFrame r 5 2) := by
  let g := eightSeedGram r
  obtain ⟨ha, hq, hh, ht⟩ := seed_bounds r
  have hb : Mem (seedIntervals 0) g.b := ha
  have hx := gram_mem r 0 5
  have hg1 := gram_mem r 1 5
  have hg2 := gram_mem r 2 5
  have n0 : Mem (20756419049/200000000000, 20756419143/200000000000) ((g.a)*(gram8 r.val 0 5)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-95599029/500000000000, -191196077/1000000000000) ((gram8 r.val 1 5)-((g.a)*(gram8 r.val 0 5))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (253273569687/250000000000, 101309427887/100000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-193701659/1000000000000, -193699651/1000000000000) (((gram8 r.val 1 5)-((g.a)*(gram8 r.val 0 5)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-193701659/1000000000000, -193699651/1000000000000) (((gram8 r.val 1 5)-((g.a)*(gram8 r.val 0 5)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (20756419049/200000000000, 20756419143/200000000000) ((g.b)*(gram8 r.val 0 5)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (543806883019/1000000000000, 54380688349/100000000000) ((gram8 r.val 2 5)-((g.b)*(gram8 r.val 0 5))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (8257513/62500000000, 66060789/500000000000) ((g.h)*(((gram8 r.val 1 5)-((g.a)*(gram8 r.val 0 5)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (543674761441/1000000000000, 271837381641/500000000000) (((gram8 r.val 2 5)-((g.b)*(gram8 r.val 0 5)))-((g.h)*(((gram8 r.val 1 5)-((g.a)*(gram8 r.val 0 5)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1401554506863/1000000000000, 1401554507787/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (152397962433/200000000000, 47624363453/62500000000) ((((gram8 r.val 2 5)-((g.b)*(gram8 r.val 0 5)))-((g.h)*(((gram8 r.val 1 5)-((g.a)*(gram8 r.val 0 5)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (152397962433/200000000000, 47624363453/62500000000) ((((gram8 r.val 2 5)-((g.b)*(gram8 r.val 0 5)))-((g.h)*(((gram8 r.val 1 5)-((g.a)*(gram8 r.val 0 5)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [eightFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point6 (r : EightRoot) :
    Mem (pointInterval 6 0) (eightFrame r 6 0) ∧
    Mem (pointInterval 6 1) (eightFrame r 6 1) ∧
    Mem (pointInterval 6 2) (eightFrame r 6 2) := by
  let g := eightSeedGram r
  obtain ⟨ha, hq, hh, ht⟩ := seed_bounds r
  have hb : Mem (seedIntervals 0) g.b := ha
  have hx := gram_mem r 0 6
  have hg1 := gram_mem r 1 6
  have hg2 := gram_mem r 2 6
  have n0 : Mem (-20756419143/200000000000, -20756419049/200000000000) ((g.a)*(gram8 r.val 0 6)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (264041300781/1000000000000, 132020650987/500000000000) ((gram8 r.val 1 6)-((g.a)*(gram8 r.val 0 6))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (253273569687/250000000000, 101309427887/100000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (133749365587/500000000000, 2089833847/7812500000) (((gram8 r.val 1 6)-((g.a)*(gram8 r.val 0 6)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (133749365587/500000000000, 2089833847/7812500000) (((gram8 r.val 1 6)-((g.a)*(gram8 r.val 0 6)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (-20756419143/200000000000, -20756419049/200000000000) ((g.b)*(gram8 r.val 0 6)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (326615267319/1000000000000, 326615268269/1000000000000) ((gram8 r.val 2 6)-((g.b)*(gram8 r.val 0 6))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-91228838119/500000000000, -22807209413/125000000000) ((g.h)*(((gram8 r.val 1 6)-((g.a)*(gram8 r.val 0 6)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (509072942623/1000000000000, 509072944507/1000000000000) (((gram8 r.val 2 6)-((g.b)*(gram8 r.val 0 6)))-((g.h)*(((gram8 r.val 1 6)-((g.a)*(gram8 r.val 0 6)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1401554506863/1000000000000, 1401554507787/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (142698695411/200000000000, 713493480167/1000000000000) ((((gram8 r.val 2 6)-((g.b)*(gram8 r.val 0 6)))-((g.h)*(((gram8 r.val 1 6)-((g.a)*(gram8 r.val 0 6)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (142698695411/200000000000, 713493480167/1000000000000) ((((gram8 r.val 2 6)-((g.b)*(gram8 r.val 0 6)))-((g.h)*(((gram8 r.val 1 6)-((g.a)*(gram8 r.val 0 6)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [eightFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point7 (r : EightRoot) :
    Mem (pointInterval 7 0) (eightFrame r 7 0) ∧
    Mem (pointInterval 7 1) (eightFrame r 7 1) ∧
    Mem (pointInterval 7 2) (eightFrame r 7 2) := by
  let g := eightSeedGram r
  obtain ⟨ha, hq, hh, ht⟩ := seed_bounds r
  have hb : Mem (seedIntervals 0) g.b := ha
  have hx := gram_mem r 0 7
  have hg1 := gram_mem r 1 7
  have hg2 := gram_mem r 2 7
  have n0 : Mem (-16601395277/1000000000000, -16601394959/1000000000000) ((g.a)*(gram8 r.val 0 7)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-19718361993/31250000000, -630987583457/1000000000000) ((gram8 r.val 1 7)-((g.a)*(gram8 r.val 0 7))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (253273569687/250000000000, 101309427887/100000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-319624955581/500000000000, -639249910761/1000000000000) (((gram8 r.val 1 7)-((g.a)*(gram8 r.val 0 7)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-319624955581/500000000000, -639249910761/1000000000000) (((gram8 r.val 1 7)-((g.a)*(gram8 r.val 0 7)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (-16601395277/1000000000000, -16601394959/1000000000000) ((g.b)*(gram8 r.val 0 7)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-107650068047/1000000000000, -53825033851/500000000000) ((gram8 r.val 2 7)-((g.b)*(gram8 r.val 0 7))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (436024694937/1000000000000, 87204939083/200000000000) ((g.h)*(((gram8 r.val 1 7)-((g.a)*(gram8 r.val 0 7)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-271837381731/500000000000, -543674762639/1000000000000) (((gram8 r.val 2 7)-((g.b)*(gram8 r.val 0 7)))-((g.h)*(((gram8 r.val 1 7)-((g.a)*(gram8 r.val 0 7)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1401554506863/1000000000000, 1401554507787/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-761989815501/1000000000000, -190497453461/250000000000) ((((gram8 r.val 2 7)-((g.b)*(gram8 r.val 0 7)))-((g.h)*(((gram8 r.val 1 7)-((g.a)*(gram8 r.val 0 7)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-761989815501/1000000000000, -190497453461/250000000000) ((((gram8 r.val 2 7)-((g.b)*(gram8 r.val 0 7)))-((g.h)*(((gram8 r.val 1 7)-((g.a)*(gram8 r.val 0 7)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [eightFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

theorem point_mem (r : EightRoot) (i : Fin 8) (k : Fin 3) :
    Mem (pointInterval i k) (eightFrame r i k) := by
  fin_cases i
  · fin_cases k
    · exact (point0 r).1
    · exact (point0 r).2.1
    · exact (point0 r).2.2
  · fin_cases k
    · exact (point1 r).1
    · exact (point1 r).2.1
    · exact (point1 r).2.2
  · fin_cases k
    · exact (point2 r).1
    · exact (point2 r).2.1
    · exact (point2 r).2.2
  · fin_cases k
    · exact (point3 r).1
    · exact (point3 r).2.1
    · exact (point3 r).2.2
  · fin_cases k
    · exact (point4 r).1
    · exact (point4 r).2.1
    · exact (point4 r).2.2
  · fin_cases k
    · exact (point5 r).1
    · exact (point5 r).2.1
    · exact (point5 r).2.2
  · fin_cases k
    · exact (point6 r).1
    · exact (point6 r).2.1
    · exact (point6 r).2.2
  · fin_cases k
    · exact (point7 r).1
    · exact (point7 r).2.1
    · exact (point7 r).2.2

end LinePackings.EightFrameBounds
