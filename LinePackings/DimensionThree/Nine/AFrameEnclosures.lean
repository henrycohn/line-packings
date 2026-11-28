module

public import LinePackings.DimensionThree.Nine.Frames
public import LinePackings.DimensionThree.Nine.GramData
public import LinePackings.Arithmetic.RationalBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Actual coordinate enclosures for nine-line form A
All outward comparisons are proved in Lean.
-/

@[expose] public section
namespace LinePackings.NineAFrameBounds
open PolynomialCertificate RationalBounds

def gramLower : Matrix (Fin 3) (Fin 9) ℚ :=
  !![1, -334681159641/500000000000, -73573805521/1000000000000, -334681159641/500000000000, 36786902757/500000000000, 669362319281/1000000000000, -334681159641/500000000000, -334681159641/500000000000, -73573805521/1000000000000;
     -334681159641/500000000000, 1, 669362319281/1000000000000, 669362319281/1000000000000, 36786902757/500000000000, -334681159641/500000000000, 36786902757/500000000000, 36786902757/500000000000, -334681159641/500000000000;
     -73573805521/1000000000000, 669362319281/1000000000000, 1, 669362319281/1000000000000, 669362319281/1000000000000, 36786902757/500000000000, -334681159641/500000000000, -73573805521/1000000000000, -334681159641/500000000000]

def gramUpper : Matrix (Fin 3) (Fin 9) ℚ :=
  !![1, -669362319281/1000000000000, -36786902757/500000000000, -669362319281/1000000000000, 73573805521/1000000000000, 334681159641/500000000000, -669362319281/1000000000000, -669362319281/1000000000000, -36786902757/500000000000;
     -669362319281/1000000000000, 1, 334681159641/500000000000, 334681159641/500000000000, 73573805521/1000000000000, -669362319281/1000000000000, 73573805521/1000000000000, 73573805521/1000000000000, -669362319281/1000000000000;
     -36786902757/500000000000, 334681159641/500000000000, 1, 334681159641/500000000000, 334681159641/500000000000, 73573805521/1000000000000, -669362319281/1000000000000, -36786902757/500000000000, -669362319281/1000000000000]

private theorem gram_lower_check (i : Fin 3) (j : Fin 9) :
    gramLower i j ≤ (interval (NinePolynomialData.gramCoefficients false (nineSeedIndex i) j) (669362319281/1000000000000) (334681159641/500000000000)).1 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem gram_upper_check (i : Fin 3) (j : Fin 9) :
    (interval (NinePolynomialData.gramCoefficients false (nineSeedIndex i) j) (669362319281/1000000000000) (334681159641/500000000000)).2 ≤ gramUpper i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem gram_mem (r : NineRoot) (i : Fin 3) (j : Fin 9) :
    Mem (gramLower i j,gramUpper i j) (nineGram false r.val (nineSeedIndex i) j) := by
  rw [nineGram_eq_value]
  have h := value_mem_interval (NinePolynomialData.gramCoefficients false (nineSeedIndex i) j)
    (669362319281/1000000000000) (334681159641/500000000000) r.val (by norm_num)
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [(root9_narrow r.property).1])
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [(root9_narrow r.property).2])
  exact ⟨(Rat.cast_le.mpr (gram_lower_check i j)).trans h.1,
    h.2.trans (Rat.cast_le.mpr (gram_upper_check i j))⟩

def seedIntervals : Fin 5 → ℚ × ℚ := ![(-334681159641/500000000000, -669362319281/1000000000000), (-73573805521/1000000000000, -36786902757/500000000000), (371468062397/500000000000, 742936124797/1000000000000), (52167572477/62500000000, 417340579823/500000000000), (272898450377/500000000000, 545796900779/1000000000000)]

theorem seed_bounds (r : NineRoot) :
    Mem (seedIntervals 0) (nineSeedGram false r).a ∧ Mem (seedIntervals 1) (nineSeedGram false r).b ∧
    Mem (seedIntervals 2) (nineSeedGram false r).q ∧ Mem (seedIntervals 3) (nineSeedGram false r).h ∧
    Mem (seedIntervals 4) (nineSeedGram false r).t := by
  let g := nineSeedGram false r
  have hone : Mem (1,1) (1:ℝ) := by norm_num [Mem]
  have ha : Mem (-334681159641/500000000000, -669362319281/1000000000000) (g.a) := by
    convert gram_mem r 0 1 using 1 <;> rfl
  have hb : Mem (-73573805521/1000000000000, -36786902757/500000000000) (g.b) := by
    convert gram_mem r 0 2 using 1 <;> rfl
  have hc : Mem (669362319281/1000000000000, 334681159641/500000000000) (g.c) := by
    convert gram_mem r 1 2 using 1 <;> rfl
  have n0 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.a)*(g.a)) :=
    RationalBounds.mul ha ha (by decide +kernel) (by decide +kernel)
  have n1 : Mem (22078163421/40000000000, 551954085527/1000000000000) (((1:ℝ))-((g.a)*(g.a))) :=
    RationalBounds.sub hone n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (371468062397/500000000000, 742936124797/1000000000000) (Real.sqrt (((1:ℝ))-((g.a)*(g.a)))) :=
    RationalBounds.sqrt n1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq : Mem (371468062397/500000000000, 742936124797/1000000000000) (g.q) := by
    simpa only [SeedGram.q, pow_two] using n2
  have n3 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.a)*(g.b)) :=
    RationalBounds.mul ha hb (by decide +kernel) (by decide +kernel)
  have n4 : Mem (620114786179/1000000000000, 124022957237/200000000000) ((g.c)-((g.a)*(g.b))) :=
    RationalBounds.sub hc n3 (by decide +kernel) (by decide +kernel)
  have n5 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n6 : Mem (52167572477/62500000000, 417340579823/500000000000) (((g.c)-((g.a)*(g.b)))*(1/(g.q))) :=
    RationalBounds.mul n4 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (52167572477/62500000000, 417340579823/500000000000) (((g.c)-((g.a)*(g.b)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n6
  have hh : Mem (52167572477/62500000000, 417340579823/500000000000) (g.h) := by
    simpa only [SeedGram.h] using n7
  have n8 : Mem (5413104857/1000000000000, 5413104859/1000000000000) ((g.b)*(g.b)) :=
    RationalBounds.mul hb hb (by decide +kernel) (by decide +kernel)
  have n9 : Mem (174173159561/250000000000, 174173159567/250000000000) ((g.h)*(g.h)) :=
    RationalBounds.mul hh hh (by decide +kernel) (by decide +kernel)
  have n10 : Mem (994586895141/1000000000000, 994586895143/1000000000000) (((1:ℝ))-((g.b)*(g.b))) :=
    RationalBounds.sub hone n8 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (297894256873/1000000000000, 297894256899/1000000000000) ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h))) :=
    RationalBounds.sub n10 n9 (by decide +kernel) (by decide +kernel)
  have n12 : Mem (272898450377/500000000000, 545796900779/1000000000000) (Real.sqrt ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h)))) :=
    RationalBounds.sqrt n11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht : Mem (272898450377/500000000000, 545796900779/1000000000000) (g.t) := by
    simpa only [SeedGram.t, pow_two] using n12
  exact ⟨ha,hb,hq,hh,ht⟩

def pointLower : Matrix (Fin 9) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     -66936232, 74293612, 0;
     -7357381, 83468115, 54579690;
     -66936232, 29789425, 68059760;
     7357380, 16531884, 98349203;
     66936231, -29789426, 68059760;
     -66936232, -50404348, -54579691;
     -66936232, -50404348, 54579690;
     -7357381, -96725658, 24290247]

def pointUpper : Matrix (Fin 9) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     -66936231, 74293613, 0;
     -7357380, 83468116, 54579691;
     -66936231, 29789426, 68059761;
     7357381, 16531885, 98349204;
     66936232, -29789425, 68059761;
     -66936231, -50404347, -54579690;
     -66936231, -50404347, 54579691;
     -7357380, -96725657, 24290248]

def pointInterval (i : Fin 9) (k : Fin 3) : ℚ × ℚ :=
  ((pointLower i k : ℚ)/100000000,(pointUpper i k : ℚ)/100000000)

private theorem point0 (r : NineRoot) :
    Mem (pointInterval 0 0) (nineFrame false r 0 0) ∧
    Mem (pointInterval 0 1) (nineFrame false r 0 1) ∧
    Mem (pointInterval 0 2) (nineFrame false r 0 2) := by
  rw [nineFrame_zero]
  norm_num [Mem,pointInterval,pointLower,pointUpper,vector3]

private theorem point1 (r : NineRoot) :
    Mem (pointInterval 1 0) (nineFrame false r 1 0) ∧
    Mem (pointInterval 1 1) (nineFrame false r 1 1) ∧
    Mem (pointInterval 1 2) (nineFrame false r 1 2) := by
  let g := nineSeedGram false r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  rw [nineFrame_one]
  refine ⟨RationalBounds.weaken ha (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hq (by decide +kernel) (by decide +kernel), ?_⟩
  norm_num [Mem,pointInterval,pointLower,pointUpper,vector3]

private theorem point2 (r : NineRoot) :
    Mem (pointInterval 2 0) (nineFrame false r 2 0) ∧
    Mem (pointInterval 2 1) (nineFrame false r 2 1) ∧
    Mem (pointInterval 2 2) (nineFrame false r 2 2) := by
  let g := nineSeedGram false r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  rw [nineFrame_two]
  exact ⟨RationalBounds.weaken hb (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hh (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken ht (by decide +kernel) (by decide +kernel)⟩

private theorem point3 (r : NineRoot) :
    Mem (pointInterval 3 0) (nineFrame false r 3 0) ∧
    Mem (pointInterval 3 1) (nineFrame false r 3 1) ∧
    Mem (pointInterval 3 2) (nineFrame false r 3 2) := by
  let g := nineSeedGram false r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 3
  have hg1 := gram_mem r 1 3
  have hg2 := gram_mem r 2 3
  have n0 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.a)*(nineGram false r.val 0 3)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (110658202403/500000000000, 221316404809/1000000000000) ((nineGram false r.val 1 3)-((g.a)*(nineGram false r.val 0 3))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (3723678211/12500000000, 148947128443/500000000000) (((nineGram false r.val 1 3)-((g.a)*(nineGram false r.val 0 3)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (3723678211/12500000000, 148947128443/500000000000) (((nineGram false r.val 1 3)-((g.a)*(nineGram false r.val 0 3)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.b)*(nineGram false r.val 0 3)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (620114786179/1000000000000, 124022957237/200000000000) ((nineGram false r.val 2 3)-((g.b)*(nineGram false r.val 0 3))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (12432336189/50000000000, 24864672379/100000000000) ((g.h)*(((nineGram false r.val 1 3)-((g.a)*(nineGram false r.val 0 3)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (371468062389/1000000000000, 74293612481/200000000000) (((nineGram false r.val 2 3)-((g.b)*(nineGram false r.val 0 3)))-((g.h)*(((nineGram false r.val 1 3)-((g.a)*(nineGram false r.val 0 3)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (183218336083/100000000000, 366436672183/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (170149400747/250000000000, 13611952061/20000000000) ((((nineGram false r.val 2 3)-((g.b)*(nineGram false r.val 0 3)))-((g.h)*(((nineGram false r.val 1 3)-((g.a)*(nineGram false r.val 0 3)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (170149400747/250000000000, 13611952061/20000000000) ((((nineGram false r.val 2 3)-((g.b)*(nineGram false r.val 0 3)))-((g.h)*(((nineGram false r.val 1 3)-((g.a)*(nineGram false r.val 0 3)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point4 (r : NineRoot) :
    Mem (pointInterval 4 0) (nineFrame false r 4 0) ∧
    Mem (pointInterval 4 1) (nineFrame false r 4 1) ∧
    Mem (pointInterval 4 2) (nineFrame false r 4 2) := by
  let g := nineSeedGram false r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 4
  have hg1 := gram_mem r 1 4
  have hg2 := gram_mem r 2 4
  have n0 : Mem (-24623766551/500000000000, -49247533097/1000000000000) ((g.a)*(nineGram false r.val 0 4)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (122821338611/1000000000000, 122821338623/1000000000000) ((nineGram false r.val 1 4)-((g.a)*(nineGram false r.val 0 4))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (165318840357/1000000000000, 1322550723/8000000000) (((nineGram false r.val 1 4)-((g.a)*(nineGram false r.val 0 4)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (165318840357/1000000000000, 1322550723/8000000000) (((nineGram false r.val 1 4)-((g.a)*(nineGram false r.val 0 4)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (-5413104859/1000000000000, -5413104857/1000000000000) ((g.b)*(nineGram false r.val 0 4)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (337387712069/500000000000, 674775424141/1000000000000) ((nineGram false r.val 2 4)-((g.b)*(nineGram false r.val 0 4))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (68994260689/500000000000, 34497130349/250000000000) ((g.h)*(((nineGram false r.val 1 4)-((g.a)*(nineGram false r.val 0 4)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (268393451371/500000000000, 536786902763/1000000000000) (((nineGram false r.val 2 4)-((g.b)*(nineGram false r.val 0 4)))-((g.h)*(((nineGram false r.val 1 4)-((g.a)*(nineGram false r.val 0 4)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (183218336083/100000000000, 366436672183/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (196698406303/200000000000, 2458730079/2500000000) ((((nineGram false r.val 2 4)-((g.b)*(nineGram false r.val 0 4)))-((g.h)*(((nineGram false r.val 1 4)-((g.a)*(nineGram false r.val 0 4)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (196698406303/200000000000, 2458730079/2500000000) ((((nineGram false r.val 2 4)-((g.b)*(nineGram false r.val 0 4)))-((g.h)*(((nineGram false r.val 1 4)-((g.a)*(nineGram false r.val 0 4)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point5 (r : NineRoot) :
    Mem (pointInterval 5 0) (nineFrame false r 5 0) ∧
    Mem (pointInterval 5 1) (nineFrame false r 5 1) ∧
    Mem (pointInterval 5 2) (nineFrame false r 5 2) := by
  let g := nineSeedGram false r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 5
  have hg1 := gram_mem r 1 5
  have hg2 := gram_mem r 2 5
  have n0 : Mem (-17921836579/40000000000, -448045914473/1000000000000) ((g.a)*(nineGram false r.val 0 5)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-221316404809/1000000000000, -110658202403/500000000000) ((nineGram false r.val 1 5)-((g.a)*(nineGram false r.val 0 5))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-148947128443/500000000000, -3723678211/12500000000) (((nineGram false r.val 1 5)-((g.a)*(nineGram false r.val 0 5)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-148947128443/500000000000, -3723678211/12500000000) (((nineGram false r.val 1 5)-((g.a)*(nineGram false r.val 0 5)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (-24623766551/500000000000, -49247533097/1000000000000) ((g.b)*(nineGram false r.val 0 5)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (122821338611/1000000000000, 122821338623/1000000000000) ((nineGram false r.val 2 5)-((g.b)*(nineGram false r.val 0 5))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-24864672379/100000000000, -12432336189/50000000000) ((g.h)*(((nineGram false r.val 1 5)-((g.a)*(nineGram false r.val 0 5)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (371468062391/1000000000000, 371468062413/1000000000000) (((nineGram false r.val 2 5)-((g.b)*(nineGram false r.val 0 5)))-((g.h)*(((nineGram false r.val 1 5)-((g.a)*(nineGram false r.val 0 5)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (183218336083/100000000000, 366436672183/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (42537350187/62500000000, 136119520613/200000000000) ((((nineGram false r.val 2 5)-((g.b)*(nineGram false r.val 0 5)))-((g.h)*(((nineGram false r.val 1 5)-((g.a)*(nineGram false r.val 0 5)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (42537350187/62500000000, 136119520613/200000000000) ((((nineGram false r.val 2 5)-((g.b)*(nineGram false r.val 0 5)))-((g.h)*(((nineGram false r.val 1 5)-((g.a)*(nineGram false r.val 0 5)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point6 (r : NineRoot) :
    Mem (pointInterval 6 0) (nineFrame false r 6 0) ∧
    Mem (pointInterval 6 1) (nineFrame false r 6 1) ∧
    Mem (pointInterval 6 2) (nineFrame false r 6 2) := by
  let g := nineSeedGram false r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 6
  have hg1 := gram_mem r 1 6
  have hg2 := gram_mem r 2 6
  have n0 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.a)*(nineGram false r.val 0 6)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-374472108961/1000000000000, -46809013619/125000000000) ((nineGram false r.val 1 6)-((g.a)*(nineGram false r.val 0 6))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-504043478927/1000000000000, -504043478911/1000000000000) (((nineGram false r.val 1 6)-((g.a)*(nineGram false r.val 0 6)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-504043478927/1000000000000, -504043478911/1000000000000) (((nineGram false r.val 1 6)-((g.a)*(nineGram false r.val 0 6)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.b)*(nineGram false r.val 0 6)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-22456557887/31250000000, -359304926189/500000000000) ((nineGram false r.val 2 6)-((g.b)*(nineGram false r.val 0 6))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-420715595503/1000000000000, -210357797741/500000000000) ((g.h)*(((nineGram false r.val 1 6)-((g.a)*(nineGram false r.val 0 6)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-148947128451/500000000000, -476630811/1600000000) (((nineGram false r.val 2 6)-((g.b)*(nineGram false r.val 0 6)))-((g.h)*(((nineGram false r.val 1 6)-((g.a)*(nineGram false r.val 0 6)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (183218336083/100000000000, 366436672183/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-68224612601/125000000000, -545796900733/1000000000000) ((((nineGram false r.val 2 6)-((g.b)*(nineGram false r.val 0 6)))-((g.h)*(((nineGram false r.val 1 6)-((g.a)*(nineGram false r.val 0 6)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-68224612601/125000000000, -545796900733/1000000000000) ((((nineGram false r.val 2 6)-((g.b)*(nineGram false r.val 0 6)))-((g.h)*(((nineGram false r.val 1 6)-((g.a)*(nineGram false r.val 0 6)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point7 (r : NineRoot) :
    Mem (pointInterval 7 0) (nineFrame false r 7 0) ∧
    Mem (pointInterval 7 1) (nineFrame false r 7 1) ∧
    Mem (pointInterval 7 2) (nineFrame false r 7 2) := by
  let g := nineSeedGram false r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 7
  have hg1 := gram_mem r 1 7
  have hg2 := gram_mem r 2 7
  have n0 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.a)*(nineGram false r.val 0 7)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-374472108961/1000000000000, -46809013619/125000000000) ((nineGram false r.val 1 7)-((g.a)*(nineGram false r.val 0 7))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-504043478927/1000000000000, -504043478911/1000000000000) (((nineGram false r.val 1 7)-((g.a)*(nineGram false r.val 0 7)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-504043478927/1000000000000, -504043478911/1000000000000) (((nineGram false r.val 1 7)-((g.a)*(nineGram false r.val 0 7)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.b)*(nineGram false r.val 0 7)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-122821338623/1000000000000, -122821338611/1000000000000) ((nineGram false r.val 2 7)-((g.b)*(nineGram false r.val 0 7))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-420715595503/1000000000000, -210357797741/500000000000) ((g.h)*(((nineGram false r.val 1 7)-((g.a)*(nineGram false r.val 0 7)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (297894256859/1000000000000, 74473564223/250000000000) (((nineGram false r.val 2 7)-((g.b)*(nineGram false r.val 0 7)))-((g.h)*(((nineGram false r.val 1 7)-((g.a)*(nineGram false r.val 0 7)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (183218336083/100000000000, 366436672183/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (545796900703/1000000000000, 54579690079/100000000000) ((((nineGram false r.val 2 7)-((g.b)*(nineGram false r.val 0 7)))-((g.h)*(((nineGram false r.val 1 7)-((g.a)*(nineGram false r.val 0 7)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (545796900703/1000000000000, 54579690079/100000000000) ((((nineGram false r.val 2 7)-((g.b)*(nineGram false r.val 0 7)))-((g.h)*(((nineGram false r.val 1 7)-((g.a)*(nineGram false r.val 0 7)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point8 (r : NineRoot) :
    Mem (pointInterval 8 0) (nineFrame false r 8 0) ∧
    Mem (pointInterval 8 1) (nineFrame false r 8 1) ∧
    Mem (pointInterval 8 2) (nineFrame false r 8 2) := by
  let g := nineSeedGram false r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 8
  have hg1 := gram_mem r 1 8
  have hg2 := gram_mem r 2 8
  have n0 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.a)*(nineGram false r.val 0 8)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-22456557887/31250000000, -359304926189/500000000000) ((nineGram false r.val 1 8)-((g.a)*(nineGram false r.val 0 8))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-38690263047/40000000000, -967256576161/1000000000000) (((nineGram false r.val 1 8)-((g.a)*(nineGram false r.val 0 8)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-38690263047/40000000000, -967256576161/1000000000000) (((nineGram false r.val 1 8)-((g.a)*(nineGram false r.val 0 8)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (5413104857/1000000000000, 5413104859/1000000000000) ((g.b)*(nineGram false r.val 0 8)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-674775424141/1000000000000, -337387712069/500000000000) ((nineGram false r.val 2 8)-((g.b)*(nineGram false r.val 0 8))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-807350840677/1000000000000, -807350840651/1000000000000) ((g.h)*(((nineGram false r.val 1 8)-((g.a)*(nineGram false r.val 0 8)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (13257541651/100000000000, 132575416539/1000000000000) (((nineGram false r.val 2 8)-((g.b)*(nineGram false r.val 0 8)))-((g.h)*(((nineGram false r.val 1 8)-((g.a)*(nineGram false r.val 0 8)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (183218336083/100000000000, 366436672183/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (30362809023/125000000000, 971609889/4000000000) ((((nineGram false r.val 2 8)-((g.b)*(nineGram false r.val 0 8)))-((g.h)*(((nineGram false r.val 1 8)-((g.a)*(nineGram false r.val 0 8)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (30362809023/125000000000, 971609889/4000000000) ((((nineGram false r.val 2 8)-((g.b)*(nineGram false r.val 0 8)))-((g.h)*(((nineGram false r.val 1 8)-((g.a)*(nineGram false r.val 0 8)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

theorem point_mem (r : NineRoot) (i : Fin 9) (k : Fin 3) :
    Mem (pointInterval i k) (nineFrame false r i k) := by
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
  · fin_cases k
    · exact (point8 r).1
    · exact (point8 r).2.1
    · exact (point8 r).2.2

end LinePackings.NineAFrameBounds
