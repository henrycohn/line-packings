module

public import LinePackings.DimensionThree.Nine.Frames
public import LinePackings.DimensionThree.Nine.GramData
public import LinePackings.Arithmetic.RationalBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Actual coordinate enclosures for nine-line form B
All outward comparisons are proved in Lean.
-/

@[expose] public section
namespace LinePackings.NineBFrameBounds
open PolynomialCertificate RationalBounds

def gramLower : Matrix (Fin 3) (Fin 9) ℚ :=
  !![1, 669362319281/1000000000000, 669362319281/1000000000000, 669362319281/1000000000000, 36786902757/500000000000, 404211486233/1000000000000, 36786902757/500000000000, 404211486233/1000000000000, 404211486233/1000000000000;
     669362319281/1000000000000, 1, 36786902757/500000000000, 669362319281/1000000000000, 669362319281/1000000000000, 669362319281/1000000000000, -73573805521/1000000000000, -404211486239/1000000000000, -73573805521/1000000000000;
     669362319281/1000000000000, 36786902757/500000000000, 1, -73573805521/1000000000000, -334681159641/500000000000, 404211486233/1000000000000, 669362319281/1000000000000, 669362319281/1000000000000, 36786902757/500000000000]

def gramUpper : Matrix (Fin 3) (Fin 9) ℚ :=
  !![1, 334681159641/500000000000, 334681159641/500000000000, 334681159641/500000000000, 73573805521/1000000000000, 404211486239/1000000000000, 73573805521/1000000000000, 404211486239/1000000000000, 404211486239/1000000000000;
     334681159641/500000000000, 1, 73573805521/1000000000000, 334681159641/500000000000, 334681159641/500000000000, 334681159641/500000000000, -36786902757/500000000000, -404211486233/1000000000000, -36786902757/500000000000;
     334681159641/500000000000, 73573805521/1000000000000, 1, -36786902757/500000000000, -669362319281/1000000000000, 404211486239/1000000000000, 334681159641/500000000000, 334681159641/500000000000, 73573805521/1000000000000]

private theorem gram_lower_check (i : Fin 3) (j : Fin 9) :
    gramLower i j ≤ (interval (NinePolynomialData.gramCoefficients true (nineSeedIndex i) j) (669362319281/1000000000000) (334681159641/500000000000)).1 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem gram_upper_check (i : Fin 3) (j : Fin 9) :
    (interval (NinePolynomialData.gramCoefficients true (nineSeedIndex i) j) (669362319281/1000000000000) (334681159641/500000000000)).2 ≤ gramUpper i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem gram_mem (r : NineRoot) (i : Fin 3) (j : Fin 9) :
    Mem (gramLower i j,gramUpper i j) (nineGram true r.val (nineSeedIndex i) j) := by
  rw [nineGram_eq_value]
  have h := value_mem_interval (NinePolynomialData.gramCoefficients true (nineSeedIndex i) j)
    (669362319281/1000000000000) (334681159641/500000000000) r.val (by norm_num)
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [(root9_narrow r.property).1])
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [(root9_narrow r.property).2])
  exact ⟨(Rat.cast_le.mpr (gram_lower_check i j)).trans h.1,
    h.2.trans (Rat.cast_le.mpr (gram_upper_check i j))⟩

def seedIntervals : Fin 5 → ℚ × ℚ := ![(669362319281/1000000000000, 334681159641/500000000000), (669362319281/1000000000000, 334681159641/500000000000), (371468062397/500000000000, 742936124797/1000000000000), (-504043478927/1000000000000, -504043478911/1000000000000), (545796900757/1000000000000, 21831876031/40000000000)]

theorem seed_bounds (r : NineRoot) :
    Mem (seedIntervals 0) (nineSeedGram true r).a ∧ Mem (seedIntervals 1) (nineSeedGram true r).b ∧
    Mem (seedIntervals 2) (nineSeedGram true r).q ∧ Mem (seedIntervals 3) (nineSeedGram true r).h ∧
    Mem (seedIntervals 4) (nineSeedGram true r).t := by
  let g := nineSeedGram true r
  have hone : Mem (1,1) (1:ℝ) := by norm_num [Mem]
  have ha : Mem (669362319281/1000000000000, 334681159641/500000000000) (g.a) := by
    convert gram_mem r 0 1 using 1 <;> rfl
  have hb : Mem (669362319281/1000000000000, 334681159641/500000000000) (g.b) := by
    convert gram_mem r 0 2 using 1 <;> rfl
  have hc : Mem (36786902757/500000000000, 73573805521/1000000000000) (g.c) := by
    convert gram_mem r 1 2 using 1 <;> rfl
  have n0 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.a)*(g.a)) :=
    RationalBounds.mul ha ha (by decide +kernel) (by decide +kernel)
  have n1 : Mem (22078163421/40000000000, 551954085527/1000000000000) (((1:ℝ))-((g.a)*(g.a))) :=
    RationalBounds.sub hone n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (371468062397/500000000000, 742936124797/1000000000000) (Real.sqrt (((1:ℝ))-((g.a)*(g.a)))) :=
    RationalBounds.sqrt n1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq : Mem (371468062397/500000000000, 742936124797/1000000000000) (g.q) := by
    simpa only [SeedGram.q, pow_two] using n2
  have n3 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.a)*(g.b)) :=
    RationalBounds.mul ha hb (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-374472108961/1000000000000, -46809013619/125000000000) ((g.c)-((g.a)*(g.b))) :=
    RationalBounds.sub hc n3 (by decide +kernel) (by decide +kernel)
  have n5 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-504043478927/1000000000000, -504043478911/1000000000000) (((g.c)-((g.a)*(g.b)))*(1/(g.q))) :=
    RationalBounds.mul n4 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-504043478927/1000000000000, -504043478911/1000000000000) (((g.c)-((g.a)*(g.b)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n6
  have hh : Mem (-504043478927/1000000000000, -504043478911/1000000000000) (g.h) := by
    simpa only [SeedGram.h] using n7
  have n8 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.b)*(g.b)) :=
    RationalBounds.mul hb hb (by decide +kernel) (by decide +kernel)
  have n9 : Mem (31757478579/125000000000, 254059828649/1000000000000) ((g.h)*(g.h)) :=
    RationalBounds.mul hh hh (by decide +kernel) (by decide +kernel)
  have n10 : Mem (22078163421/40000000000, 551954085527/1000000000000) (((1:ℝ))-((g.b)*(g.b))) :=
    RationalBounds.sub hone n8 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (74473564219/250000000000, 59578851379/200000000000) ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h))) :=
    RationalBounds.sub n10 n9 (by decide +kernel) (by decide +kernel)
  have n12 : Mem (545796900757/1000000000000, 21831876031/40000000000) (Real.sqrt ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h)))) :=
    RationalBounds.sqrt n11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht : Mem (545796900757/1000000000000, 21831876031/40000000000) (g.t) := by
    simpa only [SeedGram.t, pow_two] using n12
  exact ⟨ha,hb,hq,hh,ht⟩

def pointLower : Matrix (Fin 9) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     66936231, 74293612, 0;
     66936231, -50404348, 54579690;
     66936231, 29789425, -68059761;
     7357380, 83468115, -54579691;
     40421148, 53678690, 74058955;
     7357380, -16531885, 98349203;
     40421148, -90825497, -10810177;
     40421148, -46321310, -78869938]

def pointUpper : Matrix (Fin 9) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     66936232, 74293613, 0;
     66936232, -50404347, 54579691;
     66936232, 29789426, -68059760;
     7357381, 83468116, -54579690;
     40421149, 53678691, 74058956;
     7357381, -16531884, 98349204;
     40421149, -90825496, -10810176;
     40421149, -46321309, -78869937]

def pointInterval (i : Fin 9) (k : Fin 3) : ℚ × ℚ :=
  ((pointLower i k : ℚ)/100000000,(pointUpper i k : ℚ)/100000000)

private theorem point0 (r : NineRoot) :
    Mem (pointInterval 0 0) (nineFrame true r 0 0) ∧
    Mem (pointInterval 0 1) (nineFrame true r 0 1) ∧
    Mem (pointInterval 0 2) (nineFrame true r 0 2) := by
  rw [nineFrame_zero]
  norm_num [Mem,pointInterval,pointLower,pointUpper,vector3]

private theorem point1 (r : NineRoot) :
    Mem (pointInterval 1 0) (nineFrame true r 1 0) ∧
    Mem (pointInterval 1 1) (nineFrame true r 1 1) ∧
    Mem (pointInterval 1 2) (nineFrame true r 1 2) := by
  let g := nineSeedGram true r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  rw [nineFrame_one]
  refine ⟨RationalBounds.weaken ha (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hq (by decide +kernel) (by decide +kernel), ?_⟩
  norm_num [Mem,pointInterval,pointLower,pointUpper,vector3]

private theorem point2 (r : NineRoot) :
    Mem (pointInterval 2 0) (nineFrame true r 2 0) ∧
    Mem (pointInterval 2 1) (nineFrame true r 2 1) ∧
    Mem (pointInterval 2 2) (nineFrame true r 2 2) := by
  let g := nineSeedGram true r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  rw [nineFrame_two]
  exact ⟨RationalBounds.weaken hb (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hh (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken ht (by decide +kernel) (by decide +kernel)⟩

private theorem point3 (r : NineRoot) :
    Mem (pointInterval 3 0) (nineFrame true r 3 0) ∧
    Mem (pointInterval 3 1) (nineFrame true r 3 1) ∧
    Mem (pointInterval 3 2) (nineFrame true r 3 2) := by
  let g := nineSeedGram true r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 3
  have hg1 := gram_mem r 1 3
  have hg2 := gram_mem r 2 3
  have n0 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.a)*(nineGram true r.val 0 3)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (110658202403/500000000000, 221316404809/1000000000000) ((nineGram true r.val 1 3)-((g.a)*(nineGram true r.val 0 3))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (3723678211/12500000000, 148947128443/500000000000) (((nineGram true r.val 1 3)-((g.a)*(nineGram true r.val 0 3)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (3723678211/12500000000, 148947128443/500000000000) (((nineGram true r.val 1 3)-((g.a)*(nineGram true r.val 0 3)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (448045914473/1000000000000, 17921836579/40000000000) ((g.b)*(nineGram true r.val 0 3)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-130404929999/250000000000, -521619719987/1000000000000) ((nineGram true r.val 2 3)-((g.b)*(nineGram true r.val 0 3))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-75075828797/500000000000, -30030331517/200000000000) ((g.h)*(((nineGram true r.val 1 3)-((g.a)*(nineGram true r.val 0 3)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-371468062411/1000000000000, -371468062393/1000000000000) (((nineGram true r.val 2 3)-((g.b)*(nineGram true r.val 0 3)))-((g.h)*(((nineGram true r.val 1 3)-((g.a)*(nineGram true r.val 0 3)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1832183360843/1000000000000, 366436672181/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-340298801529/500000000000, -680597603001/1000000000000) ((((nineGram true r.val 2 3)-((g.b)*(nineGram true r.val 0 3)))-((g.h)*(((nineGram true r.val 1 3)-((g.a)*(nineGram true r.val 0 3)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-340298801529/500000000000, -680597603001/1000000000000) ((((nineGram true r.val 2 3)-((g.b)*(nineGram true r.val 0 3)))-((g.h)*(((nineGram true r.val 1 3)-((g.a)*(nineGram true r.val 0 3)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point4 (r : NineRoot) :
    Mem (pointInterval 4 0) (nineFrame true r 4 0) ∧
    Mem (pointInterval 4 1) (nineFrame true r 4 1) ∧
    Mem (pointInterval 4 2) (nineFrame true r 4 2) := by
  let g := nineSeedGram true r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 4
  have hg1 := gram_mem r 1 4
  have hg2 := gram_mem r 2 4
  have n0 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.a)*(nineGram true r.val 0 4)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (620114786179/1000000000000, 124022957237/200000000000) ((nineGram true r.val 1 4)-((g.a)*(nineGram true r.val 0 4))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (52167572477/62500000000, 417340579823/500000000000) (((nineGram true r.val 1 4)-((g.a)*(nineGram true r.val 0 4)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (52167572477/62500000000, 417340579823/500000000000) (((nineGram true r.val 1 4)-((g.a)*(nineGram true r.val 0 4)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.b)*(nineGram true r.val 0 4)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-22456557887/31250000000, -359304926189/500000000000) ((nineGram true r.val 2 4)-((g.b)*(nineGram true r.val 0 4))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-420715595503/1000000000000, -210357797741/500000000000) ((g.h)*(((nineGram true r.val 1 4)-((g.a)*(nineGram true r.val 0 4)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-148947128451/500000000000, -476630811/1600000000) (((nineGram true r.val 2 4)-((g.b)*(nineGram true r.val 0 4)))-((g.h)*(((nineGram true r.val 1 4)-((g.a)*(nineGram true r.val 0 4)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1832183360843/1000000000000, 366436672181/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-272898450403/500000000000, -545796900737/1000000000000) ((((nineGram true r.val 2 4)-((g.b)*(nineGram true r.val 0 4)))-((g.h)*(((nineGram true r.val 1 4)-((g.a)*(nineGram true r.val 0 4)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-272898450403/500000000000, -545796900737/1000000000000) ((((nineGram true r.val 2 4)-((g.b)*(nineGram true r.val 0 4)))-((g.h)*(((nineGram true r.val 1 4)-((g.a)*(nineGram true r.val 0 4)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point5 (r : NineRoot) :
    Mem (pointInterval 5 0) (nineFrame true r 5 0) ∧
    Mem (pointInterval 5 1) (nineFrame true r 5 1) ∧
    Mem (pointInterval 5 2) (nineFrame true r 5 2) := by
  let g := nineSeedGram true r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 5
  have hg1 := gram_mem r 1 5
  have hg2 := gram_mem r 2 5
  have n0 : Mem (16910246119/62500000000, 27056393791/100000000000) ((g.a)*(nineGram true r.val 0 5)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (398798381371/1000000000000, 199399190689/500000000000) ((nineGram true r.val 1 5)-((g.a)*(nineGram true r.val 0 5))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (536786902749/1000000000000, 536786902763/1000000000000) (((nineGram true r.val 1 5)-((g.a)*(nineGram true r.val 0 5)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (536786902749/1000000000000, 536786902763/1000000000000) (((nineGram true r.val 1 5)-((g.a)*(nineGram true r.val 0 5)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (16910246119/62500000000, 27056393791/100000000000) ((g.b)*(nineGram true r.val 0 5)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (133647548323/1000000000000, 26729509667/200000000000) ((nineGram true r.val 2 5)-((g.b)*(nineGram true r.val 0 5))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-33820492239/125000000000, -54112787579/200000000000) ((g.h)*(((nineGram true r.val 1 5)-((g.a)*(nineGram true r.val 0 5)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (202105743109/500000000000, 404211486247/1000000000000) (((nineGram true r.val 2 5)-((g.b)*(nineGram true r.val 0 5)))-((g.h)*(((nineGram true r.val 1 5)-((g.a)*(nineGram true r.val 0 5)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1832183360843/1000000000000, 366436672181/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (74058955931/100000000000, 740589559389/1000000000000) ((((nineGram true r.val 2 5)-((g.b)*(nineGram true r.val 0 5)))-((g.h)*(((nineGram true r.val 1 5)-((g.a)*(nineGram true r.val 0 5)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (74058955931/100000000000, 740589559389/1000000000000) ((((nineGram true r.val 2 5)-((g.b)*(nineGram true r.val 0 5)))-((g.h)*(((nineGram true r.val 1 5)-((g.a)*(nineGram true r.val 0 5)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point6 (r : NineRoot) :
    Mem (pointInterval 6 0) (nineFrame true r 6 0) ∧
    Mem (pointInterval 6 1) (nineFrame true r 6 1) ∧
    Mem (pointInterval 6 2) (nineFrame true r 6 2) := by
  let g := nineSeedGram true r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 6
  have hg1 := gram_mem r 1 6
  have hg2 := gram_mem r 2 6
  have n0 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.a)*(nineGram true r.val 0 6)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-122821338623/1000000000000, -122821338611/1000000000000) ((nineGram true r.val 1 6)-((g.a)*(nineGram true r.val 0 6))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-1322550723/8000000000, -165318840357/1000000000000) (((nineGram true r.val 1 6)-((g.a)*(nineGram true r.val 0 6)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-1322550723/8000000000, -165318840357/1000000000000) (((nineGram true r.val 1 6)-((g.a)*(nineGram true r.val 0 6)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (49247533097/1000000000000, 24623766551/500000000000) ((g.b)*(nineGram true r.val 0 6)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (620114786179/1000000000000, 124022957237/200000000000) ((nineGram true r.val 2 6)-((g.b)*(nineGram true r.val 0 6))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (83327883423/1000000000000, 16665576687/200000000000) ((g.h)*(((nineGram true r.val 1 6)-((g.a)*(nineGram true r.val 0 6)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (67098362843/125000000000, 268393451381/500000000000) (((nineGram true r.val 2 6)-((g.b)*(nineGram true r.val 0 6)))-((g.h)*(((nineGram true r.val 1 6)-((g.a)*(nineGram true r.val 0 6)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1832183360843/1000000000000, 366436672181/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (491746015763/500000000000, 983492031593/1000000000000) ((((nineGram true r.val 2 6)-((g.b)*(nineGram true r.val 0 6)))-((g.h)*(((nineGram true r.val 1 6)-((g.a)*(nineGram true r.val 0 6)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (491746015763/500000000000, 983492031593/1000000000000) ((((nineGram true r.val 2 6)-((g.b)*(nineGram true r.val 0 6)))-((g.h)*(((nineGram true r.val 1 6)-((g.a)*(nineGram true r.val 0 6)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point7 (r : NineRoot) :
    Mem (pointInterval 7 0) (nineFrame true r 7 0) ∧
    Mem (pointInterval 7 1) (nineFrame true r 7 1) ∧
    Mem (pointInterval 7 2) (nineFrame true r 7 2) := by
  let g := nineSeedGram true r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 7
  have hg1 := gram_mem r 1 7
  have hg2 := gram_mem r 2 7
  have n0 : Mem (16910246119/62500000000, 27056393791/100000000000) ((g.a)*(nineGram true r.val 0 7)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-674775424149/1000000000000, -674775424137/1000000000000) ((nineGram true r.val 1 7)-((g.a)*(nineGram true r.val 0 7))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-227063741293/250000000000, -18165099303/20000000000) (((nineGram true r.val 1 7)-((g.a)*(nineGram true r.val 0 7)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-227063741293/250000000000, -18165099303/20000000000) (((nineGram true r.val 1 7)-((g.a)*(nineGram true r.val 0 7)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (16910246119/62500000000, 27056393791/100000000000) ((g.b)*(nineGram true r.val 0 7)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (398798381371/1000000000000, 199399190689/500000000000) ((nineGram true r.val 2 7)-((g.b)*(nineGram true r.val 0 7))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (114449998093/250000000000, 457799992399/1000000000000) ((g.h)*(((nineGram true r.val 1 7)-((g.a)*(nineGram true r.val 0 7)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-14750402757/250000000000, -29500805497/500000000000) (((nineGram true r.val 2 7)-((g.b)*(nineGram true r.val 0 7)))-((g.h)*(((nineGram true r.val 1 7)-((g.a)*(nineGram true r.val 0 7)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1832183360843/1000000000000, 366436672181/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-108101769993/1000000000000, -54050884963/500000000000) ((((nineGram true r.val 2 7)-((g.b)*(nineGram true r.val 0 7)))-((g.h)*(((nineGram true r.val 1 7)-((g.a)*(nineGram true r.val 0 7)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-108101769993/1000000000000, -54050884963/500000000000) ((((nineGram true r.val 2 7)-((g.b)*(nineGram true r.val 0 7)))-((g.h)*(((nineGram true r.val 1 7)-((g.a)*(nineGram true r.val 0 7)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point8 (r : NineRoot) :
    Mem (pointInterval 8 0) (nineFrame true r 8 0) ∧
    Mem (pointInterval 8 1) (nineFrame true r 8 1) ∧
    Mem (pointInterval 8 2) (nineFrame true r 8 2) := by
  let g := nineSeedGram true r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 8
  have hg1 := gram_mem r 1 8
  have hg2 := gram_mem r 2 8
  have n0 : Mem (16910246119/62500000000, 27056393791/100000000000) ((g.a)*(nineGram true r.val 0 8)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-344137743431/1000000000000, -172068871709/500000000000) ((nineGram true r.val 1 8)-((g.a)*(nineGram true r.val 0 8))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (336502683953/250000000000, 1346010735819/1000000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-463213097259/1000000000000, -231606548619/500000000000) (((nineGram true r.val 1 8)-((g.a)*(nineGram true r.val 0 8)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-463213097259/1000000000000, -231606548619/500000000000) (((nineGram true r.val 1 8)-((g.a)*(nineGram true r.val 0 8)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (16910246119/62500000000, 27056393791/100000000000) ((g.b)*(nineGram true r.val 0 8)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-49247533099/250000000000, -196990132383/1000000000000) ((nineGram true r.val 2 8)-((g.b)*(nineGram true r.val 0 8))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (14592471313/62500000000, 233479541027/1000000000000) ((g.h)*(((nineGram true r.val 1 8)-((g.a)*(nineGram true r.val 0 8)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-430469673423/1000000000000, -430469673391/1000000000000) (((nineGram true r.val 2 8)-((g.b)*(nineGram true r.val 0 8)))-((g.h)*(((nineGram true r.val 1 8)-((g.a)*(nineGram true r.val 0 8)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (1832183360843/1000000000000, 366436672181/200000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-39434968651/50000000000, -394349686467/500000000000) ((((nineGram true r.val 2 8)-((g.b)*(nineGram true r.val 0 8)))-((g.h)*(((nineGram true r.val 1 8)-((g.a)*(nineGram true r.val 0 8)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-39434968651/50000000000, -394349686467/500000000000) ((((nineGram true r.val 2 8)-((g.b)*(nineGram true r.val 0 8)))-((g.h)*(((nineGram true r.val 1 8)-((g.a)*(nineGram true r.val 0 8)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [nineFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

theorem point_mem (r : NineRoot) (i : Fin 9) (k : Fin 3) :
    Mem (pointInterval i k) (nineFrame true r i k) := by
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

end LinePackings.NineBFrameBounds
