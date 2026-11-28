module

public import LinePackings.DimensionThree.Ten.CoreFrames
public import LinePackings.DimensionThree.Ten.CoreGramData
public import LinePackings.Arithmetic.RationalBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Actual coordinate enclosures for fixed nine-line core of the ten-line family
All outward comparisons are proved in Lean.
-/

@[expose] public section
namespace LinePackings.TenCoreFrameBounds
open PolynomialCertificate RationalBounds

def gramLower : Matrix (Fin 3) (Fin 9) ℚ :=
  !![1, -11684396981/200000000000, -137228132327/200000000000, -137228132327/200000000000, 0, 343070330817/500000000000, 12771867673/50000000000, -137228132327/200000000000, -11684396981/200000000000;
     -11684396981/200000000000, 1, 343070330817/500000000000, -31929669183/125000000000, -137228132327/200000000000, 343070330817/500000000000, 343070330817/500000000000, 0, 29210992451/500000000000;
     -137228132327/200000000000, 343070330817/500000000000, 1, 29210992451/500000000000, -137228132327/200000000000, 0, 29210992451/500000000000, 343070330817/500000000000, -31929669183/125000000000]

def gramUpper : Matrix (Fin 3) (Fin 9) ℚ :=
  !![1, -29210992451/500000000000, -343070330817/500000000000, -343070330817/500000000000, 0, 137228132327/200000000000, 31929669183/125000000000, -343070330817/500000000000, -29210992451/500000000000;
     -29210992451/500000000000, 1, 137228132327/200000000000, -12771867673/50000000000, -343070330817/500000000000, 137228132327/200000000000, 137228132327/200000000000, 0, 11684396981/200000000000;
     -343070330817/500000000000, 137228132327/200000000000, 1, 11684396981/200000000000, -343070330817/500000000000, 0, 11684396981/200000000000, 137228132327/200000000000, -12771867673/50000000000]

private theorem gram_lower_check (i : Fin 3) (j : Fin 9) :
    gramLower i j ≤ (interval (TenCorePolynomialData.gramCoefficients (core10SeedIndex i) j) (343070330817/500000000000) (137228132327/200000000000)).1 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem gram_upper_check (i : Fin 3) (j : Fin 9) :
    (interval (TenCorePolynomialData.gramCoefficients (core10SeedIndex i) j) (343070330817/500000000000) (137228132327/200000000000)).2 ≤ gramUpper i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem gram_mem (i : Fin 3) (j : Fin 9) :
    Mem (gramLower i j,gramUpper i j) (core10OrderedGram (core10SeedIndex i) j) := by
  rw [core10OrderedGram_eq_value]
  have h := value_mem_interval (TenCorePolynomialData.gramCoefficients (core10SeedIndex i) j)
    (343070330817/500000000000) (137228132327/200000000000) coherence10 (by norm_num)
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [coherence10_narrow.1])
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [coherence10_narrow.2])
  exact ⟨(Rat.cast_le.mpr (gram_lower_check i j)).trans h.1,
    h.2.trans (Rat.cast_le.mpr (gram_upper_check i j))⟩

def seedIntervals : Fin 5 → ℚ × ℚ := ![(-11684396981/200000000000, -29210992451/500000000000), (-137228132327/200000000000, -343070330817/500000000000), (62393248573/62500000000, 99829197717/100000000000), (647160326869/1000000000000, 161790081719/250000000000), (83064170889/250000000000, 13290267343/40000000000)]

theorem seed_bounds :
    Mem (seedIntervals 0) (core10SeedGram).a ∧ Mem (seedIntervals 1) (core10SeedGram).b ∧
    Mem (seedIntervals 2) (core10SeedGram).q ∧ Mem (seedIntervals 3) (core10SeedGram).h ∧
    Mem (seedIntervals 4) (core10SeedGram).t := by
  let g := core10SeedGram
  have hone : Mem (1,1) (1:ℝ) := by norm_num [Mem]
  have ha : Mem (-11684396981/200000000000, -29210992451/500000000000) (g.a) := by
    have hx : Mem (-11684396981/200000000000, -29210992451/500000000000) (core10OrderedGram 0 1) := gram_mem 0 1
    rw [core10OrderedGram_seed.1] at hx
    exact hx
  have hb : Mem (-137228132327/200000000000, -343070330817/500000000000) (g.b) := by
    have hx : Mem (-137228132327/200000000000, -343070330817/500000000000) (core10OrderedGram 0 2) := gram_mem 0 2
    rw [core10OrderedGram_seed.2.1] at hx
    exact hx
  have hc : Mem (343070330817/500000000000, 137228132327/200000000000) (g.c) := by
    have hx : Mem (343070330817/500000000000, 137228132327/200000000000) (core10OrderedGram 1 2) := gram_mem 1 2
    rw [core10OrderedGram_seed.2.2] at hx
    exact hx
  have n0 : Mem (3413128319/1000000000000, 3413128321/1000000000000) ((g.a)*(g.a)) :=
    RationalBounds.mul ha ha (by decide +kernel) (by decide +kernel)
  have n1 : Mem (996586871679/1000000000000, 996586871681/1000000000000) (((1:ℝ))-((g.a)*(g.a))) :=
    RationalBounds.sub hone n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (62393248573/62500000000, 99829197717/100000000000) (Real.sqrt (((1:ℝ))-((g.a)*(g.a)))) :=
    RationalBounds.sqrt n1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq : Mem (62393248573/62500000000, 99829197717/100000000000) (g.q) := by
    simpa only [SeedGram.q, pow_two] using n2
  have n3 : Mem (20042849687/500000000000, 40085699377/1000000000000) ((g.a)*(g.b)) :=
    RationalBounds.mul ha hb (by decide +kernel) (by decide +kernel)
  have n4 : Mem (646054962257/1000000000000, 646054962261/1000000000000) ((g.c)-((g.a)*(g.b))) :=
    RationalBounds.sub hc n3 (by decide +kernel) (by decide +kernel)
  have n5 : Mem (1001710945163/1000000000000, 500855472583/500000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n6 : Mem (647160326869/1000000000000, 161790081719/250000000000) (((g.c)-((g.a)*(g.b)))*(1/(g.q))) :=
    RationalBounds.mul n4 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (647160326869/1000000000000, 161790081719/250000000000) (((g.c)-((g.a)*(g.b)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n6
  have hh : Mem (647160326869/1000000000000, 161790081719/250000000000) (g.h) := by
    simpa only [SeedGram.h] using n7
  have n8 : Mem (470789007547/1000000000000, 470789007549/1000000000000) ((g.b)*(g.b)) :=
    RationalBounds.mul hb hb (by decide +kernel) (by decide +kernel)
  have n9 : Mem (418816488673/1000000000000, 418816488683/1000000000000) ((g.h)*(g.h)) :=
    RationalBounds.mul hh hh (by decide +kernel) (by decide +kernel)
  have n10 : Mem (529210992451/1000000000000, 529210992453/1000000000000) (((1:ℝ))-((g.b)*(g.b))) :=
    RationalBounds.sub hone n8 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (13799312971/125000000000, 5519725189/50000000000) ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h))) :=
    RationalBounds.sub n10 n9 (by decide +kernel) (by decide +kernel)
  have n12 : Mem (83064170889/250000000000, 13290267343/40000000000) (Real.sqrt ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h)))) :=
    RationalBounds.sqrt n11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht : Mem (83064170889/250000000000, 13290267343/40000000000) (g.t) := by
    simpa only [SeedGram.t, pow_two] using n12
  exact ⟨ha,hb,hq,hh,ht⟩

def pointLower : Matrix (Fin 9) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     -5842199, 99829197, 0;
     -68614067, 64716032, 33225668;
     -68614067, -29602868, -66451337;
     0, -68731462, -72635985;
     68614066, 72746889, -1;
     25543735, 70226330, -66451337;
     -68614067, -4015429, 72635984;
     -5842199, 5510297, -99677006]

def pointUpper : Matrix (Fin 9) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     -5842198, 99829198, 0;
     -68614066, 64716033, 33225669;
     -68614066, -29602867, -66451336;
     0, -68731461, -72635984;
     68614067, 72746890, 1;
     25543736, 70226331, -66451336;
     -68614066, -4015428, 72635985;
     -5842198, 5510298, -99677005]

def pointInterval (i : Fin 9) (k : Fin 3) : ℚ × ℚ :=
  ((pointLower i k : ℚ)/100000000,(pointUpper i k : ℚ)/100000000)

private theorem point0 :
    Mem (pointInterval 0 0) (core10Frame 0 0) ∧
    Mem (pointInterval 0 1) (core10Frame 0 1) ∧
    Mem (pointInterval 0 2) (core10Frame 0 2) := by
  rw [core10Frame_zero]
  norm_num [Mem,pointInterval,pointLower,pointUpper,vector3]

private theorem point1 :
    Mem (pointInterval 1 0) (core10Frame 1 0) ∧
    Mem (pointInterval 1 1) (core10Frame 1 1) ∧
    Mem (pointInterval 1 2) (core10Frame 1 2) := by
  let g := core10SeedGram
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds
  rw [core10Frame_one]
  refine ⟨RationalBounds.weaken ha (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hq (by decide +kernel) (by decide +kernel), ?_⟩
  norm_num [Mem,pointInterval,pointLower,pointUpper,vector3]

private theorem point2 :
    Mem (pointInterval 2 0) (core10Frame 2 0) ∧
    Mem (pointInterval 2 1) (core10Frame 2 1) ∧
    Mem (pointInterval 2 2) (core10Frame 2 2) := by
  let g := core10SeedGram
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds
  rw [core10Frame_two]
  exact ⟨RationalBounds.weaken hb (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hh (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken ht (by decide +kernel) (by decide +kernel)⟩

private theorem point3 :
    Mem (pointInterval 3 0) (core10Frame 3 0) ∧
    Mem (pointInterval 3 1) (core10Frame 3 1) ∧
    Mem (pointInterval 3 2) (core10Frame 3 2) := by
  let g := core10SeedGram
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds
  have hx := gram_mem 0 3
  have hg1 := gram_mem 1 3
  have hg2 := gram_mem 2 3
  have n0 : Mem (20042849687/500000000000, 40085699377/1000000000000) ((g.a)*(core10OrderedGram 0 3)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-295523052841/1000000000000, -147761526417/500000000000) ((core10OrderedGram 1 3)-((g.a)*(core10OrderedGram 0 3))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (1001710945163/1000000000000, 500855472583/500000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-14801433829/50000000000, -296028676571/1000000000000) (((core10OrderedGram 1 3)-((g.a)*(core10OrderedGram 0 3)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-14801433829/50000000000, -296028676571/1000000000000) (((core10OrderedGram 1 3)-((g.a)*(core10OrderedGram 0 3)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (470789007547/1000000000000, 470789007549/1000000000000) ((g.b)*(core10OrderedGram 0 3)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-412367022647/1000000000000, -206183511321/500000000000) ((core10OrderedGram 2 3)-((g.b)*(core10OrderedGram 0 3))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-191578015101/1000000000000, -47894503773/250000000000) ((g.h)*(((core10OrderedGram 1 3)-((g.a)*(core10OrderedGram 0 3)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-44157801511/200000000000, -220789007541/1000000000000) (((core10OrderedGram 2 3)-((g.b)*(core10OrderedGram 0 3)))-((g.h)*(((core10OrderedGram 1 3)-((g.a)*(core10OrderedGram 0 3)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (3009721246959/1000000000000, 752430311783/250000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-166128341793/250000000000, -664513367091/1000000000000) ((((core10OrderedGram 2 3)-((g.b)*(core10OrderedGram 0 3)))-((g.h)*(((core10OrderedGram 1 3)-((g.a)*(core10OrderedGram 0 3)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-166128341793/250000000000, -664513367091/1000000000000) ((((core10OrderedGram 2 3)-((g.b)*(core10OrderedGram 0 3)))-((g.h)*(((core10OrderedGram 1 3)-((g.a)*(core10OrderedGram 0 3)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [core10Frame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point4 :
    Mem (pointInterval 4 0) (core10Frame 4 0) ∧
    Mem (pointInterval 4 1) (core10Frame 4 1) ∧
    Mem (pointInterval 4 2) (core10Frame 4 2) := by
  let g := core10SeedGram
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds
  have hx := gram_mem 0 4
  have hg1 := gram_mem 1 4
  have hg2 := gram_mem 2 4
  have n0 : Mem (0, 0) ((g.a)*(core10OrderedGram 0 4)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-137228132327/200000000000, -343070330817/500000000000) ((core10OrderedGram 1 4)-((g.a)*(core10OrderedGram 0 4))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (1001710945163/1000000000000, 500855472583/500000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-171828652671/250000000000, -17182865267/25000000000) (((core10OrderedGram 1 4)-((g.a)*(core10OrderedGram 0 4)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-171828652671/250000000000, -17182865267/25000000000) (((core10OrderedGram 1 4)-((g.a)*(core10OrderedGram 0 4)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (0, 0) ((g.b)*(core10OrderedGram 0 4)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-137228132327/200000000000, -343070330817/500000000000) ((core10OrderedGram 2 4)-((g.b)*(core10OrderedGram 0 4))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-444802748117/1000000000000, -444802748109/1000000000000) ((g.h)*(((core10OrderedGram 1 4)-((g.a)*(core10OrderedGram 0 4)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-120668956763/500000000000, -241337913517/1000000000000) (((core10OrderedGram 2 4)-((g.b)*(core10OrderedGram 0 4)))-((g.h)*(((core10OrderedGram 1 4)-((g.a)*(core10OrderedGram 0 4)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (3009721246959/1000000000000, 752430311783/250000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-363179923039/500000000000, -90794980751/125000000000) ((((core10OrderedGram 2 4)-((g.b)*(core10OrderedGram 0 4)))-((g.h)*(((core10OrderedGram 1 4)-((g.a)*(core10OrderedGram 0 4)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-363179923039/500000000000, -90794980751/125000000000) ((((core10OrderedGram 2 4)-((g.b)*(core10OrderedGram 0 4)))-((g.h)*(((core10OrderedGram 1 4)-((g.a)*(core10OrderedGram 0 4)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [core10Frame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point5 :
    Mem (pointInterval 5 0) (core10Frame 5 0) ∧
    Mem (pointInterval 5 1) (core10Frame 5 1) ∧
    Mem (pointInterval 5 2) (core10Frame 5 2) := by
  let g := core10SeedGram
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds
  have hx := gram_mem 0 5
  have hg1 := gram_mem 1 5
  have hg2 := gram_mem 2 5
  have n0 : Mem (-40085699377/1000000000000, -20042849687/500000000000) ((g.a)*(core10OrderedGram 0 5)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (45389147563/62500000000, 181556590253/250000000000) ((core10OrderedGram 1 5)-((g.a)*(core10OrderedGram 0 5))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (1001710945163/1000000000000, 500855472583/500000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (727468894487/1000000000000, 363734447247/500000000000) (((core10OrderedGram 1 5)-((g.a)*(core10OrderedGram 0 5)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (727468894487/1000000000000, 363734447247/500000000000) (((core10OrderedGram 1 5)-((g.a)*(core10OrderedGram 0 5)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (-470789007549/1000000000000, -470789007547/1000000000000) ((g.b)*(core10OrderedGram 0 5)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (470789007547/1000000000000, 470789007549/1000000000000) ((core10OrderedGram 2 5)-((g.b)*(core10OrderedGram 0 5))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (470789007543/1000000000000, 470789007553/1000000000000) ((g.h)*(((core10OrderedGram 1 5)-((g.a)*(core10OrderedGram 0 5)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-3/500000000000, 3/500000000000) (((core10OrderedGram 2 5)-((g.b)*(core10OrderedGram 0 5)))-((g.h)*(((core10OrderedGram 1 5)-((g.a)*(core10OrderedGram 0 5)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (3009721246959/1000000000000, 752430311783/250000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-19/1000000000000, 19/1000000000000) ((((core10OrderedGram 2 5)-((g.b)*(core10OrderedGram 0 5)))-((g.h)*(((core10OrderedGram 1 5)-((g.a)*(core10OrderedGram 0 5)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-19/1000000000000, 19/1000000000000) ((((core10OrderedGram 2 5)-((g.b)*(core10OrderedGram 0 5)))-((g.h)*(((core10OrderedGram 1 5)-((g.a)*(core10OrderedGram 0 5)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [core10Frame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point6 :
    Mem (pointInterval 6 0) (core10Frame 6 0) ∧
    Mem (pointInterval 6 1) (core10Frame 6 1) ∧
    Mem (pointInterval 6 2) (core10Frame 6 2) := by
  let g := core10SeedGram
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds
  have hx := gram_mem 0 6
  have hg1 := gram_mem 1 6
  have hg2 := gram_mem 2 6
  have n0 : Mem (-14923157209/1000000000000, -14923157207/1000000000000) ((g.a)*(core10OrderedGram 0 6)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (701063818841/1000000000000, 175265954711/250000000000) ((core10OrderedGram 1 6)-((g.a)*(core10OrderedGram 0 6))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (1001710945163/1000000000000, 500855472583/500000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (70226330059/100000000000, 175565825149/250000000000) (((core10OrderedGram 1 6)-((g.a)*(core10OrderedGram 0 6)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (70226330059/100000000000, 175565825149/250000000000) (((core10OrderedGram 1 6)-((g.a)*(core10OrderedGram 0 6)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (-175265954713/1000000000000, -175265954709/1000000000000) ((g.b)*(core10OrderedGram 0 6)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (233687939611/1000000000000, 116843969809/500000000000) ((core10OrderedGram 2 6)-((g.b)*(core10OrderedGram 0 6))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (454476947157/1000000000000, 454476947167/1000000000000) ((g.h)*(((core10OrderedGram 1 6)-((g.a)*(core10OrderedGram 0 6)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-55197251889/250000000000, -220789007539/1000000000000) (((core10OrderedGram 2 6)-((g.b)*(core10OrderedGram 0 6)))-((g.h)*(((core10OrderedGram 1 6)-((g.a)*(core10OrderedGram 0 6)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (3009721246959/1000000000000, 752430311783/250000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-26580534687/40000000000, -132902673417/200000000000) ((((core10OrderedGram 2 6)-((g.b)*(core10OrderedGram 0 6)))-((g.h)*(((core10OrderedGram 1 6)-((g.a)*(core10OrderedGram 0 6)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-26580534687/40000000000, -132902673417/200000000000) ((((core10OrderedGram 2 6)-((g.b)*(core10OrderedGram 0 6)))-((g.h)*(((core10OrderedGram 1 6)-((g.a)*(core10OrderedGram 0 6)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [core10Frame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point7 :
    Mem (pointInterval 7 0) (core10Frame 7 0) ∧
    Mem (pointInterval 7 1) (core10Frame 7 1) ∧
    Mem (pointInterval 7 2) (core10Frame 7 2) := by
  let g := core10SeedGram
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds
  have hx := gram_mem 0 7
  have hg1 := gram_mem 1 7
  have hg2 := gram_mem 2 7
  have n0 : Mem (20042849687/500000000000, 40085699377/1000000000000) ((g.a)*(core10OrderedGram 0 7)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-40085699377/1000000000000, -20042849687/500000000000) ((core10OrderedGram 1 7)-((g.a)*(core10OrderedGram 0 7))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (1001710945163/1000000000000, 500855472583/500000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-40154283811/1000000000000, -40154283807/1000000000000) (((core10OrderedGram 1 7)-((g.a)*(core10OrderedGram 0 7)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-40154283811/1000000000000, -40154283807/1000000000000) (((core10OrderedGram 1 7)-((g.a)*(core10OrderedGram 0 7)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (470789007547/1000000000000, 470789007549/1000000000000) ((g.b)*(core10OrderedGram 0 7)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (43070330817/200000000000, 26918956761/125000000000) ((core10OrderedGram 2 7)-((g.b)*(core10OrderedGram 0 7))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-25986259437/1000000000000, -25986259433/1000000000000) ((g.h)*(((core10OrderedGram 1 7)-((g.a)*(core10OrderedGram 0 7)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (120668956759/500000000000, 9653516541/40000000000) (((core10OrderedGram 2 7)-((g.b)*(core10OrderedGram 0 7)))-((g.h)*(((core10OrderedGram 1 7)-((g.a)*(core10OrderedGram 0 7)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (3009721246959/1000000000000, 752430311783/250000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (726359846011/1000000000000, 29054393843/40000000000) ((((core10OrderedGram 2 7)-((g.b)*(core10OrderedGram 0 7)))-((g.h)*(((core10OrderedGram 1 7)-((g.a)*(core10OrderedGram 0 7)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (726359846011/1000000000000, 29054393843/40000000000) ((((core10OrderedGram 2 7)-((g.b)*(core10OrderedGram 0 7)))-((g.h)*(((core10OrderedGram 1 7)-((g.a)*(core10OrderedGram 0 7)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [core10Frame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point8 :
    Mem (pointInterval 8 0) (core10Frame 8 0) ∧
    Mem (pointInterval 8 1) (core10Frame 8 1) ∧
    Mem (pointInterval 8 2) (core10Frame 8 2) := by
  let g := core10SeedGram
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds
  have hx := gram_mem 0 8
  have hg1 := gram_mem 1 8
  have hg2 := gram_mem 2 8
  have n0 : Mem (3413128319/1000000000000, 3413128321/1000000000000) ((g.a)*(core10OrderedGram 0 8)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (55008856581/1000000000000, 27504428293/500000000000) ((core10OrderedGram 1 8)-((g.a)*(core10OrderedGram 0 8))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (1001710945163/1000000000000, 500855472583/500000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (27551486859/500000000000, 13775743431/250000000000) (((core10OrderedGram 1 8)-((g.a)*(core10OrderedGram 0 8)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (27551486859/500000000000, 13775743431/250000000000) (((core10OrderedGram 1 8)-((g.a)*(core10OrderedGram 0 8)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (20042849687/500000000000, 40085699377/1000000000000) ((g.b)*(core10OrderedGram 0 8)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-295523052841/1000000000000, -147761526417/500000000000) ((core10OrderedGram 2 8)-((g.b)*(core10OrderedGram 0 8))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (17830229241/500000000000, 4457557311/125000000000) ((g.h)*(((core10OrderedGram 1 8)-((g.a)*(core10OrderedGram 0 8)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-331183511329/1000000000000, -82795877829/250000000000) (((core10OrderedGram 2 8)-((g.b)*(core10OrderedGram 0 8)))-((g.h)*(((core10OrderedGram 1 8)-((g.a)*(core10OrderedGram 0 8)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (3009721246959/1000000000000, 752430311783/250000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-996770050747/1000000000000, -19935401013/20000000000) ((((core10OrderedGram 2 8)-((g.b)*(core10OrderedGram 0 8)))-((g.h)*(((core10OrderedGram 1 8)-((g.a)*(core10OrderedGram 0 8)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-996770050747/1000000000000, -19935401013/20000000000) ((((core10OrderedGram 2 8)-((g.b)*(core10OrderedGram 0 8)))-((g.h)*(((core10OrderedGram 1 8)-((g.a)*(core10OrderedGram 0 8)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [core10Frame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

theorem point_mem (i : Fin 9) (k : Fin 3) :
    Mem (pointInterval i k) (core10Frame i k) := by
  fin_cases i
  · fin_cases k
    · exact (point0).1
    · exact (point0).2.1
    · exact (point0).2.2
  · fin_cases k
    · exact (point1).1
    · exact (point1).2.1
    · exact (point1).2.2
  · fin_cases k
    · exact (point2).1
    · exact (point2).2.1
    · exact (point2).2.2
  · fin_cases k
    · exact (point3).1
    · exact (point3).2.1
    · exact (point3).2.2
  · fin_cases k
    · exact (point4).1
    · exact (point4).2.1
    · exact (point4).2.2
  · fin_cases k
    · exact (point5).1
    · exact (point5).2.1
    · exact (point5).2.2
  · fin_cases k
    · exact (point6).1
    · exact (point6).2.1
    · exact (point6).2.2
  · fin_cases k
    · exact (point7).1
    · exact (point7).2.1
    · exact (point7).2.2
  · fin_cases k
    · exact (point8).1
    · exact (point8).2.1
    · exact (point8).2.2

end LinePackings.TenCoreFrameBounds
