module

public import LinePackings.DimensionThree.Eleven.Frames
public import LinePackings.DimensionThree.Eleven.GramValues
public import LinePackings.Arithmetic.RationalBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Actual coordinate enclosures for eleven-line source frame
All outward comparisons are proved in Lean.
-/

@[expose] public section
namespace LinePackings.ElevenFrameBounds
open PolynomialCertificate RationalBounds

def gramLower : Matrix (Fin 3) (Fin 11) ℚ :=
  !![1, 57164192477/250000000000, 57164192477/250000000000, 57164192477/250000000000, 57164192477/250000000000, 57164192477/250000000000, 357217248697/500000000000, -142886899479/200000000000, -142886899479/200000000000, 357217248697/500000000000, 357217248697/500000000000;
     57164192477/250000000000, 1, -142886899479/200000000000, 345144293441/1000000000000, -142886899479/200000000000, 345144293441/1000000000000, -103560980663/200000000000, 47131334497/1000000000000, 47131334497/1000000000000, 357217248697/500000000000, 357217248697/500000000000;
     57164192477/250000000000, -142886899479/200000000000, 1, 345144293441/1000000000000, 345144293441/1000000000000, -142886899479/200000000000, 357217248697/500000000000, 47131334497/1000000000000, -142886899479/200000000000, -103560980663/200000000000, -11782833627/250000000000]

def gramUpper : Matrix (Fin 3) (Fin 11) ℚ :=
  !![1, 228656769947/1000000000000, 228656769947/1000000000000, 228656769947/1000000000000, 228656769947/1000000000000, 228656769947/1000000000000, 142886899479/200000000000, -357217248697/500000000000, -357217248697/500000000000, 142886899479/200000000000, 142886899479/200000000000;
     228656769947/1000000000000, 1, -357217248697/500000000000, 345144293531/1000000000000, -357217248697/500000000000, 345144293531/1000000000000, -258902451617/500000000000, 11782833627/250000000000, 11782833627/250000000000, 142886899479/200000000000, 142886899479/200000000000;
     228656769947/1000000000000, -357217248697/500000000000, 1, 345144293531/1000000000000, 345144293531/1000000000000, -357217248697/500000000000, 142886899479/200000000000, 11782833627/250000000000, -357217248697/500000000000, -258902451617/500000000000, -47131334497/1000000000000]

private theorem gram_lower_check (i : Fin 3) (j : Fin 11) :
    gramLower i j ≤ (interval (ElevenPolynomialData.gramCoefficients (elevenSeedIndex i) j) (357217248697/500000000000) (142886899479/200000000000)).1 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem gram_upper_check (i : Fin 3) (j : Fin 11) :
    (interval (ElevenPolynomialData.gramCoefficients (elevenSeedIndex i) j) (357217248697/500000000000) (142886899479/200000000000)).2 ≤ gramUpper i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem gram_mem (r : ElevenRoot) (i : Fin 3) (j : Fin 11) :
    Mem (gramLower i j,gramUpper i j) (elevenGram r.val (elevenSeedIndex i) j) := by
  rw [elevenGram_eq_value r.property]
  have h := value_mem_interval (ElevenPolynomialData.gramCoefficients (elevenSeedIndex i) j)
    (357217248697/500000000000) (142886899479/200000000000) r.val (by norm_num)
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [(root11_narrow r.property).1])
    (by norm_num only [Rat.cast_div,Rat.cast_ofNat]; linarith only [(root11_narrow r.property).2])
  exact ⟨(Rat.cast_le.mpr (gram_lower_check i j)).trans h.1,
    h.2.trans (Rat.cast_le.mpr (gram_upper_check i j))⟩

def seedIntervals : Fin 5 → ℚ × ℚ := ![(57164192477/250000000000, 228656769947/1000000000000), (57164192477/250000000000, 228656769947/1000000000000), (973507104009/1000000000000, 48675355201/50000000000), (-393791895653/500000000000, -31503351651/40000000000), (286106559357/500000000000, 286106559387/500000000000)]

theorem seed_bounds (r : ElevenRoot) :
    Mem (seedIntervals 0) (elevenSeedGram r).a ∧ Mem (seedIntervals 1) (elevenSeedGram r).b ∧
    Mem (seedIntervals 2) (elevenSeedGram r).q ∧ Mem (seedIntervals 3) (elevenSeedGram r).h ∧
    Mem (seedIntervals 4) (elevenSeedGram r).t := by
  let g := elevenSeedGram r
  have hone : Mem (1,1) (1:ℝ) := by norm_num [Mem]
  have ha : Mem (57164192477/250000000000, 228656769947/1000000000000) (g.a) := by
    have hx : Mem (57164192477/250000000000, 228656769947/1000000000000) (elevenGram r.val 0 1) := gram_mem r 0 1
    rw [(elevenGram_seed r.property).1] at hx
    exact hx
  have hb : Mem (57164192477/250000000000, 228656769947/1000000000000) (g.b) := by
    have hx : Mem (57164192477/250000000000, 228656769947/1000000000000) (elevenGram r.val 0 2) := gram_mem r 0 2
    rw [(elevenGram_seed r.property).2.1] at hx
    exact hx
  have hc : Mem (-142886899479/200000000000, -357217248697/500000000000) (g.c) := by
    have hx : Mem (-142886899479/200000000000, -357217248697/500000000000) (elevenGram r.val 1 2) := gram_mem r 1 2
    rw [(elevenGram_seed r.property).2.2] at hx
    exact hx
  have n0 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.a)*(g.a)) :=
    RationalBounds.mul ha ha (by decide +kernel) (by decide +kernel)
  have n1 : Mem (947716081557/1000000000000, 118464510197/125000000000) (((1:ℝ))-((g.a)*(g.a))) :=
    RationalBounds.sub hone n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (973507104009/1000000000000, 48675355201/50000000000) (Real.sqrt (((1:ℝ))-((g.a)*(g.a)))) :=
    RationalBounds.sqrt n1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hq : Mem (973507104009/1000000000000, 48675355201/50000000000) (g.q) := by
    simpa only [SeedGram.q, pow_two] using n2
  have n3 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.a)*(g.b)) :=
    RationalBounds.mul ha hb (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-383359207919/500000000000, -383359207909/500000000000) ((g.c)-((g.a)*(g.b))) :=
    RationalBounds.sub hc n3 (by decide +kernel) (by decide +kernel)
  have n5 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-393791895653/500000000000, -31503351651/40000000000) (((g.c)-((g.a)*(g.b)))*(1/(g.q))) :=
    RationalBounds.mul n4 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-393791895653/500000000000, -31503351651/40000000000) (((g.c)-((g.a)*(g.b)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n6
  have hh : Mem (-393791895653/500000000000, -31503351651/40000000000) (g.h) := by
    simpa only [SeedGram.h] using n7
  have n8 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.b)*(g.b)) :=
    RationalBounds.mul hb hb (by decide +kernel) (by decide +kernel)
  have n9 : Mem (620288228279/1000000000000, 77536028541/125000000000) ((g.h)*(g.h)) :=
    RationalBounds.mul hh hh (by decide +kernel) (by decide +kernel)
  have n10 : Mem (947716081557/1000000000000, 118464510197/125000000000) (((1:ℝ))-((g.b)*(g.b))) :=
    RationalBounds.sub hone n8 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (327427853229/1000000000000, 327427853297/1000000000000) ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h))) :=
    RationalBounds.sub n10 n9 (by decide +kernel) (by decide +kernel)
  have n12 : Mem (286106559357/500000000000, 286106559387/500000000000) (Real.sqrt ((((1:ℝ))-((g.b)*(g.b)))-((g.h)*(g.h)))) :=
    RationalBounds.sqrt n11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht : Mem (286106559357/500000000000, 286106559387/500000000000) (g.t) := by
    simpa only [SeedGram.t, pow_two] using n12
  exact ⟨ha,hb,hq,hh,ht⟩

def pointLower : Matrix (Fin 11) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     22865676, 97350710, 0;
     22865676, -78758380, 57221311;
     22865676, 30083023, 92586027;
     22865676, -78758380, -57221312;
     22865676, 30083023, -92586028;
     71443449, -69970233, -1;
     -71443450, 21621991, 66545645;
     -71443450, 21621991, -66545646;
     71443449, 56607107, -41127472;
     71443449, 56607107, 41127470]

def pointUpper : Matrix (Fin 11) (Fin 3) ℤ :=
  !![100000000, 0, 0;
     22865677, 97350711, 0;
     22865677, -78758379, 57221312;
     22865677, 30083024, 92586028;
     22865677, -78758379, -57221311;
     22865677, 30083024, -92586027;
     71443450, -69970232, 1;
     -71443449, 21621992, 66545646;
     -71443449, 21621992, -66545645;
     71443450, 56607108, -41127470;
     71443450, 56607108, 41127471]

def pointInterval (i : Fin 11) (k : Fin 3) : ℚ × ℚ :=
  ((pointLower i k : ℚ)/100000000,(pointUpper i k : ℚ)/100000000)

private theorem point0 (r : ElevenRoot) :
    Mem (pointInterval 0 0) (elevenFrame r 0 0) ∧
    Mem (pointInterval 0 1) (elevenFrame r 0 1) ∧
    Mem (pointInterval 0 2) (elevenFrame r 0 2) := by
  rw [elevenFrame_zero]
  norm_num [Mem,pointInterval,pointLower,pointUpper,vector3]

private theorem point1 (r : ElevenRoot) :
    Mem (pointInterval 1 0) (elevenFrame r 1 0) ∧
    Mem (pointInterval 1 1) (elevenFrame r 1 1) ∧
    Mem (pointInterval 1 2) (elevenFrame r 1 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  rw [elevenFrame_one]
  refine ⟨RationalBounds.weaken ha (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hq (by decide +kernel) (by decide +kernel), ?_⟩
  norm_num [Mem,pointInterval,pointLower,pointUpper,vector3]

private theorem point2 (r : ElevenRoot) :
    Mem (pointInterval 2 0) (elevenFrame r 2 0) ∧
    Mem (pointInterval 2 1) (elevenFrame r 2 1) ∧
    Mem (pointInterval 2 2) (elevenFrame r 2 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  rw [elevenFrame_two]
  exact ⟨RationalBounds.weaken hb (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken hh (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken ht (by decide +kernel) (by decide +kernel)⟩

private theorem point3 (r : ElevenRoot) :
    Mem (pointInterval 3 0) (elevenFrame r 3 0) ∧
    Mem (pointInterval 3 1) (elevenFrame r 3 1) ∧
    Mem (pointInterval 3 2) (elevenFrame r 3 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 3
  have hg1 := gram_mem r 1 3
  have hg2 := gram_mem r 2 3
  have n0 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.a)*(elevenGram r.val 0 3)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (146430187499/500000000000, 292860375107/1000000000000) ((elevenGram r.val 1 3)-((g.a)*(elevenGram r.val 0 3))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (300830239233/1000000000000, 6016604787/20000000000) (((elevenGram r.val 1 3)-((g.a)*(elevenGram r.val 0 3)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (300830239233/1000000000000, 6016604787/20000000000) (((elevenGram r.val 1 3)-((g.a)*(elevenGram r.val 0 3)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.b)*(elevenGram r.val 0 3)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (146430187499/500000000000, 292860375107/1000000000000) ((elevenGram r.val 2 3)-((g.b)*(elevenGram r.val 0 3))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-236929020447/1000000000000, -47385804069/200000000000) ((g.h)*(((elevenGram r.val 1 3)-((g.a)*(elevenGram r.val 0 3)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (529789395343/1000000000000, 264894697777/500000000000) (((elevenGram r.val 2 3)-((g.b)*(elevenGram r.val 0 3)))-((g.h)*(((elevenGram r.val 1 3)-((g.a)*(elevenGram r.val 0 3)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (436900154501/250000000000, 1747600618189/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (925860274713/1000000000000, 925860275181/1000000000000) ((((elevenGram r.val 2 3)-((g.b)*(elevenGram r.val 0 3)))-((g.h)*(((elevenGram r.val 1 3)-((g.a)*(elevenGram r.val 0 3)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (925860274713/1000000000000, 925860275181/1000000000000) ((((elevenGram r.val 2 3)-((g.b)*(elevenGram r.val 0 3)))-((g.h)*(((elevenGram r.val 1 3)-((g.a)*(elevenGram r.val 0 3)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [elevenFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point4 (r : ElevenRoot) :
    Mem (pointInterval 4 0) (elevenFrame r 4 0) ∧
    Mem (pointInterval 4 1) (elevenFrame r 4 1) ∧
    Mem (pointInterval 4 2) (elevenFrame r 4 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 4
  have hg1 := gram_mem r 1 4
  have hg2 := gram_mem r 2 4
  have n0 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.a)*(elevenGram r.val 0 4)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-383359207919/500000000000, -383359207909/500000000000) ((elevenGram r.val 1 4)-((g.a)*(elevenGram r.val 0 4))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-393791895653/500000000000, -31503351651/40000000000) (((elevenGram r.val 1 4)-((g.a)*(elevenGram r.val 0 4)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-393791895653/500000000000, -31503351651/40000000000) (((elevenGram r.val 1 4)-((g.a)*(elevenGram r.val 0 4)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.b)*(elevenGram r.val 0 4)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (146430187499/500000000000, 292860375107/1000000000000) ((elevenGram r.val 2 4)-((g.b)*(elevenGram r.val 0 4))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (620288228279/1000000000000, 77536028541/125000000000) ((g.h)*(((elevenGram r.val 1 4)-((g.a)*(elevenGram r.val 0 4)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-32742785333/100000000000, -81856963293/250000000000) (((elevenGram r.val 2 4)-((g.b)*(elevenGram r.val 0 4)))-((g.h)*(((elevenGram r.val 1 4)-((g.a)*(elevenGram r.val 0 4)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (436900154501/250000000000, 1747600618189/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-143053279723/250000000000, -114442623711/200000000000) ((((elevenGram r.val 2 4)-((g.b)*(elevenGram r.val 0 4)))-((g.h)*(((elevenGram r.val 1 4)-((g.a)*(elevenGram r.val 0 4)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-143053279723/250000000000, -114442623711/200000000000) ((((elevenGram r.val 2 4)-((g.b)*(elevenGram r.val 0 4)))-((g.h)*(((elevenGram r.val 1 4)-((g.a)*(elevenGram r.val 0 4)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [elevenFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point5 (r : ElevenRoot) :
    Mem (pointInterval 5 0) (elevenFrame r 5 0) ∧
    Mem (pointInterval 5 1) (elevenFrame r 5 1) ∧
    Mem (pointInterval 5 2) (elevenFrame r 5 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 5
  have hg1 := gram_mem r 1 5
  have hg2 := gram_mem r 2 5
  have n0 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.a)*(elevenGram r.val 0 5)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (146430187499/500000000000, 292860375107/1000000000000) ((elevenGram r.val 1 5)-((g.a)*(elevenGram r.val 0 5))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (300830239233/1000000000000, 6016604787/20000000000) (((elevenGram r.val 1 5)-((g.a)*(elevenGram r.val 0 5)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (300830239233/1000000000000, 6016604787/20000000000) (((elevenGram r.val 1 5)-((g.a)*(elevenGram r.val 0 5)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (6535489803/125000000000, 52283918443/1000000000000) ((g.b)*(elevenGram r.val 0 5)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-383359207919/500000000000, -383359207909/500000000000) ((elevenGram r.val 2 5)-((g.b)*(elevenGram r.val 0 5))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-236929020447/1000000000000, -47385804069/200000000000) ((g.h)*(((elevenGram r.val 1 5)-((g.a)*(elevenGram r.val 0 5)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-529789395493/1000000000000, -529789395371/1000000000000) (((elevenGram r.val 2 5)-((g.b)*(elevenGram r.val 0 5)))-((g.h)*(((elevenGram r.val 1 5)-((g.a)*(elevenGram r.val 0 5)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (436900154501/250000000000, 1747600618189/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-462930137537/500000000000, -462930137381/500000000000) ((((elevenGram r.val 2 5)-((g.b)*(elevenGram r.val 0 5)))-((g.h)*(((elevenGram r.val 1 5)-((g.a)*(elevenGram r.val 0 5)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-462930137537/500000000000, -462930137381/500000000000) ((((elevenGram r.val 2 5)-((g.b)*(elevenGram r.val 0 5)))-((g.h)*(((elevenGram r.val 1 5)-((g.a)*(elevenGram r.val 0 5)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [elevenFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point6 (r : ElevenRoot) :
    Mem (pointInterval 6 0) (elevenFrame r 6 0) ∧
    Mem (pointInterval 6 1) (elevenFrame r 6 1) ∧
    Mem (pointInterval 6 2) (elevenFrame r 6 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 6
  have hg1 := gram_mem r 1 6
  have hg2 := gram_mem r 2 6
  have n0 : Mem (40840071121/250000000000, 81680142257/500000000000) ((g.a)*(elevenGram r.val 0 6)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (-681165187829/1000000000000, -340582593859/500000000000) ((elevenGram r.val 1 6)-((g.a)*(elevenGram r.val 0 6))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (-699702328853/1000000000000, -699702328729/1000000000000) (((elevenGram r.val 1 6)-((g.a)*(elevenGram r.val 0 6)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (-699702328853/1000000000000, -699702328729/1000000000000) (((elevenGram r.val 1 6)-((g.a)*(elevenGram r.val 0 6)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (40840071121/250000000000, 81680142257/500000000000) ((g.b)*(elevenGram r.val 0 6)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (6888427661/12500000000, 551074212911/1000000000000) ((elevenGram r.val 2 6)-((g.b)*(elevenGram r.val 0 6))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (68884276603/125000000000, 34442138309/62500000000) ((g.h)*(((elevenGram r.val 1 6)-((g.a)*(elevenGram r.val 0 6)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-1/15625000000, 87/1000000000000) (((elevenGram r.val 2 6)-((g.b)*(elevenGram r.val 0 6)))-((g.h)*(((elevenGram r.val 1 6)-((g.a)*(elevenGram r.val 0 6)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (436900154501/250000000000, 1747600618189/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-7/62500000000, 153/1000000000000) ((((elevenGram r.val 2 6)-((g.b)*(elevenGram r.val 0 6)))-((g.h)*(((elevenGram r.val 1 6)-((g.a)*(elevenGram r.val 0 6)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-7/62500000000, 153/1000000000000) ((((elevenGram r.val 2 6)-((g.b)*(elevenGram r.val 0 6)))-((g.h)*(((elevenGram r.val 1 6)-((g.a)*(elevenGram r.val 0 6)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [elevenFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point7 (r : ElevenRoot) :
    Mem (pointInterval 7 0) (elevenFrame r 7 0) ∧
    Mem (pointInterval 7 1) (elevenFrame r 7 1) ∧
    Mem (pointInterval 7 2) (elevenFrame r 7 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 7
  have hg1 := gram_mem r 1 7
  have hg2 := gram_mem r 2 7
  have n0 : Mem (-81680142257/500000000000, -40840071121/250000000000) ((g.a)*(elevenGram r.val 0 7)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (210491618981/1000000000000, 105245809511/500000000000) ((elevenGram r.val 1 7)-((g.a)*(elevenGram r.val 0 7))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (10810995529/50000000000, 108109955313/500000000000) (((elevenGram r.val 1 7)-((g.a)*(elevenGram r.val 0 7)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (10810995529/50000000000, 108109955313/500000000000) (((elevenGram r.val 1 7)-((g.a)*(elevenGram r.val 0 7)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (-81680142257/500000000000, -40840071121/250000000000) ((g.b)*(elevenGram r.val 0 7)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (210491618981/1000000000000, 105245809511/500000000000) ((elevenGram r.val 2 7)-((g.b)*(elevenGram r.val 0 7))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-170291296967/1000000000000, -170291296923/1000000000000) ((g.h)*(((elevenGram r.val 1 7)-((g.a)*(elevenGram r.val 0 7)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (5949733061/15625000000, 380782915989/1000000000000) (((elevenGram r.val 2 7)-((g.b)*(elevenGram r.val 0 7)))-((g.h)*(((elevenGram r.val 1 7)-((g.a)*(elevenGram r.val 0 7)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (436900154501/250000000000, 1747600618189/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (665456459159/1000000000000, 665456459379/1000000000000) ((((elevenGram r.val 2 7)-((g.b)*(elevenGram r.val 0 7)))-((g.h)*(((elevenGram r.val 1 7)-((g.a)*(elevenGram r.val 0 7)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (665456459159/1000000000000, 665456459379/1000000000000) ((((elevenGram r.val 2 7)-((g.b)*(elevenGram r.val 0 7)))-((g.h)*(((elevenGram r.val 1 7)-((g.a)*(elevenGram r.val 0 7)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [elevenFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point8 (r : ElevenRoot) :
    Mem (pointInterval 8 0) (elevenFrame r 8 0) ∧
    Mem (pointInterval 8 1) (elevenFrame r 8 1) ∧
    Mem (pointInterval 8 2) (elevenFrame r 8 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 8
  have hg1 := gram_mem r 1 8
  have hg2 := gram_mem r 2 8
  have n0 : Mem (-81680142257/500000000000, -40840071121/250000000000) ((g.a)*(elevenGram r.val 0 8)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (210491618981/1000000000000, 105245809511/500000000000) ((elevenGram r.val 1 8)-((g.a)*(elevenGram r.val 0 8))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (10810995529/50000000000, 108109955313/500000000000) (((elevenGram r.val 1 8)-((g.a)*(elevenGram r.val 0 8)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (10810995529/50000000000, 108109955313/500000000000) (((elevenGram r.val 1 8)-((g.a)*(elevenGram r.val 0 8)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (-81680142257/500000000000, -40840071121/250000000000) ((g.b)*(elevenGram r.val 0 8)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-551074212911/1000000000000, -6888427661/12500000000) ((elevenGram r.val 2 8)-((g.b)*(elevenGram r.val 0 8))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-170291296967/1000000000000, -170291296923/1000000000000) ((g.h)*(((elevenGram r.val 1 8)-((g.a)*(elevenGram r.val 0 8)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-95195728997/250000000000, -380782915913/1000000000000) (((elevenGram r.val 2 8)-((g.b)*(elevenGram r.val 0 8)))-((g.h)*(((elevenGram r.val 1 8)-((g.a)*(elevenGram r.val 0 8)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (436900154501/250000000000, 1747600618189/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-665456459377/1000000000000, -332728229587/500000000000) ((((elevenGram r.val 2 8)-((g.b)*(elevenGram r.val 0 8)))-((g.h)*(((elevenGram r.val 1 8)-((g.a)*(elevenGram r.val 0 8)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-665456459377/1000000000000, -332728229587/500000000000) ((((elevenGram r.val 2 8)-((g.b)*(elevenGram r.val 0 8)))-((g.h)*(((elevenGram r.val 1 8)-((g.a)*(elevenGram r.val 0 8)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [elevenFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point9 (r : ElevenRoot) :
    Mem (pointInterval 9 0) (elevenFrame r 9 0) ∧
    Mem (pointInterval 9 1) (elevenFrame r 9 1) ∧
    Mem (pointInterval 9 2) (elevenFrame r 9 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 9
  have hg1 := gram_mem r 1 9
  have hg2 := gram_mem r 2 9
  have n0 : Mem (40840071121/250000000000, 81680142257/500000000000) ((g.a)*(elevenGram r.val 0 9)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (6888427661/12500000000, 551074212911/1000000000000) ((elevenGram r.val 1 9)-((g.a)*(elevenGram r.val 0 9))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (283035537493/500000000000, 283035537513/500000000000) (((elevenGram r.val 1 9)-((g.a)*(elevenGram r.val 0 9)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (283035537493/500000000000, 283035537513/500000000000) (((elevenGram r.val 1 9)-((g.a)*(elevenGram r.val 0 9)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (40840071121/250000000000, 81680142257/500000000000) ((g.b)*(elevenGram r.val 0 9)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-681165187829/1000000000000, -340582593859/500000000000) ((elevenGram r.val 2 9)-((g.b)*(elevenGram r.val 0 9))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-222914201709/500000000000, -55728550421/125000000000) ((g.h)*(((elevenGram r.val 1 9)-((g.a)*(elevenGram r.val 0 9)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (-235336784461/1000000000000, -2353367843/10000000000) (((elevenGram r.val 2 9)-((g.b)*(elevenGram r.val 0 9)))-((g.h)*(((elevenGram r.val 1 9)-((g.a)*(elevenGram r.val 0 9)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (436900154501/250000000000, 1747600618189/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (-411274710007/1000000000000, -411274709681/1000000000000) ((((elevenGram r.val 2 9)-((g.b)*(elevenGram r.val 0 9)))-((g.h)*(((elevenGram r.val 1 9)-((g.a)*(elevenGram r.val 0 9)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (-411274710007/1000000000000, -411274709681/1000000000000) ((((elevenGram r.val 2 9)-((g.b)*(elevenGram r.val 0 9)))-((g.h)*(((elevenGram r.val 1 9)-((g.a)*(elevenGram r.val 0 9)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [elevenFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

private theorem point10 (r : ElevenRoot) :
    Mem (pointInterval 10 0) (elevenFrame r 10 0) ∧
    Mem (pointInterval 10 1) (elevenFrame r 10 1) ∧
    Mem (pointInterval 10 2) (elevenFrame r 10 2) := by
  let g := elevenSeedGram r
  obtain ⟨ha,hb,hq,hh,ht⟩ := seed_bounds r
  have hx := gram_mem r 0 10
  have hg1 := gram_mem r 1 10
  have hg2 := gram_mem r 2 10
  have n0 : Mem (40840071121/250000000000, 81680142257/500000000000) ((g.a)*(elevenGram r.val 0 10)) :=
    RationalBounds.mul ha hx (by decide +kernel) (by decide +kernel)
  have n1 : Mem (6888427661/12500000000, 551074212911/1000000000000) ((elevenGram r.val 1 10)-((g.a)*(elevenGram r.val 0 10))) :=
    RationalBounds.sub hg1 n0 (by decide +kernel) (by decide +kernel)
  have n2 : Mem (256803467553/250000000000, 41088554809/40000000000) (1/(g.q)) :=
    RationalBounds.inv_pos hq (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n3 : Mem (283035537493/500000000000, 283035537513/500000000000) (((elevenGram r.val 1 10)-((g.a)*(elevenGram r.val 0 10)))*(1/(g.q))) :=
    RationalBounds.mul n1 n2 (by decide +kernel) (by decide +kernel)
  have n4 : Mem (283035537493/500000000000, 283035537513/500000000000) (((elevenGram r.val 1 10)-((g.a)*(elevenGram r.val 0 10)))/(g.q)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n3
  have n5 : Mem (40840071121/250000000000, 81680142257/500000000000) ((g.b)*(elevenGram r.val 0 10)) :=
    RationalBounds.mul hb hx (by decide +kernel) (by decide +kernel)
  have n6 : Mem (-105245809511/500000000000, -210491618981/1000000000000) ((elevenGram r.val 2 10)-((g.b)*(elevenGram r.val 0 10))) :=
    RationalBounds.sub hg2 n5 (by decide +kernel) (by decide +kernel)
  have n7 : Mem (-222914201709/500000000000, -55728550421/125000000000) ((g.h)*(((elevenGram r.val 1 10)-((g.a)*(elevenGram r.val 0 10)))/(g.q))) :=
    RationalBounds.mul hh n4 (by decide +kernel) (by decide +kernel)
  have n8 : Mem (117668392173/500000000000, 235336784437/1000000000000) (((elevenGram r.val 2 10)-((g.b)*(elevenGram r.val 0 10)))-((g.h)*(((elevenGram r.val 1 10)-((g.a)*(elevenGram r.val 0 10)))/(g.q)))) :=
    RationalBounds.sub n6 n7 (by decide +kernel) (by decide +kernel)
  have n9 : Mem (436900154501/250000000000, 1747600618189/1000000000000) (1/(g.t)) :=
    RationalBounds.inv_pos ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n10 : Mem (205637354881/500000000000, 82254941993/200000000000) ((((elevenGram r.val 2 10)-((g.b)*(elevenGram r.val 0 10)))-((g.h)*(((elevenGram r.val 1 10)-((g.a)*(elevenGram r.val 0 10)))/(g.q))))*(1/(g.t))) :=
    RationalBounds.mul n8 n9 (by decide +kernel) (by decide +kernel)
  have n11 : Mem (205637354881/500000000000, 82254941993/200000000000) ((((elevenGram r.val 2 10)-((g.b)*(elevenGram r.val 0 10)))-((g.h)*(((elevenGram r.val 1 10)-((g.a)*(elevenGram r.val 0 10)))/(g.q))))/(g.t)) := by
    simpa only [div_eq_mul_inv, one_div, one_mul] using n10
  rw [elevenFrame_eq_formula]
  exact ⟨RationalBounds.weaken hx (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n4 (by decide +kernel) (by decide +kernel),
    RationalBounds.weaken n11 (by decide +kernel) (by decide +kernel)⟩

theorem point_mem (r : ElevenRoot) (i : Fin 11) (k : Fin 3) :
    Mem (pointInterval i k) (elevenFrame r i k) := by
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
  · fin_cases k
    · exact (point9 r).1
    · exact (point9 r).2.1
    · exact (point9 r).2.2
  · fin_cases k
    · exact (point10 r).1
    · exact (point10 r).2.1
    · exact (point10 r).2.2

end LinePackings.ElevenFrameBounds
