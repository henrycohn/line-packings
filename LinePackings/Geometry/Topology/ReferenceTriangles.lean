module

public import LinePackings.Geometry.Convex.ConvexBoundaryDiskCharts
public import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Independent triangular halves of the standard diamond

These literal convex sets are fixed before any target curve is chosen.
Their whole common segment and union will serve as the gluing domain.
-/

public section

namespace LinePackings

/-- The complete upper triangle with vertices `-1`, `1` and `I`. -/
@[expose] def upperReferenceTriangle : Set ℂ :=
  {z | 0 ≤ z.im ∧ |z.re|+z.im ≤ 1}

/-- The complete reflected lower triangle. -/
@[expose] def lowerReferenceTriangle : Set ℂ :=
  {z | z.im ≤ 0 ∧ |z.re|-z.im ≤ 1}

/-- The entire closed diamond, independent of all target polygonal regions. -/
@[expose] def referenceDiamond : Set ℂ :=
  {z | |z.re|+|z.im| ≤ 1}

theorem isClosed_upperReferenceTriangle : IsClosed upperReferenceTriangle :=
  (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le (Complex.continuous_re.abs.add Complex.continuous_im) continuous_const)

theorem upperReferenceTriangle_subset_closedBall :
    upperReferenceTriangle ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
    rw [abs_of_nonneg hz.1]
    exact hz.2)

theorem isCompact_upperReferenceTriangle : IsCompact upperReferenceTriangle :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_upperReferenceTriangle
    upperReferenceTriangle_subset_closedBall

theorem convex_upperReferenceTriangle : Convex ℝ upperReferenceTriangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ (a • x+b • y).im ∧ |(a • x+b • y).re|+(a • x+b • y).im ≤ 1
  simp only [Complex.add_im,Complex.smul_im,Complex.add_re,Complex.smul_re]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_⟩
  calc
    |a*x.re+b*y.re|+(a*x.im+b*y.im) ≤
        a*|x.re|+b*|y.re|+(a*x.im+b*y.im) := by
      refine add_le_add ?_ le_rfl
      calc
        |a*x.re+b*y.re| ≤ |a*x.re|+|b*y.re| := abs_add_le _ _
        _ = a*|x.re|+b*|y.re| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ = a*(|x.re|+x.im)+b*(|y.re|+y.im) := by ring
    _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by rw [mul_one,mul_one,hab]

theorem isOpenMap_re_add_im : IsOpenMap (fun z : ℂ => z.re+z.im) := by
  let f : ℂ →L[ℝ] ℝ := Complex.reCLM+Complex.imCLM
  apply f.isOpenMap
  intro t
  refine ⟨(t : ℂ),?_⟩
  change (t : ℂ).re+(t : ℂ).im = t
  rw [Complex.ofReal_re,Complex.ofReal_im,add_zero]

theorem isOpenMap_neg_re_add_im : IsOpenMap (fun z : ℂ => -z.re+z.im) := by
  let f : ℂ →L[ℝ] ℝ := -Complex.reCLM+Complex.imCLM
  apply f.isOpenMap
  intro t
  refine ⟨(-t : ℂ),?_⟩
  change -(-t : ℂ).re+(-t : ℂ).im = t
  rw [Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,neg_neg,add_zero]

theorem interior_upperReferenceTriangle : interior upperReferenceTriangle =
    {z : ℂ | 0 < z.im ∧ |z.re|+z.im < 1} := by
  have hset : upperReferenceTriangle =
      (Complex.im ⁻¹' Set.Ici 0) ∩
        ((fun z : ℂ => z.re+z.im) ⁻¹' Set.Iic 1 ∩
          (fun z : ℂ => -z.re+z.im) ⁻¹' Set.Iic 1) := by
    ext z
    change (0 ≤ z.im ∧ |z.re|+z.im ≤ 1) ↔
      (0 ≤ z.im ∧ z.re+z.im ≤ 1 ∧ -z.re+z.im ≤ 1)
    constructor
    · rintro ⟨hy,hs⟩
      exact ⟨hy,by linarith only [le_abs_self z.re,hs],by linarith only [neg_le_abs z.re,hs]⟩
    · rintro ⟨hy,hp,hm⟩
      refine ⟨hy,?_⟩
      by_cases hx : 0 ≤ z.re
      · rw [abs_of_nonneg hx]; exact hp
      · rw [abs_of_neg (lt_of_not_ge hx)]; exact hm
  rw [hset,interior_inter,interior_inter,
    ← Complex.isOpenMap_im.preimage_interior_eq_interior_preimage Complex.continuous_im,
    ← isOpenMap_re_add_im.preimage_interior_eq_interior_preimage
      (Complex.continuous_re.add Complex.continuous_im),
    ← isOpenMap_neg_re_add_im.preimage_interior_eq_interior_preimage
      (Complex.continuous_re.neg.add Complex.continuous_im),interior_Ici,interior_Iic]
  ext z
  change (0 < z.im ∧ z.re+z.im < 1 ∧ -z.re+z.im < 1) ↔
    (0 < z.im ∧ |z.re|+z.im < 1)
  constructor
  · rintro ⟨hy,hp,hm⟩
    refine ⟨hy,?_⟩
    by_cases hx : 0 ≤ z.re
    · rw [abs_of_nonneg hx]; exact hp
    · rw [abs_of_neg (lt_of_not_ge hx)]; exact hm
  · rintro ⟨hy,hs⟩
    exact ⟨hy,by linarith only [le_abs_self z.re,hs],by linarith only [neg_le_abs z.re,hs]⟩

theorem upperReferenceTriangle_interior_nonempty : (interior upperReferenceTriangle).Nonempty := by
  rw [interior_upperReferenceTriangle]
  exact ⟨Complex.I/2,by norm_num⟩

theorem frontier_upperReferenceTriangle : frontier upperReferenceTriangle =
    {z : ℂ | 0 ≤ z.im ∧ |z.re|+z.im ≤ 1 ∧ (z.im = 0 ∨ |z.re|+z.im = 1)} := by
  rw [isClosed_upperReferenceTriangle.frontier_eq,interior_upperReferenceTriangle]
  ext z
  change ((0 ≤ z.im ∧ |z.re|+z.im ≤ 1) ∧ ¬ (0 < z.im ∧ |z.re|+z.im < 1)) ↔ _
  constructor
  · rintro ⟨⟨hy,hs⟩,hnot⟩
    refine ⟨hy,hs,?_⟩
    by_cases hz : z.im = 0
    · exact Or.inl hz
    · exact Or.inr (le_antisymm hs (not_lt.mp (fun hlt => hnot
        ⟨lt_of_le_of_ne hy (Ne.symm hz),hlt⟩)))
  · rintro ⟨hy,hs,hzero | hone⟩
    · exact ⟨⟨hy,hs⟩,fun ht => (ne_of_gt ht.1) hzero⟩
    · exact ⟨⟨hy,hs⟩,fun ht => (ne_of_lt ht.2) hone⟩

theorem lowerReferenceTriangle_eq_neg_image :
    lowerReferenceTriangle = (fun z : ℂ => -z) '' upperReferenceTriangle := by
  ext z
  constructor
  · intro hz
    refine ⟨-z,?_,neg_neg z⟩
    change 0 ≤ (-z).im ∧ |(-z).re|+(-z).im ≤ 1
    rw [Complex.neg_im,Complex.neg_re,abs_neg]
    exact ⟨neg_nonneg.mpr hz.1,hz.2⟩
  · rintro ⟨x,hx,rfl⟩
    change (-x).im ≤ 0 ∧ |(-x).re|-(-x).im ≤ 1
    rw [Complex.neg_im,Complex.neg_re,abs_neg,sub_neg_eq_add]
    exact ⟨neg_nonpos.mpr hx.1,hx.2⟩

theorem isCompact_lowerReferenceTriangle : IsCompact lowerReferenceTriangle := by
  rw [lowerReferenceTriangle_eq_neg_image]
  exact isCompact_upperReferenceTriangle.image continuous_neg

theorem convex_lowerReferenceTriangle : Convex ℝ lowerReferenceTriangle := by
  rw [lowerReferenceTriangle_eq_neg_image]
  exact convex_upperReferenceTriangle.linear_image (-LinearMap.id (R := ℝ) (M := ℂ))

theorem lowerReferenceTriangle_interior_nonempty : (interior lowerReferenceTriangle).Nonempty := by
  have heq : (Homeomorph.neg ℂ) '' upperReferenceTriangle = lowerReferenceTriangle :=
    lowerReferenceTriangle_eq_neg_image.symm
  have h := upperReferenceTriangle_interior_nonempty.image (Homeomorph.neg ℂ)
  rw [(Homeomorph.neg ℂ).image_interior,heq] at h
  exact h

theorem reference_triangles_union :
    upperReferenceTriangle ∪ lowerReferenceTriangle = referenceDiamond := by
  ext z
  change (0 ≤ z.im ∧ |z.re|+z.im ≤ 1) ∨ (z.im ≤ 0 ∧ |z.re|-z.im ≤ 1) ↔
    |z.re|+|z.im| ≤ 1
  constructor
  · rintro (⟨hy,hs⟩ | ⟨hy,hs⟩)
    · rw [abs_of_nonneg hy]; exact hs
    · rw [abs_of_nonpos hy]; exact hs
  · intro hs
    by_cases hy : 0 ≤ z.im
    · left; exact ⟨hy,by rwa [abs_of_nonneg hy] at hs⟩
    · right; exact ⟨(lt_of_not_ge hy).le,by rwa [abs_of_neg (lt_of_not_ge hy)] at hs⟩

theorem reference_triangles_inter :
    upperReferenceTriangle ∩ lowerReferenceTriangle = {z : ℂ | z.im = 0 ∧ |z.re| ≤ 1} := by
  ext z
  constructor
  · rintro ⟨hu,hl⟩
    have hy : z.im = 0 := le_antisymm hl.1 hu.1
    exact ⟨hy,by have h := hu.2; rwa [hy,add_zero] at h⟩
  · rintro ⟨hy,hx⟩
    constructor
    · change 0 ≤ z.im ∧ |z.re|+z.im ≤ 1
      rw [hy,add_zero]; exact ⟨le_rfl,hx⟩
    · change z.im ≤ 0 ∧ |z.re|-z.im ≤ 1
      rw [hy,sub_zero]; exact ⟨le_rfl,hx⟩

end LinePackings
