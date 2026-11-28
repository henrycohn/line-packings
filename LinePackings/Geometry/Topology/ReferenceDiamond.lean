module

public import LinePackings.Geometry.Topology.ReferenceTriangleArcs

/-! # The whole convex reference diamond and its complete outer boundary

The two reference triangles cover this independent compact convex body.
The shared segment lies inside it; the actual frontier consists of just
the upper and lower outer arcs, with all four corners retained.
-/

public section

namespace LinePackings

theorem isCompact_referenceDiamond : IsCompact referenceDiamond := by
  rw [← reference_triangles_union]
  exact isCompact_upperReferenceTriangle.union isCompact_lowerReferenceTriangle

theorem convex_referenceDiamond : Convex ℝ referenceDiamond := by
  intro x hx y hy a b ha hb hab
  change |(a • x+b • y).re|+|(a • x+b • y).im| ≤ 1
  simp only [Complex.add_re,Complex.smul_re,Complex.add_im,Complex.smul_im]
  have hbound (u v : ℝ) : |a*u+b*v| ≤ a*|u|+b*|v| := by
    calc
      |a*u+b*v| ≤ |a*u|+|b*v| := abs_add_le _ _
      _ = a*|u|+b*|v| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  calc
    |a*x.re+b*y.re|+|a*x.im+b*y.im| ≤
        (a*|x.re|+b*|y.re|)+(a*|x.im|+b*|y.im|) := add_le_add (hbound _ _) (hbound _ _)
    _ = a*(|x.re|+|x.im|)+b*(|y.re|+|y.im|) := by ring
    _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by rw [mul_one,mul_one,hab]

theorem interior_referenceDiamond : interior referenceDiamond =
    {z : ℂ | |z.re|+|z.im| < 1} := by
  have hstrict (f : ℂ → ℝ) (hf : Continuous f) (ho : IsOpenMap f)
      (hsub : referenceDiamond ⊆ f ⁻¹' Set.Iic 1) {z : ℂ}
      (hz : z ∈ interior referenceDiamond) : f z < 1 := by
    have h := interior_mono hsub hz
    rw [← ho.preimage_interior_eq_interior_preimage hf,interior_Iic] at h
    exact h
  apply Set.Subset.antisymm
  · intro z hz
    have hp : z.re+z.im < 1 := hstrict _ (Complex.continuous_re.add Complex.continuous_im)
      isOpenMap_re_add_im (fun w hw => by
        change |w.re|+|w.im| ≤ 1 at hw
        change w.re+w.im ≤ 1
        linarith only [hw,le_abs_self w.re,le_abs_self w.im]) hz
    have hm : -z.re+z.im < 1 := hstrict _ (Complex.continuous_re.neg.add Complex.continuous_im)
      isOpenMap_neg_re_add_im (fun w hw => by
        change |w.re|+|w.im| ≤ 1 at hw
        change -w.re+w.im ≤ 1
        linarith only [hw,neg_le_abs w.re,le_abs_self w.im]) hz
    have hnp : -(z.re+z.im) < 1 := hstrict _ (Complex.continuous_re.add Complex.continuous_im).neg
      ((Homeomorph.neg ℝ).isOpenMap.comp isOpenMap_re_add_im) (fun w hw => by
        change |w.re|+|w.im| ≤ 1 at hw
        change -(w.re+w.im) ≤ 1
        linarith only [hw,neg_le_abs w.re,neg_le_abs w.im]) hz
    have hnm : -(-z.re+z.im) < 1 := hstrict _ (Complex.continuous_re.neg.add Complex.continuous_im).neg
      ((Homeomorph.neg ℝ).isOpenMap.comp isOpenMap_neg_re_add_im) (fun w hw => by
        change |w.re|+|w.im| ≤ 1 at hw
        change -(-w.re+w.im) ≤ 1
        linarith only [hw,le_abs_self w.re,neg_le_abs w.im]) hz
    change |z.re|+|z.im| < 1
    by_cases hx : 0 ≤ z.re <;> by_cases hy : 0 ≤ z.im
    · rw [abs_of_nonneg hx,abs_of_nonneg hy]; exact hp
    · rw [abs_of_nonneg hx,abs_of_neg (lt_of_not_ge hy)]
      linarith only [hnm]
    · rw [abs_of_neg (lt_of_not_ge hx),abs_of_nonneg hy]; exact hm
    · rw [abs_of_neg (lt_of_not_ge hx),abs_of_neg (lt_of_not_ge hy)]
      linarith only [hnp]
  · exact lt_subset_interior_le (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const

theorem referenceDiamond_interior_nonempty : (interior referenceDiamond).Nonempty := by
  rw [interior_referenceDiamond]
  exact ⟨0,by norm_num⟩

theorem frontier_referenceDiamond : frontier referenceDiamond =
    {z : ℂ | |z.re|+|z.im| = 1} := by
  rw [isCompact_referenceDiamond.isClosed.frontier_eq,interior_referenceDiamond]
  ext z
  change (|z.re|+|z.im| ≤ 1 ∧ ¬ |z.re|+|z.im| < 1) ↔ |z.re|+|z.im| = 1
  exact ⟨fun h => le_antisymm h.1 (not_lt.mp h.2),fun h => ⟨h.le,not_lt.mpr h.ge⟩⟩

theorem frontier_referenceDiamond_eq_outer_arcs : frontier referenceDiamond =
    Set.range (fun t : unitInterval => upperReferenceArc (t : ℝ)) ∪
      Set.range (fun t : unitInterval => -upperReferenceArc (t : ℝ)) := by
  rw [frontier_referenceDiamond,range_upperReferenceArc_unitInterval]
  ext z
  constructor
  · intro hz
    change |z.re|+|z.im| = 1 at hz
    by_cases hy : 0 ≤ z.im
    · exact Or.inl ⟨hy,by rwa [abs_of_nonneg hy] at hz⟩
    · right
      have hm : -z ∈ Set.range (fun t : unitInterval => upperReferenceArc (t : ℝ)) := by
        rw [range_upperReferenceArc_unitInterval]
        change 0 ≤ (-z).im ∧ |(-z).re|+(-z).im = 1
        rw [Complex.neg_re,Complex.neg_im,abs_neg]
        exact ⟨neg_nonneg.mpr (lt_of_not_ge hy).le,by rwa [abs_of_neg (lt_of_not_ge hy)] at hz⟩
      obtain ⟨t,ht⟩ := hm
      change upperReferenceArc (t : ℝ) = -z at ht
      exact ⟨t,(congrArg Neg.neg ht).trans (neg_neg z)⟩
  · rintro (⟨hy,hs⟩ | ⟨t,rfl⟩)
    · change |z.re|+|z.im| = 1
      rw [abs_of_nonneg hy]; exact hs
    · change |(-upperReferenceArc (t : ℝ)).re|+|(-upperReferenceArc (t : ℝ)).im| = 1
      rw [Complex.neg_re,Complex.neg_im,abs_neg,abs_neg,
        abs_of_nonneg (upperReferenceArc_im_nonneg t.property),upperReferenceArc_re,upperReferenceArc_im]
      ring

end LinePackings
