module

public import LinePackings.Geometry.Topology.ReferenceTriangles
public import LinePackings.Geometry.PrefixChordEdges

/-! # Complete outer arc and closing segment of the upper reference triangle

The outer arc is the literal two-sided tent graph. Its real coordinate is
injective on the whole real line. Both closed endpoints and the entire shared
segment are retained, so no seam or chord point is omitted from later gluing.
-/

public section

namespace LinePackings

/-- The upper outer arc from `1` through `I` to `-1`, with its literal real formula. -/
@[expose] def upperReferenceArc (t : ℝ) : ℂ := ⟨1-2*t,1-|1-2*t|⟩

theorem upperReferenceArc_re (t : ℝ) : (upperReferenceArc t).re = 1-2*t := rfl

theorem upperReferenceArc_im (t : ℝ) : (upperReferenceArc t).im = 1-|1-2*t| := rfl

theorem continuous_upperReferenceArc : Continuous upperReferenceArc := by
  have h : Continuous (fun t : ℝ => (1-2*t,1-|1-2*t|)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).prodMk
      (continuous_const.sub (continuous_const.sub (continuous_const.mul continuous_id)).abs)
  exact Complex.equivRealProdCLM.symm.continuous.comp h

theorem upperReferenceArc_zero : upperReferenceArc 0 = 1 := by
  apply Complex.ext <;> norm_num [upperReferenceArc]

theorem upperReferenceArc_one : upperReferenceArc 1 = -1 := by
  apply Complex.ext <;> norm_num [upperReferenceArc]

theorem upperReferenceArc_injective : Function.Injective upperReferenceArc := by
  intro s t hst
  have hr := congrArg Complex.re hst
  rw [upperReferenceArc_re,upperReferenceArc_re] at hr
  linarith only [hr]

theorem upperReferenceArc_im_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ (upperReferenceArc t).im := by
  rw [upperReferenceArc_im]
  have h : |1-2*t| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  exact sub_nonneg.mpr h

theorem upperReferenceArc_im_eq_zero_iff {t : ℝ} :
    (upperReferenceArc t).im = 0 ↔ t = 0 ∨ t = 1 := by
  rw [upperReferenceArc_im]
  constructor
  · intro h
    by_cases ht : 0 ≤ 1-2*t
    · rw [abs_of_nonneg ht] at h
      exact Or.inl (by linarith only [h])
    · rw [abs_of_neg (lt_of_not_ge ht)] at h
      exact Or.inr (by linarith only [h])
  · rintro (rfl | rfl) <;> norm_num

theorem range_upperReferenceArc_unitInterval :
    Set.range (fun t : unitInterval => upperReferenceArc (t : ℝ)) =
      {z : ℂ | 0 ≤ z.im ∧ |z.re|+z.im = 1} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    refine ⟨upperReferenceArc_im_nonneg t.property,?_⟩
    rw [upperReferenceArc_re,upperReferenceArc_im]
    ring
  · rintro ⟨hy,hs⟩
    have habs : |z.re| ≤ 1 := by linarith only [hy,hs]
    have hb := abs_le.mp habs
    let t : unitInterval := ⟨(1-z.re)/2,by constructor <;> linarith only [hb.1,hb.2]⟩
    refine ⟨t,?_⟩
    have hr : 1-2*(t : ℝ) = z.re := by dsimp only [t]; ring
    apply Complex.ext
    · exact hr
    · rw [upperReferenceArc_im,hr]
      linarith only [hs]

theorem reference_chord_re (t : ℝ) :
    (AffineMap.lineMap (-1 : ℂ) 1 t).re = 2*t-1 := by
  rw [AffineMap.lineMap_apply_module']
  simp only [Complex.add_re,Complex.smul_re,Complex.sub_re,Complex.neg_re,Complex.one_re]
  ring

theorem reference_chord_im (t : ℝ) :
    (AffineMap.lineMap (-1 : ℂ) 1 t).im = 0 := by
  rw [AffineMap.lineMap_apply_module']
  simp only [Complex.add_im,Complex.smul_im,Complex.sub_im,Complex.neg_im,Complex.one_im,
    neg_zero,sub_zero,smul_zero,add_zero]

theorem mem_reference_chord_iff (z : ℂ) :
    z ∈ segment ℝ (-1 : ℂ) 1 ↔ z.im = 0 ∧ |z.re| ≤ 1 := by
  rw [← range_lineMap_unitInterval]
  constructor
  · rintro ⟨t,rfl⟩
    rw [reference_chord_re,reference_chord_im]
    exact ⟨rfl,abs_le.mpr ⟨by linarith only [t.property.1],by linarith only [t.property.2]⟩⟩
  · rintro ⟨hy,hx⟩
    have hb := abs_le.mp hx
    let t : unitInterval := ⟨(z.re+1)/2,by constructor <;> linarith only [hb.1,hb.2]⟩
    refine ⟨t,?_⟩
    apply Complex.ext
    · rw [reference_chord_re]
      dsimp only [t]
      ring
    · exact (reference_chord_im (t : ℝ)).trans hy.symm

theorem neg_reference_chord (t : ℝ) :
    -AffineMap.lineMap (-1 : ℂ) 1 t = AffineMap.lineMap (-1 : ℂ) 1 (1-t) := by
  apply Complex.ext
  · rw [Complex.neg_re,reference_chord_re,reference_chord_re]
    ring
  · rw [Complex.neg_im,reference_chord_im,reference_chord_im,neg_zero]

theorem reference_chord_mem_triangles (t : unitInterval) :
    AffineMap.lineMap (-1 : ℂ) 1 (t : ℝ) ∈ upperReferenceTriangle ∩ lowerReferenceTriangle := by
  rw [reference_triangles_inter]
  change (AffineMap.lineMap (-1 : ℂ) 1 (t : ℝ)).im = 0 ∧
    |(AffineMap.lineMap (-1 : ℂ) 1 (t : ℝ)).re| ≤ 1
  rw [reference_chord_im,reference_chord_re]
  exact ⟨rfl,abs_le.mpr ⟨by linarith only [t.property.1],by linarith only [t.property.2]⟩⟩

theorem reference_triangles_inter_eq_segment :
    upperReferenceTriangle ∩ lowerReferenceTriangle = segment ℝ (-1 : ℂ) 1 := by
  rw [reference_triangles_inter]
  ext z
  exact (mem_reference_chord_iff z).symm

theorem frontier_upperReferenceTriangle_eq_arc_union_segment :
    frontier upperReferenceTriangle =
      Set.range (fun t : unitInterval => upperReferenceArc (t : ℝ)) ∪ segment ℝ (-1 : ℂ) 1 := by
  rw [frontier_upperReferenceTriangle,range_upperReferenceArc_unitInterval]
  ext z
  rw [Set.mem_union,mem_reference_chord_iff]
  constructor
  · rintro ⟨hy,hs,hzero | hone⟩
    · exact Or.inr ⟨hzero,by rwa [hzero,add_zero] at hs⟩
    · exact Or.inl ⟨hy,hone⟩
  · rintro (⟨hy,hs⟩ | ⟨hy,hx⟩)
    · exact ⟨hy,hs.le,Or.inr hs⟩
    · refine ⟨by rw [hy],?_,Or.inl hy⟩
      rwa [hy,add_zero]

end LinePackings
