module

public import LinePackings.Geometry.CornerDiagonals

/-! # The entire strict corner triangle is empty when its vertex set is empty

The protected incident sides prevent an edge from entering the open
triangle without an original vertex there. This supplies the full open
triangle, not only the base diagonal, in the empty-corner case.
-/

public section

namespace LinePackings

theorem empty_corner_triangle_disjoint_trace {n : ℕ} (v : Fin n → ℝ × ℝ)
    (hopen : ∀ j k, j ≠ k →
      Disjoint (openSegment ℝ (v j) (v (finRotate n j)))
        (segment ℝ (v k) (v (finRotate n k))))
    (i : Fin n) (ho : v i = (0,0))
    (ha : v ((finRotate n).symm i) = (1,0)) (hb : v (finRotate n i) = (0,1))
    (hclass : ∀ j, 0 ≤ (v j).1 ∧ 0 ≤ (v j).2 ∧ (v j).1+(v j).2 ≤ 1 →
      j = i ∨ j = (finRotate n).symm i ∨ j = finRotate n i) :
    Disjoint {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}
      (⋃ l, segment ℝ (v l) (v (finRotate n l))) := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  let H : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ+LinearMap.snd ℝ ℝ ℝ
  have hrotp : finRotate n p = i := (finRotate n).apply_symm_apply i
  have hpa : v p = (1,0) := ha
  have hqb : v q = (0,1) := hb
  have hsidea : segment ℝ (0,0) (1,0) = segment ℝ (v p) (v (finRotate n p)) := by
    rw [hrotp,hpa,ho,segment_symm ℝ (1,0) (0,0)]
  have hsideb : segment ℝ (0,0) (0,1) = segment ℝ (v i) (v (finRotate n i)) := by rw [ho,hb]
  apply Set.disjoint_left.mpr
  rintro z ⟨hzx,hzy,hzH⟩ hztrace
  have hnotVertex (j : Fin n) : v j ≠ z := by
    intro heq
    have hj := hclass j (heq.symm ▸ ⟨hzx.le,hzy.le,hzH.le⟩)
    rcases hj with rfl | hj | hj
    · rw [ho] at heq
      have hx := congrArg Prod.fst heq
      exact (ne_of_gt hzx) hx.symm
    · rw [hj,ha] at heq
      have hy := congrArg Prod.snd heq
      exact (ne_of_gt hzy) hy.symm
    · rw [hj,hb] at heq
      have hx := congrArg Prod.fst heq
      exact (ne_of_gt hzx) hx.symm
  obtain ⟨l,hzedge⟩ := Set.mem_iUnion.mp hztrace
  have hli : l ≠ i := by
    intro h
    subst l
    rw [ho,hb] at hzedge
    exact (ne_of_gt hzx) ((mem_vertical_corner_segment_iff z).mp hzedge).2.2
  have hlp : l ≠ p := by
    intro h
    subst l
    rw [hrotp,hpa,ho,segment_symm] at hzedge
    exact (ne_of_gt hzy) ((mem_horizontal_corner_segment_iff z).mp hzedge).2.2
  have hhead : finRotate n l ≠ i := fun h => hlp
    ((finRotate n).injective (h.trans hrotp.symm))
  have hav : Disjoint (openSegment ℝ (v l) (v (finRotate n l)))
      (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) := by
    rw [hsidea,hsideb]
    exact Set.disjoint_union_right.mpr ⟨hopen l p hlp,hopen l i hli⟩
  have hzo := mem_openSegment_of_ne_left_right (hnotVertex l) (hnotVertex _) hzedge
  have hcontrad (j k : Fin n) (hji : j ≠ i) (hzk : z ∈ openSegment ℝ (v j) (v k))
      (havjk : Disjoint (openSegment ℝ (v j) (v k))
        (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)))
      (hlow : H (v j) ≤ H z) : False := by
    obtain ⟨hx,hy⟩ := nonneg_endpoint_of_avoids_corner_sides hzx hzy hzH.le hzk havjk hlow
    have hlt : H (v j) < 1 := hlow.trans_lt hzH
    rcases hclass j ⟨hx,hy,hlt.le⟩ with hj | hj | hj
    · exact hji hj
    · rw [hj,ha] at hlt
      change (1 : ℝ)+0 < 1 at hlt
      rw [add_zero] at hlt
      exact lt_irrefl (1 : ℝ) hlt
    · rw [hj,hb] at hlt
      change (0 : ℝ)+1 < 1 at hlt
      rw [zero_add] at hlt
      exact lt_irrefl (1 : ℝ) hlt
  rcases linearMap_endpoint_le_of_mem_segment H hzedge with hlow | hlow
  · exact hcontrad l (finRotate n l) hli hzo hav hlow
  · have hzrev := openSegment_symm ℝ (v l) (v (finRotate n l)) ▸ hzo
    have havrev : Disjoint (openSegment ℝ (v (finRotate n l)) (v l))
        (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) := by rw [openSegment_symm]; exact hav
    exact hcontrad (finRotate n l) l hhead hzrev havrev hlow

end LinePackings
