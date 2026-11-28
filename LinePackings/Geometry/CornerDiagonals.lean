module

public import LinePackings.Geometry.Topology.TriangleCornerGeometry
public import LinePackings.Geometry.Topology.CyclicOrderTools
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.NormNum

/-! # A noncrossing diagonal in a normalized simple polygon corner

If the corner triangle is empty, use its base. Otherwise minimize affine
height among its other original vertices. The protected-side barrier excludes
every edge crossing, including base vertices and collinear marks. Neither
case assumes polygon separation or a triangulation.
-/

public section

namespace LinePackings

theorem finRotate_thrice_ne_self_of_four_le {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    finRotate n (finRotate n (finRotate n i)) ≠ i := by
  let : NeZero n := ⟨by omega⟩
  rw [finRotate_apply,finRotate_apply,finRotate_apply]
  intro h
  have hz : (1 : Fin n)+(1+1) = 0 :=
    add_left_cancel (by simpa only [add_assoc,add_zero] using h)
  have hv := congrArg Fin.val hz
  norm_num only [Fin.val_add,Fin.coe_ofNat_eq_mod,
    Nat.mod_eq_of_lt (by omega : 1 < n),Nat.mod_eq_of_lt (by omega : 2 < n),
    Nat.mod_eq_of_lt (by omega : 3 < n),Nat.zero_mod] at hv

theorem exists_diagonal_in_standard_corner {n : ℕ} (hn : 4 ≤ n)
    (v : Fin n → ℝ × ℝ)
    (hvertex : ∀ j k, v k ∈ segment ℝ (v j) (v (finRotate n j)) →
      k = j ∨ k = finRotate n j)
    (hopen : ∀ j k, j ≠ k →
      Disjoint (openSegment ℝ (v j) (v (finRotate n j)))
        (segment ℝ (v k) (v (finRotate n k))))
    (i : Fin n) (ho : v i = (0,0))
    (ha : v ((finRotate n).symm i) = (1,0)) (hb : v (finRotate n i) = (0,1)) :
    ∃ j k : Fin n, j ≠ k ∧ finRotate n j ≠ k ∧ finRotate n k ≠ j ∧
      Disjoint (openSegment ℝ (v j) (v k)) (⋃ l, segment ℝ (v l) (v (finRotate n l))) ∧
      segment ℝ (v j) (v k) ⊆ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} ∧
      ∀ z ∈ openSegment ℝ (v j) (v k), 0 < z.1 ∧ 0 < z.2 := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  let H : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ+LinearMap.snd ℝ ℝ ℝ
  have hrotp : finRotate n p = i := (finRotate n).apply_symm_apply i
  have hpa : v p = (1,0) := ha
  have hqb : v q = (0,1) := hb
  have hqi : q ≠ i := finRotate_ne_self_of_two_le (by omega) i
  have hpq : p ≠ q := by
    intro h
    have heq := (congrArg (finRotate n) h).symm.trans hrotp
    exact finRotate_twice_ne_self_of_three_le (by omega) i heq
  have hqnext : finRotate n q ≠ p := by
    intro h
    have heq := (congrArg (finRotate n) h).trans hrotp
    exact finRotate_thrice_ne_self_of_four_le hn i heq
  have hhead_ne (l : Fin n) (hlp : l ≠ p) : finRotate n l ≠ i := by
    intro h
    exact hlp ((finRotate n).injective (h.trans hrotp.symm))
  have hHp : H (v p) = 1 := by change (v p).1+(v p).2 = 1; rw [hpa]; norm_num
  have hHq : H (v q) = 1 := by change (v q).1+(v q).2 = 1; rw [hqb]; norm_num
  have hbaseHeight (j : Fin n) (hj : j = p ∨ j = q) : H (v j) = 1 := by
    rcases hj with rfl | rfl
    · exact hHp
    · exact hHq
  have hsidea : segment ℝ (0,0) (1,0) = segment ℝ (v p) (v (finRotate n p)) := by
    rw [hrotp,hpa,ho,segment_symm ℝ (1,0) (0,0)]
  have hsideb : segment ℝ (0,0) (0,1) = segment ℝ (v i) (v (finRotate n i)) := by
    rw [ho,hb]
  have hbarrier (l : Fin n) (hli : l ≠ i) (hlp : l ≠ p) :
      Disjoint (openSegment ℝ (v l) (v (finRotate n l)))
        (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) := by
    rw [hsidea,hsideb]
    exact Set.disjoint_union_right.mpr ⟨hopen l p hlp,hopen l i hli⟩
  have hnonincident (l : Fin n) {z : ℝ × ℝ} (hzx : 0 < z.1) (hzy : 0 < z.2)
      (hz : z ∈ segment ℝ (v l) (v (finRotate n l))) : l ≠ i ∧ l ≠ p := by
    constructor
    · intro h
      subst l
      rw [ho,hb] at hz
      exact (ne_of_gt hzx) ((mem_vertical_corner_segment_iff z).mp hz).2.2
    · intro h
      subst l
      rw [hrotp,hpa,ho,segment_symm] at hz
      exact (ne_of_gt hzy) ((mem_horizontal_corner_segment_iff z).mp hz).2.2
  have hnotSpecial (j : Fin n) (hx : 0 < (v j).1) (hy : 0 < (v j).2) :
      j ≠ i ∧ j ≠ p ∧ j ≠ q := by
    refine ⟨?_,?_,?_⟩
    · intro h
      rw [h,ho] at hx
      exact lt_irrefl (0 : ℝ) hx
    · intro h
      rw [h,hpa] at hy
      exact lt_irrefl (0 : ℝ) hy
    · intro h
      rw [h,hqb] at hx
      exact lt_irrefl (0 : ℝ) hx
  let S : Set (Fin n) := {j | j ≠ i ∧ j ≠ p ∧ j ≠ q ∧
    0 ≤ (v j).1 ∧ 0 ≤ (v j).2 ∧ H (v j) ≤ 1}
  have hpositive (j : Fin n) (hj : j ∈ S) : 0 < (v j).1 ∧ 0 < (v j).2 := by
    obtain ⟨hji,hjp,hjq,hx,hy,hsum⟩ := hj
    change (v j).1+(v j).2 ≤ 1 at hsum
    constructor
    · by_contra hnot
      have hx0 : (v j).1 = 0 := le_antisymm (le_of_not_gt hnot) hx
      have hm : v j ∈ segment ℝ (v i) (v (finRotate n i)) := by
        rw [ho,hb]
        exact (mem_vertical_corner_segment_iff (v j)).mpr
          ⟨hy,by linarith only [hsum,hx0],hx0⟩
      exact (hvertex i j hm).elim hji hjq
    · by_contra hnot
      have hy0 : (v j).2 = 0 := le_antisymm (le_of_not_gt hnot) hy
      have hm : v j ∈ segment ℝ (v p) (v (finRotate n p)) := by
        rw [hrotp,hpa,ho,segment_symm]
        exact (mem_horizontal_corner_segment_iff (v j)).mpr
          ⟨hx,by linarith only [hsum,hy0],hy0⟩
      exact (hvertex p j hm).elim hjp (hrotp ▸ hji)
  by_cases hS : S.Nonempty
  · obtain ⟨w,hw,hmin⟩ := Set.exists_min_image S (fun j => H (v j)) (Set.toFinite _) hS
    obtain ⟨hwi,hwp,hwq,hwx,hwy,hwsum⟩ := hw
    have hwpos := hpositive w ⟨hwi,hwp,hwq,hwx,hwy,hwsum⟩
    have hdiagpos (z : ℝ × ℝ) (hz : z ∈ openSegment ℝ (v i) (v w)) :
        0 < z.1 ∧ 0 < z.2 ∧ H z < H (v w) := by
      rw [ho] at hz
      exact corner_radial_openSegment_positive hwpos.1 hwpos.2 hz
    refine ⟨i,w,hwi.symm,hwq.symm,hhead_ne w hwp,?_,?_,?_⟩
    · apply Set.disjoint_left.mpr
      intro z hzd hztrace
      obtain ⟨hzx,hzy,hzH⟩ := hdiagpos z hzd
      have hzsum : z.1+z.2 ≤ 1 := hzH.le.trans hwsum
      have hnotVertex (j : Fin n) : v j ≠ z := by
        intro heq
        have hjpos : 0 < (v j).1 ∧ 0 < (v j).2 := heq.symm ▸ ⟨hzx,hzy⟩
        obtain ⟨hji,hjp,hjq⟩ := hnotSpecial j hjpos.1 hjpos.2
        have hjS : j ∈ S := ⟨hji,hjp,hjq,hjpos.1.le,hjpos.2.le,heq.symm ▸ hzsum⟩
        have hle := hmin j hjS
        rw [heq] at hle
        exact (not_le_of_gt hzH) hle
      obtain ⟨l,hzedge⟩ := Set.mem_iUnion.mp hztrace
      obtain ⟨hli,hlp⟩ := hnonincident l hzx hzy hzedge
      have hzo := mem_openSegment_of_ne_left_right (hnotVertex l)
        (hnotVertex (finRotate n l)) hzedge
      have hav := hbarrier l hli hlp
      have hav' : Disjoint (openSegment ℝ (v (finRotate n l)) (v l))
          (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) := by
        rw [openSegment_symm]
        exact hav
      have hcontrad (j k : Fin n) (hji : j ≠ i)
          (hzk : z ∈ openSegment ℝ (v j) (v k))
          (havjk : Disjoint (openSegment ℝ (v j) (v k))
            (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)))
          (hlow : H (v j) ≤ H z) : False := by
        have hxy := nonneg_endpoint_of_avoids_corner_sides hzx hzy hzsum hzk havjk hlow
        have hjlt : H (v j) < 1 := hlow.trans_lt (hzH.trans_le hwsum)
        have hjp : j ≠ p := by intro h; rw [h,hHp] at hjlt; exact lt_irrefl (1 : ℝ) hjlt
        have hjq : j ≠ q := by intro h; rw [h,hHq] at hjlt; exact lt_irrefl (1 : ℝ) hjlt
        have hjS : j ∈ S := ⟨hji,hjp,hjq,hxy.1,hxy.2,hjlt.le⟩
        exact (not_lt_of_ge (hmin j hjS)) (hlow.trans_lt hzH)
      rcases linearMap_endpoint_le_of_mem_segment H
        (openSegment_subset_segment ℝ _ _ hzo) with hlow | hlow
      · exact hcontrad l (finRotate n l) hli hzo hav hlow
      · exact hcontrad (finRotate n l) l (hhead_ne l hlp)
          (openSegment_symm ℝ (v l) (v (finRotate n l)) ▸ hzo) hav' hlow
    · apply convex_corner_triangle.segment_subset
      · rw [ho]
        norm_num
      · exact ⟨hwx,hwy,hwsum⟩
    · intro z hz
      exact ⟨(hdiagpos z hz).1,(hdiagpos z hz).2.1⟩
  · have hclass (j : Fin n) (htri : 0 ≤ (v j).1 ∧ 0 ≤ (v j).2 ∧ H (v j) ≤ 1) :
        j = i ∨ j = p ∨ j = q := by
      by_cases hji : j = i
      · exact Or.inl hji
      by_cases hjp : j = p
      · exact Or.inr (Or.inl hjp)
      by_cases hjq : j = q
      · exact Or.inr (Or.inr hjq)
      exact False.elim (hS ⟨j,hji,hjp,hjq,htri⟩)
    have hdiagpos (z : ℝ × ℝ) (hz : z ∈ openSegment ℝ (v p) (v q)) :
        0 < z.1 ∧ 0 < z.2 ∧ H z = 1 := by
      rw [hpa,hqb] at hz
      exact corner_base_openSegment_positive hz
    refine ⟨p,q,hpq,?_,hqnext,?_,?_,?_⟩
    · rw [hrotp]
      exact hqi.symm
    · apply Set.disjoint_left.mpr
      intro z hzd hztrace
      obtain ⟨hzx,hzy,hzH⟩ := hdiagpos z hzd
      have hzsum : z.1+z.2 ≤ 1 := hzH.le
      have hnotVertex (j : Fin n) : v j ≠ z := by
        intro heq
        have hjpos : 0 < (v j).1 ∧ 0 < (v j).2 := heq.symm ▸ ⟨hzx,hzy⟩
        obtain ⟨hji,hjp,hjq⟩ := hnotSpecial j hjpos.1 hjpos.2
        have hjtri : 0 ≤ (v j).1 ∧ 0 ≤ (v j).2 ∧ H (v j) ≤ 1 :=
          ⟨hjpos.1.le,hjpos.2.le,heq.symm ▸ hzsum⟩
        exact (hclass j hjtri).elim hji (fun h => h.elim hjp hjq)
      obtain ⟨l,hzedge⟩ := Set.mem_iUnion.mp hztrace
      obtain ⟨hli,hlp⟩ := hnonincident l hzx hzy hzedge
      have hhead := hhead_ne l hlp
      have hzo := mem_openSegment_of_ne_left_right (hnotVertex l)
        (hnotVertex (finRotate n l)) hzedge
      have hav := hbarrier l hli hlp
      have hzo' : z ∈ openSegment ℝ (v (finRotate n l)) (v l) := openSegment_symm ℝ (v l) (v (finRotate n l)) ▸ hzo
      have hav' : Disjoint (openSegment ℝ (v (finRotate n l)) (v l))
          (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) := by
        rw [openSegment_symm]
        exact hav
      have hbaseIndex (j k : Fin n) (hji : j ≠ i)
          (hzk : z ∈ openSegment ℝ (v j) (v k))
          (havjk : Disjoint (openSegment ℝ (v j) (v k))
            (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)))
          (hlow : H (v j) ≤ H z) : j = p ∨ j = q := by
        have hxy := nonneg_endpoint_of_avoids_corner_sides hzx hzy hzsum hzk havjk hlow
        exact (hclass j ⟨hxy.1,hxy.2,hlow.trans hzH.le⟩).resolve_left hji
      have hEnds : (l = p ∨ l = q) ∧ (finRotate n l = p ∨ finRotate n l = q) := by
        rcases linearMap_endpoint_le_of_mem_segment H
          (openSegment_subset_segment ℝ _ _ hzo) with hlow | hlow
        · have hlbase := hbaseIndex l (finRotate n l) hli hzo hav hlow
          have hlH := hbaseHeight l hlbase
          have hrH := linearMap_right_eq_of_mem_openSegment H hzo (hzH.trans hlH.symm)
          refine ⟨hlbase,hbaseIndex (finRotate n l) l hhead hzo' hav' ?_⟩
          rw [hrH,hlH,hzH]
        · have hrbase := hbaseIndex (finRotate n l) l hhead hzo' hav' hlow
          have hrH := hbaseHeight (finRotate n l) hrbase
          have hlH := linearMap_right_eq_of_mem_openSegment H hzo' (hzH.trans hrH.symm)
          refine ⟨hbaseIndex l (finRotate n l) hli hzo hav ?_,hrbase⟩
          rw [hlH,hrH,hzH]
      have hlq : l = q := hEnds.1.resolve_left hlp
      have hrnq : finRotate n l ≠ q := fun h => hli ((finRotate n).injective h)
      have hrp : finRotate n l = p := hEnds.2.resolve_right hrnq
      exact hqnext (hlq ▸ hrp)
    · apply convex_corner_triangle.segment_subset
      · rw [hpa]
        norm_num
      · rw [hqb]
        norm_num
    · intro z hz
      exact ⟨(hdiagpos z hz).1,(hdiagpos z hz).2.1⟩

end LinePackings
