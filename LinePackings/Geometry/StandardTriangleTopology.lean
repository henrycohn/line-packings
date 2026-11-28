module

public import LinePackings.Geometry.Topology.TriangleCornerGeometry
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-! # The complete interior and frontier of the standard affine triangle

The three whole edges, including the base, are exactly the frontier.
The strict three inequalities are the entire ambient interior, and an
explicit point proves it nonempty.
-/

public section

namespace LinePackings

theorem isCompact_corner_triangle :
    IsCompact {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} := by
  rw [corner_triangle_eq_convexHull]
  exact (((Set.finite_singleton ((0,1) : ℝ × ℝ)).insert (0,0)).insert (1,0)).isCompact_convexHull ℝ

theorem interior_corner_triangle :
    interior {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} =
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1} := by
  let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun z => (z.1+z.2,z.2)
      invFun := fun z => (z.1-z.2,z.2)
      left_inv := by intro z; apply Prod.ext; exact add_sub_cancel_right z.1 z.2; rfl
      right_inv := by intro z; apply Prod.ext; exact sub_add_cancel z.1 z.2; rfl
      continuous_toFun := (continuous_fst.add continuous_snd).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd }
  have hfst : IsOpenMap (Prod.fst : ℝ × ℝ → ℝ) := isOpenMap_fst
  have hsnd : IsOpenMap (Prod.snd : ℝ × ℝ → ℝ) := isOpenMap_snd
  have hsum : IsOpenMap (fun z : ℝ × ℝ => z.1+z.2) := hfst.comp H.isOpenMap
  change interior ((Prod.fst ⁻¹' Set.Ici (0 : ℝ)) ∩
    ((Prod.snd ⁻¹' Set.Ici (0 : ℝ)) ∩ ((fun z : ℝ × ℝ => z.1+z.2) ⁻¹' Set.Iic 1))) = _
  rw [interior_inter,interior_inter,
    ← hfst.preimage_interior_eq_interior_preimage continuous_fst,
    ← hsnd.preimage_interior_eq_interior_preimage continuous_snd,
    ← hsum.preimage_interior_eq_interior_preimage (continuous_fst.add continuous_snd),
    interior_Ici,interior_Iic]
  rfl

theorem corner_triangle_interior_nonempty :
    (interior {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1}).Nonempty := by
  rw [interior_corner_triangle]
  exact ⟨(1/4,1/4),by norm_num⟩

theorem frontier_corner_triangle :
    frontier {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1+z.2 ≤ 1} =
      (segment ℝ (0,0) (1,0) ∪ segment ℝ (0,0) (0,1)) ∪ segment ℝ (1,0) (0,1) := by
  rw [isCompact_corner_triangle.isClosed.frontier_eq,interior_corner_triangle]
  ext z
  constructor
  · rintro ⟨⟨hx,hy,hsum⟩,hnot⟩
    by_cases hy0 : z.2 = 0
    · exact Or.inl (Or.inl ((mem_horizontal_corner_segment_iff z).mpr
        ⟨hx,by linarith only [hsum,hy0],hy0⟩))
    by_cases hx0 : z.1 = 0
    · exact Or.inl (Or.inr ((mem_vertical_corner_segment_iff z).mpr
        ⟨hy,by linarith only [hsum,hx0],hx0⟩))
    have hxpos : 0 < z.1 := lt_of_le_of_ne hx (Ne.symm hx0)
    have hypos : 0 < z.2 := lt_of_le_of_ne hy (Ne.symm hy0)
    have heq : z.1+z.2 = 1 := by
      by_contra hne
      exact hnot ⟨hxpos,hypos,lt_of_le_of_ne hsum hne⟩
    exact Or.inr ((mem_corner_base_iff z).mpr ⟨hx,hy,heq⟩)
  · rintro ((hz | hz) | hz)
    · obtain ⟨hx,hx1,hy0⟩ := (mem_horizontal_corner_segment_iff z).mp hz
      refine ⟨⟨hx,by rw [hy0],by rw [hy0,add_zero]; exact hx1⟩,?_⟩
      intro hstrict
      exact (ne_of_gt hstrict.2.1) hy0
    · obtain ⟨hy,hy1,hx0⟩ := (mem_vertical_corner_segment_iff z).mp hz
      refine ⟨⟨by rw [hx0],hy,by rw [hx0,zero_add]; exact hy1⟩,?_⟩
      intro hstrict
      exact (ne_of_gt hstrict.1) hx0
    · obtain ⟨hx,hy,hsum⟩ := (mem_corner_base_iff z).mp hz
      exact ⟨⟨hx,hy,hsum.le⟩,fun hstrict => (not_lt_of_ge hsum.ge) hstrict.2.2⟩

end LinePackings
