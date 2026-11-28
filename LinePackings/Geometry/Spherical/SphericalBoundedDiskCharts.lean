module

public import LinePackings.Geometry.Topology.PolygonBoundedDiskCharts
public import LinePackings.Geometry.Spherical.UnitSphere
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Transporting the same whole clocked bounded disk to the original sphere

Every interior point and every boundary parameter retain the same supplied
whole-sphere map. The closure is the literal closure of the actual finite
bounded region, and its entire open disk and original curve are identified.
-/

public section

namespace LinePackings

open scoped OnePoint

theorem exists_lifted_clocked_region_disk_chart {V : Type*} [NormedAddCommGroup V]
    (p : ℝ) (hp : p ≠ 0) (c : AddCircle p → ℂ) (F : AddCircle p → UnitSphere V)
    (T : UnitSphere V ≃ₜ OnePoint ℂ) (hTF : ∀ t, T (F t) = (c t : OnePoint ℂ))
    (U : Set ℂ) (ho : IsOpen U) (hfront : frontier U = Set.range c) (hcompact : IsCompact (closure U))
    (E : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hE : ∀ t, (E (standardDiskBoundaryPoint p hp t)).val = c t) :
    let S := T ⁻¹' ((↑) '' U)
    ∃ H : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S,
      (∀ z, (H z).val = T.symm ((E z).val : OnePoint ℂ)) ∧
      H '' {z | ‖z.val‖ < 1} = {z : closure S | z.val ∈ S} ∧
      H '' {z | ‖z.val‖ = 1} = {z : closure S | z.val ∈ Set.range F} ∧
      (∀ t, (H (standardDiskBoundaryPoint p hp t)).val = F t) ∧
      T.symm ∞ ∉ closure S := by
  let O : Set (OnePoint ℂ) := (↑) '' U
  let K : Set (OnePoint ℂ) := (↑) '' closure U
  let S := T ⁻¹' O
  have hKclosed : IsClosed K := (hcompact.image OnePoint.continuous_coe).isClosed
  have hOopen : IsOpen O := OnePoint.isOpen_image_coe.mpr ho
  have hclO : closure O = K := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.image_mono subset_closure) hKclosed
    · exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hclS : closure S = T ⁻¹' K := by rw [← T.preimage_closure,hclO]
  have hfO : frontier O = (↑) '' Set.range c := by
    rw [hOopen.frontier_eq,hclO,← hfront,ho.frontier_eq]
    exact (Set.image_sdiff OnePoint.coe_injective (closure U) U).symm
  have hfS : frontier S = Set.range F := by
    rw [← T.preimage_frontier,hfO]
    ext z
    constructor
    · rintro ⟨w,⟨t,rfl⟩,heq⟩
      exact ⟨t,T.injective ((hTF t).trans heq)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨c t,Set.mem_range_self t,(hTF t).symm⟩
  let g (z : Metric.closedBall (0 : ℂ) 1) : UnitSphere V := T.symm ((E z).val : OnePoint ℂ)
  have hgcont : Continuous g := T.symm.continuous.comp
    (OnePoint.continuous_coe.comp (continuous_subtype_val.comp E.continuous))
  have hginj : Function.Injective g := by
    intro x y hxy
    exact E.injective (Subtype.ext (OnePoint.coe_injective (T.symm.injective hxy)))
  let : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hg : Topology.IsClosedEmbedding g := hgcont.isClosedEmbedding hginj
  have hgrange : Set.range g = closure S := by
    rw [hclS]
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(E x).val,(E x).property,(T.apply_symm_apply _).symm⟩
    · rintro ⟨w,hw,heq⟩
      refine ⟨E.symm ⟨w,hw⟩,?_⟩
      change T.symm ((E (E.symm ⟨w,hw⟩)).val : OnePoint ℂ) = z
      rw [E.apply_symm_apply]
      exact (congrArg T.symm heq).trans (T.symm_apply_apply z)
  let H : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure S :=
    hg.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgrange)
  have hHvalue (z : Metric.closedBall (0 : ℂ) 1) : (H z).val = g z := rfl
  have hHclock (t : AddCircle p) : (H (standardDiskBoundaryPoint p hp t)).val = F t := by
    rw [hHvalue]
    apply T.injective
    change T (T.symm ((E (standardDiskBoundaryPoint p hp t)).val : OnePoint ℂ)) = T (F t)
    rw [T.apply_symm_apply,hE,hTF]
  obtain ⟨hHopen,hHsphere⟩ := clocked_disk_chart_images p hp F S
    (hOopen.preimage T.continuous) hfS H hHclock
  refine ⟨H,hHvalue,hHopen,hHsphere,hHclock,?_⟩
  rw [hclS]
  change T (T.symm ∞) ∉ K
  rw [T.apply_symm_apply]
  rintro ⟨z,_,hz⟩
  exact (OnePoint.coe_ne_infty z) hz

end LinePackings
