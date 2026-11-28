module

public import LinePackings.Geometry.Circles.StandardCircleClocks

/-! # Exact open-disk and whole-boundary images of a clocked region chart

The canonical boundary clock covers the entire standard disk boundary.
An actual homeomorphism with every prescribed boundary value therefore sends
exactly the open disk to the original open region, with no missing endpoints.
-/

public section

namespace LinePackings

theorem range_standardDiskBoundaryPoint (p : ℝ) (hp : p ≠ 0) :
    Set.range (standardDiskBoundaryPoint p hp) =
      {z : Metric.closedBall (0 : ℂ) 1 | ‖z.val‖ = 1} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact norm_standardDiskBoundaryPoint p hp t
  · intro hz
    let u : UnitSphere ℂ := ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩
    let e := standardCircleClock p hp
    refine ⟨e.symm u,?_⟩
    apply Subtype.ext
    rw [standardDiskBoundaryPoint,closedBallRadialPoint_one]
    change (e (e.symm u)).val = z.val
    rw [e.apply_symm_apply]

theorem clocked_disk_chart_images {Y : Type*} [TopologicalSpace Y] (p : ℝ) (hp : p ≠ 0)
    (c : AddCircle p → Y) (U : Set Y) (ho : IsOpen U) (hfront : frontier U = Set.range c)
    (E : Metric.closedBall (0 : ℂ) 1 ≃ₜ closure U)
    (hE : ∀ t, (E (standardDiskBoundaryPoint p hp t)).val = c t) :
    E '' {z | ‖z.val‖ < 1} = {z : closure U | z.val ∈ U} ∧
      E '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} := by
  have hSphere : E '' {z | ‖z.val‖ = 1} = {z : closure U | z.val ∈ Set.range c} := by
    rw [← range_standardDiskBoundaryPoint p hp]
    ext z
    constructor
    · rintro ⟨x,⟨t,rfl⟩,rfl⟩
      change (E (standardDiskBoundaryPoint p hp t)).val ∈ Set.range c
      rw [hE]
      exact Set.mem_range_self t
    · rintro ⟨t,ht⟩
      exact ⟨standardDiskBoundaryPoint p hp t,Set.mem_range_self t,Subtype.ext ((hE t).trans ht)⟩
  refine ⟨?_,hSphere⟩
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (E x).val ∈ U
    by_contra hnot
    have hb : (E x).val ∈ Set.range c := by
      rw [← hfront,ho.frontier_eq]
      exact ⟨(E x).property,hnot⟩
    have hm : E x ∈ E '' {z | ‖z.val‖ = 1} := hSphere.symm ▸ hb
    obtain ⟨y,hy,heq⟩ := hm
    rw [E.injective heq] at hy
    exact (ne_of_lt hx) hy
  · intro hz
    have hle : ‖(E.symm z).val‖ ≤ 1 := by
      exact mem_closedBall_zero_iff.mp (E.symm z).property
    have hne : ‖(E.symm z).val‖ ≠ 1 := by
      intro heq
      have hm : z ∈ E '' {z | ‖z.val‖ = 1} := ⟨E.symm z,heq,E.apply_symm_apply z⟩
      have hb : z.val ∈ Set.range c := (Set.ext_iff.mp hSphere z).mp hm
      rw [← hfront,ho.frontier_eq] at hb
      exact hb.2 hz
    exact ⟨E.symm z,lt_of_le_of_ne hle hne,E.apply_symm_apply z⟩

end LinePackings
