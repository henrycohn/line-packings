module

public import LinePackings.Geometry.Topology.RadialDiskHomeomorph
public import LinePackings.Geometry.Circles.StandardCircleClocks
public import Mathlib.Analysis.Convex.GaugeRescale

/-! # A convex disk chart with its entire prescribed boundary parametrization

An ambient convex-body normalization first gives the standard disk. The
actual boundary map is then a whole circle homeomorphism; its proved radial
extension corrects the disk chart on every boundary point simultaneously.
No boundary-compatible disk chart is an input.
-/

public section

namespace LinePackings

theorem exists_convex_disk_chart_with_boundary (C : Set ℂ) (hC : IsCompact C)
    (hconv : Convex ℝ C) (hne : (interior C).Nonempty)
    (c : UnitSphere ℂ → ℂ) (hc : Topology.IsClosedEmbedding c) (hrange : Set.range c = frontier C) :
    ∃ g : Metric.closedBall (0 : ℂ) 1 → ℂ, Topology.IsClosedEmbedding g ∧
      Set.range g = C ∧
      g '' {z | ‖z.val‖ < 1} = interior C ∧
      g '' {z | ‖z.val‖ = 1} = frontier C ∧
      ∀ u : UnitSphere ℂ, g (closedBallRadialPoint u 1) = c u := by
  obtain ⟨h,hi,hbody,hfront⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hconv hne hC.isBounded
  rw [hC.isClosed.closure_eq] at hbody
  have hpoint (u : UnitSphere ℂ) : h (c u) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [← hfront]
    apply Set.mem_image_of_mem h
    rw [← hrange]
    exact Set.mem_range_self u
  let b : UnitSphere ℂ → UnitSphere ℂ := fun u => ⟨h (c u),hpoint u⟩
  have hbcont : Continuous b := (h.continuous.comp hc.continuous).subtype_mk _
  have hbinj : Function.Injective b := by
    intro u v huv
    exact hc.injective (h.injective (congrArg Subtype.val huv))
  have hbsurj : Function.Surjective b := by
    intro v
    have hv : v.val ∈ h '' frontier C := hfront.symm ▸ v.property
    obtain ⟨x,hx,hxv⟩ := hv
    rw [← hrange] at hx
    obtain ⟨u,rfl⟩ := hx
    exact ⟨u,Subtype.ext hxv⟩
  let : CompactSpace (UnitSphere ℂ) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  let e : UnitSphere ℂ ≃ₜ UnitSphere ℂ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b ⟨hbinj,hbsurj⟩) hbcont
  obtain ⟨H,⟨hH,hNorm,hOpen,hSphere⟩,_⟩ := existsUnique_radial_disk_homeomorph e
  let g : Metric.closedBall (0 : ℂ) 1 → ℂ := fun z => h.symm (H z).val
  have hgcont : Continuous g := h.symm.continuous.comp (continuous_subtype_val.comp H.continuous)
  have hginj : Function.Injective g := by
    intro x y heq
    exact H.injective (Subtype.ext (h.symm.injective heq))
  let : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hback (S : Set ℂ) : h.symm '' (h '' S) = S := by
    simp only [Set.image_image,Homeomorph.symm_apply_apply,Set.image_id']
  have hDiskRange : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ''
      (Set.univ : Set (Metric.closedBall (0 : ℂ) 1)) = Metric.closedBall 0 1 := by
    rw [Set.image_univ,Subtype.range_coe_subtype]
    rfl
  have hOpenRange : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ''
      {z | ‖z.val‖ < 1} = Metric.ball 0 1 := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact mem_ball_zero_iff.mpr hx
    · intro hz
      exact ⟨⟨z,Metric.ball_subset_closedBall hz⟩,mem_ball_zero_iff.mp hz,rfl⟩
  have hSphereRange : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ''
      {z | ‖z.val‖ = 1} = Metric.sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact mem_sphere_zero_iff_norm.mpr hx
    · intro hz
      have hn := mem_sphere_zero_iff_norm.mp hz
      exact ⟨⟨z,by rw [Metric.mem_closedBall,dist_zero_right,hn]⟩,hn,rfl⟩
  have htransport (S : Set (Metric.closedBall (0 : ℂ) 1)) :
      g '' S = h.symm '' ((Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) '' (H '' S)) := by
    rw [Set.image_image,Set.image_image]
  have hHuniv : H '' (Set.univ : Set (Metric.closedBall (0 : ℂ) 1)) = Set.univ := by
    ext z
    constructor
    · intro _; exact Set.mem_univ z
    · intro _; exact ⟨H.symm z,Set.mem_univ _,H.apply_symm_apply z⟩
  refine ⟨g,hgcont.isClosedEmbedding hginj,?_,?_,?_,?_⟩
  · rw [← Set.image_univ,htransport,hHuniv,hDiskRange,← hbody,hback]
  · rw [htransport,hOpen,hOpenRange,← hi,hback]
  · rw [htransport,hSphere,hSphereRange,← hfront,hback]
  · intro u
    change h.symm (H (closedBallRadialPoint u 1)).val = c u
    rw [hH,closedBallRadialPoint_one]
    change h.symm (h (c u)) = c u
    exact h.symm_apply_apply (c u)


theorem exists_convex_disk_chart_with_clock (C : Set ℂ) (hC : IsCompact C)
    (hconv : Convex ℝ C) (hne : (interior C).Nonempty)
    (p : ℝ) (hp : p ≠ 0) (c : AddCircle p → ℂ) (hc : Topology.IsClosedEmbedding c)
    (hrange : Set.range c = frontier C) :
    ∃ g : Metric.closedBall (0 : ℂ) 1 → ℂ, Topology.IsClosedEmbedding g ∧
      Set.range g = C ∧ g '' {z | ‖z.val‖ < 1} = interior C ∧
      g '' {z | ‖z.val‖ = 1} = frontier C ∧
      ∀ t : AddCircle p, g (standardDiskBoundaryPoint p hp t) = c t := by
  let e := standardCircleClock p hp
  let d : UnitSphere ℂ → ℂ := c ∘ e.symm
  have hd : Topology.IsClosedEmbedding d := hc.comp e.symm.isClosedEmbedding
  have hdrange : Set.range d = Set.range c := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨e.symm u,rfl⟩
    · rintro ⟨t,rfl⟩
      refine ⟨e t,?_⟩
      change c (e.symm (e t)) = c t
      rw [e.symm_apply_apply]
  obtain ⟨g,hg,hgrange,hgopen,hgsphere,hgboundary⟩ :=
    exists_convex_disk_chart_with_boundary C hC hconv hne d hd (hdrange.trans hrange)
  refine ⟨g,hg,hgrange,hgopen,hgsphere,?_⟩
  intro t
  change g (closedBallRadialPoint (e t) 1) = c t
  rw [hgboundary]
  change c (e.symm (e t)) = c t
  rw [e.symm_apply_apply]

end LinePackings
