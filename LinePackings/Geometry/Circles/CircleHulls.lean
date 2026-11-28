module

public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Full planar hulls of finite circle sets

Three distinct points on a circle give full real affine span in the complex
plane. The hull has a genuine nonempty interior, regardless of whether
the circle center lies in it. Convex-body normalization gives one ambient
homeomorphism carrying its interior, whole hull and frontier to the disk.
-/

public section

namespace LinePackings

theorem intrinsicFrontier_eq_frontier_of_affineSpan_eq_top {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : affineSpan ℝ S = ⊤) :
    intrinsicFrontier ℝ S = frontier S := by
  rw [intrinsicFrontier,hS]
  let e : (⊤ : AffineSubspace ℝ E) ≃ₜ E := Homeomorph.Set.univ E
  change e '' frontier (e ⁻¹' S) = frontier S
  rw [e.image_frontier,e.image_preimage]

theorem affineSpan_circle_generators_eq_top {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    affineSpan ℝ K = ⊤ := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := (Set.two_lt_ncard_iff hK).mp (by omega)
  have hcos : EuclideanGeometry.Cospherical K := by
    refine ⟨0,r,?_⟩
    intro w hw
    rw [dist_zero_right]
    exact hnorm w hw
  have ha := hcos.affineIndependent_of_mem_of_ne hx hy hz hxy hxz hyz
  have htop := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
    norm_num only [Fintype.card_fin,Complex.finrank_real_complex])
  apply top_unique
  rw [← htop]
  apply affineSpan_mono ℝ
  rintro w ⟨i,rfl⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem circleHull_interior_nonempty {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    (interior (convexHull ℝ K)).Nonempty :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    (affineSpan_circle_generators_eq_top hK hcard hnorm)

theorem exists_circleHull_disk_normalization {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    ∃ h : ℂ ≃ₜ ℂ, h '' interior (convexHull ℝ K) = Metric.ball 0 1 ∧
      h '' convexHull ℝ K = Metric.closedBall 0 1 ∧
      h '' frontier (convexHull ℝ K) = Metric.sphere 0 1 := by
  obtain ⟨h,hi,hc,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_convexHull ℝ K) (circleHull_interior_nonempty hK hcard hnorm)
    (hK.isCompact_convexHull ℝ).isBounded
  rw [(hK.isCompact_convexHull ℝ).isClosed.closure_eq] at hc
  exact ⟨h,hi,hc,hf⟩

theorem isConnected_circleHull_frontier {K : Set ℂ} (hK : K.Finite)
    (hcard : 3 ≤ K.ncard) {r : ℝ} (hnorm : ∀ z ∈ K, ‖z‖ = r) :
    IsConnected (frontier (convexHull ℝ K)) := by
  obtain ⟨h,_,_,hfrontier⟩ := exists_circleHull_disk_normalization hK hcard hnorm
  rw [← h.isConnected_image,hfrontier]
  exact isConnected_sphere (by norm_num only [Complex.rank_real_complex]) 0 zero_le_one

end LinePackings
