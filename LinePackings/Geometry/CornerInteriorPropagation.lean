module

public import LinePackings.Geometry.ExtremeCornerRegions
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Propagating the actual bounded side along the constructed diagonal

A radial chord meets the proved positive local side near its original
corner. An empty strict triangle meets that same side and lies in the
same component; its positive closed base is obtained by an actual radial
limit. No interior-diagonal certificate is a supplied premise.
-/

public section

namespace LinePackings

open Filter Topology

theorem radial_diagonal_subset_of_corner_square {B U : Set ℂ}
    (hcomponent : ∀ x ∈ U, connectedComponentIn Bᶜ x = U)
    (A : ℂ ≃ᵃ[ℝ] ℝ × ℝ) (o w : ℂ) (hAo : A o = (0,0))
    {r : ℝ} (hr : 0 < r)
    (hside : U ∩ A ⁻¹' planeSquare r = A ⁻¹' (planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2}))
    (havoid : Disjoint (openSegment ℝ o w) B)
    (hpos : ∀ z ∈ openSegment ℝ o w, 0 < (A z).1 ∧ 0 < (A z).2) :
    openSegment ℝ o w ⊆ U := by
  have hAcont : Continuous A := (AffineMap.continuous_linear_iff (f := A.toAffineMap)).mp
    A.linear.toLinearMap.continuous_of_finiteDimensional
  let W := A ⁻¹' planeSquare r
  have hW : IsOpen W := (isOpen_planeSquare r).preimage hAcont
  have hoW : o ∈ W := by change A o ∈ planeSquare r; rw [hAo]; exact zero_mem_planeSquare hr
  have hline : Continuous (fun t : ℝ => AffineMap.lineMap o w t) := by
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun t : ℝ => AffineMap.lineMap o w t) (𝓝[>] 0) (𝓝 o) := by
    simpa only [AffineMap.lineMap_apply_zero] using
      (hline.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have htOne : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  have htPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,htW,ht1,ht0⟩ := ((hlim.eventually (hW.mem_nhds hoW)).and (htOne.and htPos)).exists
  have ht : (t : ℝ) ∈ Set.Ioo 0 1 := ⟨ht0,ht1⟩
  have hzD := lineMap_mem_openSegment ℝ o w ht
  have hzside : AffineMap.lineMap o w t ∈ A ⁻¹' (planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2}) :=
    ⟨htW,hpos _ hzD⟩
  have hzU : AffineMap.lineMap o w t ∈ U := ((hside.symm ▸ hzside) :
    AffineMap.lineMap o w t ∈ U ∩ A ⁻¹' planeSquare r).1
  have hsub := (convex_openSegment (𝕜 := ℝ) o w).isPreconnected.subset_connectedComponentIn hzD
    havoid.subset_compl_right
  change openSegment ℝ o w ⊆ connectedComponentIn Bᶜ (AffineMap.lineMap o w t) at hsub
  rw [hcomponent _ hzU] at hsub
  exact hsub

theorem positive_corner_triangle_subset_closure_region {B U : Set ℂ}
    (hcomponent : ∀ x ∈ U, connectedComponentIn Bᶜ x = U)
    (A : ℂ ≃ᵃ[ℝ] ℝ × ℝ) (o : ℂ) (hAo : A o = (0,0))
    {r : ℝ} (hr : 0 < r)
    (hside : U ∩ A ⁻¹' planeSquare r = A ⁻¹' (planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2}))
    (havoid : Disjoint {z : ℂ | 0 < (A z).1 ∧ 0 < (A z).2 ∧ (A z).1+(A z).2 < 1} B) :
    ∀ z : ℂ, 0 < (A z).1 → 0 < (A z).2 → (A z).1+(A z).2 ≤ 1 → z ∈ closure U := by
  let Q : Set ℂ := {z | 0 < (A z).1 ∧ 0 < (A z).2 ∧ (A z).1+(A z).2 < 1}
  have hconv : Convex ℝ Q :=
    (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
        ((convex_Iio (1 : ℝ)).linear_preimage
          (LinearMap.fst ℝ ℝ ℝ+LinearMap.snd ℝ ℝ ℝ)))).affine_preimage A.toAffineMap
  let ρ := min r (1/2)
  have hρ : 0 < ρ := lt_min hr (half_pos zero_lt_one)
  have hρr : ρ ≤ r := min_le_left _ _
  have hρ1 : ρ ≤ 1/2 := min_le_right _ _
  let x := A.symm (ρ/2,ρ/2)
  have hxA : A x = (ρ/2,ρ/2) := A.apply_symm_apply _
  have hxQ : x ∈ Q := by
    change 0 < (A x).1 ∧ 0 < (A x).2 ∧ (A x).1+(A x).2 < 1
    rw [hxA]
    exact ⟨half_pos hρ,half_pos hρ,by change ρ/2+ρ/2 < 1; linarith only [hρ1]⟩
  have hxside : x ∈ A ⁻¹' (planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2}) := by
    change A x ∈ planeSquare r ∩ {z | 0 < z.1 ∧ 0 < z.2}
    rw [hxA]
    refine ⟨?_,half_pos hρ,half_pos hρ⟩
    change (-r < ρ/2 ∧ ρ/2 < r) ∧ (-r < ρ/2 ∧ ρ/2 < r)
    constructor <;> constructor <;> linarith only [hr,hρ,hρr]
  have hxU : x ∈ U := ((hside.symm ▸ hxside) : x ∈ U ∩ A ⁻¹' planeSquare r).1
  have hQsub : Q ⊆ U := by
    have hsub := hconv.isPreconnected.subset_connectedComponentIn hxQ havoid.subset_compl_right
    change Q ⊆ connectedComponentIn Bᶜ x at hsub
    rw [hcomponent _ hxU] at hsub
    exact hsub
  intro z hz1 hz2 hzsum
  have hline : Continuous (fun t : ℝ => AffineMap.lineMap o z t) := by
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun t : ℝ => AffineMap.lineMap o z t) (𝓝[<] 1) (𝓝 z) := by
    simpa only [AffineMap.lineMap_apply_one] using
      (hline.continuousAt (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with t ht1 ht0
  change t < 1 at ht1
  change 0 < t at ht0
  apply hQsub
  have hAline : A (AffineMap.lineMap o z t) = t • A z := by
    have h := A.toAffineMap.apply_lineMap o z t
    change A (AffineMap.lineMap o z t) = AffineMap.lineMap (A o) (A z) t at h
    rw [hAo] at h
    have heq : AffineMap.lineMap ((0,0) : ℝ × ℝ) (A z) t = t • A z := by
      change AffineMap.lineMap (0 : ℝ × ℝ) (A z) t = _
      rw [AffineMap.lineMap_apply_module,smul_zero,zero_add]
    exact h.trans heq
  change 0 < (A (AffineMap.lineMap o z t)).1 ∧ 0 < (A (AffineMap.lineMap o z t)).2 ∧
    (A (AffineMap.lineMap o z t)).1+(A (AffineMap.lineMap o z t)).2 < 1
  rw [hAline]
  change 0 < t*(A z).1 ∧ 0 < t*(A z).2 ∧ t*(A z).1+t*(A z).2 < 1
  refine ⟨mul_pos ht0 hz1,mul_pos ht0 hz2,?_⟩
  calc
    t*(A z).1+t*(A z).2 = t*((A z).1+(A z).2) := (mul_add _ _ _).symm
    _ ≤ t*1 := mul_le_mul_of_nonneg_left hzsum ht0.le
    _ < 1 := by rw [mul_one]; exact ht1

end LinePackings
