module

public import LinePackings.Geometry.Spherical.UnitSphere
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Normed.Module.Normalize

/-! # Literal radial normalization of an entire convex-body boundary

Compactness, convexity and origin interior produce the complete boundary
homeomorphism with the unit sphere. Its forward value is normalization,
and its inverse is the explicit positive reciprocal gauge scaling.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_convexBody_radial_homeomorph {C : Set E} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hzero : (0 : E) ∈ interior C) :
    ∃ e : {x : E // x ∈ frontier C} ≃ₜ UnitSphere E,
      (∀ x, (e x).val = NormedSpace.normalize x.val) ∧
      ∀ z, (e.symm z).val = (gauge C z.val)⁻¹ • z.val := by
  have hnhds : C ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.mp hzero
  have hgauge {x : E} : gauge C x = 1 ↔ x ∈ frontier C :=
    gauge_eq_one_iff_mem_frontier hconv hnhds
  have hne {x : E} (hx : x ∈ frontier C) : x ≠ 0 := by
    intro heq
    have h := hgauge.mpr hx
    rw [heq,gauge_zero] at h
    exact zero_ne_one h
  let f : {x : E // x ∈ frontier C} → UnitSphere E := fun x =>
    ⟨NormedSpace.normalize x.val,by
      rw [mem_sphere_zero_iff_norm]
      exact NormedSpace.norm_normalize (hne x.property)⟩
  have hinj : Function.Injective f := by
    intro x y heq
    have hnorm : NormedSpace.normalize x.val = NormedSpace.normalize y.val := congrArg Subtype.val heq
    have hg := congrArg (gauge C) hnorm
    simp only [NormedSpace.normalize,gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      smul_eq_mul,hgauge.mpr x.property,hgauge.mpr y.property,mul_one] at hg
    have hn : ‖x.val‖ = ‖y.val‖ := inv_injective hg
    apply Subtype.ext
    calc
      x.val = ‖x.val‖ • NormedSpace.normalize x.val := (NormedSpace.norm_smul_normalize _).symm
      _ = ‖y.val‖ • NormedSpace.normalize y.val := by rw [hn,hnorm]
      _ = y.val := NormedSpace.norm_smul_normalize _
  have hpos (z : UnitSphere E) : 0 < gauge C z.val :=
    (gauge_pos (absorbent_nhds_zero hnhds) (NormedSpace.isVonNBounded_of_isBounded ℝ hC.isBounded)).mpr
      (unitSphere_ne_zero z)
  have hfront (z : UnitSphere E) : (gauge C z.val)⁻¹ • z.val ∈ frontier C := by
    apply hgauge.mp
    rw [gauge_smul_of_nonneg (inv_pos.mpr (hpos z)).le,smul_eq_mul,inv_mul_cancel₀ (ne_of_gt (hpos z))]
  have hright (z : UnitSphere E) : f ⟨(gauge C z.val)⁻¹ • z.val,hfront z⟩ = z := by
    apply Subtype.ext
    change NormedSpace.normalize ((gauge C z.val)⁻¹ • z.val) = z.val
    rw [NormedSpace.normalize_smul_of_pos (inv_pos.mpr (hpos z)),
      NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm z)]
  have hsurj : Function.Surjective f := fun z => ⟨⟨_,hfront z⟩,hright z⟩
  have hcont : Continuous f := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hne x.property))).smul
      continuous_subtype_val
  have hcompact : IsCompact (frontier C) := hC.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans hC.isClosed.closure_subset)
  let : CompactSpace {x : E // x ∈ frontier C} := isCompact_iff_compactSpace.mp hcompact
  have hh : IsHomeomorph f := isHomeomorph_iff_continuous_bijective.mpr ⟨hcont,hinj,hsurj⟩
  let e := IsHomeomorph.homeomorph f hh
  refine ⟨e,fun _ => rfl,?_⟩
  intro z
  have heq : (⟨(gauge C z.val)⁻¹ • z.val,hfront z⟩ : {x : E // x ∈ frontier C}) = e.symm z := by
    apply e.injective
    exact (hright z).trans (e.apply_symm_apply z).symm
  exact (congrArg Subtype.val heq).symm

theorem normalize_injOn_convexBody_frontier {C : Set E} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hzero : (0 : E) ∈ interior C) :
    Set.InjOn (NormedSpace.normalize : E → E) (frontier C) := by
  obtain ⟨e,hvalue,_⟩ := exists_convexBody_radial_homeomorph hC hconv hzero
  intro x hx y hy hxy
  have heq : e ⟨x,hx⟩ = e ⟨y,hy⟩ := Subtype.ext
    ((hvalue ⟨x,hx⟩).trans (hxy.trans (hvalue ⟨y,hy⟩).symm))
  exact congrArg Subtype.val (e.injective heq)

theorem normalize_image_convexBody_frontier {C : Set E} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hzero : (0 : E) ∈ interior C) :
    NormedSpace.normalize '' frontier C = Metric.sphere (0 : E) 1 := by
  obtain ⟨e,hvalue,_⟩ := exists_convexBody_radial_homeomorph hC hconv hzero
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := (e ⟨x,hx⟩).property
    rwa [hvalue] at h
  · intro hz
    obtain ⟨x,hx⟩ := e.surjective ⟨z,hz⟩
    exact ⟨x.val,x.property,(hvalue x).symm.trans (congrArg Subtype.val hx)⟩

end LinePackings
