module

public import LinePackings.Geometry.Spherical.Gnomonic
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.Constructions
import Mathlib.Tactic.Ring

/-! # Whole-plane normalization onto an open hemisphere

For the actual height-one plane of a nonzero normal, the scaling into
the unit-pole gnomonic plane is by the normal's norm. Both the full
forward map and its inverse are explicit; no zero-vector fallback occurs.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_heightPlane_normalization_homeomorph (A : AffineSubspace ℝ E)
    (ν : E) (hν : ν ≠ 0) (hplane : (A : Set E) = {x | inner ℝ ν x = 1}) :
    ∃ p : UnitSphere E, ∃ e : A ≃ₜ OpenHemisphere p,
      p.val = NormedSpace.normalize ν ∧
      (∀ x : A, (e x).val.val = NormedSpace.normalize x.val) ∧
      ∀ y : OpenHemisphere p, (e.symm y).val = (inner ℝ ν y.val.val)⁻¹ • y.val.val := by
  let scale := ‖ν‖
  have hscale : 0 < scale := norm_pos_iff.mpr hν
  have hscalene : scale ≠ 0 := ne_of_gt hscale
  let p : UnitSphere E := ⟨NormedSpace.normalize ν,by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize hν⟩
  have hinner (x : E) : inner ℝ p.val x = scale⁻¹ * inner ℝ ν x := by
    change inner ℝ (‖ν‖⁻¹ • ν) x = _
    rw [real_inner_smul_left]
  have hheight (x : A) : inner ℝ ν x.val = 1 := by
    have h := x.property
    change x.val ∈ (A : Set E) at h
    rwa [hplane] at h
  have hforward (x : A) : inner ℝ p.val (scale • x.val) = 1 := by
    rw [real_inner_smul_right,hinner,hheight,mul_one,mul_inv_cancel₀ hscalene]
  have hinverse (z : GnomonicPlane p) : scale⁻¹ • z.val ∈ A := by
    change scale⁻¹ • z.val ∈ (A : Set E)
    rw [hplane]
    change inner ℝ ν (scale⁻¹ • z.val) = 1
    rw [real_inner_smul_right,← hinner]
    exact z.property
  let T : A ≃ₜ GnomonicPlane p :=
    { toFun := fun x => ⟨scale • x.val,hforward x⟩
      invFun := fun z => ⟨scale⁻¹ • z.val,hinverse z⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change scale⁻¹ • (scale • x.val) = x.val
        rw [smul_smul,inv_mul_cancel₀ hscalene,one_smul]
      right_inv := by
        intro z
        apply Subtype.ext
        change scale • (scale⁻¹ • z.val) = z.val
        rw [smul_smul,mul_inv_cancel₀ hscalene,one_smul]
      continuous_toFun := (continuous_const.smul continuous_subtype_val).subtype_mk hforward
      continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk hinverse }
  let e : A ≃ₜ OpenHemisphere p := T.trans (gnomonicHomeomorph p).symm
  refine ⟨p,e,rfl,?_,?_⟩
  · intro x
    change NormedSpace.normalize (scale • x.val) = NormedSpace.normalize x.val
    exact NormedSpace.normalize_smul_of_pos hscale x.val
  · intro y
    change scale⁻¹ • ((inner ℝ p.val y.val.val)⁻¹ • y.val.val) = _
    rw [smul_smul,hinner,mul_inv_rev,inv_inv]
    have hcoef : scale⁻¹ * ((inner ℝ ν y.val.val)⁻¹ * scale) = (inner ℝ ν y.val.val)⁻¹ := by
      rw [mul_left_comm,inv_mul_cancel₀ hscalene,mul_one]
    rw [hcoef]

theorem exists_openEmbedding_heightPlane_normalization (A : AffineSubspace ℝ E)
    (ν : E) (hν : ν ≠ 0) (hplane : (A : Set E) = {x | inner ℝ ν x = 1}) :
    ∃ m : A → UnitSphere E, Topology.IsOpenEmbedding m ∧
      (∀ x : A, (m x).val = NormedSpace.normalize x.val) ∧
      Set.range m = {z : UnitSphere E | 0 < inner ℝ ν z.val} := by
  obtain ⟨p,e,hp,hvalue,_⟩ := exists_heightPlane_normalization_homeomorph A ν hν hplane
  let m : A → UnitSphere E := fun x => (e x).val
  have hm := (isOpen_hemisphere p).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hpos (z : UnitSphere E) : 0 < inner ℝ p.val z.val ↔ 0 < inner ℝ ν z.val := by
    rw [hp,NormedSpace.normalize,real_inner_smul_left,
      mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hν))]
  refine ⟨m,hm,hvalue,?_⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact (hpos (m x)).mp (e x).property
  · intro hz
    obtain ⟨x,hx⟩ := e.surjective ⟨z,(hpos z).mpr hz⟩
    exact ⟨x,congrArg Subtype.val hx⟩

end LinePackings
