module

public import LinePackings.Geometry.Spherical.SphericalSegments
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topology of the short contact arcs

The positive-cone definition is the image of the closed unit interval under
the normalized chord. This parametrization is continuous and injective for
distinct, nonantipodal unit endpoints, and is a closed topological embedding
on that interval. In particular, each spherical segment is compact.
-/

public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_add_affine_of_unit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (t : ℝ) :
    inner ℝ (p+q) ((1-t) • p + t • q) = 1 + inner ℝ p q := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, hq, one_pow, mul_one, real_inner_comm q p]
  ring

theorem affine_ne_zero_of_unit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : -1 < inner ℝ p q) (t : ℝ) : (1-t) • p + t • q ≠ 0 := by
  intro hzero
  have h := inner_add_affine_of_unit hp hq t
  rw [hzero, inner_zero_right] at h
  linarith

theorem continuous_sphericalArc {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : -1 < inner ℝ p q) : Continuous (sphericalArc p q) := by
  have hf : Continuous (fun t : ℝ => (1-t) • p + t • q) := by fun_prop
  exact (hf.norm.inv₀ (fun t => norm_ne_zero_iff.mpr
    (affine_ne_zero_of_unit hp hq hpq t))).smul hf

theorem norm_sphericalArc {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : -1 < inner ℝ p q) (t : ℝ) : ‖sphericalArc p q t‖ = 1 :=
  NormedSpace.norm_normalize (affine_ne_zero_of_unit hp hq hpq t)

theorem sphericalArc_zero {p q : E} (hp : ‖p‖ = 1) : sphericalArc p q 0 = p := by
  simp only [sphericalArc, sub_zero, one_smul, zero_smul, add_zero]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one hp

theorem sphericalArc_one {p q : E} (hq : ‖q‖ = 1) : sphericalArc p q 1 = q := by
  simp only [sphericalArc, sub_self, zero_smul, one_smul, zero_add]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one hq

theorem sphericalArc_mem_sphericalSegment {p q : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : -1 < inner ℝ p q)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sphericalArc p q t ∈ sphericalSegment p q := by
  refine ⟨norm_sphericalArc hp hq hpq t,
    ‖(1-t) • p + t • q‖⁻¹*(1-t), ‖(1-t) • p + t • q‖⁻¹*t,
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sub_nonneg.mpr ht.2),
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ht.1, ?_⟩
  simp only [sphericalArc, NormedSpace.normalize, smul_add, smul_smul]

theorem sphericalSegment_eq_image_arc {p q : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : -1 < inner ℝ p q) :
    sphericalSegment p q = sphericalArc p q '' Set.Icc (0 : ℝ) 1 := by
  ext z
  constructor
  · rintro ⟨hz, a, b, ha, hb, heq⟩
    have hsum : 0 < a+b := by
      by_contra! h
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [heq, ha0, hb0] at hz
    refine ⟨b/(a+b), ⟨div_nonneg hb hsum.le,
      (div_le_one hsum).mpr (by linarith)⟩, ?_⟩
    have hcoeff : 1-b/(a+b) = (a+b)⁻¹*a := by field_simp; ring
    have hchord : (1-b/(a+b)) • p + (b/(a+b)) • q = (a+b)⁻¹ • z := by
      rw [hcoeff, heq, smul_add, smul_smul, smul_smul]
      congr 1
      rw [div_eq_mul_inv, mul_comm]
    rw [sphericalArc, hchord,
      NormedSpace.normalize_smul_of_pos (inv_pos.mpr hsum),
      NormedSpace.normalize_eq_self_of_norm_eq_one hz]
  · rintro ⟨t, ht, rfl⟩
    exact sphericalArc_mem_sphericalSegment hp hq hpq ht

theorem isCompact_sphericalSegment {p q : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : -1 < inner ℝ p q) :
    IsCompact (sphericalSegment p q) := by
  rw [sphericalSegment_eq_image_arc hp hq hpq]
  exact isCompact_Icc.image (continuous_sphericalArc hp hq hpq)

theorem sphericalArc_injective {p q : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : -1 < inner ℝ p q) (hpq1 : inner ℝ p q < 1) :
    Function.Injective (sphericalArc p q) := by
  intro s t hst
  have hin : inner ℝ (p+q) (sphericalArc p q s) =
      inner ℝ (p+q) (sphericalArc p q t) := congrArg (inner ℝ (p+q)) hst
  simp only [sphericalArc, NormedSpace.normalize, real_inner_smul_right,
    inner_add_affine_of_unit hp hq] at hin
  have hn : ‖(1-s) • p + s • q‖ = ‖(1-t) • p + t • q‖ :=
    inv_injective (mul_right_cancel₀ (by linarith : 1+inner ℝ p q ≠ 0) hin)
  have hraw : (1-s) • p + s • q = (1-t) • p + t • q := by
    calc
      (1-s) • p + s • q = ‖(1-s) • p + s • q‖ • sphericalArc p q s :=
        (NormedSpace.norm_smul_normalize _).symm
      _ = ‖(1-t) • p + t • q‖ • sphericalArc p q t := by rw [hn, hst]
      _ = _ := NormedSpace.norm_smul_normalize _
  have hi := congrArg (inner ℝ p) hraw
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hp, one_pow, mul_one] at hi
  have hz : (s-t)*(1-inner ℝ p q) = 0 := by nlinarith only [hi]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))

/-- The actual closed arc is an embedded copy of the closed unit interval. -/
theorem isClosedEmbedding_sphericalArc {p q : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : -1 < inner ℝ p q) (hpq1 : inner ℝ p q < 1) :
    Topology.IsClosedEmbedding
      (fun t : Set.Icc (0 : ℝ) 1 => sphericalArc p q t) :=
  ((continuous_sphericalArc hp hq hpq).comp continuous_subtype_val).isClosedEmbedding
    ((sphericalArc_injective hp hq hpq hpq1).comp Subtype.val_injective)

end LinePackings
