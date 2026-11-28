module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short spherical segments and separation

A spherical segment consists of the unit vectors in the positive cone of its
endpoints. For distinct, nonantipodal unit endpoints it is exactly the short
great-circle arc, parametrized by normalizing their affine segment.

The noncrossing proof is algebraic. If two unit endpoint pairs have inner
products at least `c`, while all four cross inner products are at most `c`,
then their spherical segments are disjoint for `0 ≤ c < 1`. This also excludes
packing vertices from contact arcs. No face, embedding, or completeness
assumption is built into the definitions.
-/

@[expose] public section

namespace LinePackings

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def sphericalSegment (p q : E) : Set E :=
  {z | ‖z‖ = 1 ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • p + b • q}

noncomputable def sphericalArc (p q : E) (t : ℝ) : E :=
  NormedSpace.normalize ((1-t) • p + t • q)

theorem left_mem_sphericalSegment {p q : E} (hp : ‖p‖ = 1) :
    p ∈ sphericalSegment p q := by
  refine ⟨hp, 1, 0, by norm_num, le_rfl, ?_⟩
  simp

theorem right_mem_sphericalSegment {p q : E} (hq : ‖q‖ = 1) :
    q ∈ sphericalSegment p q := by
  refine ⟨hq, 0, 1, le_rfl, by norm_num, ?_⟩
  simp

theorem sphericalSegment_comm (p q : E) :
    sphericalSegment p q = sphericalSegment q p := by
  ext z
  constructor <;> rintro ⟨hz, a, b, ha, hb, heq⟩ <;>
    exact ⟨hz, b, a, hb, ha, heq.trans (add_comm _ _)⟩

theorem sphericalSegment_neg (p q : E) :
    sphericalSegment (-p) (-q) = Neg.neg '' sphericalSegment p q := by
  ext z
  constructor
  · rintro ⟨hz, a, b, ha, hb, heq⟩
    refine ⟨-z, ⟨by simpa using hz, a, b, ha, hb, ?_⟩, neg_neg z⟩
    rw [heq]
    simp [add_comm]
  · rintro ⟨z, ⟨hz, a, b, ha, hb, heq⟩, rfl⟩
    refine ⟨by simpa using hz, a, b, ha, hb, ?_⟩
    rw [heq]
    simp [add_comm]

theorem norm_sq_smul_add_of_unit {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (a b : ℝ) :
    ‖a • p + b • q‖^2 = a^2 + b^2 + 2*a*b*inner ℝ p q := by
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, sq_abs, hp, hq,
    mul_one, real_inner_smul_left, real_inner_smul_right]
  ring

/-- A unit positive combination has a uniformly bounded coefficient sum. -/
theorem sphericalSegment_coefficients_bound {p q z : E} {a b c : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (hc : c ≤ 1) (hpq : c ≤ inner ℝ p q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (heq : z = a • p + b • q) :
    (1+c)*(a+b)^2 ≤ 2 := by
  have hn := norm_sq_smul_add_of_unit hp hq a b
  rw [← heq, hz, one_pow] at hn
  have hi := mul_le_mul_of_nonneg_left hpq
    (by positivity : 0 ≤ 2*a*b)
  have hs := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (a-b))
  nlinarith only [hn, hi, hs]

/-- Contact arcs with four separated endpoints cannot meet. The endpoint
inner products may exceed `c`, allowing a degenerate second arc at a vertex. -/
theorem disjoint_sphericalSegments {p q r s : E} {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (hpq : c ≤ inner ℝ p q) (hrs : c ≤ inner ℝ r s)
    (hpr : inner ℝ p r ≤ c) (hps : inner ℝ p s ≤ c)
    (hqr : inner ℝ q r ≤ c) (hqs : inner ℝ q s ≤ c) :
    Disjoint (sphericalSegment p q) (sphericalSegment r s) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hz, a, b, ha, hb, heq⟩ ⟨_, d, e, hd, he, hother⟩
  have hfirst := sphericalSegment_coefficients_bound hp hq hz hc1.le hpq ha hb heq
  have hsecond := sphericalSegment_coefficients_bound hr hs hz hc1.le hrs hd he hother
  have hinner : inner ℝ (a • p + b • q) (d • r + e • s) = 1 := by
    rw [← heq, ← hother, real_inner_self_eq_norm_sq, hz, one_pow]
  simp only [inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right] at hinner
  have h1 := mul_le_mul_of_nonneg_left hpr (mul_nonneg ha hd)
  have h2 := mul_le_mul_of_nonneg_left hps (mul_nonneg ha he)
  have h3 := mul_le_mul_of_nonneg_left hqr (mul_nonneg hb hd)
  have h4 := mul_le_mul_of_nonneg_left hqs (mul_nonneg hb he)
  have hcross : 1 ≤ c*((a+b)*(d+e)) := by
    nlinarith only [hinner, h1, h2, h3, h4]
  have hsum : (1+c)*((a+b)*(d+e)) ≤ 2 := by
    have hdiff := mul_nonneg (by linarith : 0 ≤ 1+c) (sq_nonneg ((a+b)-(d+e)))
    nlinarith only [hfirst, hsecond, hdiff]
  have hu := mul_le_mul_of_nonneg_left hsum hc
  have hl := mul_le_mul_of_nonneg_left hcross (by linarith : 0 ≤ 1+c)
  nlinarith only [hu, hl, hc1]

/-- A point separated from both endpoints cannot lie on their contact arc. -/
theorem not_mem_sphericalSegment_of_inner_le {p q r : E} {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : c ≤ inner ℝ p q)
    (hpr : inner ℝ p r ≤ c) (hqr : inner ℝ q r ≤ c) :
    r ∉ sphericalSegment p q := by
  have hrr : c ≤ inner ℝ r r := by
    rw [real_inner_self_eq_norm_sq, hr, one_pow]
    exact hc1.le
  exact fun h => Set.disjoint_left.mp
    (disjoint_sphericalSegments hc hc1 hp hq hr hr hpq hrr hpr hpr hqr hqr)
    h (left_mem_sphericalSegment hr)

private theorem endpoint_of_zero_coefficient {p z : E} {a : ℝ}
    (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) (ha : 0 ≤ a) (heq : z = a • p) : z = p := by
  have hn := hz
  rw [heq, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_nonneg ha] at hn
  simpa [hn] using heq

private theorem mem_sphericalSegment_of_shared_coefficients {p q r z : E}
    {a b d e : ℝ} (hr : ‖r‖ = 1) (hb : 0 ≤ b) (he : 0 < e) (hda : d ≤ a)
    (hpq : z = a • p + b • q) (hpr : z = d • p + e • r) :
    r ∈ sphericalSegment p q := by
  have heq : e • r = (a-d) • p + b • q := by
    calc
      e • r = z - d • p := by rw [hpr]; module
      _ = (a-d) • p + b • q := by rw [hpq]; module
  refine ⟨hr, e⁻¹*(a-d), e⁻¹*b,
    mul_nonneg (inv_nonneg.mpr he.le) (sub_nonneg.mpr hda),
    mul_nonneg (inv_nonneg.mpr he.le) hb, ?_⟩
  calc
    r = e⁻¹ • (e • r) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    _ = _ := by rw [heq, smul_add, smul_smul, smul_smul]

/-- Distinct contact arcs incident at the same vertex meet only at that vertex. -/
theorem sphericalSegments_inter_eq_singleton {p q r : E} {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c < 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : inner ℝ p q = c) (hpr : inner ℝ p r = c)
    (hqr : inner ℝ q r ≤ c) :
    sphericalSegment p q ∩ sphericalSegment p r = {p} := by
  ext z
  constructor
  · rintro ⟨⟨hz, a, b, ha, hb, heq⟩, ⟨_, d, e, hd, he, hother⟩⟩
    change z = p
    by_cases hb0 : b = 0
    · exact endpoint_of_zero_coefficient hp hz ha (by simpa [hb0] using heq)
    by_cases he0 : e = 0
    · exact endpoint_of_zero_coefficient hp hz hd (by simpa [he0] using hother)
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hepos : 0 < e := lt_of_le_of_ne he (Ne.symm he0)
    rcases le_total d a with hda | had
    · exact (not_mem_sphericalSegment_of_inner_le hc hc1 hp hq hr hpq.ge hpr.le hqr
        (mem_sphericalSegment_of_shared_coefficients hr hb hepos hda heq hother)).elim
    · have hrq : inner ℝ r q ≤ c := by rwa [real_inner_comm]
      exact (not_mem_sphericalSegment_of_inner_le hc hc1 hp hr hq hpr.ge hpq.le hrq
        (mem_sphericalSegment_of_shared_coefficients hq he hbpos had hother heq)).elim
  · rintro rfl
    exact ⟨left_mem_sphericalSegment hp, left_mem_sphericalSegment hp⟩

end LinePackings
