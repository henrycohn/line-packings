module

public import LinePackings.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Unit triples at a common nonzero supporting height span three-space

Three distinct cospherical points are affinely independent. A common
height-one functional turns affine independence into linear independence;
in dimension three the resulting triple spans the whole ambient space.
-/

public section

namespace LinePackings

theorem linearIndependent_of_affineIndependent_of_unit_height
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] {p : ι → E}
    (hp : AffineIndependent ℝ p) (f : E →ₗ[ℝ] ℝ) (hf : ∀ i, f (p i) = 1) :
    LinearIndependent ℝ p := by
  rw [linearIndependent_iff']
  intro s w hsum i hi
  have hw := congrArg f hsum
  simp only [map_sum,map_smul,smul_eq_mul,hf,mul_one,map_zero] at hw
  exact hp.eq_zero_of_sum_eq_zero hw hsum i hi

theorem span_unit_triple_of_common_height {p q r : Space 3}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : Space 3 →L[ℝ] ℝ) (hfp : f p = 1) (hfq : f q = 1) (hfr : f r = 1) :
    Submodule.span ℝ ({p,q,r} : Set (Space 3)) = ⊤ := by
  have hcos : EuclideanGeometry.Cospherical {x : Space 3 | ‖x‖ = 1} := by
    refine ⟨0,1,?_⟩
    intro x hx
    rw [dist_zero_right]
    exact hx
  have ha := hcos.affineIndependent_of_mem_of_ne hp hq hr hpq hpr hqr
  have hl := linearIndependent_of_affineIndependent_of_unit_height ha f.toLinearMap (by
    intro i
    fin_cases i
    · exact hfp
    · exact hfq
    · exact hfr)
  have hspan := hl.span_eq_top_of_card_eq_finrank' (by
    norm_num only [Fintype.card_fin,Space,finrank_euclideanSpace])
  have hrange : Set.range ![p,q,r] = ({p,q,r} : Set (Space 3)) := by
    ext x
    simp only [Matrix.range_cons,Matrix.range_empty,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,
      Set.mem_empty_iff_false,or_false]
  rwa [hrange] at hspan

theorem inner_gt_neg_one_of_common_height {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (f : E →L[ℝ] ℝ)
    (hfp : f p = 1) (hfq : f q = 1) : -1 < inner ℝ p q := by
  have hne : p ≠ -q := by
    intro h
    rw [h,map_neg,hfq] at hfp
    norm_num at hfp
  have h := (inner_lt_one_iff_real_of_norm_eq_one hp (by simpa only [norm_neg] using hq)).mpr hne
  rw [inner_neg_right] at h
  linarith only [h]

theorem linearIndependent_pair_of_common_height {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q : E} (hpq : p ≠ q) (f : E →ₗ[ℝ] ℝ) (hfp : f p = 1) (hfq : f q = 1) :
    LinearIndependent ℝ ![p,q] := by
  have hp0 : p ≠ 0 := by
    intro hzero
    simp only [hzero,map_zero,zero_ne_one] at hfp
  apply (LinearIndependent.pair_iff' hp0).mpr
  intro a heq
  have h := congrArg f heq
  simp only [map_smul,smul_eq_mul,hfp,hfq,mul_one] at h
  rw [h,one_smul] at heq
  exact hpq heq

theorem finrank_span_pair_of_common_height {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q : E} (hpq : p ≠ q) (f : E →ₗ[ℝ] ℝ) (hfp : f p = 1) (hfq : f q = 1) :
    Module.finrank ℝ (Submodule.span ℝ ({p,q} : Set E)) = 2 := by
  have h := finrank_span_eq_card (linearIndependent_pair_of_common_height hpq f hfp hfq)
  have hrange : Set.range ![p,q] = ({p,q} : Set E) := by
    ext x
    simp only [Matrix.range_cons,Matrix.range_empty,Set.mem_union,Set.mem_insert_iff,
      Set.mem_singleton_iff,Set.mem_empty_iff_false,or_false]
  rw [hrange] at h
  simpa only [Fintype.card_fin] using h

end LinePackings
