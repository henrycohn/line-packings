module

public import LinePackings.Geometry.Convex.SupportingGeometry
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Exposed circle vertices and the complete intersection with a support line

Each member of a cospherical set is exposed in its entire convex hull.
In the real complex plane a nonzero functional has at most two cospherical
points at any fixed level, including level zero.
-/

public section

namespace LinePackings

theorem isExposed_singleton_of_cospherical {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hcos : EuclideanGeometry.Cospherical S) {p : E} (hp : p ∈ S) :
    IsExposed ℝ (convexHull ℝ S) {p} := by
  obtain ⟨o,r,hr⟩ := hcos
  let f : E →L[ℝ] ℝ := innerSL ℝ (p-o)
  have hpnorm : ‖p-o‖ = r := by simpa only [dist_eq_norm] using hr p hp
  have hpoint (x : E) (hx : x ∈ S) : f x ≤ f p ∧ (f x = f p ↔ x = p) := by
    have hxnorm : ‖x-o‖ = r := by simpa only [dist_eq_norm] using hr x hx
    have hn : ‖x-o‖ = ‖p-o‖ := hxnorm.trans hpnorm.symm
    have hbound := real_inner_le_norm (p-o) (x-o)
    rw [hn,← pow_two,← real_inner_self_eq_norm_sq] at hbound
    simp only [inner_sub_right] at hbound
    have hle : f x ≤ f p := (sub_le_sub_iff_right _).mp hbound
    refine ⟨hle,?_⟩
    constructor
    · intro heq
      have hinner : inner ℝ (x-o) (p-o) = ‖p-o‖^2 := by
        rw [real_inner_comm,← real_inner_self_eq_norm_sq]
        simp only [inner_sub_right]
        change f x-f o = f p-f o
        exact congrArg (fun t : ℝ => t-f o) heq
      have hsub : x-o = p-o := eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) hn.le hinner
      exact sub_left_inj.mp hsub
    · rintro rfl
      rfl
  have hactive : {x ∈ S | f x = f p} = ({p} : Set E) := by
    ext x
    exact ⟨fun h => (hpoint x h.1).2.mp h.2,fun h => by rw [h]; exact ⟨hp,rfl⟩⟩
  have hsection : {x ∈ convexHull ℝ S | f x = f p} = ({p} : Set E) := by
    rw [supporting_section_eq_convexHull f (fun x hx => (hpoint x hx).1),hactive,convexHull_singleton]
  rw [← hsection]
  exact isExposed_supporting_section f (linear_le_on_convexHull f (fun x hx => (hpoint x hx).1))

theorem cospherical_inter_segment {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hcos : EuclideanGeometry.Cospherical S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    S ∩ segment ℝ p q = {p,q} := by
  ext x
  constructor
  · rintro ⟨hx,hseg⟩
    by_cases hxp : x = p
    · exact Or.inl hxp
    by_cases hxq : x = q
    · exact Or.inr hxq
    have hext : x ∈ (convexHull ℝ S).extremePoints ℝ := exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.mpr (isExposed_singleton_of_cospherical hcos hx))
    have hopen := mem_openSegment_of_ne_left_right (Ne.symm hxp) (Ne.symm hxq) hseg
    have h := hext.2 (subset_convexHull ℝ S hp) (subset_convexHull ℝ S hq) hopen
    exact False.elim (hxp h.symm)
  · rintro (hx | hx)
    · rw [hx]
      exact ⟨hp,left_mem_segment ℝ p q⟩
    · have hxq : x = q := hx
      rw [hxq]
      exact ⟨hq,right_mem_segment ℝ p q⟩

theorem segment_ne_convexHull_of_cospherical {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hcos : EuclideanGeometry.Cospherical S) (hcard : 3 ≤ S.ncard)
    {p q : E} (hp : p ∈ S) (hq : q ∈ S) : segment ℝ p q ≠ convexHull ℝ S := by
  intro heq
  have hsub : S ⊆ ({p,q} : Set E) := by
    intro x hx
    rw [← cospherical_inter_segment hcos hp hq]
    exact ⟨hx,heq.symm ▸ subset_convexHull ℝ S hx⟩
  have hpair : ({p,q} : Set E).ncard ≤ 2 := by
    by_cases hpq : p = q
    · simp only [hpq,Set.pair_eq_singleton,Set.ncard_singleton]
      omega
    · rw [Set.ncard_pair hpq]
  have hsmall : S.ncard ≤ 2 := (Set.ncard_le_ncard hsub).trans hpair
  omega

theorem eq_or_eq_of_cospherical_level {S : Set ℂ} (hcos : EuclideanGeometry.Cospherical S)
    {p q z : ℂ} (hp : p ∈ S) (hq : q ∈ S) (hz : z ∈ S) (hpq : p ≠ q)
    (f : ℂ →L[ℝ] ℝ) (hf : f ≠ 0) {M : ℝ}
    (hfp : f p = M) (hfq : f q = M) (hfz : f z = M) : z = p ∨ z = q := by
  by_contra! hne
  have ha := hcos.affineIndependent_of_mem_of_ne hp hq hz hpq hne.1.symm hne.2.symm
  have hspan := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
    norm_num only [Fintype.card_fin,Complex.finrank_real_complex])
  have hagree : (Set.range ![p,q,z]).EqOn f.toLinearMap.toAffineMap (AffineMap.const ℝ ℂ M) := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hfp
    · exact hfq
    · exact hfz
  have heq := AffineMap.ext_on hspan hagree
  have hall (x : ℂ) : f x = M := congrArg (fun k : ℂ →ᵃ[ℝ] ℝ => k x) heq
  have hM : M = 0 := by simpa only [map_zero] using (hall 0).symm
  apply hf
  ext x
  exact (hall x).trans hM

theorem ncard_cospherical_level_le_two {S : Set ℂ} (hfinite : S.Finite)
    (hcos : EuclideanGeometry.Cospherical S) (f : ℂ →L[ℝ] ℝ) (hf : f ≠ 0) (M : ℝ) :
    {x ∈ S | f x = M}.ncard ≤ 2 := by
  by_contra! hcard
  have hfin : {x ∈ S | f x = M}.Finite := hfinite.subset (fun _ h => h.1)
  obtain ⟨p,q,z,hp,hq,hz,hpq,hpz,hqz⟩ := (Set.two_lt_ncard_iff hfin).mp hcard
  rcases eq_or_eq_of_cospherical_level hcos hp.1 hq.1 hz.1 hpq f hf hp.2 hq.2 hz.2 with h | h
  · exact hpz h.symm
  · exact hqz h.symm

end LinePackings
