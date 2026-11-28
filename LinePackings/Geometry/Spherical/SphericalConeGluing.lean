module

public import LinePackings.Geometry.TangentSectors
public import LinePackings.Geometry.Spherical.SphericalSegments
import Mathlib.Tactic.Linarith

/-! # A common hemisphere and convex union from actual local endpoint sectors

The local hypotheses concern the full gnomonic neighborhoods of the two
endpoints. The proof constructs interior-dual normals from the sector rays,
derives their inequalities on both old cones, and applies the crossing
lemma. No convexity, salience, hemisphere or exact-intersection hypothesis
is imposed on the merged union. A geometric cellulation is not constructed here.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tangentProjection_union_mem_of_local_sector (p : UnitSphere E)
    (C D S : PointedCone ℝ E) (hpC : p.val ∈ C) (hpD : p.val ∈ D)
    (hlocal : ∀ᶠ z : OpenHemisphere p in 𝓝 (⟨p,self_mem_hemisphere p⟩ : OpenHemisphere p),
      z.val.val ∈ (C : Set E) ∪ (D : Set E) → (gnomonicProjection p z).val-p.val ∈ S)
    {x : E} (hx : x ∈ (C : Set E) ∪ (D : Set E)) : tangentProjectionMap p x ∈ S := by
  rcases hx with hx | hx
  · exact tangentProjection_mem_of_local_sector p C S hpC
      (hlocal.mono fun z hz hC => hz (Or.inl hC)) hx
  · exact tangentProjection_mem_of_local_sector p D S hpD
      (hlocal.mono fun z hz hD => hz (Or.inr hD)) hx

theorem convex_union_and_hemisphere_of_local_sectors (C D : PointedCone ℝ E)
    (p q u v r s : UnitSphere E)
    (hpC : p.val ∈ C) (hqC : q.val ∈ C) (hpD : p.val ∈ D) (hqD : q.val ∈ D)
    (h : E →ₗ[ℝ] ℝ) (hker : LinearMap.ker h = Submodule.span ℝ ({p.val,q.val} : Set E))
    (hC : ∀ x ∈ C, 0 ≤ h x) (hD : ∀ x ∈ D, h x ≤ 0)
    (hpqlo : -1 < inner ℝ p.val q.val) (hpqhi : inner ℝ p.val q.val < 1)
    (hpu : inner ℝ p.val u.val = 0) (hpv : inner ℝ p.val v.val = 0)
    (hqr : inner ℝ q.val r.val = 0) (hqs : inner ℝ q.val s.val = 0)
    (huv : -1 < inner ℝ u.val v.val) (hrs : -1 < inner ℝ r.val s.val)
    (hlocalP : ∀ᶠ z : OpenHemisphere p in 𝓝 (⟨p,self_mem_hemisphere p⟩ : OpenHemisphere p),
      z.val.val ∈ (C : Set E) ∪ (D : Set E) → (gnomonicProjection p z).val-p.val ∈
        PointedCone.hull ℝ ({u.val,v.val} : Set E))
    (hlocalQ : ∀ᶠ z : OpenHemisphere q in 𝓝 (⟨q,self_mem_hemisphere q⟩ : OpenHemisphere q),
      z.val.val ∈ (C : Set E) ∪ (D : Set E) → (gnomonicProjection q z).val-q.val ∈
        PointedCone.hull ℝ ({r.val,s.val} : Set E)) :
    Convex ℝ ((C : Set E) ∪ (D : Set E)) ∧
      (C : Set E) ∩ (D : Set E) = PointedCone.hull ℝ ({p.val,q.val} : Set E) ∧
      ∃ n : UnitSphere E, ∀ x ∈ (C : Set E) ∪ (D : Set E), x ≠ 0 → 0 < inner ℝ n.val x := by
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (u.val+v.val)).toLinearMap
  let g : E →ₗ[ℝ] ℝ := (innerSL ℝ (r.val+s.val)).toLinearMap
  have hnp : inner ℝ p.val (u.val+v.val) = 0 := by rw [inner_add_right,hpu,hpv,zero_add]
  have hnq : inner ℝ q.val (r.val+s.val) = 0 := by rw [inner_add_right,hqr,hqs,zero_add]
  have hprojectP {x : E} (hx : x ∈ (C : Set E) ∪ (D : Set E)) :
      tangentProjectionMap p x ∈ PointedCone.hull ℝ ({u.val,v.val} : Set E) :=
    tangentProjection_union_mem_of_local_sector p C D _ hpC hpD hlocalP hx
  have hprojectQ {x : E} (hx : x ∈ (C : Set E) ∪ (D : Set E)) :
      tangentProjectionMap q x ∈ PointedCone.hull ℝ ({r.val,s.val} : Set E) :=
    tangentProjection_union_mem_of_local_sector q C D _ hqC hqD hlocalQ hx
  have hf (x : E) (hx : x ∈ (C : Set E) ∪ (D : Set E)) : 0 ≤ f x := by
    change 0 ≤ inner ℝ (u.val+v.val) x
    rw [← inner_tangentProjectionMap_of_perp p hnp x]
    exact inner_sector_sum_nonneg u v huv (hprojectP hx)
  have hg (x : E) (hx : x ∈ (C : Set E) ∪ (D : Set E)) : 0 ≤ g x := by
    change 0 ≤ inner ℝ (r.val+s.val) x
    rw [← inner_tangentProjectionMap_of_perp q hnq x]
    exact inner_sector_sum_nonneg r s hrs (hprojectQ hx)
  have hfpos (x : E) (hx : x ∈ (C : Set E) ∪ (D : Set E))
      (hx0 : tangentProjectionMap p x ≠ 0) : 0 < f x := by
    change 0 < inner ℝ (u.val+v.val) x
    rw [← inner_tangentProjectionMap_of_perp p hnp x]
    exact inner_sector_sum_pos u v huv (hprojectP hx) hx0
  have hgpos (x : E) (hx : x ∈ (C : Set E) ∪ (D : Set E))
      (hx0 : tangentProjectionMap q x ≠ 0) : 0 < g x := by
    change 0 < inner ℝ (r.val+s.val) x
    rw [← inner_tangentProjectionMap_of_perp q hnq x]
    exact inner_sector_sum_pos r s hrs (hprojectQ hx) hx0
  have hfp : f p.val = 0 := by change inner ℝ (u.val+v.val) p.val = 0; rw [real_inner_comm]; exact hnp
  have hgq : g q.val = 0 := by change inner ℝ (r.val+s.val) q.val = 0; rw [real_inner_comm]; exact hnq
  have hfq : 0 < f q.val := hfpos q.val (Or.inl hqC) (tangentProjectionMap_ne_zero p q hpqlo hpqhi)
  have hgp : 0 < g p.val := hgpos p.val (Or.inl hpC) (tangentProjectionMap_ne_zero q p
    (by rwa [real_inner_comm]) (by rwa [real_inner_comm]))
  refine ⟨convex_cone_union_of_forms C D hpC hqC hpD hqD h f g hker hC hD hfp hfq hgq hgp hf hg,
    cone_inter_eq_coneHull_pair C D hpC hqC hpD hqD h f g hker hC hD hfp hfq hgq hgp hf hg,?_⟩
  have hsum (x : E) (hx : x ∈ (C : Set E) ∪ (D : Set E)) (hx0 : x ≠ 0) : 0 < f x+g x := by
    by_cases hproj : tangentProjectionMap p x = 0
    · have heq := (tangentProjectionMap_eq_zero_iff p x).mp hproj
      have hnonneg := hg x hx
      rw [heq,map_smul,smul_eq_mul] at hnonneg
      have ha : 0 ≤ inner ℝ p.val x := (mul_nonneg_iff_of_pos_right hgp).mp hnonneg
      have ha0 : inner ℝ p.val x ≠ 0 := by
        intro hzero
        apply hx0
        rw [hzero,zero_smul] at heq
        exact heq
      have hapos := lt_of_le_of_ne ha (Ne.symm ha0)
      have hgx : 0 < g x := by rw [heq,map_smul,smul_eq_mul]; exact mul_pos hapos hgp
      exact add_pos_of_nonneg_of_pos (hf x hx) hgx
    · exact add_pos_of_pos_of_nonneg (hfpos x hx hproj) (hg x hx)
  let n : E := (u.val+v.val)+(r.val+s.val)
  have hn (x : E) : inner ℝ n x = f x+g x := by rw [inner_add_left]; rfl
  have hn0 : n ≠ 0 := by
    intro hzero
    have hp := hsum p.val (Or.inl hpC) (unitSphere_ne_zero p)
    rw [← hn,hzero,inner_zero_left] at hp
    exact (lt_irrefl 0) hp
  refine ⟨⟨NormedSpace.normalize n,by rw [mem_sphere_zero_iff_norm]; exact NormedSpace.norm_normalize hn0⟩,?_⟩
  intro x hx hx0
  change 0 < inner ℝ (‖n‖⁻¹ • n) x
  rw [real_inner_smul_left,hn]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn0)) (hsum x hx hx0)

theorem cone_union_salient_of_hemisphere (C D : PointedCone ℝ E)
    (hconv : Convex ℝ ((C : Set E) ∪ (D : Set E))) (n : UnitSphere E)
    (hn : ∀ x ∈ (C : Set E) ∪ (D : Set E), x ≠ 0 → 0 < inner ℝ n.val x) :
    (C ⊔ D : PointedCone ℝ E).toConvexCone.Salient := by
  intro x hx hx0 hneg
  have hx' : x ∈ (C : Set E) ∪ (D : Set E) := by
    rw [← cone_sup_eq_union_of_convex C D hconv]
    exact hx
  have hneg' : -x ∈ (C : Set E) ∪ (D : Set E) := by
    rw [← cone_sup_eq_union_of_convex C D hconv]
    exact hneg
  have hp := hn x hx' hx0
  have hm := hn (-x) hneg' (neg_ne_zero.mpr hx0)
  rw [inner_neg_right] at hm
  linarith only [hp,hm]

theorem sphericalSegment_subset_cone_union (C D : PointedCone ℝ E)
    (hconv : Convex ℝ ((C : Set E) ∪ (D : Set E))) {p q : E}
    (hp : p ∈ (C : Set E) ∪ (D : Set E)) (hq : q ∈ (C : Set E) ∪ (D : Set E)) :
    sphericalSegment p q ⊆ (C : Set E) ∪ (D : Set E) := by
  rw [← cone_sup_eq_union_of_convex C D hconv] at hp hq ⊢
  rintro z ⟨_,a,b,ha,hb,rfl⟩
  exact (C ⊔ D).add_mem (PointedCone.smul_mem (C ⊔ D) ha hp)
    (PointedCone.smul_mem (C ⊔ D) hb hq)

end LinePackings
