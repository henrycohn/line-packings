module

public import LinePackings.Geometry.Convex.FacetChordContactTrace
public import LinePackings.Geometry.Spherical.SphericalArcTopology

/-! # Shared noncontact arcs approach both actual endpoints off the trace

A genuine nonendpoint point is produced in every specified sphere
neighborhood. Global continuity and injectivity of the actual normalized
chord are used; the common point is never replaced by the endpoint itself.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem exists_sphereArc_nonendpoint_in_nhds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : UnitSphere E) (hlo : -1 < inner ℝ p.val q.val) (hhi : inner ℝ p.val q.val < 1)
    {W : Set (UnitSphere E)} (hW : W ∈ 𝓝 p) :
    ∃ z ∈ W, z.val ∈ sphericalSegment p.val q.val ∧ z.val ≠ p.val ∧ z.val ≠ q.val := by
  let γ : ℝ → UnitSphere E := fun t => ⟨sphericalArc p.val q.val t,by
    rw [mem_sphere_zero_iff_norm]
    exact norm_sphericalArc (unitSphere_norm p) (unitSphere_norm q) hlo t⟩
  have hcont : Continuous γ := (continuous_sphericalArc (unitSphere_norm p) (unitSphere_norm q) hlo).subtype_mk _
  have hγ0 : γ 0 = p := Subtype.ext (sphericalArc_zero (unitSphere_norm p))
  have hW' : W ∈ 𝓝 (γ 0) := by rw [hγ0]; exact hW
  have hnear := (hcont.continuousAt (x := 0)).eventually hW'
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let t := min δ 1 / 2
  have htpos : 0 < t := half_pos (lt_min hδ zero_lt_one)
  have htδ : t < δ := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have ht1 : t < 1 := (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_right _ _)
  have htW : γ t ∈ W := hball (by simpa only [Real.dist_eq,sub_zero,abs_of_pos htpos] using htδ)
  have hinj := sphericalArc_injective (unitSphere_norm p) (unitSphere_norm q) hlo hhi
  refine ⟨γ t,htW,sphericalArc_mem_sphericalSegment (unitSphere_norm p) (unitSphere_norm q) hlo ⟨htpos.le,ht1.le⟩,?_,?_⟩
  · intro h
    exact (ne_of_gt htpos) (hinj (h.trans (sphericalArc_zero (unitSphere_norm p)).symm))
  · intro h
    exact (ne_of_lt ht1) (hinj (h.trans (sphericalArc_one (unitSphere_norm q)).symm))

theorem exists_shared_noncontact_arc_point_in_nhds {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    {F G : Set (Space 3)} (hF : F ∈ contactCoreFacets P) (hG : G ∈ contactCoreFacets P)
    (p q : UnitSphere (Space 3)) (hp : p.val ∈ contactCorePoints P) (hq : q.val ∈ contactCorePoints P)
    (hpF : p.val ∈ F) (hqF : q.val ∈ F) (hpG : p.val ∈ G) (hqG : q.val ∈ G)
    (hpq : p.val ≠ q.val) (hnot : inner ℝ p.val q.val ≠ coherence P.val)
    {W : Set (UnitSphere (Space 3))} (hW : W ∈ 𝓝 p) :
    ∃ z ∈ W, z.val ∈ sphericalSegment p.val q.val ∧
      z.val ∈ NormedSpace.normalize '' F ∧ z.val ∈ NormedSpace.normalize '' G ∧
      z ∉ sphereContactTrace P ∧ z.val ≠ p.val ∧ z.val ≠ q.val := by
  obtain ⟨f,_,_,hface⟩ := contactCoreFacet_support P hc hstar hF
  have hfp : f p.val = 1 := by have h := hpF; rw [hface] at h; exact h.2
  have hfq : f q.val = 1 := by have h := hqF; rw [hface] at h; exact h.2
  have hlo := inner_gt_neg_one_of_common_height (unitSphere_norm p) (unitSphere_norm q) f hfp hfq
  have hhi := (inner_lt_one_iff_real_of_norm_eq_one (unitSphere_norm p) (unitSphere_norm q)).mpr hpq
  obtain ⟨z,hzW,hzarc,hzp,hzq⟩ := exists_sphereArc_nonendpoint_in_nhds p q hlo hhi hW
  have hzseg : z.val ∈ NormedSpace.normalize '' segment ℝ p.val q.val := by
    rwa [normalize_segment_of_unit (unitSphere_norm p) (unitSphere_norm q) hlo]
  obtain ⟨y,hy,hyz⟩ := hzseg
  have hzF : z.val ∈ NormedSpace.normalize '' F :=
    ⟨y,(contactCoreFacet_convex P hF).segment_subset hpF hqF hy,hyz⟩
  have hzG : z.val ∈ NormedSpace.normalize '' G :=
    ⟨y,(contactCoreFacet_convex P hG).segment_subset hpG hqG hy,hyz⟩
  refine ⟨z,hzW,hzarc,hzF,hzG,?_,hzp,hzq⟩
  intro hztrace
  have hpair : z.val ∈ ({p.val,q.val} : Set (Space 3)) :=
    (contactCoreFacet_noncontact_arc_inter_trace P hc hstar hF ⟨hp,hpF⟩ ⟨hq,hqF⟩ hpq hnot) ▸ ⟨hzarc,hztrace⟩
  exact hpair.elim hzp hzq

end LinePackings
