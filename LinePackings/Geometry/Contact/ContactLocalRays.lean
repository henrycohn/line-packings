module

public import LinePackings.Geometry.Spherical.GnomonicContactRays
public import LinePackings.Geometry.NonnegativeRays
import Mathlib.Tactic.Ring

/-! # The complete contact trace in a small tangent-plane ball

One positive radius excludes all nonincident arcs. At every smaller
positive radius, the actual trace is exactly all outgoing nonnegative
tangent rays truncated by that radius. Isolated vertices remain covered
by the same literal equivalence with an empty outgoing family.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem contactTangent_ray_mem_iff {N : ℕ} (P : LinePacking 3 N) (u : LiftedVertex N)
    (w : sphereTangentPlane (liftedSpherePoint P u)) :
    w ∈ nonnegativeRayUnion (contactTangentDirections P u) ↔
      ∃ e : OutgoingContactDart P u, ∃ t : ℝ, 0 ≤ t ∧ w = t • outgoingContactTangent P u e := by
  constructor
  · rintro ⟨_,⟨e,rfl⟩,t,ht,heq⟩
    exact ⟨e,t,ht,heq.symm⟩
  · rintro ⟨e,t,ht,heq⟩
    exact ⟨outgoingContactTangent P u e,⟨e,rfl⟩,t,ht,heq.symm⟩

theorem exists_contact_vertex_ray_radius {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (u : LiftedVertex N) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val ∧
      ∀ η : ℝ, 0 < η → η ≤ ε →
        ∀ w : sphereTangentPlane (liftedSpherePoint P u), ‖w‖ < η →
          (((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val ∈ sphereContactTrace P ↔
            ∃ e : OutgoingContactDart P u, ∃ t : ℝ, 0 ≤ t ∧ t < η ∧
              w = t • outgoingContactTangent P u e) := by
  let p := liftedSpherePoint P u
  let L := Real.sqrt (1-(coherence P.val)^2)/coherence P.val
  have hD : 0 < 1-(coherence P.val)^2 := by
    calc
      0 < (1-coherence P.val)*(1+coherence P.val) :=
        mul_pos (sub_pos.mpr P.property.coherence_lt_one) (add_pos zero_lt_one hc)
      _ = 1-(coherence P.val)^2 := by ring
  have hL : 0 < L := div_pos (Real.sqrt_pos.mpr hD) hc
  let m : sphereTangentPlane p → UnitSphere (Space 3) := fun w => ((gnomonicDisplacementHomeomorph p).symm w).val
  have hm0 : m 0 = p := by
    change ((gnomonicDisplacementHomeomorph p).symm 0).val = p
    rw [gnomonicDisplacementHomeomorph_symm_zero]
  have hcont : Continuous m := (isOpenEmbedding_gnomonicTangentNormalization p).continuous
  have hnear : ∀ᶠ w in 𝓝 (0 : sphereTangentPlane p), m w ∈ sphereContactTrace P ↔
      ∃ v : LiftedVertex N, (liftedContactGraph P.val).Adj u v ∧
        (m w).val ∈ sphericalSegment (liftedPoint P.val u) (liftedPoint P.val v) := by
    have htarget : ∀ᶠ z in 𝓝 (m 0), z ∈ sphereContactTrace P ↔
        ∃ v : LiftedVertex N, (liftedContactGraph P.val).Adj u v ∧
          z.val ∈ sphericalSegment (liftedPoint P.val u) (liftedPoint P.val v) := by
      rw [hm0]
      exact eventually_trace_iff_at_vertex P u
    exact (hcont.continuousAt (x := 0)).eventually htarget
  obtain ⟨δ,hδ,hnearδ⟩ := Metric.eventually_nhds_iff.mp hnear
  let ε := min δ (L/2)
  have hε : 0 < ε := lt_min hδ (half_pos hL)
  have hεL : ε < L := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hL)
  refine ⟨ε,hε,hεL,?_⟩
  intro η _hηpos hη w hw
  have hwδ : dist w 0 < δ := by
    simpa only [dist_zero_right] using hw.trans_le (hη.trans (min_le_left _ _))
  have hnearw := hnearδ hwδ
  constructor
  · intro hz
    obtain ⟨v,hv,hzarc⟩ := hnearw.mp hz
    let e : OutgoingContactDart P u := ⟨⟨(u,v),hv⟩,rfl⟩
    obtain ⟨t,ht0,_,ht⟩ := (tangentNormalization_mem_contactArc_iff P hc u e w).mp hzarc
    have hnorm : ‖w‖ = t := by
      rw [ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,norm_outgoingContactTangent,mul_one]
    exact ⟨e,t,ht0,hnorm ▸ hw,ht⟩
  · rintro ⟨e,t,ht0,htη,ht⟩
    have htL : t ≤ L := htη.le.trans (hη.trans hεL.le)
    have hzarc := (tangentNormalization_mem_contactArc_iff P hc u e w).mpr ⟨t,ht0,htL,ht⟩
    apply (mem_contactTrace P _).mpr
    refine ⟨e.val,?_⟩
    simpa only [e.property] using hzarc

theorem exists_contact_vertex_ray_neighborhood {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (u : LiftedVertex N) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val ∧
      ∀ η : ℝ, 0 < η → η ≤ ε →
        ∀ w : sphereTangentPlane (liftedSpherePoint P u), ‖w‖ < η →
          (((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val ∈ sphereContactTrace P ↔
            w ∈ nonnegativeRayUnion (contactTangentDirections P u)) := by
  obtain ⟨ε,hε,hεL,htrace⟩ := exists_contact_vertex_ray_radius P hc u
  refine ⟨ε,hε,hεL,?_⟩
  intro η hη hηε w hw
  rw [htrace η hη hηε w hw,contactTangent_ray_mem_iff]
  constructor
  · rintro ⟨e,t,ht,_,heq⟩
    exact ⟨e,t,ht,heq⟩
  · rintro ⟨e,t,ht,heq⟩
    have htη : t < η := by
      simpa only [heq,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,norm_outgoingContactTangent,mul_one] using hw
    exact ⟨e,t,ht,htη,heq⟩

end LinePackings
