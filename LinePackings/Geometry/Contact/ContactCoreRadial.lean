module

public import LinePackings.Geometry.Contact.ContactExposedEdges
public import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Radial identification of the contact-core hull boundary with the sphere

For a positive-coherence packing with strict stars, normalization is a
homeomorphism from the entire hull boundary onto the entire unit sphere.
Every actual contact chord lies in that boundary and maps to its contact arc.
No assertion about the complementary cells is used.
-/

@[expose] public section

namespace LinePackings

open Filter
open scoped Topology

variable {N : ℕ}

theorem contactCoreHull_mem_nhds_zero (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) : contactCoreHull P ∈ 𝓝 (0 : Space 3) :=
  mem_interior_iff_mem_nhds.mp (zero_mem_interior_contactCoreHull P hc hstar)

theorem contactCoreHull_gauge_eq_one (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {x : Space 3} :
    gauge (contactCoreHull P) x = 1 ↔ x ∈ frontier (contactCoreHull P) :=
  gauge_eq_one_iff_mem_frontier (convex_contactCoreHull P) (contactCoreHull_mem_nhds_zero P hc hstar)

theorem contactCoreHull_boundary_ne_zero (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) {x : Space 3} (hx : x ∈ frontier (contactCoreHull P)) :
    x ≠ 0 := by
  intro h
  have hg := (contactCoreHull_gauge_eq_one P hc hstar).mpr hx
  rw [h,gauge_zero] at hg
  exact zero_ne_one hg

noncomputable def contactCoreBoundaryProjection (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (x : {x : Space 3 // x ∈ frontier (contactCoreHull P)}) : UnitSphere (Space 3) :=
  ⟨NormedSpace.normalize x.val,by
    rw [mem_sphere_zero_iff_norm]
    exact NormedSpace.norm_normalize (contactCoreHull_boundary_ne_zero P hc hstar x.property)⟩

theorem contactCoreBoundaryProjection_val (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) (x : {x : Space 3 // x ∈ frontier (contactCoreHull P)}) :
    (contactCoreBoundaryProjection P hc hstar x).val = NormedSpace.normalize x.val := rfl

theorem contactCoreBoundaryProjection_injective (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) : Function.Injective (contactCoreBoundaryProjection P hc hstar) := by
  intro x y h
  have heq : NormedSpace.normalize x.val = NormedSpace.normalize y.val := congrArg Subtype.val h
  have hg := congrArg (gauge (contactCoreHull P)) heq
  simp only [NormedSpace.normalize,gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    smul_eq_mul,(contactCoreHull_gauge_eq_one P hc hstar).mpr x.property,
    (contactCoreHull_gauge_eq_one P hc hstar).mpr y.property,mul_one] at hg
  have hn : ‖x.val‖ = ‖y.val‖ := inv_injective hg
  apply Subtype.ext
  calc
    x.val = ‖x.val‖ • NormedSpace.normalize x.val := (NormedSpace.norm_smul_normalize _).symm
    _ = ‖y.val‖ • NormedSpace.normalize y.val := by rw [hn,heq]
    _ = y.val := NormedSpace.norm_smul_normalize _

theorem contactCoreBoundaryProjection_surjective (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) : Function.Surjective (contactCoreBoundaryProjection P hc hstar) := by
  intro z
  have hpos : 0 < gauge (contactCoreHull P) z.val :=
    (gauge_pos (absorbent_nhds_zero (contactCoreHull_mem_nhds_zero P hc hstar))
      (NormedSpace.isVonNBounded_of_isBounded ℝ (isCompact_contactCoreHull P).isBounded)).mpr
        (unitSphere_ne_zero z)
  have hb : (gauge (contactCoreHull P) z.val)⁻¹ • z.val ∈ frontier (contactCoreHull P) := by
    apply (contactCoreHull_gauge_eq_one P hc hstar).mp
    rw [gauge_smul_of_nonneg (inv_pos.mpr hpos).le,smul_eq_mul,inv_mul_cancel₀ (ne_of_gt hpos)]
  refine ⟨⟨_,hb⟩,?_⟩
  apply Subtype.ext
  rw [contactCoreBoundaryProjection_val,NormedSpace.normalize_smul_of_pos (inv_pos.mpr hpos),
    NormedSpace.normalize_eq_self_of_norm_eq_one (unitSphere_norm z)]

theorem continuous_contactCoreBoundaryProjection (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) : Continuous (contactCoreBoundaryProjection P hc hstar) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.norm.inv₀ (fun x => norm_ne_zero_iff.mpr
    (contactCoreHull_boundary_ne_zero P hc hstar x.property))).smul continuous_subtype_val

theorem isHomeomorph_contactCoreBoundaryProjection (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) : IsHomeomorph (contactCoreBoundaryProjection P hc hstar) := by
  have hcompact : IsCompact (frontier (contactCoreHull P)) :=
    (isCompact_contactCoreHull P).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (isCompact_contactCoreHull P).isClosed.closure_subset)
  let : CompactSpace {x : Space 3 // x ∈ frontier (contactCoreHull P)} :=
    isCompact_iff_compactSpace.mp hcompact
  exact isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_contactCoreBoundaryProjection P hc hstar,
      contactCoreBoundaryProjection_injective P hc hstar,
      contactCoreBoundaryProjection_surjective P hc hstar⟩

theorem contactChord_subset_frontier (P : LinePacking 3 N) (e : ContactDart P) :
    segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ⊆ frontier (contactCoreHull P) := by
  intro x hx
  refine ⟨subset_closure (contactChord_subset_coreHull P e hx),?_⟩
  intro hxi
  have hf : Continuous (fun t : ℝ => x+t • x) := by fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), x+t • x ∈ contactCoreHull P := by
    have hnbhd : contactCoreHull P ∈ 𝓝 ((fun t : ℝ => x+t • x) 0) := by
      simpa only [zero_smul,add_zero] using mem_interior_iff_mem_nhds.mp hxi
    exact hf.continuousAt.eventually hnbhd
  have hnear' : ∀ᶠ t in 𝓝[>] (0 : ℝ), x+t • x ∈ contactCoreHull P ∧ 0 < t :=
    (hnear.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t,ht,htpos⟩ := hnear'.exists
  have hle := inner_contactEdgeNormal_le_on_coreHull P e ht
  rw [inner_add_right,real_inner_smul_right,inner_contactEdgeNormal_eq_on_chord P e hx] at hle
  have hpos : 0 < 1+coherence P.val := by linarith only [coherence_nonneg P.val]
  have hprod := mul_pos htpos hpos
  linarith only [hle,hprod]

end LinePackings
