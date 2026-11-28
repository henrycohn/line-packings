module

public import LinePackings.Geometry.Contact.ContactTrace
public import LinePackings.Geometry.Topology.ArcTangents
public import LinePackings.Geometry.Contact.LiftedContactStars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Actual normalized outgoing tangents of contact darts -/

@[expose] public section

namespace LinePackings

variable {N : ℕ}

noncomputable def contactTangentVector (P : LinePacking 3 N) (e : ContactDart P) : Space 3 :=
  liftedPoint P.val e.snd-coherence P.val • liftedPoint P.val e.fst

theorem contactTangentVector_ne_zero (P : LinePacking 3 N) (e : ContactDart P) :
    contactTangentVector P e ≠ 0 := by
  have h := tangentProjection_ne_zero (norm_liftedPoint P.property.1 e.fst)
    (norm_liftedPoint P.property.1 e.snd)
    (by rw [e.adj.2]; linarith only [coherence_nonneg P.val])
    (by rw [e.adj.2]; exact P.property.coherence_lt_one)
  simpa only [e.adj.2,contactTangentVector] using h

theorem inner_contactTangentVector (P : LinePacking 3 N) (e : ContactDart P) :
    inner ℝ (liftedPoint P.val e.fst) (contactTangentVector P e) = 0 := by
  simpa only [e.adj.2,contactTangentVector] using
    (inner_tangentProjection (norm_liftedPoint P.property.1 e.fst)
      (y := liftedPoint P.val e.snd))

theorem norm_sq_contactTangentVector (P : LinePacking 3 N) (e : ContactDart P) :
    ‖contactTangentVector P e‖^2 = 1-(coherence P.val)^2 := by
  simpa only [e.adj.2,contactTangentVector] using
    norm_sq_tangentProjection (norm_liftedPoint P.property.1 e.fst)
      (norm_liftedPoint P.property.1 e.snd)

theorem norm_contactTangentVector (P : LinePacking 3 N) (e : ContactDart P) :
    ‖contactTangentVector P e‖ = Real.sqrt (1-(coherence P.val)^2) := by
  rw [← norm_sq_contactTangentVector P e,Real.sqrt_sq (norm_nonneg _)]

noncomputable def contactTangent (P : LinePacking 3 N) (e : ContactDart P) : Space 3 :=
  NormedSpace.normalize (contactTangentVector P e)

theorem norm_contactTangent (P : LinePacking 3 N) (e : ContactDart P) :
    ‖contactTangent P e‖ = 1 := NormedSpace.norm_normalize (contactTangentVector_ne_zero P e)

theorem inner_contactTangent (P : LinePacking 3 N) (e : ContactDart P) :
    inner ℝ (liftedPoint P.val e.fst) (contactTangent P e) = 0 := by
  rw [contactTangent,NormedSpace.normalize,real_inner_smul_right,inner_contactTangentVector,mul_zero]

theorem liftedPoint_eq_of_contactTangent (P : LinePacking 3 N) (e : ContactDart P) :
    liftedPoint P.val e.snd = coherence P.val • liftedPoint P.val e.fst+
      Real.sqrt (1-(coherence P.val)^2) • contactTangent P e := by
  rw [← norm_contactTangentVector P e,contactTangent,NormedSpace.norm_smul_normalize,
    contactTangentVector]
  module

theorem contactTangent_injective_at_vertex (P : LinePacking 3 N) {e f : ContactDart P}
    (hstart : e.fst = f.fst) (ht : contactTangent P e = contactTangent P f) : e = f := by
  have hpoint : liftedPoint P.val e.snd = liftedPoint P.val f.snd := by
    rw [liftedPoint_eq_of_contactTangent P e,liftedPoint_eq_of_contactTangent P f,hstart,ht]
  exact SimpleGraph.Dart.ext e f (Prod.ext hstart (liftedPoint_injective P.property hpoint))

theorem inner_contactTangent_pos_iff (P : LinePacking 3 N) (e : ContactDart P) (w : Space 3)
    (hw : inner ℝ (liftedPoint P.val e.fst) w = 0) :
    0 < inner ℝ w (contactTangent P e) ↔ 0 < inner ℝ w (liftedPoint P.val e.snd) := by
  have hw' : inner ℝ w (liftedPoint P.val e.fst) = 0 := by
    rw [real_inner_comm]
    exact hw
  have hn : 0 < ‖contactTangentVector P e‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (contactTangentVector_ne_zero P e))
  rw [contactTangent,NormedSpace.normalize,real_inner_smul_right,
    contactTangentVector,inner_sub_right,real_inner_smul_right,hw',mul_zero,sub_zero]
  exact mul_pos_iff_of_pos_left hn

theorem eventually_contactTangent_mem_arc (P : LinePacking 3 N) (e : ContactDart P) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      tangentMotion (liftedPoint P.val e.fst) (contactTangent P e) t ∈
        sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  have h := eventually_tangentProjection_mem_arc (norm_liftedPoint P.property.1 e.fst)
    (norm_liftedPoint P.property.1 e.snd)
    (by rw [e.adj.2]; linarith only [coherence_nonneg P.val])
    (by rw [e.adj.2]; exact P.property.coherence_lt_one)
  simpa only [e.adj.2,contactTangent,contactTangentVector] using h

theorem contactTangent_strict_star (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (hstar : StrictContactStars P.val) (e : ContactDart P) (w : Space 3)
    (hw : ‖w‖ = 1) (hperp : inner ℝ (liftedPoint P.val e.fst) w = 0) :
    ∃ f : ContactDart P, f.fst = e.fst ∧ 0 < inner ℝ w (contactTangent P f) := by
  obtain ⟨v,hv,hpos⟩ := liftedContactGraph_strict_star P.property.1 hc hstar e.fst
    ⟨e.snd,e.adj⟩ w hw hperp
  let f : ContactDart P := ⟨(e.fst,v),hv⟩
  exact ⟨f,rfl,(inner_contactTangent_pos_iff P f w hperp).mpr hpos⟩

end LinePackings
