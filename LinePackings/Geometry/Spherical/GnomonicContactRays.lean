module

public import LinePackings.Geometry.Contact.ContactTangentDirections
public import LinePackings.Geometry.Contact.ContactCharts
import Mathlib.Tactic.Abel

/-! # Exact displacement parameters on whole contact arcs

The full gnomonic contact segment becomes the complete nonnegative tangent
interval, with its actual common endpoint length. Both membership directions
are retained, including parameter zero and the other contact endpoint.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactArc_mem_iff_gnomonic_segment (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) (z : OpenHemisphere (liftedSpherePoint P e.fst)) :
    z.val.val ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ↔
      (gnomonicProjection (liftedSpherePoint P e.fst) z).val ∈
        segment ℝ (liftedPoint P.val e.fst) ((coherence P.val)⁻¹ • liftedPoint P.val e.snd) := by
  constructor
  · intro hz
    have h : gnomonicProjection (liftedSpherePoint P e.fst) z ∈
        gnomonicProjection (liftedSpherePoint P e.fst) '' contactVertexArc P e hc := ⟨z,hz,rfl⟩
    rw [gnomonic_contactArc_image P e hc] at h
    exact h
  · intro hz
    have h : gnomonicProjection (liftedSpherePoint P e.fst) z ∈
        gnomonicProjection (liftedSpherePoint P e.fst) '' contactVertexArc P e hc := by
      rw [gnomonic_contactArc_image P e hc]
      exact hz
    obtain ⟨w,hw,heq⟩ := h
    have hwz : w = z := (gnomonicHomeomorph (liftedSpherePoint P e.fst)).injective heq
    exact hwz ▸ hw

theorem contactArc_mem_iff_gnomonic_displacement (P : LinePacking 3 N) (e : ContactDart P)
    (hc : 0 < coherence P.val) (z : OpenHemisphere (liftedSpherePoint P e.fst)) :
    z.val.val ∈ sphericalSegment (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.sqrt (1-(coherence P.val)^2)/coherence P.val ∧
        (gnomonicDisplacementHomeomorph (liftedSpherePoint P e.fst) z).val = t • contactTangent P e := by
  let L := Real.sqrt (1-(coherence P.val)^2)/coherence P.val
  have hL : 0 < L := gnomonic_contact_radius_pos P e hc
  have hdir : (coherence P.val)⁻¹ • liftedPoint P.val e.snd-liftedPoint P.val e.fst = L • contactTangent P e := by
    simpa only [gnomonicProjection_contactVertexNeighbor] using gnomonic_contact_direction P e hc
  rw [contactArc_mem_iff_gnomonic_segment P e hc,segment_eq_image' ℝ]
  constructor
  · rintro ⟨θ,⟨hθ0,hθ1⟩,hθ⟩
    dsimp only at hθ
    refine ⟨θ*L,mul_nonneg hθ0 hL.le,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_right hθ1 hL.le).trans_eq (one_mul L)
    · change (gnomonicProjection (liftedSpherePoint P e.fst) z).val-liftedPoint P.val e.fst = _
      rw [← hθ,hdir,smul_smul]
      abel
  · rintro ⟨t,ht0,htL,ht⟩
    refine ⟨t/L,⟨div_nonneg ht0 hL.le,(div_le_one hL).mpr htL⟩,?_⟩
    dsimp only
    rw [hdir,smul_smul,div_mul_cancel₀ t (ne_of_gt hL)]
    change (gnomonicProjection (liftedSpherePoint P e.fst) z).val-liftedPoint P.val e.fst = t • contactTangent P e at ht
    rw [← ht]
    abel

theorem tangentNormalization_mem_contactArc_iff (P : LinePacking 3 N) (hc : 0 < coherence P.val)
    (u : LiftedVertex N) (e : OutgoingContactDart P u)
    (w : sphereTangentPlane (liftedSpherePoint P u)) :
    ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val.val ∈
        sphericalSegment (liftedPoint P.val u) (liftedPoint P.val e.val.snd) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.sqrt (1-(coherence P.val)^2)/coherence P.val ∧
        w = t • outgoingContactTangent P u e := by
  rcases e with ⟨e,rfl⟩
  have h := contactArc_mem_iff_gnomonic_displacement P e hc
    ((gnomonicDisplacementHomeomorph (liftedSpherePoint P e.fst)).symm w)
  rw [(gnomonicDisplacementHomeomorph (liftedSpherePoint P e.fst)).apply_symm_apply] at h
  constructor
  · intro hz
    obtain ⟨t,ht0,htL,ht⟩ := h.mp hz
    exact ⟨t,ht0,htL,Subtype.ext ht⟩
  · rintro ⟨t,ht0,htL,ht⟩
    exact h.mpr ⟨t,ht0,htL,congrArg Subtype.val ht⟩

end LinePackings
