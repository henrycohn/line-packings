module

public import LinePackings.Geometry.Spherical.SphereContactArcs
public import LinePackings.Geometry.Spherical.GnomonicContactRays

/-! # Strict interior points of every actual outgoing contact arc

A positive tangent parameter strictly below the common endpoint radius
gives a point of the full arc distinct from both endpoints.
-/

public section

namespace LinePackings

theorem tangentNormalization_contactArc_nonendpoints {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (u : LiftedVertex N) (e : OutgoingContactDart P u)
    {t : ℝ} (ht : 0 < t) (htL : t < Real.sqrt (1-(coherence P.val)^2)/coherence P.val) :
    let z := ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm
      (t • outgoingContactTangent P u e)).val
    z ∈ sphereContactArc P e.val ∧ z.val ≠ liftedPoint P.val u ∧ z.val ≠ liftedPoint P.val e.val.snd := by
  have hzarc := (tangentNormalization_mem_contactArc_iff P hc u e
    (t • outgoingContactTangent P u e)).mpr ⟨t,ht.le,htL.le,rfl⟩
  have hzarc' : ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm
      (t • outgoingContactTangent P u e)).val ∈ sphereContactArc P e.val := by
    change _ ∈ sphericalSegment (liftedPoint P.val e.val.fst) (liftedPoint P.val e.val.snd)
    rwa [e.property]
  refine ⟨hzarc',?_,?_⟩
  · intro heq
    have hm := isOpenEmbedding_gnomonicTangentNormalization (liftedSpherePoint P u)
    have hp : ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm
        (t • outgoingContactTangent P u e)).val =
        ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm 0).val := by
      rw [gnomonicDisplacementHomeomorph_symm_zero]
      exact Subtype.ext heq
    have hw := hm.injective hp
    have hn := congrArg norm hw
    rw [norm_smul,norm_outgoingContactTangent,Real.norm_eq_abs,abs_of_pos ht,mul_one,norm_zero] at hn
    exact (ne_of_gt ht) hn
  · rcases e with ⟨e,rfl⟩
    intro heq
    have hz : (gnomonicDisplacementHomeomorph (liftedSpherePoint P e.fst)).symm
        (t • outgoingContactTangent P e.fst ⟨e,rfl⟩) = contactVertexNeighbor P e hc :=
      Subtype.ext (Subtype.ext heq)
    have hdisp := congrArg (gnomonicDisplacementHomeomorph (liftedSpherePoint P e.fst)) hz
    rw [(gnomonicDisplacementHomeomorph (liftedSpherePoint P e.fst)).apply_symm_apply] at hdisp
    have hval := congrArg Subtype.val hdisp
    change t • contactTangent P e =
      (gnomonicProjection (liftedSpherePoint P e.fst) (contactVertexNeighbor P e hc)).val - liftedPoint P.val e.fst at hval
    rw [gnomonic_contact_direction P e hc] at hval
    have hn := congrArg norm hval
    rw [norm_smul,norm_smul,norm_contactTangent,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos ht,abs_of_pos (gnomonic_contact_radius_pos P e hc),mul_one,mul_one] at hn
    exact (ne_of_lt htL) hn

end LinePackings
