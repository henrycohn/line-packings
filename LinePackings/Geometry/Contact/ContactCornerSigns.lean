module

public import LinePackings.Geometry.Contact.ContactTangentDirections
public import LinePackings.Geometry.PositivePairSectors
public import LinePackings.Geometry.SpatialDeterminant

/-! # The signs of both actual contact sides inside a positive tangent sector

The inverse displacement chart preserves the sign after positive
normalization. The actual contact endpoint decomposition supplies the
positive scale from a tangent side determinant to an edge determinant.
-/

public section

namespace LinePackings

theorem tripleDet_contact_endpoint {N : ℕ} (P : LinePacking 3 N)
    (e : ContactDart P) (z : Space 3) :
    tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z =
      Real.sqrt (1-(coherence P.val)^2) *
        tripleDet (liftedPoint P.val e.fst) (contactTangent P e) z := by
  rw [liftedPoint_eq_of_contactTangent P e,tripleDet_cyclic,tripleDet_add_left,
    tripleDet_smul_left,tripleDet_smul_left,tripleDet_self_left,mul_zero,zero_add,
    ← tripleDet_cyclic (liftedPoint P.val e.fst) (contactTangent P e) z]

theorem gnomonic_positive_sector_side_signs (p : UnitSphere (Space 3))
    {a b w : sphereTangentPlane p} (hdet : 0 < tripleDet p.val a.val b.val)
    (hw : w ∈ positivePairSector a b) :
    0 < tripleDet p.val a.val ((gnomonicDisplacementHomeomorph p).symm w).val.val ∧
      tripleDet p.val b.val ((gnomonicDisplacementHomeomorph p).symm w).val.val < 0 := by
  obtain ⟨s,t,hs,ht,heq⟩ := hw
  have hwval : w.val = s • a.val+t • b.val := (congrArg Subtype.val heq).symm
  have hn : 0 < ‖p.val+w.val‖ :=
    norm_pos_iff.mpr (gnomonicPlane_ne_zero p ((gnomonicPlaneDisplacement p).symm w))
  have hA : 0 < tripleDet p.val a.val (p.val+w.val) := by
    rw [tripleDet_add_right,tripleDet_self_left,zero_add,hwval,tripleDet_add_right,
      tripleDet_smul_right,tripleDet_smul_right,tripleDet_self_right,mul_zero,zero_add]
    exact mul_pos ht hdet
  have hB : tripleDet p.val b.val (p.val+w.val) < 0 := by
    rw [tripleDet_add_right,tripleDet_self_left,zero_add,hwval,tripleDet_add_right,
      tripleDet_smul_right,tripleDet_smul_right,tripleDet_self_right,mul_zero,add_zero,
      tripleDet_swap_right]
    exact mul_neg_of_pos_of_neg hs (neg_lt_zero.mpr hdet)
  constructor
  · rw [gnomonicDisplacementHomeomorph_symm_val,NormedSpace.normalize,tripleDet_smul_right]
    exact mul_pos (inv_pos.mpr hn) hA
  · rw [gnomonicDisplacementHomeomorph_symm_val,NormedSpace.normalize,tripleDet_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hn) hB

theorem contact_corner_sector_signs {N : ℕ} (P : LinePacking 3 N) (u : LiftedVertex N)
    (e f : OutgoingContactDart P u)
    (hdet : 0 < tripleDet (liftedPoint P.val u) (contactTangent P e.val) (contactTangent P f.val))
    {w : sphereTangentPlane (liftedSpherePoint P u)}
    (hw : w ∈ positivePairSector (outgoingContactTangent P u e) (outgoingContactTangent P u f)) :
    let z := ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
    0 < tripleDet (liftedPoint P.val u) (liftedPoint P.val e.val.snd) z.val ∧
      tripleDet (liftedPoint P.val u) (liftedPoint P.val f.val.snd) z.val < 0 := by
  have hsign := gnomonic_positive_sector_side_signs (liftedSpherePoint P u)
    (a := outgoingContactTangent P u e) (b := outgoingContactTangent P u f) hdet hw
  have hk : 0 < Real.sqrt (1-(coherence P.val)^2) := by
    rw [← norm_contactTangentVector P e.val]
    exact norm_pos_iff.mpr (contactTangentVector_ne_zero P e.val)
  constructor
  · have heq := tripleDet_contact_endpoint P e.val
      ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val.val
    rw [e.property] at heq
    rw [heq]
    exact mul_pos hk hsign.1
  · have heq := tripleDet_contact_endpoint P f.val
      ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val.val
    rw [f.property] at heq
    rw [heq]
    exact mul_neg_of_pos_of_neg hk hsign.2

end LinePackings
