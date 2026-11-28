module

public import LinePackings.Geometry.Contact.ContactArcParameters
public import LinePackings.Geometry.Contact.ContactCoreRadial
import Mathlib.Tactic.Linarith

/-! # The literal full chord behind each shared spherical edge parameter

The same closed parameter t gives the affine chord and its normalized
contact arc. Every chord point lies in the actual hull boundary.
-/

public section

namespace LinePackings

variable {N : ℕ}

@[expose] noncomputable def contactChordParam (P : LinePacking 3 N)
    (e : ContactDart P) (t : unitInterval) : Space 3 :=
  (1-(t : ℝ)) • liftedPoint P.val e.fst+(t : ℝ) • liftedPoint P.val e.snd

theorem contactChordParam_zero (P : LinePacking 3 N) (e : ContactDart P) :
    contactChordParam P e 0 = liftedPoint P.val e.fst := by
  change (1-0 : ℝ) • liftedPoint P.val e.fst+(0 : ℝ) • liftedPoint P.val e.snd = _
  rw [sub_zero,one_smul,zero_smul,add_zero]

theorem contactChordParam_one (P : LinePacking 3 N) (e : ContactDart P) :
    contactChordParam P e 1 = liftedPoint P.val e.snd := by
  change (1-1 : ℝ) • liftedPoint P.val e.fst+(1 : ℝ) • liftedPoint P.val e.snd = _
  rw [sub_self,zero_smul,one_smul,zero_add]

theorem contactChordParam_mem (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) :
    contactChordParam P e t ∈ segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) :=
  ⟨1-(t : ℝ),(t : ℝ),sub_nonneg.mpr t.property.2,t.property.1,sub_add_cancel 1 _,rfl⟩

theorem range_contactChordParam (P : LinePacking 3 N) (e : ContactDart P) :
    Set.range (contactChordParam P e) = segment ℝ (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact contactChordParam_mem P e t
  · rintro ⟨a,b,ha,hb,hab,heq⟩
    have hb1 : b ≤ 1 := by linarith only [ha,hab]
    have haeq : 1-b = a := by linarith only [hab]
    refine ⟨⟨b,hb,hb1⟩,?_⟩
    change (1-b) • liftedPoint P.val e.fst+b • liftedPoint P.val e.snd = z
    rw [haeq]
    exact heq

theorem normalize_contactChordParam (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) :
    NormedSpace.normalize (contactChordParam P e t) = (contactArcParam P e t).val := rfl

theorem contactChordParam_mem_frontier (P : LinePacking 3 N) (e : ContactDart P)
    (t : unitInterval) : contactChordParam P e t ∈ frontier (contactCoreHull P) :=
  contactChord_subset_frontier P e (contactChordParam_mem P e t)

theorem contactCoreBoundaryProjection_chord (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (e : ContactDart P) (t : unitInterval) :
    contactCoreBoundaryProjection P hc hstar
      ⟨contactChordParam P e t,contactChordParam_mem_frontier P e t⟩ = contactArcParam P e t :=
  Subtype.ext (normalize_contactChordParam P e t)

end LinePackings
