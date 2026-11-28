module

public import LinePackings.Geometry.Contact.ContactArcAntipodes
public import LinePackings.Geometry.Contact.ContactFaceAntipodalGeometry

/-! # Antipodal transport of a positive whole-face side

The transported positive dart is the antipode of the reversed dart.
The full original face and its complete incident arc are transported.
-/

public section

namespace LinePackings

theorem contactFace_positive_side_antipode_symm {N : ℕ} (P : LinePacking 3 N)
    (x : ContactFaceBase P) (e : ContactDart P)
    (hArc : sphereContactArc P e ⊆ frontier (contactFace P x))
    (hpos : ∀ z ∈ contactFace P x,
      0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val) :
    sphereContactArc P (contactDartAntipode P e.symm) ⊆
        frontier (contactFace P (contactFaceBaseAntipode P x)) ∧
      ∀ z ∈ contactFace P (contactFaceBaseAntipode P x),
        0 < tripleDet (liftedPoint P.val (contactDartAntipode P e.symm).fst)
          (liftedPoint P.val (contactDartAntipode P e.symm).snd) z.val := by
  constructor
  · rw [← antipode_image_sphereContactArc P e.symm,sphereContactArc_symm,
      ← antipode_image_frontier_contactFace P x]
    exact Set.image_mono hArc
  · intro z hz
    rw [← antipode_image_contactFace P x] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    rw [tripleDet_contactDart_antipode_symm]
    exact hpos w hw

end LinePackings
