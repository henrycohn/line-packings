module

public import LinePackings.Geometry.Contact.ContactFaceBoundaryGraph

/-! # Projective labels do not repeat on an actual face boundary

Equal unsigned labels are equal lifted vertices or antipodes. One common
open hemisphere for the entire face closure excludes the antipodal case.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem contactFaceVertices_label_injective (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    Function.Injective (fun u : contactFaceVertices P x => u.val.1) := by
  intro a b hab
  rcases liftedVertex_eq_or_antipode_of_fst_eq hab with heq | hanti
  · exact Subtype.ext heq.symm
  · obtain ⟨v,hv⟩ := exists_hemisphere_closure_contactFace P hc hstar x
    have ha := hv (liftedSpherePoint P a.val) a.property.1
    have hb := hv (liftedSpherePoint P b.val) b.property.1
    rw [hanti,liftedSpherePoint_antipode] at hb
    change 0 < inner ℝ v.val (-(liftedPoint P.val a.val)) at hb
    rw [inner_neg_right] at hb
    exact False.elim ((not_lt_of_ge ha.le) (neg_pos.mp hb))

theorem ncard_contactFaceVertices_le (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    (contactFaceVertices P x).ncard ≤ N := by
  have h := Nat.card_le_card_of_injective (fun u : contactFaceVertices P x => u.val.1)
    (contactFaceVertices_label_injective P hc hstar x)
  simpa only [Nat.card_fin,Nat.card_coe_set_eq] using h

end LinePackings
