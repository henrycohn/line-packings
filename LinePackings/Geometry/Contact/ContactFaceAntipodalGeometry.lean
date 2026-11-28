module

public import LinePackings.Geometry.Contact.ContactFaceConeGeometry

/-! # Antipodal contact faces have disjoint whole closures

The existing antipodal component map transports the entire closure and
frontier. The proved common open hemisphere then excludes every overlap
between a face closure and the closure of its antipodal face.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem antipode_image_closure_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    unitSphereAntipode '' closure (contactFace P x) = closure (contactFace P (contactFaceBaseAntipode P x)) := by
  rw [(unitSphereAntipode (E := Space 3)).image_closure,antipode_image_contactFace]

theorem antipode_image_frontier_contactFace (P : LinePacking 3 N) (x : ContactFaceBase P) :
    unitSphereAntipode '' frontier (contactFace P x) = frontier (contactFace P (contactFaceBaseAntipode P x)) := by
  rw [(unitSphereAntipode (E := Space 3)).image_frontier,antipode_image_contactFace]

theorem disjoint_closure_contactFace_antipode (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    Disjoint (closure (contactFace P x)) (closure (contactFace P (contactFaceBaseAntipode P x))) := by
  rw [← antipode_image_closure_contactFace P x]
  obtain ⟨a,ha⟩ := exists_hemisphere_closure_contactFace P hc hstar x
  apply Set.disjoint_left.mpr
  rintro z hz ⟨w,hw,rfl⟩
  have hp := ha w hw
  have hn := ha (unitSphereAntipode w) hz
  change 0 < inner ℝ a.val (-w.val) at hn
  rw [inner_neg_right] at hn
  exact (not_lt_of_ge hp.le) (neg_pos.mp hn)

theorem contactFace_ne_antipodal_contactFace (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    contactFace P x ≠ contactFace P (contactFaceBaseAntipode P x) := by
  intro heq
  obtain ⟨z,hz⟩ := (isConnected_contactFace P x).nonempty
  have hzcl : z ∈ closure (contactFace P x) := subset_closure hz
  have hzanti : z ∈ closure (contactFace P (contactFaceBaseAntipode P x)) :=
    congrArg closure heq ▸ hzcl
  exact Set.disjoint_left.mp (disjoint_closure_contactFace_antipode P hc hstar x) hzcl hzanti

end LinePackings
