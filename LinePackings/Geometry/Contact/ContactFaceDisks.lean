module

public import LinePackings.Geometry.Contact.ContactFaceConeGeometry
public import LinePackings.Geometry.Convex.ConeSectionDiskCharts

/-! # Whole contact faces have simultaneous disk and boundary-circle charts

One open embedding maps the open disk to the original contact component,
the closed disk to its entire sphere closure, and the circle to its entire
sphere frontier. These are ordinary sphere topology conclusions.
-/

public section

namespace LinePackings

variable {N : ℕ}

theorem exists_contactFace_disk_chart (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    ∃ g : ℂ → UnitSphere (Space 3), Topology.IsOpenEmbedding g ∧
      g '' Metric.ball (0 : ℂ) 1 = contactFace P x ∧
      g '' Metric.closedBall (0 : ℂ) 1 = closure (contactFace P x) ∧
      g '' Metric.sphere (0 : ℂ) 1 = frontier (contactFace P x) := by
  obtain ⟨C,hsection,hint,a,ha⟩ := exists_contactFace_cone_geometry P hc hstar x
  have hcompact : IsCompact {z : UnitSphere (Space 3) | z.val ∈ C} :=
    hsection.symm ▸ isCompact_closure_contactFace P x
  have hne : (interior {z : UnitSphere (Space 3) | z.val ∈ C}).Nonempty :=
    hint.symm ▸ (isConnected_contactFace P x).nonempty
  obtain ⟨g,hg,hi,hbody,hfront⟩ := exists_hemispherical_cone_section_disk_chart C hcompact hne a ha
  have hfr : frontier (closure (contactFace P x)) = frontier (contactFace P x) := by
    simp only [frontier,closure_closure,interior_closure_contactFace P hc hstar x,
      (isOpen_contactFace P x).interior_eq]
  rw [hint] at hi
  rw [hsection] at hbody hfront
  rw [hfr] at hfront
  exact ⟨g,hg,hi,hbody,hfront⟩

theorem closure_contactFace_homeomorphic_closedDisk (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    Nonempty ((Metric.closedBall (0 : ℂ) 1) ≃ₜ closure (contactFace P x)) := by
  obtain ⟨g,hg,_,hbody,_⟩ := exists_contactFace_disk_chart P hc hstar x
  exact ⟨(hg.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hbody)⟩

theorem frontier_contactFace_homeomorphic_circle (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P) :
    Nonempty ((Metric.sphere (0 : ℂ) 1) ≃ₜ frontier (contactFace P x)) := by
  obtain ⟨g,hg,_,_,hfront⟩ := exists_contactFace_disk_chart P hc hstar x
  exact ⟨(hg.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hfront)⟩

end LinePackings
