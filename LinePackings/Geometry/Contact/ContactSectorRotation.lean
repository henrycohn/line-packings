module

public import LinePackings.Geometry.Contact.PositiveContactRotation
public import LinePackings.Geometry.Contact.ContactRaySamples

/-! # A local trace-complement sector determines the actual positive successor

Every actual outgoing tangent would produce a small actual contact-arc
sample in the sector. Thus a whole local complement cell has an empty
gap among all outgoing darts, and the full rotation characterization applies.
-/

public section

namespace LinePackings

theorem contactTangent_not_mem_sector_of_local_complement {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (u : LiftedVertex N)
    (a b : sphereTangentPlane (liftedSpherePoint P u)) {ε : ℝ}
    (hε : 0 < ε) (hεL : ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val)
    (hcell : (fun w : sphereTangentPlane (liftedSpherePoint P u) =>
        ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val) ''
      (Metric.ball 0 ε ∩ positivePairSector a b) ⊆ (sphereContactTrace P)ᶜ) :
    ∀ g : OutgoingContactDart P u, outgoingContactTangent P u g ∉ positivePairSector a b := by
  intro g hg
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have htε : t < ε := half_lt_self hε
  have hball : t • outgoingContactTangent P u g ∈
      Metric.ball (0 : sphereTangentPlane (liftedSpherePoint P u)) ε := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,norm_outgoingContactTangent,
      Real.norm_eq_abs,abs_of_pos ht,mul_one]
    exact htε
  have hnot := hcell ⟨t • outgoingContactTangent P u g,
    ⟨hball,positivePairSector_smul_mem ht hg⟩,rfl⟩
  have hsample := tangentNormalization_contactArc_nonendpoints P hc u g ht (htε.trans hεL)
  exact hnot (sphereContactArc_subset_trace P g.val hsample.1)

theorem contact_rotation_eq_of_local_sector {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (u : LiftedVertex N) (e f : OutgoingContactDart P u) {ε : ℝ}
    (hε : 0 < ε) (hεL : ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val)
    (hdet : 0 < tripleDet (liftedPoint P.val u) (contactTangent P e.val) (contactTangent P f.val))
    (hcell : (fun w : sphereTangentPlane (liftedSpherePoint P u) =>
        ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val) ''
      (Metric.ball 0 ε ∩ positivePairSector (outgoingContactTangent P u e)
        (outgoingContactTangent P u f)) ⊆ (sphereContactTrace P)ᶜ) : ρ e.val = f.val := by
  apply (hρ e.val f.val).mpr
  refine ⟨f.property.trans e.property.symm,?_,?_⟩
  · rwa [e.property]
  · intro g hg hmem
    let g' : OutgoingContactDart P u := ⟨g,hg.trans e.property⟩
    exact contactTangent_not_mem_sector_of_local_complement P hc u _ _ hε hεL hcell g'
      ((mem_contactTangent_sector_iff P u e f g').mp hmem)

end LinePackings
