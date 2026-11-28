module

public import LinePackings.Geometry.Contact.ContactFaceVertexSectors
public import LinePackings.Geometry.Contact.ContactFaceBoundaryArcs
public import LinePackings.Geometry.Contact.ContactRaySamples

/-! # Exactly two actual outgoing boundary darts at an incident face vertex

The uniform two-ray frontier germ supplies genuine nonendpoint samples.
Whole-arc saturation extends them to both complete sides. Every other
outgoing boundary dart would have the same one of the two unit tangents.
-/

public section

namespace LinePackings

theorem exists_two_contactFace_boundary_darts {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (x : ContactFaceBase P)
    (u : LiftedVertex N) (hu : liftedSpherePoint P u ∈ frontier (contactFace P x)) :
    ∃ e f : OutgoingContactDart P u, e ≠ f ∧
      LinearIndependent ℝ ![outgoingContactTangent P u e,outgoingContactTangent P u f] ∧
      0 < Real.arccos (inner ℝ (outgoingContactTangent P u e) (outgoingContactTangent P u f)) ∧
      Real.arccos (inner ℝ (outgoingContactTangent P u e) (outgoingContactTangent P u f)) < Real.pi ∧
      sphereContactArc P e.val ⊆ frontier (contactFace P x) ∧
      sphereContactArc P f.val ⊆ frontier (contactFace P x) ∧
      ∀ g : OutgoingContactDart P u,
        (liftedSpherePoint P g.val.snd ∈ frontier (contactFace P x) ↔ g = e ∨ g = f) ∧
        (sphereContactArc P g.val ⊆ frontier (contactFace P x) ↔ g = e ∨ g = f) := by
  have husupp := mem_support_of_mem_contactFace_frontier P x u hu
  obtain ⟨n,_,v,_,hrange,hgeom,ε,hε,hεL,_,hfaces⟩ :=
    exists_contact_vertex_face_sector_model P hc hstar u husupp
  obtain ⟨i,hi,_⟩ := hfaces x hu
  have hvi : v i ∈ contactTangentDirections P u := hrange ▸ Set.mem_range_self i
  have hvj : v (finRotate n i) ∈ contactTangentDirections P u := hrange ▸ Set.mem_range_self _
  obtain ⟨e,he⟩ := hvi
  obtain ⟨f,hf⟩ := hvj
  have hef : e ≠ f := by
    intro h
    exact (hgeom i).2.1 (he.symm.trans ((congrArg (outgoingContactTangent P u) h).trans hf))
  let p := liftedSpherePoint P u
  let m : sphereTangentPlane p → UnitSphere (Space 3) := fun w => ((gnomonicDisplacementHomeomorph p).symm w).val
  let B := Metric.ball (0 : sphereTangentPlane p) ε
  let W := m '' B
  let R := nonnegativeRayUnion ({v i,v (finRotate n i)} : Set (sphereTangentPlane p))
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have htε : t < ε := half_lt_self hε
  have htL : t < Real.sqrt (1-(coherence P.val)^2)/coherence P.val := htε.trans hεL
  let w (g : OutgoingContactDart P u) := t • outgoingContactTangent P u g
  let z (g : OutgoingContactDart P u) := m (w g)
  have hm : Topology.IsOpenEmbedding m := isOpenEmbedding_gnomonicTangentNormalization p
  have hfront := (hi ε hε le_rfl).2.2
  change W ∩ frontier (contactFace P x) = m '' (B ∩ R) at hfront
  have hball (g : OutgoingContactDart P u) : w g ∈ B := by
    change dist (t • outgoingContactTangent P u g) 0 < ε
    rw [dist_zero_right,norm_smul,norm_outgoingContactTangent,Real.norm_eq_abs,abs_of_pos ht,mul_one]
    exact htε
  have hsample (g : OutgoingContactDart P u) :
      z g ∈ sphereContactArc P g.val ∧ (z g).val ≠ liftedPoint P.val u ∧
        (z g).val ≠ liftedPoint P.val g.val.snd :=
    tangentNormalization_contactArc_nonendpoints P hc u g ht htL
  have hunit : ∀ a ∈ ({v i,v (finRotate n i)} : Set (sphereTangentPlane p)), ‖a‖ = 1 := by
    intro a ha
    rcases ha with ha | ha
    · rw [ha]
      exact (hgeom i).1
    · have haq : a = v (finRotate n i) := ha
      rw [haq]
      exact (hgeom (finRotate n i)).1
  have harc_iff (g : OutgoingContactDart P u) :
      sphereContactArc P g.val ⊆ frontier (contactFace P x) ↔
        outgoingContactTangent P u g = v i ∨ outgoingContactTangent P u g = v (finRotate n i) := by
    constructor
    · intro hside
      have hzfront : z g ∈ W ∩ frontier (contactFace P x) :=
        ⟨⟨w g,hball g,rfl⟩,hside (hsample g).1⟩
      obtain ⟨w',⟨_,hwR⟩,hwz⟩ := (Set.ext_iff.mp hfront (z g)).mp hzfront
      have hwray : w g ∈ R := (hm.injective hwz) ▸ hwR
      have hg0 : outgoingContactTangent P u g ≠ 0 := norm_ne_zero_iff.mp (by
        rw [norm_outgoingContactTangent]
        exact one_ne_zero)
      have hw0 : w g ≠ 0 := smul_ne_zero ht.ne' hg0
      have hdir := (mem_nonnegativeRayUnion_iff_normalize_mem hunit hw0).mp hwray
      change NormedSpace.normalize (t • outgoingContactTangent P u g) ∈ ({v i,v (finRotate n i)} : Set _) at hdir
      rw [NormedSpace.normalize_smul_of_pos ht,
        NormedSpace.normalize_eq_self_of_norm_eq_one (norm_outgoingContactTangent P u g)] at hdir
      exact hdir
    · intro hdir
      have hwR : w g ∈ R := ⟨outgoingContactTangent P u g,hdir,t,ht.le,rfl⟩
      have hzfront : z g ∈ frontier (contactFace P x) :=
        ((Set.ext_iff.mp hfront (z g)).mpr ⟨w g,⟨hball g,hwR⟩,rfl⟩).2
      apply sphereContactArc_subset_frontier_of_nonendpoint_mem_closure P hc hstar x g.val (hsample g).1
      · simpa only [g.property] using (hsample g).2.1
      · exact (hsample g).2.2
      · exact hzfront.1
  have hcorner : LinearIndependent ℝ ![outgoingContactTangent P u e,outgoingContactTangent P u f] ∧
      0 < Real.arccos (inner ℝ (outgoingContactTangent P u e) (outgoingContactTangent P u f)) ∧
      Real.arccos (inner ℝ (outgoingContactTangent P u e) (outgoingContactTangent P u f)) < Real.pi := by
    rw [he,hf]
    exact (hgeom i).2.2
  refine ⟨e,f,hef,hcorner.1,hcorner.2.1,hcorner.2.2,
    (harc_iff e).mpr (Or.inl he),(harc_iff f).mpr (Or.inr hf),?_⟩
  intro g
  have hclass : (sphereContactArc P g.val ⊆ frontier (contactFace P x)) ↔ g = e ∨ g = f := by
    rw [harc_iff]
    constructor
    · rintro (hge | hgf)
      · exact Or.inl (outgoingContactTangent_injective P u (hge.trans he.symm))
      · exact Or.inr (outgoingContactTangent_injective P u (hgf.trans hf.symm))
    · rintro (rfl | rfl)
      · exact Or.inl he
      · exact Or.inr hf
  have hpoint : liftedSpherePoint P g.val.snd ∈ frontier (contactFace P x) ↔
      sphereContactArc P g.val ⊆ frontier (contactFace P x) := by
    rw [sphereContactArc_subset_frontier_iff_endpoints P hc hstar x g.val]
    have hfst : liftedSpherePoint P g.val.fst ∈ frontier (contactFace P x) := by
      rwa [g.property]
    exact ⟨fun h => ⟨hfst,h⟩,And.right⟩
  exact ⟨hpoint.trans hclass,hclass⟩

end LinePackings
