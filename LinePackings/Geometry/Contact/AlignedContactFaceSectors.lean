module

public import LinePackings.Geometry.Contact.PositiveContactFaceSectors
public import LinePackings.Geometry.Contact.ContactSectorRotation

/-! # A full uniform face model aligned with the intrinsic vertex rotation

The SAME complete tangent family and radius carry all local face germs.
Its full outgoing dart enumeration follows the given geometric rotation.
The closed producer supplies that rotation and retains all its original
characterization, fiber and antipodal data.
-/

public section

namespace LinePackings

theorem exists_aligned_contact_face_sector_model {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (u : LiftedVertex N) (hu : u ∈ (liftedContactGraph P.val).support) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → sphereTangentPlane (liftedSpherePoint P u),
      Function.Injective v ∧ Set.range v = contactTangentDirections P u ∧
      (∀ i, ‖v i‖ = 1 ∧ v i ≠ v (finRotate n i) ∧
        LinearIndependent ℝ ![v i,v (finRotate n i)] ∧
        0 < Real.arccos (inner ℝ (v i) (v (finRotate n i))) ∧
        Real.arccos (inner ℝ (v i) (v (finRotate n i))) < Real.pi) ∧
      (∀ i, 0 < tripleDet (liftedPoint P.val u) (v i).val (v (finRotate n i)).val) ∧
      ∃ w : Fin n ≃ OutgoingContactDart P u,
        (∀ i, outgoingContactTangent P u (w i) = v i) ∧
        (∀ i, ρ (w i).val = (w (finRotate n i)).val) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val ∧
        (∀ η : ℝ, 0 < η → η ≤ ε →
          let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
            ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
          let B := Metric.ball (0 : sphereTangentPlane (liftedSpherePoint P u)) η
          let W := m '' B
          let S := fun i => m '' (B ∩ positivePairSector (v i) (v (finRotate n i)))
          IsOpen W ∧ liftedSpherePoint P u ∈ W ∧
          (∀ i, IsOpen (S i) ∧ IsPathConnected (S i)) ∧
          (Pairwise fun i j => Disjoint (S i) (S j)) ∧
          W ∩ (sphereContactTrace P)ᶜ = (⋃ i, S i) ∧
          (∀ i, ∀ z ∈ S i, connectedComponentIn (W ∩ (sphereContactTrace P)ᶜ) z = S i) ∧
          (∀ i, W ∩ closure (S i) = m '' (B ∩
            (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
              Set (sphereTangentPlane (liftedSpherePoint P u))))) ∧
          (∀ i, liftedSpherePoint P u ∈ frontier (S i)) ∧
          ∀ x : ContactFaceBase P,
            contactFace P x ∩ W = ⋃ i ∈ {i | (S i ∩ contactFace P x).Nonempty}, S i) ∧
        ∀ x : ContactFaceBase P, liftedSpherePoint P u ∈ frontier (contactFace P x) →
          ∃! i : Fin n, ∀ η : ℝ, 0 < η → η ≤ ε →
            let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
              ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
            let B := Metric.ball (0 : sphereTangentPlane (liftedSpherePoint P u)) η
            let W := m '' B
            let H := (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
              Set (sphereTangentPlane (liftedSpherePoint P u)))
            contactFace P x ∩ W = m '' (B ∩ positivePairSector (v i) (v (finRotate n i))) ∧
              W ∩ closure (contactFace P x) = m '' (B ∩ H) ∧
              W ∩ frontier (contactFace P x) = m '' (B ∩
                nonnegativeRayUnion ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u)))) := by
  classical
  obtain ⟨n,hn,v,hinj,hrange,hgeom,hpos,ε,hε,hεL,hmodel,hfaces⟩ :=
    exists_positive_contact_vertex_face_sector_model P hc hstar u hu
  have hmem (i : Fin n) : ∃ e : OutgoingContactDart P u, outgoingContactTangent P u e = v i := by
    have hi : v i ∈ contactTangentDirections P u := hrange ▸ Set.mem_range_self i
    exact hi
  choose w hw using hmem
  have hwinj : Function.Injective w := by
    intro i j hij
    apply hinj
    rw [← hw i,← hw j,hij]
  have hwsurj : Function.Surjective w := by
    intro e
    have he : outgoingContactTangent P u e ∈ Set.range v := hrange.symm ▸ Set.mem_range_self e
    obtain ⟨i,hi⟩ := he
    exact ⟨i,outgoingContactTangent_injective P u ((hw i).trans hi)⟩
  let W : Fin n ≃ OutgoingContactDart P u := Equiv.ofBijective w ⟨hwinj,hwsurj⟩
  have hW (i : Fin n) : outgoingContactTangent P u (W i) = v i := hw i
  refine ⟨n,hn,v,hinj,hrange,hgeom,hpos,W,hW,?_,ε,hε,hεL,hmodel,hfaces⟩
  intro i
  apply contact_rotation_eq_of_local_sector P hc ρ hρ u (W i) (W (finRotate n i)) hε hεL
  · change 0 < tripleDet (liftedPoint P.val u) (outgoingContactTangent P u (W i)).val
      (outgoingContactTangent P u (W (finRotate n i))).val
    rw [hW,hW]
    exact hpos i
  · intro z hz
    have hcover := (hmodel ε hε le_rfl).2.2.2.2.1
    dsimp only at hcover
    apply ((Set.ext_iff.mp hcover z).mpr _).2
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    simpa only [hW] using hz

theorem exists_aligned_contact_rotation {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) :
    ∃ ρ : Equiv.Perm (ContactDart P),
      (∀ e, (ρ e).fst = e.fst) ∧
      (∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
        0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
        ∀ g : ContactDart P, g.fst = e.fst →
          contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f)) ∧
      (∀ u : LiftedVertex N, u ∈ (liftedContactGraph P.val).support →
        ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Fin n ≃ OutgoingContactDart P u,
          ∀ i, ρ (w i).val = (w (finRotate n i)).val) ∧
      (∀ e, contactDartAntipode P (ρ e) = ρ.symm (contactDartAntipode P e)) ∧
      ∀ u : LiftedVertex N, u ∈ (liftedContactGraph P.val).support →
        ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → sphereTangentPlane (liftedSpherePoint P u),
          Function.Injective v ∧ Set.range v = contactTangentDirections P u ∧
          (∀ i, ‖v i‖ = 1 ∧ v i ≠ v (finRotate n i) ∧
            LinearIndependent ℝ ![v i,v (finRotate n i)] ∧
            0 < Real.arccos (inner ℝ (v i) (v (finRotate n i))) ∧
            Real.arccos (inner ℝ (v i) (v (finRotate n i))) < Real.pi) ∧
          (∀ i, 0 < tripleDet (liftedPoint P.val u) (v i).val (v (finRotate n i)).val) ∧
          ∃ w : Fin n ≃ OutgoingContactDart P u,
            (∀ i, outgoingContactTangent P u (w i) = v i) ∧
            (∀ i, ρ (w i).val = (w (finRotate n i)).val) ∧
          ∃ ε : ℝ, 0 < ε ∧ ε < Real.sqrt (1-(coherence P.val)^2)/coherence P.val ∧
            (∀ η : ℝ, 0 < η → η ≤ ε →
              let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
                ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
              let B := Metric.ball (0 : sphereTangentPlane (liftedSpherePoint P u)) η
              let W := m '' B
              let S := fun i => m '' (B ∩ positivePairSector (v i) (v (finRotate n i)))
              IsOpen W ∧ liftedSpherePoint P u ∈ W ∧
              (∀ i, IsOpen (S i) ∧ IsPathConnected (S i)) ∧
              (Pairwise fun i j => Disjoint (S i) (S j)) ∧
              W ∩ (sphereContactTrace P)ᶜ = (⋃ i, S i) ∧
              (∀ i, ∀ z ∈ S i, connectedComponentIn (W ∩ (sphereContactTrace P)ᶜ) z = S i) ∧
              (∀ i, W ∩ closure (S i) = m '' (B ∩
                (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
                  Set (sphereTangentPlane (liftedSpherePoint P u))))) ∧
              (∀ i, liftedSpherePoint P u ∈ frontier (S i)) ∧
              ∀ x : ContactFaceBase P,
                contactFace P x ∩ W = ⋃ i ∈ {i | (S i ∩ contactFace P x).Nonempty}, S i) ∧
            ∀ x : ContactFaceBase P, liftedSpherePoint P u ∈ frontier (contactFace P x) →
              ∃! i : Fin n, ∀ η : ℝ, 0 < η → η ≤ ε →
                let m := fun w : sphereTangentPlane (liftedSpherePoint P u) =>
                  ((gnomonicDisplacementHomeomorph (liftedSpherePoint P u)).symm w).val
                let B := Metric.ball (0 : sphereTangentPlane (liftedSpherePoint P u)) η
                let W := m '' B
                let H := (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
                  Set (sphereTangentPlane (liftedSpherePoint P u)))
                contactFace P x ∩ W = m '' (B ∩ positivePairSector (v i) (v (finRotate n i))) ∧
                  W ∩ closure (contactFace P x) = m '' (B ∩ H) ∧
                  W ∩ frontier (contactFace P x) = m '' (B ∩
                    nonnegativeRayUnion ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u)))) := by
  obtain ⟨ρ,hfst,hchar,hfiber,hanti⟩ := exists_positive_contact_rotation P hc hstar
  exact ⟨ρ,hfst,hchar,hfiber,hanti,fun u hu =>
    exists_aligned_contact_face_sector_model P hc hstar ρ hchar u hu⟩

end LinePackings
