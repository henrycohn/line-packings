module

public import LinePackings.Geometry.Contact.AlignedContactFaceSectors
public import LinePackings.Geometry.Contact.ContactFaceCornerGerms
public import LinePackings.Geometry.Contact.ContactFaceSideMap

/-! # Complete uniform sectors labeled by the intrinsic whole-face assignment

One full family and radius work for all incident faces. The unique sector
index carries the positive first side and the negative second side of that
same face, and retains every smaller-radius open/closure/frontier identity.
-/

public section

namespace LinePackings

theorem exists_labeled_contact_face_sector_model {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hρ : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (L : ContactDart P → Set (UnitSphere (Space 3)))
    (hL : ∀ (e : ContactDart P) (C : Set (UnitSphere (Space 3))), L e = C ↔
      C ∈ Set.range (contactFace P) ∧ sphereContactArc P e ⊆ frontier C ∧
      ∀ z ∈ C, 0 < tripleDet (liftedPoint P.val e.fst) (liftedPoint P.val e.snd) z.val)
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
          ∃! i : Fin n, L (w i).val = contactFace P x ∧
            L (w (finRotate n i)).val.symm = contactFace P x ∧
            ∀ η : ℝ, 0 < η → η ≤ ε →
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
  obtain ⟨n,hn,v,hinj,hrange,hgeom,hpos,w,hw,hstep,ε,hε,hεL,hmodel,hfaces⟩ :=
    exists_aligned_contact_face_sector_model P hc hstar ρ hρ u hu
  refine ⟨n,hn,v,hinj,hrange,hgeom,hpos,w,hw,hstep,ε,hε,hεL,hmodel,?_⟩
  intro x hx
  obtain ⟨i,hi,hunique⟩ := hfaces x hx
  have hdet : 0 < tripleDet (liftedPoint P.val u) (contactTangent P (w i).val)
      (contactTangent P (w (finRotate n i)).val) := by
    change 0 < tripleDet (liftedPoint P.val u) (outgoingContactTangent P u (w i)).val
      (outgoingContactTangent P u (w (finRotate n i))).val
    rw [hw,hw]
    exact hpos i
  obtain ⟨_,hArcE,hArcF,_,hposE,_,hnegF,_⟩ :=
    contactFace_corner_of_positive_germ P hc hstar x u (w i) (w (finRotate n i)) hε hεL hdet
      (by simpa only [hw] using (hi ε hε le_rfl).1)
      (by simpa only [hw] using (hi ε hε le_rfl).2.2)
  have hLe : L (w i).val = contactFace P x := by
    apply (hL _ _).mpr
    refine ⟨⟨x,rfl⟩,hArcE,?_⟩
    simpa only [(w i).property] using hposE
  have hLf : L (w (finRotate n i)).val.symm = contactFace P x := by
    apply (hL _ _).mpr
    refine ⟨⟨x,rfl⟩,?_,?_⟩
    · simpa only [sphereContactArc_symm] using hArcF
    · intro z hz
      change 0 < tripleDet (liftedPoint P.val (w (finRotate n i)).val.snd)
        (liftedPoint P.val (w (finRotate n i)).val.fst) z.val
      rw [(w (finRotate n i)).property,tripleDet_swap_left]
      exact neg_pos.mpr (hnegF z hz)
  exact ⟨i,⟨hLe,hLf,hi⟩,fun j hj => hunique j hj.2.2⟩

end LinePackings
