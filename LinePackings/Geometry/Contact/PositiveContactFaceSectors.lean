module

public import LinePackings.Geometry.Contact.ContactFaceVertexSectors
public import LinePackings.Geometry.TangentSectorSigns

/-! # One outward-positive vertex model for all actual face germs

The complete old model is oriented by at most one reversal. The same radius
works for all faces, and each face retains its unique index at every smaller
positive radius, together with the full closure and two-ray frontier germs.
-/

public section

namespace LinePackings

theorem exists_positive_contact_vertex_face_sector_model {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → sphereTangentPlane (liftedSpherePoint P u),
      Function.Injective v ∧ Set.range v = contactTangentDirections P u ∧
      (∀ i, ‖v i‖ = 1 ∧ v i ≠ v (finRotate n i) ∧
        LinearIndependent ℝ ![v i,v (finRotate n i)] ∧
        0 < Real.arccos (inner ℝ (v i) (v (finRotate n i))) ∧
        Real.arccos (inner ℝ (v i) (v (finRotate n i))) < Real.pi) ∧
      (∀ i, 0 < tripleDet (liftedPoint P.val u) (v i).val (v (finRotate n i)).val) ∧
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
  obtain ⟨n,hn,v,hinj,hrange,hgeom,ε,hε,hεL,hmodel,hfaces⟩ :=
    exists_contact_vertex_face_sector_model P hc hstar u hu
  let p := liftedSpherePoint P u
  let m : sphereTangentPlane p → UnitSphere (Space 3) := fun z =>
    ((gnomonicDisplacementHomeomorph p).symm z).val
  have hdis : Pairwise fun i j => Disjoint (positivePairSector (v i) (v (finRotate n i)))
      (positivePairSector (v j) (v (finRotate n j))) := by
    intro i j hij
    exact disjoint_positivePairSectors_of_local_images m hε ((hmodel ε hε le_rfl).2.2.2.1 hij)
  rcases tangent_sector_cycle_uniform_sign p (by omega : 2 ≤ n) v
      (fun i => (hgeom i).2.2.1) hdis with hpos | hneg
  · exact ⟨n,hn,v,hinj,hrange,hgeom,hpos,ε,hε,hεL,hmodel,hfaces⟩
  · let w : Fin n → sphereTangentPlane p := fun i => v (Fin.rev i)
    let κ : Equiv.Perm (Fin n) := (finRotate n).trans Fin.revPerm
    have hκ (i : Fin n) : finRotate n (κ i) = Fin.rev i := finRotate_rev_finRotate i
    have hO (i : Fin n) : positivePairSector (w i) (w (finRotate n i)) =
        positivePairSector (v (κ i)) (v (finRotate n (κ i))) := by
      rw [hκ,positivePairSector_comm]
      rfl
    have hpair (i : Fin n) : ({w i,w (finRotate n i)} : Set (sphereTangentPlane p)) =
        {v (κ i),v (finRotate n (κ i))} := by
      rw [hκ,Set.pair_comm]
      rfl
    refine ⟨n,hn,w,hinj.comp Fin.rev_injective,(range_comp_finRev v).trans hrange,
      ?_,?_,ε,hε,hεL,?_,?_⟩
    · intro i
      have hg := hgeom (κ i)
      rw [hκ] at hg
      refine ⟨(hgeom (Fin.rev i)).1,hg.2.1.symm,LinearIndependent.pair_symm_iff.mpr hg.2.2.1,?_,?_⟩
      · change 0 < Real.arccos (inner ℝ (v (Fin.rev i)) (v (κ i)))
        rw [real_inner_comm]
        exact hg.2.2.2.1
      · change Real.arccos (inner ℝ (v (Fin.rev i)) (v (κ i))) < Real.pi
        rw [real_inner_comm]
        exact hg.2.2.2.2
    · intro i
      have h := hneg (κ i)
      rw [hκ] at h
      change 0 < tripleDet (liftedPoint P.val u) (v (Fin.rev i)).val (v (κ i)).val
      rw [tripleDet_swap_right]
      exact neg_pos.mpr h
    · intro η hη hηε
      dsimp only
      simp_rw [hO,hpair]
      obtain ⟨hW,hpW,hS,hSd,hcover,hcomp,hclosure,hpole,hlabels⟩ := hmodel η hη hηε
      let S (i : Fin n) : Set (UnitSphere (Space 3)) :=
        m '' (Metric.ball 0 η ∩ positivePairSector (v i) (v (finRotate n i)))
      refine ⟨hW,hpW,(fun i => hS (κ i)),?_,?_,
        (fun i z hz => hcomp (κ i) z hz),(fun i => hclosure (κ i)),(fun i => hpole (κ i)),?_⟩
      · intro i j hij
        exact hSd (fun h => hij (κ.injective h))
      · exact hcover.trans (κ.surjective.iUnion_comp S).symm
      · intro x
        exact (hlabels x).trans (κ.surjective.iUnion_comp
          (fun i => ⋃ (_ : (S i ∩ contactFace P x).Nonempty), S i)).symm
    · intro x hx
      obtain ⟨j,hj,hunique⟩ := hfaces x hx
      refine ⟨κ.symm j,?_,?_⟩
      · intro η hη hηε
        dsimp only
        simp_rw [hO,hpair,κ.apply_symm_apply]
        exact hj η hη hηε
      · intro i hi
        apply κ.injective
        rw [κ.apply_symm_apply]
        apply hunique (κ i)
        intro η hη hηε
        have h := hi η hη hηε
        dsimp only at h
        simp_rw [hO,hpair] at h
        exact h

end LinePackings
