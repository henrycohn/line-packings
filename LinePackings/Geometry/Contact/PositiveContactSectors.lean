module

public import LinePackings.Geometry.Contact.ContactTangentSectors
public import LinePackings.Geometry.TangentSectorSigns

/-! # The complete outgoing tangent star with outward-positive order

The entire sector partition is retained. One reversal, when necessary,
orients all its consecutive pairs positively with respect to the unit pole.
-/

public section

namespace LinePackings

theorem exists_positive_contactTangent_sector_partition {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val) (u : LiftedVertex N)
    (hu : u ∈ (liftedContactGraph P.val).support) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → sphereTangentPlane (liftedSpherePoint P u),
      Function.Injective v ∧ Set.range v = contactTangentDirections P u ∧
      (∀ i, ‖v i‖ = 1 ∧ v i ≠ v (finRotate n i) ∧
        LinearIndependent ℝ ![v i,v (finRotate n i)] ∧
        0 < Real.arccos (inner ℝ (v i) (v (finRotate n i))) ∧
        Real.arccos (inner ℝ (v i) (v (finRotate n i))) < Real.pi) ∧
      (Set.univ : Set (sphereTangentPlane (liftedSpherePoint P u))) =
        (⋃ i, (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
          Set (sphereTangentPlane (liftedSpherePoint P u)))) ∧
      (Pairwise fun i j => Disjoint (positivePairSector (v i) (v (finRotate n i)))
        (positivePairSector (v j) (v (finRotate n j)))) ∧
      (nonnegativeRayUnion (contactTangentDirections P u))ᶜ =
        (⋃ i, positivePairSector (v i) (v (finRotate n i))) ∧
      ∀ i, 0 < tripleDet (liftedPoint P.val u) (v i).val (v (finRotate n i)).val := by
  obtain ⟨n,hn,v,hinj,hrange,hgeom,hcover,hdis,hcompl⟩ :=
    exists_contactTangent_sector_partition P hc hstar u hu
  rcases tangent_sector_cycle_uniform_sign (liftedSpherePoint P u) (by omega : 2 ≤ n)
      v (fun i => (hgeom i).2.2.1) hdis with hpos | hneg
  · exact ⟨n,hn,v,hinj,hrange,hgeom,hcover,hdis,hcompl,hpos⟩
  · let w : Fin n → sphereTangentPlane (liftedSpherePoint P u) := fun i => v (Fin.rev i)
    let κ : Equiv.Perm (Fin n) := (finRotate n).trans Fin.revPerm
    have hκ (i : Fin n) : finRotate n (κ i) = Fin.rev i := finRotate_rev_finRotate i
    have hpair (i : Fin n) :
        positivePairSector (w i) (w (finRotate n i)) =
          positivePairSector (v (κ i)) (v (finRotate n (κ i))) := by
      rw [hκ,positivePairSector_comm]
      rfl
    refine ⟨n,hn,w,hinj.comp Fin.rev_injective,?_,?_,?_,?_,?_,?_⟩
    · exact (range_comp_finRev v).trans hrange
    · intro i
      have hg := hgeom (κ i)
      rw [hκ] at hg
      refine ⟨(hgeom (Fin.rev i)).1,hg.2.1.symm,?_,?_,?_⟩
      · exact LinearIndependent.pair_symm_iff.mpr hg.2.2.1
      · change 0 < Real.arccos (inner ℝ (v (Fin.rev i)) (v (κ i)))
        rw [real_inner_comm]
        exact hg.2.2.2.1
      · change Real.arccos (inner ℝ (v (Fin.rev i)) (v (κ i))) < Real.pi
        rw [real_inner_comm]
        exact hg.2.2.2.2
    · rw [iUnion_cyclic_reverse v
        (fun a b => (PointedCone.hull ℝ ({a,b} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
          Set (sphereTangentPlane (liftedSpherePoint P u))))
        (fun a b => by rw [Set.pair_comm])]
      exact hcover
    · intro i j hij
      rw [hpair,hpair]
      exact hdis (fun h => hij (κ.injective h))
    · rw [iUnion_cyclic_reverse v positivePairSector positivePairSector_comm]
      exact hcompl
    · intro i
      have h := hneg (κ i)
      rw [hκ] at h
      change 0 < tripleDet (liftedPoint P.val u) (v (Fin.rev i)).val (v (κ i)).val
      rw [tripleDet_swap_right]
      exact neg_pos.mpr h

end LinePackings
