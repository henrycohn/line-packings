module

public import LinePackings.Geometry.Contact.ContactTangentHulls
public import LinePackings.Geometry.Circles.CircleStarSectors
import Mathlib.Tactic.FinCases

/-! # The whole actual tangent star has a strict cyclic sector partition

The plane isometry is used only inside the proof. The returned family lives
in the actual tangent plane, contains every outgoing direction exactly once,
and retains the full closed cone cover and disjoint open complement partition.
-/

public section

namespace LinePackings

theorem exists_contactTangent_sector_partition {N : ℕ} (P : LinePacking 3 N)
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
        (⋃ i, positivePairSector (v i) (v (finRotate n i))) := by
  obtain ⟨U,hK,hcard,hnorm,hzero⟩ := exists_contactTangentDirections_circle_chart P hc hstar u hu
  obtain ⟨n,hn,w,hwinj,hwrange,hwgeom,_,hwcover,hwdis,hwcompl⟩ :=
    exists_circleStar_sector_partition hK hcard hnorm hzero
  let v : Fin n → sphereTangentPlane (liftedSpherePoint P u) := fun i => U.symm (w i)
  have hvinj : Function.Injective v := U.symm.injective.comp hwinj
  have hback : U.symm '' (U '' contactTangentDirections P u) = contactTangentDirections P u := by
    simp only [Set.image_image,U.symm_apply_apply,Set.image_id']
  have hvrange : Set.range v = contactTangentDirections P u := by
    change Set.range (U.symm ∘ w) = _
    rw [Set.range_comp,hwrange,hback]
  have hvmem (i : Fin n) : v i ∈ contactTangentDirections P u := hvrange ▸ Set.mem_range_self i
  have hli (i : Fin n) : LinearIndependent ℝ ![v i,v (finRotate n i)] := by
    apply LinearIndependent.of_comp U.toLinearMap
    have hvec : U.toLinearMap ∘ ![v i,v (finRotate n i)] = ![w i,w (finRotate n i)] := by
      funext j
      fin_cases j <;> exact U.apply_symm_apply _
    rw [hvec]
    exact (hwgeom i).2.2.1
  have hposImage (i : Fin n) :
      U.symm '' positivePairSector (w i) (w (finRotate n i)) = positivePairSector (v i) (v (finRotate n i)) :=
    image_positivePairSector U.symm.toLinearMap _ _
  have hconeImage (i : Fin n) :
      U.symm '' (PointedCone.hull ℝ ({w i,w (finRotate n i)} : Set ℂ) : Set ℂ) =
        (PointedCone.hull ℝ ({v i,v (finRotate n i)} : Set (sphereTangentPlane (liftedSpherePoint P u))) :
          Set (sphereTangentPlane (liftedSpherePoint P u))) :=
    image_coneHull_pair U.symm.toLinearMap _ _
  have hrayImage : U.symm '' nonnegativeRayUnion (U '' contactTangentDirections P u) =
      nonnegativeRayUnion (contactTangentDirections P u) := by
    have h : U.symm '' nonnegativeRayUnion (U '' contactTangentDirections P u) =
        nonnegativeRayUnion (U.symm '' (U '' contactTangentDirections P u)) :=
      image_nonnegativeRayUnion U.symm.toLinearMap _
    rwa [hback] at h
  refine ⟨n,hn,v,hvinj,hvrange,?_,?_,?_,?_⟩
  · intro i
    have hinner : inner ℝ (v i) (v (finRotate n i)) = inner ℝ (w i) (w (finRotate n i)) :=
      U.symm.inner_map_map _ _
    refine ⟨norm_eq_one_of_mem_contactTangentDirections P u (hvmem i),
      fun h => (hwgeom i).1 (U.symm.injective h),hli i,?_,?_⟩
    · rw [hinner]
      exact (hwgeom i).2.2.2.1
    · rw [hinner]
      exact (hwgeom i).2.2.2.2
  · apply Eq.symm
    apply Set.eq_univ_of_forall
    intro x
    have hx : U x ∈ ⋃ i, (PointedCone.hull ℝ ({w i,w (finRotate n i)} : Set ℂ) : Set ℂ) :=
      hwcover ▸ Set.mem_univ (U x)
    obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp hx
    have hximage : x ∈ U.symm '' (PointedCone.hull ℝ ({w i,w (finRotate n i)} : Set ℂ) : Set ℂ) :=
      ⟨U x,hxi,U.symm_apply_apply x⟩
    rw [hconeImage] at hximage
    exact Set.mem_iUnion.mpr ⟨i,hximage⟩
  · intro i j hij
    rw [← hposImage i,← hposImage j]
    exact (Set.disjoint_image_iff U.symm.injective).mpr (hwdis hij)
  · rw [← hrayImage,← Set.image_compl_eq U.symm.bijective,hwcompl,Set.image_iUnion]
    exact Set.iUnion_congr hposImage

end LinePackings
