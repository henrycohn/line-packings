module

public import LinePackings.Geometry.Contact.ContactTangentSectors
public import LinePackings.Geometry.Circles.CircleSectorLengths
import Mathlib.Tactic.FinCases

/-! # The angles around the original complete contact star sum to `2π`

The producer retains the entire existing actual tangent-sector partition.
The angle sum follows internally from its disjointness and exact complement
cover, transported through a plane isometry only inside the proof.
-/

public section

namespace LinePackings

theorem exists_contactTangent_sector_partition_with_angle_sum {N : ℕ} (P : LinePacking 3 N)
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
      ∑ i, Real.arccos (inner ℝ (v i) (v (finRotate n i))) = 2 * Real.pi := by
  obtain ⟨n, hn, v, hinj, hrange, hgeom, hcover, hdis, hcompl⟩ :=
    exists_contactTangent_sector_partition P hc hstar u hu
  refine ⟨n, hn, v, hinj, hrange, hgeom, hcover, hdis, hcompl, ?_⟩
  obtain ⟨U⟩ := exists_sphereTangentPlane_complex_isometry (liftedSpherePoint P u)
  let w (i : Fin n) : ℂ := U (v i)
  let K := U '' contactTangentDirections P u
  have hK : K.Finite := (contactTangentDirections_finite P u).image U
  have hnorm (i : Fin n) : ‖w i‖ = 1 := (U.norm_map _).trans (hgeom i).1
  have hinner (i : Fin n) : inner ℝ (w i) (w (finRotate n i)) =
      inner ℝ (v i) (v (finRotate n i)) := U.inner_map_map _ _
  have hli (i : Fin n) : LinearIndependent ℝ ![w i, w (finRotate n i)] := by
    have hvec : U.toLinearMap ∘ ![v i, v (finRotate n i)] = ![w i, w (finRotate n i)] := by
      funext j
      fin_cases j <;> rfl
    rw [← hvec]
    exact ((hgeom i).2.2.1).map' U.toLinearMap (LinearMap.ker_eq_bot.mpr U.injective)
  have hlo (i : Fin n) : -1 < inner ℝ (w i) (w (finRotate n i)) := by
    rw [hinner]
    exact Real.arccos_lt_pi.mp (hgeom i).2.2.2.2
  have hhi (i : Fin n) : inner ℝ (w i) (w (finRotate n i)) < 1 := by
    rw [hinner]
    exact Real.arccos_pos.mp (hgeom i).2.2.2.1
  have hsector (i : Fin n) :
      U '' positivePairSector (v i) (v (finRotate n i)) = positivePairSector (w i) (w (finRotate n i)) :=
    image_positivePairSector U.toLinearMap _ _
  have hdis' : Pairwise fun i j => Disjoint (positivePairSector (w i) (w (finRotate n i)))
      (positivePairSector (w j) (w (finRotate n j))) := by
    intro i j hij
    rw [← hsector i, ← hsector j]
    exact (Set.disjoint_image_iff U.injective).mpr (hdis hij)
  have hcompl' : (nonnegativeRayUnion K)ᶜ = ⋃ i, positivePairSector (w i) (w (finRotate n i)) := by
    have hray : U '' nonnegativeRayUnion (contactTangentDirections P u) = nonnegativeRayUnion K :=
      image_nonnegativeRayUnion U.toLinearMap _
    rw [← hray, ← Set.image_compl_eq U.bijective,
      hcompl, Set.image_iUnion]
    exact Set.iUnion_congr hsector
  have hunit : ∀ z ∈ K, ‖z‖ = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (U.norm_map _).trans (norm_eq_one_of_mem_contactTangentDirections P u hz)
  have hsum := sum_angle_eq_two_pi_of_positivePairSector_partition hK hunit
    w (fun i => w (finRotate n i)) hnorm (fun i => hnorm (finRotate n i)) hli hlo hhi hdis' hcompl'
  simp_rw [angle_eq_arccos_inner_of_norm_eq_one (hnorm _) (hnorm _), hinner] at hsum
  exact hsum

end LinePackings
