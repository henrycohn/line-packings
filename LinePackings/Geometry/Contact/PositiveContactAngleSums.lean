module

public import LinePackings.Geometry.Contact.ContactTangentAngleSums
public import LinePackings.Geometry.Contact.PositiveContactRotation

/-! # Exact angle sums for the original positive contact rotation

The complete oriented sector partition retains its angle sum under reversal.
The geometric empty-gap characterization then identifies its successive
corners with the same positive rotation on all original contact darts.
-/

public section

namespace LinePackings

instance contactDartFinite {N : ℕ} (P : LinePacking 3 N) : Finite (ContactDart P) :=
  Finite.of_injective _ SimpleGraph.Dart.toProd_injective

theorem exists_positive_contactTangent_sector_partition_with_angle_sum {N : ℕ} (P : LinePacking 3 N)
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
      (∀ i, 0 < tripleDet (liftedPoint P.val u) (v i).val (v (finRotate n i)).val) ∧
      ∑ i, Real.arccos (inner ℝ (v i) (v (finRotate n i))) = 2 * Real.pi := by
  obtain ⟨n, hn, v, hinj, hrange, hgeom, hcover, hdis, hcompl, hsum⟩ :=
    exists_contactTangent_sector_partition_with_angle_sum P hc hstar u hu
  rcases tangent_sector_cycle_uniform_sign (liftedSpherePoint P u) (by omega : 2 ≤ n)
      v (fun i => (hgeom i).2.2.1) hdis with hpos | hneg
  · exact ⟨n, hn, v, hinj, hrange, hgeom, hcover, hdis, hcompl, hpos, hsum⟩
  · let w : Fin n → sphereTangentPlane (liftedSpherePoint P u) := fun i => v (Fin.rev i)
    let κ : Equiv.Perm (Fin n) := (finRotate n).trans Fin.revPerm
    have hκ (i : Fin n) : finRotate n (κ i) = Fin.rev i := finRotate_rev_finRotate i
    have hpair (i : Fin n) :
        positivePairSector (w i) (w (finRotate n i)) =
          positivePairSector (v (κ i)) (v (finRotate n (κ i))) := by
      rw [hκ, positivePairSector_comm]
      rfl
    refine ⟨n, hn, w, hinj.comp Fin.rev_injective, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (range_comp_finRev v).trans hrange
    · intro i
      have hg := hgeom (κ i)
      rw [hκ] at hg
      refine ⟨(hgeom (Fin.rev i)).1, hg.2.1.symm,
        LinearIndependent.pair_symm_iff.mpr hg.2.2.1, ?_, ?_⟩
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
      rw [hpair, hpair]
      exact hdis (fun h => hij (κ.injective h))
    · rw [iUnion_cyclic_reverse v positivePairSector positivePairSector_comm]
      exact hcompl
    · intro i
      have h := hneg (κ i)
      rw [hκ] at h
      change 0 < tripleDet (liftedPoint P.val u) (v (Fin.rev i)).val (v (κ i)).val
      rw [tripleDet_swap_right]
      exact neg_pos.mpr h
    · have hangle (i : Fin n) : Real.arccos (inner ℝ (w i) (w (finRotate n i))) =
          Real.arccos (inner ℝ (v (κ i)) (v (finRotate n (κ i)))) := by
        rw [hκ, real_inner_comm]
        rfl
      simp_rw [hangle]
      rw [Equiv.sum_comp κ (fun i : Fin n =>
        Real.arccos (inner ℝ (v i) (v (finRotate n i))))]
      exact hsum

theorem positive_contact_rotation_angle_sum {N : ℕ} (P : LinePacking 3 N)
    (hc : 0 < coherence P.val) (hstar : StrictContactStars P.val)
    (ρ : Equiv.Perm (ContactDart P))
    (hchar : ∀ e f : ContactDart P, ρ e = f ↔ f.fst = e.fst ∧
      0 < tripleDet (liftedPoint P.val e.fst) (contactTangent P e) (contactTangent P f) ∧
      ∀ g : ContactDart P, g.fst = e.fst →
        contactTangent P g ∉ positivePairSector (contactTangent P e) (contactTangent P f))
    (u : LiftedVertex N) [Fintype (OutgoingContactDart P u)]
    (hu : u ∈ (liftedContactGraph P.val).support) :
    ∑ e : OutgoingContactDart P u,
      Real.arccos (inner ℝ (contactTangent P e.val) (contactTangent P (ρ e.val))) =
        2 * Real.pi := by
  classical
  obtain ⟨n, _, v, hinj, hrange, _, _, _, hcompl, hpos, hsum⟩ :=
    exists_positive_contactTangent_sector_partition_with_angle_sum P hc hstar u hu
  have hmem (i : Fin n) : ∃ e : OutgoingContactDart P u, outgoingContactTangent P u e = v i := by
    have hi : v i ∈ contactTangentDirections P u := hrange ▸ Set.mem_range_self i
    exact hi
  choose w hw using hmem
  have hwinj : Function.Injective w := by
    intro i j hij
    apply hinj
    rw [← hw i, ← hw j, hij]
  have hwsurj : Function.Surjective w := by
    intro e
    have he : outgoingContactTangent P u e ∈ Set.range v := hrange.symm ▸ Set.mem_range_self e
    obtain ⟨i, hi⟩ := he
    exact ⟨i, outgoingContactTangent_injective P u ((hw i).trans hi)⟩
  let W : Fin n ≃ OutgoingContactDart P u := Equiv.ofBijective w ⟨hwinj, hwsurj⟩
  have hW (i : Fin n) : outgoingContactTangent P u (W i) = v i := hw i
  have hnext (i : Fin n) : ρ (W i).val = (W (finRotate n i)).val := by
    apply (hchar _ _).mpr
    refine ⟨(W (finRotate n i)).property.trans (W i).property.symm, ?_, ?_⟩
    · rw [(W i).property]
      change 0 < tripleDet (liftedPoint P.val u) (outgoingContactTangent P u (W i)).val
        (outgoingContactTangent P u (W (finRotate n i))).val
      rw [hW, hW]
      exact hpos i
    · intro g hg hsector
      let g' : OutgoingContactDart P u := ⟨g, hg.trans (W i).property⟩
      have hsector' := (mem_contactTangent_sector_iff P u (W i) (W (finRotate n i)) g').mp hsector
      rw [hW, hW] at hsector'
      have hnot : outgoingContactTangent P u g' ∈
          (nonnegativeRayUnion (contactTangentDirections P u))ᶜ :=
        hcompl.symm ▸ Set.mem_iUnion.mpr ⟨i, hsector'⟩
      exact hnot ⟨outgoingContactTangent P u g', ⟨g', rfl⟩, 1, zero_le_one, one_smul _ _⟩
  rw [← Equiv.sum_comp W]
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hnext]
  change Real.arccos (inner ℝ (outgoingContactTangent P u (W i)).val
    (outgoingContactTangent P u (W (finRotate n i))).val) = _
  rw [hW, hW]
  rfl

theorem exists_positive_contact_rotation_with_angle_sums {N : ℕ} (P : LinePacking 3 N)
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
        letI : Fintype (OutgoingContactDart P u) := Fintype.ofFinite _
        ∑ e : OutgoingContactDart P u,
          Real.arccos (inner ℝ (contactTangent P e.val) (contactTangent P (ρ e.val))) = 2 * Real.pi := by
  obtain ⟨ρ, hfst, hchar, hcycles, hanti⟩ := exists_positive_contact_rotation P hc hstar
  refine ⟨ρ, hfst, hchar, hcycles, hanti, ?_⟩
  intro u hu
  let : Fintype (OutgoingContactDart P u) := Fintype.ofFinite _
  exact positive_contact_rotation_angle_sum P hc hstar ρ hchar u hu

end LinePackings
