module

public import LinePackings.Certificates.Geometry.SphericalStressPrograms
public import LinePackings.Certificates.Geometry.SphericalStressResolutionCheck
public import LinePackings.Certificates.Geometry.SphericalStressRouted
public import LinePackings.Certificates.Geometry.StressBranchSound
public import LinePackings.Certificates.Geometry.GramOrientedRealization
public import LinePackings.Certificates.GeometryTables.Oriented
import Mathlib.Tactic.Linarith

/-! # Geometric exclusion from the packed stress and Schur certificates

The same mask must be covered by a positive-pivot program and pass the
rotation test. The actual selected packing supplies its orientations,
contact flexes, and equilibrium. Only integer checks vary between rows.
-/

@[expose] public section
namespace LinePackings.Certificates.Schur

open Census Census.PackedDisk LinePackings.Certificates.Map

private theorem realizes_signed_coordinates {N t : ℕ} (X : Configuration 3 N) (o : Bool)
    (h : Realizes true t (orientRows o (mapCoordinates X))) :
    Realizes true t (mapCoordinates (fun i => signValue o • X i)) := by
  rw [← mapCoordinates_orientation] at h
  cases o <;> simpa only [signValue,Bool.false_eq_true,ite_false,ite_true,one_smul,neg_one_smul,Pi.neg_def] using h

/-- A positive semidefinite stress block with the position kernel forces
rotation on a support accepted by the finite star test. The block may be
proved by Schur pivots, mixed minors, or another exact calculation. -/
theorem rotation_on_support_of_stress_form {N cap t mask : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hn : N ≤ 12) (hc : 0 < coherence (s.inRotation ρ)) (branch : StressBranchCheck.check t mask = true)
    (V : pinnedFlex (s.inRotation ρ) t (fun _ => False))
    (a : (contactsAt (s.inRotation ρ) (coherence (s.inRotation ρ))) → ℝ)
    (ha : ∀ p, 0 ≤ a p) (heq : a ∈ equilibriumWeights (s.inRotation ρ))
    (bits : ∀ d, stressDarts (s.inRotation ρ) a d ↔ mask.testBit d = true)
    (hvar : 0 ≤ ∑ p, a p * secondContactTerm (s.inRotation ρ) V.val p.val)
    (form : let X := s.inRotation ρ
      let f := supportLabel N mask
      let M := (contactStressMatrix X a).submatrix f f
      M.PosSemidef ∧ LinearMap.ker M.mulVecLin ≤ LinearMap.range (positionColumnMap (X ∘ f))) :
    ∃ axis : Space 3, ∀ i, (∃ p : IncidentContact (s.inRotation ρ) i, 0 < a p.val) →
      V.val i = spaceCross axis (s.inRotation ρ i) := by
  let X := s.inRotation ρ
  obtain ⟨ps,k⟩ := form
  obtain ⟨B,hB⟩ := StressRestriction.linear_velocity_of_nonnegative_variation X V.val a ha
    (isSupport_of_bits hn X a bits) ps k hvar
  have closed := stressDarts_closed s hm ht hc hn a ha heq
  have guarded (d) : stressDarts X a d ↔ d < 288 ∧ mask.testBit d = true :=
    ⟨fun h => ⟨(dart_iff.mp (closed.1 d h)).1,(bits d).mp h⟩,fun h => (bits d).mpr h.2⟩
  obtain ⟨axis,haxis⟩ := StressBranchCheck.sound s hm ht hn hc a ha heq guarded V.val V.property.1 V.property.2.1 B hB branch
  exact ⟨axis,fun i hi => haxis i ((StressRestriction.positiveVertex_iff X a i).mpr hi)⟩

theorem Programs.rotation_on_support {N cap t mask : ℕ} [NeZero N] {r : ℝ} {K : Set (Configuration 3 N)}
    (programs : Programs) (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    (hn : N ≤ 12) (hc : 0 < coherence (s.inRotation ρ)) {reverse : Bool}
    (orient : Realizes true t (orientRows reverse (mapCoordinates (s.inRotation ρ))))
    (checked : programs.check N t = true) (hit : programs.resolves t mask = true)
    (V : pinnedFlex (s.inRotation ρ) t (fun _ => False))
    (a : (contactsAt (s.inRotation ρ) (coherence (s.inRotation ρ))) → ℝ)
    (ha : ∀ p, 0 ≤ a p) (heq : a ∈ equilibriumWeights (s.inRotation ρ))
    (bits : ∀ d, stressDarts (s.inRotation ρ) a d ↔ mask.testBit d = true)
    (hvar : 0 ≤ ∑ p, a p * secondContactTerm (s.inRotation ρ) V.val p.val) :
    ∃ axis : Space 3, ∀ i, (∃ p : IncidentContact (s.inRotation ρ) i, 0 < a p.val) →
      V.val i = spaceCross axis (s.inRotation ρ i) := by
  obtain ⟨covered,branch⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨ps,hk⟩ := programs.stress_form hn checked covered (s.inRotation ρ) hc a ha heq bits
    (realizes_signed_coordinates _ _ orient)
  exact rotation_on_support_of_stress_form s hm ht hn hc branch V a ha heq bits hvar ⟨ps,hk.le⟩

private theorem oriented_packing_of_checks {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N} (rotation : checkRotation N t e = true)
    (geometry : (packedSectorsCheck hN t e && e.checkFaceConnectivity e.directedJoinTree) = true) :
    ∃ reverse, Realizes true t (orientRows reverse (mapCoordinates (s.inRotation ρ))) := by
  obtain ⟨ht,orbits⟩ := checkRotation_sound rotation
  obtain ⟨sectors,connected⟩ := Bool.and_eq_true_iff.mp geometry
  exact exists_oriented_realization_of_match s hm ht hc hn sectors orbits connected

private theorem impossible_of_program_routes {N cap t : ℕ} [NeZero N] {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hl : 1/2 < coherence s.packing.val) (hu : coherence s.packing.val < 3/4)
    {hN : 0 < N} (rotation : checkRotation N t e = true)
    (geometry : (packedSectorsCheck hN t e && e.checkFaceConnectivity e.directedJoinTree) = true)
    (source : Support t) (programs : Programs) (checked : programs.check N t = true)
    {cycle : (ℕ → Prop) → Prop}
    (routes : ∀ S, SClosed t S → (∃ d, S d) → ∃ mask, mask < 2^288 ∧
      (∀ d, S d ↔ mask.testBit d = true) ∧ (Single S ∨ Pair t S ∨ cycle S ∨ programs.resolves t mask = true))
    (cyclic : ∀ S, cycle S → NegativeFourSupport S ∨
      (TwoRegularSupport S ∧ (coherence (s.inRotation ρ))^2 ≠ 1/2)) : False := by
  have ht := (checkRotation_sound rotation).1
  have hc : 0 < coherence s.packing.val := lt_trans (by norm_num) hl
  obtain ⟨reverse,orient⟩ := oriented_packing_of_checks s hm hn hc rotation geometry
  have same := (s.rotation_facts hm).2.1
  apply impossible_of_routed_support s hm ht hn (same ▸ hl) (same ▸ hu) orient source routes cyclic
  intro X V a heq ha _ _ hvar mask bits hit
  exact programs.rotation_on_support s hm ht hn (same ▸ hc) orient checked hit V a ha heq bits hvar

/-- Every actual realization of the given table row is excluded once its
disk, support classes, and pivot programs pass their respective checks. -/
theorem impossible_of_schur_programs {N cap t hint : ℕ} [NeZero N] {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hl : 1/2 < coherence s.packing.val) (hu : coherence s.packing.val < 3/4)
    {hN : 0 < N} (rotation : checkRotation N t e = true)
    (geometry : (packedSectorsCheck hN t e && e.checkFaceConnectivity e.directedJoinTree) = true)
    (source : supportB t hint = true) (programs : Programs) (checked : programs.check N t = true)
    (routes : SupportMask.routedSupportB t hint (programs.resolves t) = true) : False :=
  impossible_of_program_routes s hm hn hl hu rotation geometry (supportB_true source) programs checked
    (fun _ hS hne => SupportMask.routedSupportB_sound source routes hS hne) (fun _ h => Or.inl h)

/-- Off the exceptional coherence, every entirely degree-two support is
excluded by the four consecutive contact steps, including a lift of a
projective pentagon. -/
theorem impossible_of_twoRegular_schur_programs {N cap t hint : ℕ} [NeZero N] {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hl : 1/2 < coherence s.packing.val) (hu : coherence s.packing.val < 3/4)
    (off : (coherence s.packing.val)^2 ≠ 1/2)
    {hN : 0 < N} (rotation : checkRotation N t e = true)
    (geometry : (packedSectorsCheck hN t e && e.checkFaceConnectivity e.directedJoinTree) = true)
    (source : supportB t hint = true) (programs : Programs) (checked : programs.check N t = true)
    (routes : SupportMask.check t hint (fun mask => SupportMask.twoRegularB mask || programs.resolves t mask) = true) :
    False :=
  impossible_of_program_routes s hm hn hl hu rotation geometry (supportB_true source) programs checked
    (fun _ hS hne => SupportMask.twoRegular_or_resolved source routes hS hne)
    (fun _ h => Or.inr ⟨h,by rw [(s.rotation_facts hm).2.1]; exact off⟩)

/-- Trivalent propagation forces the full dart mask. One checked Schur
program and one rotation test therefore cover every nonzero equilibrium. -/
theorem impossible_of_positive_stress_form {N cap t : ℕ} [NeZero N] {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N} (rotation : checkRotation N t e = true)
    (geometry : (packedSectorsCheck hN t e && e.checkFaceConnectivity e.directedJoinTree) = true)
    (source : PosStress t) (branch : StressBranchCheck.check t (dmask t) = true)
    (forms : let X := s.inRotation ρ
      ∀ reverse, Realizes true t (orientRows reverse (mapCoordinates X)) →
      ∀ a : (contactsAt X (coherence X)) → ℝ, (∀ p, 0 ≤ a p) → (∃ p, 0 < a p) →
        a ∈ equilibriumWeights X → (∀ d, stressDarts X a d ↔ (dmask t).testBit d = true) →
          let f := supportLabel N (dmask t)
          let M := (contactStressMatrix X a).submatrix f f
          M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap (X ∘ f))) :
    False := by
  let X := s.inRotation ρ
  have ht := (checkRotation_sound rotation).1
  have hc' : 0 < coherence X := (s.rotation_facts hm).2.1 ▸ hc
  obtain ⟨reverse,orient⟩ := oriented_packing_of_checks s hm hn hc rotation geometry
  obtain ⟨V,a,heq,ha,hp,_,nonrot,hvar⟩ := exists_minimal_stress_counterexample s hm ht hc' hn (Or.inl source)
  have closed := stressDarts_closed s hm ht hc' hn a ha heq
  obtain ⟨j,hj⟩ := stressDarts_nonempty s hp
  obtain ⟨_,_,_,_,d,hd,paths⟩ := source
  have root := (closed_joined closed hd (paths j (closed.1 j hj))).2.mp hj
  have bits (v : ℕ) : stressDarts X a v ↔ (dmask t).testBit v = true := by
    rw [dmask_testBit]
    exact ⟨closed.1 v,fun hv => (closed_joined closed hd (paths v hv)).2.mpr root⟩
  obtain ⟨ps,hker⟩ := forms reverse orient a ha hp heq bits
  exact nonrot (rotation_on_support_of_stress_form s hm ht hn hc' branch V a ha heq bits hvar ⟨ps,hker.le⟩)

theorem impossible_of_positive_schur_program {N cap t : ℕ} [NeZero N] {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {ρ : RotationWitness N} {e : CatalogueRotation N}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N} (rotation : checkRotation N t e = true)
    (geometry : (packedSectorsCheck hN t e && e.checkFaceConnectivity e.directedJoinTree) = true)
    (source : PosStress t) (programs : Programs) (checked : programs.check N t = true)
    (cover : programs.resolves t (dmask t) = true) : False := by
  obtain ⟨hit,branch⟩ := Bool.and_eq_true_iff.mp cover
  apply impossible_of_positive_stress_form s hm hn hc rotation geometry source branch
  intro X reverse orient a ha _ heq bits
  exact programs.stress_form hn checked hit X ((s.rotation_facts hm).2.1 ▸ hc) a ha heq bits
    (realizes_signed_coordinates X reverse orient)

end LinePackings.Certificates.Schur
