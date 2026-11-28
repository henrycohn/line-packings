module

public import LinePackings.Certificates.Geometry.SphericalStressSupports
public import LinePackings.Certificates.Geometry.SphericalStressSupportPacking
public import LinePackings.Certificates.Geometry.SphericalStressSupportChains
public import LinePackings.Certificates.Geometry.StressCycleSupport
public import LinePackings.Certificates.Geometry.StressSupport
public import LinePackings.Certificates.Geometry.OrientationChoice
import LinePackings.Certificates.Geometry.StressOrientation

/-! # Applying a checked support classification to the positive equilibrium stress -/

public section
namespace LinePackings.Certificates
open Census LinePackings.Certificates.Map

private theorem nz_of_oriented_map {N t : ℕ} {reverse : Bool} (X : Configuration 3 N)
    (ho : Realizes true t (orientRows reverse (mapCoordinates X))) (i j k : Fin N)
    (h : Nz t i.val j.val k.val) : tripleDet (X i) (X j) (X k) ≠ 0 := by
  rw [← mapCoordinates_orientation] at ho
  cases reverse with
  | false => exact nz_tripleDet_ne_zero X ho i j k h
  | true =>
    have hd := nz_tripleDet_ne_zero (-X) ho i j k h
    simpa only [Pi.neg_apply, tripleDet_neg, neg_ne_zero] using hd

/-- Select a nonrotating full flex and a minimal support for which its
second variation is nonnegative. The one- and two-dart obstructions
contradict equilibrium. An exceptional four-cycle forces a rotation, and
outside its coherence a degree-two support cannot occur. A surviving
Schur certificate supplies the same rotation on its exact mask. -/
theorem impossible_of_routed_support {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e) (hn : N ≤ 12)
    (hl : 1/2 < coherence (s.inRotation w)) (hu : coherence (s.inRotation w) < 3/4)
    {reverse : Bool} (orient : Realizes true t (orientRows reverse (mapCoordinates (s.inRotation w))))
    (source : Support t) {cycle : (ℕ → Prop) → Prop} {resolved : ℕ → Bool}
    (routes : ∀ S, SClosed t S → (∃ d, S d) →
      ∃ mask, mask < 2^288 ∧ (∀ d, S d ↔ mask.testBit d = true) ∧
        (Single S ∨ Pair t S ∨ cycle S ∨ resolved mask = true))
    (cyclic : ∀ S, cycle S → NegativeFourSupport S ∨
      (TwoRegularSupport S ∧ (coherence (s.inRotation w))^2 ≠ 1/2))
    (schur : let X := s.inRotation w
      ∀ V : pinnedFlex X t (fun _ => False), ∀ a ∈ equilibriumWeights X,
        (∀ p, 0 ≤ a p) → (∃ p, 0 < a p) → MinimalPositiveSupport (equilibriumWeights X) a →
        0 ≤ ∑ p, a p * secondContactTerm X V.val p.val →
        ∀ mask, (∀ d, stressDarts X a d ↔ mask.testBit d = true) → resolved mask = true →
          ∃ axis : Space 3, ∀ i, (∃ p : IncidentContact X i, 0 < a p.val) →
            V.val i = spaceCross axis (X i)) : False := by
  let X := s.inRotation w
  have facts := s.rotation_facts hm
  let P : LinePacking 3 N := ⟨X,facts.1⟩
  have hc : 0 < coherence X := lt_trans (by norm_num) hl
  have hz := nz_of_oriented_map X orient
  obtain ⟨V,a,heq,ha,hp,hmin,nonrot,hvar⟩ := exists_minimal_stress_counterexample s hm ht hc hn
    (Or.inr ⟨source,hz⟩)
  have closed := stressDarts_closed s hm ht hc hn a ha heq
  obtain ⟨mask,_,bits,one | two | cyc | num⟩ :=
    routes _ closed (stressDarts_nonempty s hp)
  · exact not_single_stressDarts s hm hc hn a ha heq one
  · exact not_pair_stressDarts s hm hc hn hz a ha heq two
  · rcases cyclic _ cyc with four | ⟨degree,hc2⟩
    · obtain ⟨q,hq,hpos⟩ := four.exists_signedFourCycle hn ht closed.1
      exact nonrot (hq.rotation_of_pure_cycle_stress P hc facts.2.2.2.1 facts.2.2.1
        a ha heq hpos V.val V.property.1 hvar).2
    · exact hc2 (degree.coherence_sq hn P hl hu facts.2.2.2.1 ha hp heq)
  · exact nonrot (schur V a heq ha hp hmin hvar mask bits num)

end LinePackings.Certificates
