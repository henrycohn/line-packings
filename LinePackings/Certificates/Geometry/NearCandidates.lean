module

public import LinePackings.Certificates.Geometry.Near
public import LinePackings.Certificates.Geometry.OrientationChoice
public import LinePackings.Arithmetic.RationalBounds

/-! # Recognizing an isolated frame inside a competitive packing

The assignment in a near-candidate certificate may permute and change the signs
of the lines. The two pivot bounds certify its normalization. The isolation
theorem is applied to the resulting configuration in the same gauge.
-/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

/-- Run a near-candidate rule in the prescribed orientation and recover the
same signed assignment on the actual representatives. -/
theorem near_assignment_of_gramNear {N n t : ℕ} {P : GPar} {R : ℕ → ℕ → ℝ} {ε : ℝ}
    (rule : GramNear P t n R ε) {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1)
    (hfit : nv t ≤ N) {reverse : Bool}
    (horient : Realizes true t (orientRows reverse (mapCoordinates X)))
    (hgram : GramSat P t (coherence X) (fun i j => dot3 (mapCoordinates X i) (mapCoordinates X j))) :
    ∃ a, NearCandN (nv t) n R ε (mapCoordinates X) a := by
  let x := mapCoordinates X
  obtain ⟨a, ha⟩ := rule (coherence X) (orientRows reverse x) (fun i hi =>
    (dot3_orientRows reverse x i i).trans (mapCoordinates_unit hunit i (hi.trans_le hfit)))
    horient ((gramSat_orientRows_iff reverse x).mpr hgram)
  exact ⟨a, (nearCandN_orientRows_iff reverse x).mp ha⟩

/-- A simultaneous placement covers the missing suffix up to the actual order. -/
theorem near_assignment_of_gramPlace {N n t : ℕ} {P : GPar} {R : ℕ → ℕ → ℝ} {ε : ℝ}
    (rule : GramPlace P N t n R ε) {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1)
    (hfit : nv t ≤ N) {reverse : Bool}
    (horient : Realizes true t (orientRows reverse (mapCoordinates X)))
    (hgram : GramSat P t (coherence X) (fun i j => dot3 (mapCoordinates X i) (mapCoordinates X j)))
    (hplaced : Placed (nv t) (N - nv t) (coherence X) (mapCoordinates X)) :
    ∃ a, NearCandN N n R ε (mapCoordinates X) a := by
  let x := mapCoordinates X
  obtain ⟨a, ha⟩ := rule (coherence X) (orientRows reverse x) (fun i hi =>
    (dot3_orientRows reverse x i i).trans (mapCoordinates_unit hunit i (hi.trans_le hfit)))
    horient ((gramSat_orientRows_iff reverse x).mpr hgram) ((placed_orientRows_iff reverse x).mpr hplaced)
  rw [Nat.add_sub_of_le hfit] at ha
  exact ⟨a, (nearCandN_orientRows_iff reverse x).mp ha⟩

private theorem tolerance_lt_of_mem {den : ℕ} {I : ℚ × ℚ} {x : ℝ}
    (h : RationalBounds.Mem I x) (hp : 1 / (den : ℚ) < I.1) : 1 / (den : ℝ) < x := by
  have h' := (Rat.cast_lt (K := ℝ)).mpr hp
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at h'
  exact h'.trans_le h.1

/-- A near assignment to an isolated reference frame identifies the designated
subconfiguration. The unused representatives are carried along in the same packing. -/
theorem exists_congruent_with_isolated_core {m n N den : ℕ} (hthree : 3 ≤ n)
    (hm : m ≤ N) (hn : n ≤ N) {c : ℝ} {R : Configuration 3 n}
    (I : Fin n → Fin 3 → ℚ × ℚ) (href : ∀ i k, RationalBounds.Mem (I i k) (R i k))
    (hp1 : 1 / (den : ℚ) < (I (Fin.castLE hthree 1) 1).1)
    (hp2 : 1 / (den : ℚ) < (I (Fin.castLE hthree 2) 2).1)
    (isolate : ∀ Q : Configuration 3 n, (∀ i, ‖Q i‖ = 1) → coherence Q ≤ c →
      Q (Fin.castLE hthree 0) 1 = 0 → Q (Fin.castLE hthree 0) 2 = 0 →
      Q (Fin.castLE hthree 1) 2 = 0 → (∀ i k, |Q i k - R i k| ≤ 1 / (den : ℝ)) → Q = R)
    {X : Configuration 3 N} (hX : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ c)
    {a : List (ℕ × Bool)}
    (hnear : NearCandN m n (frameCoords R) (1 / (den : ℝ)) (mapCoordinates X) a) :
    ∃ Z : Configuration 3 N, Congruent X Z ∧ Congruent (Z ∘ Fin.castLE hn) R := by
  obtain ⟨Z, hZ, Q, hQ, hunit, hcap, hg1, hg2, hg3, hclose⟩ :=
    exists_framed_of_nearCandN hthree hm hn hX (tolerance_lt_of_mem (href _ _) hp1)
      (tolerance_lt_of_mem (href _ _) hp2) hnear
  exact ⟨Z, hZ, isolate Q hunit (hcap.trans hc) hg1 hg2 hg3 hclose ▸ hQ⟩

end LinePackings.Certificates
