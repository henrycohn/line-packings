module

public import LinePackings.Certificates.Geometry.SphericalStressElimination
public import LinePackings.Certificates.Geometry.SphericalStressVelocity
import LinePackings.Geometry.Circles.TwoCircleReconstruction

/-! # Packed positive-pivot programs for a contact map

The signed heights are shared by all the positive edge supports of a map.
Each support has its own active labels and elimination order.
-/

@[expose] public section
namespace LinePackings.Certificates.Schur
open LinePackings.Certificates.Map Matrix

theorem isSupport_of_bits {N : ℕ} (hn : N ≤ 12) (X : Configuration 3 N)
    (w : (contactsAt X (coherence X)) → ℝ) {mask : ℕ}
    (bits : ∀ d, stressDarts X w d ↔ mask.testBit d = true) :
    StressRestriction.IsSupport X w (supportLabel N mask) := by
  apply StressRestriction.isSupport_of_darts X w hn
  intro i
  rw [mem_range_supportLabel]
  constructor
  · rintro ⟨d,hd,hb⟩
    exact ⟨d,(bits d).mpr hb,hd⟩
  · rintro ⟨d,hb,hd⟩
    exact ⟨d,hd,(bits d).mp hb⟩

/-- The finite program proves the full stress form on the supplied positive
support in the original packing coordinates. -/
theorem Programs.stress_form {N t mask : ℕ} [NeZero N] (P : Programs) (hn : N ≤ 12)
    (checked : P.check N t = true) (hit : P.covers mask = true) (X : Configuration 3 N)
    (hc : 0 < coherence X) (w : (contactsAt X (coherence X)) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (eqm : ∀ i, ∑ a, w a • contactPairGradient X a.val i = 0)
    (bits : ∀ d, stressDarts X w d ↔ mask.testBit d = true) {o : Bool}
    (oris : Realizes true t (mapCoordinates (fun i => signValue o • X i))) :
    let f := supportLabel N mask
    let B := (contactStressMatrix X w).submatrix f f
    B.PosSemidef ∧ LinearMap.ker B.mulVecLin = LinearMap.range (positionColumnMap (X ∘ f)) := by
  let f := supportLabel N mask
  let m := (supportLabels N mask).length
  let B := (contactStressMatrix X w).submatrix f f
  change B.PosSemidef ∧ LinearMap.ker B.mulVecLin = LinearMap.range (positionColumnMap (X ∘ f))
  obtain ⟨⟨idx, E⟩, hE, hx⟩ := List.any_eq_true.mp hit
  have hidx : idx = mask := beq_iff_eq.mp hx
  subst idx
  simp only [check, Bool.and_eq_true, List.all_eq_true] at checked
  have cut := checked.2 _ hE
  have hsup := isSupport_of_bits hn X w bits
  have hsmall : m ≤ 12 := (List.length_filter_le ..).trans (by
    rw [List.length_finRange]
    exact hn)
  dsimp only [Elimination.check] at cut
  split at cut
  next => contradiction
  next hne =>
    let _ : NeZero m := ⟨hne⟩
    let signs := Orientations.marks (N := N) (signBits P.orientations.entries P.orientations.length)
    have hsigns (a b v : Fin N) (s : Bool) (h : signs a b v s = true) :
        0 < signValue s * (signValue o * tripleDet (X a) (X b) (X v)) :=
      positive_of_derived_sign X oris (P.orientations.sound hn checked.1 h)
    apply E.checkCore_sound hsmall X f (fun i j => maskPattern _ (f i) (f j)) B
      ((contactStressMatrix_isSymm X w).submatrix f) _ (StressRestriction.diag_pos X w hw hc hsup)
      (StressRestriction.position_range_le_kernel X w hw hsup eqm) signs hsigns cut
    intro i j hij
    have h := StressRestriction.hasStressSigns X w hw hc f i j hij
    rw [StressRestriction.pattern_eq_dart_bits X w hn, bits, bits] at h
    cases h₀ : mask.testBit (24*(f i).val + 2*(f j).val) <;>
      cases h₁ : mask.testBit (24*(f i).val + 2*(f j).val + 1) <;>
      simpa only [maskPattern, B, h₀, h₁, Bool.false_eq_true, ite_false, ite_true] using h

/-- Equality in the stress inequality makes every supported velocity the
image of its position under one ambient linear field. -/
theorem Programs.linear_on_support {N t mask : ℕ} [NeZero N] (P : Programs) (hn : N ≤ 12)
    (checked : P.check N t = true) (hit : P.covers mask = true) (X V : Configuration 3 N)
    (hc : 0 < coherence X) (w : (contactsAt X (coherence X)) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (eqm : ∀ i, ∑ a, w a • contactPairGradient X a.val i = 0)
    (bits : ∀ d, stressDarts X w d ↔ mask.testBit d = true) {o : Bool}
    (oris : Realizes true t (mapCoordinates (fun i => signValue o • X i)))
    (variation : 0 ≤ ∑ p, w p * secondContactTerm X V p.val) :
    ∃ B : Space 3 →ₗ[ℝ] Space 3, ∀ i, StressRestriction.PositiveVertex X w i → V i = B (X i) := by
  obtain ⟨hps,hker⟩ := P.stress_form hn checked hit X hc w hw eqm bits oris
  exact StressRestriction.linear_velocity_of_nonnegative_variation X V w hw (isSupport_of_bits hn X w bits)
    hps hker.le variation

end LinePackings.Certificates.Schur
