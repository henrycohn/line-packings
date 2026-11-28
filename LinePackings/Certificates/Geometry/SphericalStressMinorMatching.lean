module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPlan
public import LinePackings.Geometry.Contact.ContactStressMatching
public import LinePackings.Certificates.Geometry.SphericalStressMixed
public import LinePackings.Certificates.Geometry.SphericalStressPrograms

/-! # A positive matching and a mixed minor determine a spherical stress

A matching on all but four supported vertices gives a positive principal
block. The signed maximal minor certifies the remaining positive direction.
-/

@[expose] public section
namespace LinePackings.Certificates.StressMinor
open Matrix Schur LinePackings.Certificates.Map

def matchingRows (word n : ℕ) [NeZero n] (k : ℕ) (i : Fin (k+2)) : Fin n :=
  label word n i.val

noncomputable def Plan.matchingCheck {n N : ℕ} [NeZero n] (P : Plan) (word : ℕ)
    (f : Fin n → Fin N) (p : Fin n → Fin n → Option Bool) (known : Marks N) : Bool :=
  let k := n-6
  let q := matchingRows word n k
  P.check k f p known && (decide (Function.Injective q) &&
    decide (∀ i, (StressRestriction.patternNeighbors (fun a b => p (q a) (q b)) i).card ≤ 1))

/-- A positive block on all but four supported vertices and a checked mixed
minor determine the inertia of the actual equilibrium stress. -/
theorem Plan.stress_form_of_posDef {N t mask : ℕ} (hn : N ≤ 12)
    [NeZero (supportLabels N mask).length] (P : Plan) (word : ℕ) (O : Orientations)
    (trueSigns : O.check t = true)
    (checked : P.check ((supportLabels N mask).length-6) (supportLabel N mask)
      (fun i j => maskPattern mask (supportLabel N mask i) (supportLabel N mask j))
      (Orientations.marks (signBits O.entries O.length)) = true)
    (packing : LinePacking 3 N) (hc : 1/2 < coherence packing.val)
    (stars : StrictContactStars packing.val)
    (w : (contactsAt packing.val (coherence packing.val)) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (eqm : ∀ i, ∑ a, w a • contactPairGradient packing.val a.val i = 0)
    (bits : ∀ d, stressDarts packing.val w d ↔ mask.testBit d = true) {o : Bool}
    (orient : Realizes true t (mapCoordinates (fun i => signValue o • packing.val i)))
    (positive : let f := supportLabel N mask
      let q := matchingRows word (supportLabels N mask).length ((supportLabels N mask).length-6)
      let M := (contactStressMatrix packing.val w).submatrix f f
      M.IsSymm → (∀ i, 0 < M i i) → (∀ i j, i ≠ j → |M i j| < M i i) →
        HasStressSigns M (fun i j => maskPattern mask (f i) (f j)) → (M.submatrix q q).PosDef) :
    let f := supportLabel N mask
    let M := (contactStressMatrix packing.val w).submatrix f f
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap (packing.val ∘ f)) := by
  let f := supportLabel N mask
  let n := (supportLabels N mask).length
  let k := n-6
  let M := (contactStressMatrix packing.val w).submatrix f f
  let p (i j : Fin n) := maskPattern mask (f i) (f j)
  let known := Orientations.marks (N := N) (signBits O.entries O.length)
  let q := matchingRows word n k
  have hc₀ : 0 < coherence packing.val := lt_trans (by norm_num) hc
  have sup := isSupport_of_bits hn packing.val w bits
  have small : n ≤ 12 := (List.length_filter_le ..).trans (by rw [List.length_finRange]; exact hn)
  have sym := (contactStressMatrix_isSymm packing.val w).submatrix f
  have diag := StressRestriction.diag_pos packing.val w hw hc₀ sup
  have dom (i j : Fin n) (hij : i ≠ j) : |M i j| < M i i :=
    StressRestriction.abs_entry_lt_diag packing hc stars w hw eqm sup hij
  have edges : HasStressSigns M p := by
    intro i j hij
    have h := StressRestriction.hasStressSigns packing.val w hw hc₀ f i j hij
    rw [StressRestriction.pattern_eq_dart_bits packing.val w hn, bits, bits] at h
    cases h₀ : mask.testBit (24*(f i).val + 2*(f j).val) <;>
      cases h₁ : mask.testBit (24*(f i).val + 2*(f j).val+1) <;>
      simpa only [M,p,maskPattern,h₀,h₁,Bool.false_eq_true,ite_false,ite_true] using h
  have signed (i j l : Fin N) (s : Bool) (h : known i j l s = true) :
      0 < signValue s * (signValue o * tripleDet (packing.val i) (packing.val j) (packing.val l)) :=
    positive_of_derived_sign packing.val orient (O.sound hn trueSigns h)
  obtain ⟨cover,minor⟩ := P.sound k small packing.val f M sym diag dom p edges known signed checked
  exact posSemidef_and_position_ker_of_mixed M (packing.val ∘ f) sym
    (StressRestriction.position_range_le_kernel packing.val w hw sup eqm)
    (P.common n k) (P.a n k) (P.b n k) cover q (positive sym diag dom edges) minor

/-- Evaluate the mixed minor with a positive principal block induced by a matching. -/
theorem Plan.matching_form {N t mask : ℕ} (hn : N ≤ 12)
    [NeZero (supportLabels N mask).length] (P : Plan) (word : ℕ) (O : Orientations)
    (trueSigns : O.check t = true)
    (checked : P.matchingCheck word (supportLabel N mask)
      (fun i j => maskPattern mask (supportLabel N mask i) (supportLabel N mask j))
      (Orientations.marks (signBits O.entries O.length)) = true)
    (packing : LinePacking 3 N) (hc : 1/2 < coherence packing.val)
    (stars : StrictContactStars packing.val)
    (w : (contactsAt packing.val (coherence packing.val)) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (eqm : ∀ i, ∑ a, w a • contactPairGradient packing.val a.val i = 0)
    (bits : ∀ d, stressDarts packing.val w d ↔ mask.testBit d = true) {o : Bool}
    (orient : Realizes true t (mapCoordinates (fun i => signValue o • packing.val i))) :
    let f := supportLabel N mask
    let M := (contactStressMatrix packing.val w).submatrix f f
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap (packing.val ∘ f)) := by
  simp only [Plan.matchingCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
  apply P.stress_form_of_posDef hn word O trueSigns checked.1 packing hc stars w hw eqm bits orient
  intro _ q _ sym diag dom edges
  exact StressRestriction.posDef_of_pattern_matching edges sym diag dom ⟨q, checked.2.1⟩ checked.2.2

end LinePackings.Certificates.StressMinor
