module

public import LinePackings.Certificates.Geometry.SphericalStressMinorMatching
public import LinePackings.Geometry.Contact.ContactStressPaths
import Mathlib.Tactic.NormNum

/-! # Mixed stress minors with positive blocks on short paths -/

@[expose] public section
namespace LinePackings.Certificates.StressMinor
open Matrix Schur LinePackings.Certificates.Map StressRestriction

noncomputable def Plan.shortPathsCheck {n N : ℕ} [NeZero n] (P : Plan) (word : ℕ)
    (f : Fin n → Fin N) (p : Fin n → Fin n → Option Bool) (known : Marks N) : Bool :=
  let k := n-6
  let q := matchingRows word n k
  let adj := patternNeighbors (fun i j => p (q i) (q j))
  P.check k f p known && (decide (Function.Injective q) &&
    decide ((∀ i, (adj i).card ≤ 2) ∧ (∀ i, (adj i).card = 2 → ∀ j ∈ adj i, (adj j).card ≠ 2)))

/-- Above squared coherence `1/2`, an induced union of disjoint short paths
supplies the positive block for the checked mixed minor. -/
theorem Plan.shortPaths_form {N t mask : ℕ} (hn : N ≤ 12)
    [NeZero (supportLabels N mask).length] (P : Plan) (word : ℕ) (O : Orientations)
    (trueSigns : O.check t = true)
    (checked : P.shortPathsCheck word (supportLabel N mask)
      (fun i j => maskPattern mask (supportLabel N mask i) (supportLabel N mask j))
      (Orientations.marks (signBits O.entries O.length)) = true)
    (packing : LinePacking 3 N) (hc : 1/2 < coherence packing.val)
    (hc₂ : 1/2 < coherence packing.val ^ 2) (stars : StrictContactStars packing.val)
    (w : (contactsAt packing.val (coherence packing.val)) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (eqm : ∀ i, ∑ a, w a • contactPairGradient packing.val a.val i = 0)
    (bits : ∀ d, stressDarts packing.val w d ↔ mask.testBit d = true) {o : Bool}
    (orient : Realizes true t (mapCoordinates (fun i => signValue o • packing.val i))) :
    let f := supportLabel N mask
    let M := (contactStressMatrix packing.val w).submatrix f f
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap (packing.val ∘ f)) := by
  simp only [Plan.shortPathsCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
  apply P.stress_form_of_posDef hn word O trueSigns checked.1 packing hc stars w hw eqm bits orient
  intro f q _ sym diag _ edges
  have hc₀ : 0 < coherence packing.val := (by norm_num : (0 : ℝ) < 1/2).trans hc
  refine posDef_of_pattern_short_paths edges sym diag hc₀ hc₂ (fun i j hij => ?_) ⟨q, checked.2.1⟩ checked.2.2
  exact twice_coherence_mul_abs_entry_le_diag packing hc₀ stars w hw eqm
    (f.injective.ne hij)

end LinePackings.Certificates.StressMinor
