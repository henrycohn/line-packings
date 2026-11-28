module

public import LinePackings.Certificates.Geometry.SphericalStressMinorMatching
import LinePackings.Certificates.Geometry.SphericalStressElimination
import LinePackings.Certificates.Geometry.SphericalStressPivots
import Mathlib.Tactic.NormNum

/-! # Mixed stress minors with a positive Schur prefix -/

@[expose] public section
namespace LinePackings.Certificates.StressMinor
open Matrix Schur LinePackings.Certificates.Map

noncomputable def Plan.pivotPrefixCheck {n N : ℕ} [NeZero n] [NeZero N] (P : Plan) (word : ℕ)
    (E : Elimination) (f : Fin n → Fin N) (p : Fin n → Fin n → Option Bool) (known : Marks N) : Bool :=
  let k := n-6
  let q := matchingRows word n k
  let steps := E.steps n N (k+2)
  P.check k f p known && (decide (List.ofFn q = steps.map Instruction.vertex) &&
    checkPivots f known (initialState p) steps)

private theorem posDef_of_list_pivots {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (sym : M.IsSymm)
    (q : Fin k → Fin n) (hp : PositivePivots M (List.ofFn q)) : (M.submatrix q q).PosDef := by
  let e : Fin k ≃ Fin (List.ofFn q).length := finCongr List.length_ofFn.symm
  have h := (posDef_submatrix_of_positivePivots sym hp).submatrix e.injective
  have eqn : (List.ofFn q).get ∘ e = q := by
    funext i
    rw [Function.comp_apply, List.get_ofFn]
    rfl
  simpa only [Matrix.submatrix_submatrix, eqn] using h

/-- A checked positive Schur prefix supplies all but one positive direction.
The mixed minor supplies the determinant sign for the last direction. -/
theorem Plan.pivotPrefix_form {N t mask : ℕ} [NeZero N] (hn : N ≤ 12)
    [NeZero (supportLabels N mask).length] (P : Plan) (word : ℕ) (E : Elimination) (O : Orientations)
    (trueSigns : O.check t = true)
    (checked : P.pivotPrefixCheck word E (supportLabel N mask)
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
  simp only [Plan.pivotPrefixCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at checked
  apply P.stress_form_of_posDef hn word O trueSigns checked.1 packing hc stars w hw eqm bits orient
  intro f q M sym diag _ edges
  let n := (supportLabels N mask).length
  let steps := E.steps n N (n-6+2)
  let p (i j : Fin n) := maskPattern mask (f i) (f j)
  let known := Orientations.marks (N := N) (signBits O.entries O.length)
  let height (a b : Fin N) (i : Fin n) :=
    signValue o * tripleDet (packing.val a) (packing.val b) (packing.val (f i))
  have small : n ≤ 12 := (List.length_filter_le ..).trans (by rw [List.length_finRange]; exact hn)
  have harmonic a b : height a b ∈ LinearMap.ker M.mulVecLin := by
    apply StressRestriction.position_range_le_kernel packing.val w hw (isSupport_of_bits hn packing.val w bits) eqm
    refine ⟨signValue o • spaceCross (packing.val a) (packing.val b), ?_⟩
    funext i
    rw [positionColumnMap_apply, real_inner_smul_right, inner_spaceCross_eq_tripleDet, tripleDet_cyclic]
    rfl
  have signs (a b : Fin N) (j : Fin n) (s : Bool) (h : known a b (f j) s = true) :
      0 < signValue s * height a b j :=
    positive_of_derived_sign packing.val orient (O.sound hn trueSigns h)
  apply posDef_of_list_pivots sym
  rw [checked.2.1]
  refine checkPivots_sound small f known height ?_ ?_ ?_ steps
    (initialState_models small M p diag edges) sym harmonic checked.2.2
  · rintro a b j (he | he) <;> simp only [height, he, tripleDet_self_left, tripleDet_self_right, mul_zero]
  · intro a b j h
    simpa only [signValue, Bool.false_eq_true, ite_false, one_mul] using signs a b j false h
  · intro a b j h
    simpa only [signValue, ite_true, neg_one_mul, neg_pos] using signs a b j true h

end LinePackings.Certificates.StressMinor
