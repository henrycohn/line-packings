module

public import LinePackings.Certificates.Geometry.SphericalStressMinorMatching
public import LinePackings.Certificates.Geometry.SphericalStressChargeBounds
import Mathlib.Tactic.NormNum

/-! # Mixed minors with positive principal blocks from integer row charges -/

@[expose] public section
namespace LinePackings.Certificates.StressMinor
open Matrix Schur LinePackings.Certificates.Map StressScaling

structure Scaling where
  heights : List ℕ
  budgets : List (List Charge)

def Scaling.height {k : ℕ} (q : Scaling) (i : Fin k) : ℕ := (q.heights[i.val]?).getD 0

def Scaling.charges {k : ℕ} (q : Scaling) (i : Fin k) : List Charge := (q.budgets[i.val]?).getD []

def Scaling.Valid {n k : ℕ} (A : Scaling) (t : ℕ) (f : Fin n → Fin 12) (q : Fin k → Fin n)
    (p : Fin n → Fin n → Option Bool) : Prop :=
  Function.Injective q ∧ A.heights.length = k ∧ A.budgets.length = k ∧
    (∀ i j, i ≠ j → (p (q i) (q j)).isSome → A.height j ≤ paid (A.charges i) j.val) ∧
    (∀ i : Fin k, (A.charges i).all (fun u => decide (u.Valid (maskPattern (dmask t)) (f ∘ q) i)) = true) ∧
    (∀ i : Fin k, cost (A.charges i) < 724 * A.height i)

noncomputable instance {n k : ℕ} (A : Scaling) (t : ℕ) (f : Fin n → Fin 12) (q : Fin k → Fin n)
    (p : Fin n → Fin n → Option Bool) : Decidable (A.Valid t f q p) := by
  unfold Scaling.Valid
  infer_instance

noncomputable def Plan.scaledCheck {n : ℕ} [NeZero n] (P : Plan) (word : ℕ) (A : Scaling) (t : ℕ)
    (f : Fin n → Fin 12) (p : Fin n → Fin n → Option Bool) (known : Marks 12) : Bool :=
  P.check (n-6) f p known && decide (A.Valid t f (matchingRows word n (n-6)) p)

/-- Check the positive block independently of the subsequent mixed minor. -/
theorem Scaling.posDef_submatrix_of_valid {n k t : ℕ} (A : Scaling) (X : LinePacking 3 12)
    (hc : 181/250 ≤ coherence X.val) (stars : StrictContactStars X.val)
    (contacts : contactMatrix X.val = maskPattern (dmask t))
    (w : (contactsAt X.val (coherence X.val)) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (eqm : ∀ i, ∑ a, w a • contactPairGradient X.val a.val i = 0)
    (f : Fin n ↪ Fin 12) (q : Fin k → Fin n) {p : Fin n → Fin n → Option Bool}
    (diag : ∀ i, 0 < contactStressMatrix X.val w (f i) (f i))
    (signs : HasStressSigns ((contactStressMatrix X.val w).submatrix f f) p)
    (valid : A.Valid t f q p) :
    (((contactStressMatrix X.val w).submatrix f f).submatrix q q).PosDef := by
  let M := (contactStressMatrix X.val w).submatrix f f
  have sym := (contactStressMatrix_isSymm X.val w).submatrix f
  obtain ⟨hi, _, _, hpay, hb, hcost⟩ := valid
  let u : Fin k ↪ Fin 12 := ⟨f ∘ q, f.injective.comp hi⟩
  have heq : M.submatrix q q = (contactStressMatrix X.val w).submatrix u u := rfl
  have lower : (724 : ℝ) ≤ 1000 * coherence X.val := by linarith only [hc]
  apply posDef_of_charges _ (sym.submatrix q) (fun i => diag (q i))
    ((by norm_num : (0 : ℝ) < 181/250).trans_le hc) 724 lower A.height A.charges _ _ hcost
  · intro i j hnz
    have hne : i ≠ j := by
      intro he
      exact hnz (by simp only [off, he, ite_true])
    apply hpay i j hne
    have h := signs (q i) (q j) (hi.ne hne)
    cases hp : p (q i) (q j) with
    | none =>
        have hz : contactStressMatrix X.val w (f (q i)) (f (q j)) = 0 := by
          simpa only [hp, Matrix.submatrix_apply] using h
        exact (hnz (by simp only [off, hne, ite_false, Matrix.submatrix_apply, hz, abs_zero])).elim
    | some _ => rfl
  · intro i a ha
    have h := of_decide_eq_true (List.all_eq_true.mp (hb i) a ha)
    rw [← contacts] at h
    rw [heq]
    exact a.mass_bound X hc stars w hw eqm u i h

/-- The actual stress supplies the charge bounds via its full signed contact map. -/
theorem Plan.scaled_form {t mask : ℕ} [NeZero (supportLabels 12 mask).length]
    (P : Plan) (word : ℕ) (A : Scaling) (O : Orientations) (trueSigns : O.check t = true)
    (checked : P.scaledCheck word A t (supportLabel 12 mask)
      (fun i j => maskPattern mask (supportLabel 12 mask i) (supportLabel 12 mask j))
      (Orientations.marks (signBits O.entries O.length)) = true)
    (X : LinePacking 3 12) (hc : 181/250 ≤ coherence X.val) (stars : StrictContactStars X.val)
    (contacts : contactMatrix X.val = maskPattern (dmask t))
    (w : (contactsAt X.val (coherence X.val)) → ℝ) (hw : ∀ a, 0 ≤ w a)
    (eqm : ∀ i, ∑ a, w a • contactPairGradient X.val a.val i = 0)
    (bits : ∀ d, stressDarts X.val w d ↔ mask.testBit d = true) {o : Bool}
    (orient : Realizes true t (mapCoordinates (fun i => signValue o • X.val i))) :
    let f := supportLabel 12 mask
    let M := (contactStressMatrix X.val w).submatrix f f
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap (X.val ∘ f)) := by
  obtain ⟨hm, hv⟩ := Bool.and_eq_true_iff.mp checked
  have hl : 1/2 < coherence X.val := (by norm_num : (1/2 : ℝ) < 181/250).trans_le hc
  apply P.stress_form_of_posDef (by decide) word O trueSigns hm X hl stars w hw eqm bits orient
  intro f q _ _ diag _ signs
  exact A.posDef_submatrix_of_valid X hc stars contacts w hw eqm f q diag signs (of_decide_eq_true hv)

end LinePackings.Certificates.StressMinor
