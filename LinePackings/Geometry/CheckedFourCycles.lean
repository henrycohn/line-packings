module

public import LinePackings.Geometry.Contact.SignedContacts
public import LinePackings.Geometry.Contact.LiftedContacts
public import Mathlib.Logic.Equiv.Fin.Rotate
import LinePackings.Geometry.SignedQuadrilateralIdentities
import Mathlib.Data.Fintype.Pi

/-! # Checked signed four-cycles and their actual Gram relations -/

@[expose] public section

namespace LinePackings

/-- A proposed order and choice of lifts for a four-cycle. -/
structure SignedFourCycle (N : ℕ) where
  label : Fin 4 → Fin N
  sheet : Fin 4 → Bool

/-- The first three lifted contacts are positive. The last one has the
prescribed sign. -/
def SignedFourCycle.Matches {N : ℕ} (q : SignedFourCycle N)
    (pattern : Fin N → Fin N → Option Bool) (negative : Bool) : Prop :=
  Function.Injective q.label ∧
  ∀ i : Fin 4, pattern (q.label i) (q.label (finRotate 4 i)) =
    some (((if i = 3 then negative else false).xor (q.sheet i)).xor (q.sheet (finRotate 4 i)))

instance {N : ℕ} (q : SignedFourCycle N) (pattern : Fin N → Fin N → Option Bool) (negative : Bool) :
    Decidable (q.Matches pattern negative) := by
  unfold SignedFourCycle.Matches Function.Injective
  infer_instance

noncomputable def SignedFourCycle.lifts {N : ℕ} (q : SignedFourCycle N) (X : Configuration 3 N) :
    Configuration 3 4 := fun i => liftedPoint X (q.label i,q.sheet i)

theorem SignedFourCycle.inner_lifts {N : ℕ} (q : SignedFourCycle N) (X : Configuration 3 N)
    (i j : Fin 4) : inner ℝ (q.lifts X i) (q.lifts X j) =
    signValue (q.sheet i) * signValue (q.sheet j) * gram X (q.label i) (q.label j) := by
  rcases hi : q.sheet i with _ | _ <;> rcases hj : q.sheet j with _ | _ <;>
    simp only [SignedFourCycle.lifts,liftedPoint,hi,hj,signValue,Bool.false_eq_true,
      ite_false,ite_true,inner_neg_left,inner_neg_right,neg_neg,one_mul,mul_one,neg_mul,
      gram,Matrix.gram_apply]

theorem SignedFourCycle.inner_lift_test {N : ℕ} (q : SignedFourCycle N) (X : Configuration 3 N)
    (i : Fin 4) (k : Fin N) : inner ℝ (q.lifts X i) (X k) =
    signValue (q.sheet i) * gram X (q.label i) k := by
  cases hi : q.sheet i <;>
    simp only [SignedFourCycle.lifts,liftedPoint,hi,signValue,Bool.false_eq_true,ite_false,ite_true,
      inner_neg_left,one_mul,neg_mul,gram,Matrix.gram_apply]

private theorem signed_four_cycle_next_ne : ∀ i : Fin 4, i ≠ finRotate 4 i := by decide +kernel

theorem SignedFourCycle.Matches.step {N : ℕ} {q : SignedFourCycle N}
    {pattern : Fin N → Fin N → Option Bool} {negative : Bool}
    (h : q.Matches pattern negative) {X : Configuration 3 N} {c : ℝ}
    (hreal : RealizesSignedGraph X c pattern) (i : Fin 4) :
    inner ℝ (q.lifts X i) (q.lifts X (finRotate 4 i)) = if i = 3 ∧ negative then -c else c := by
  have hentry := hreal _ _ (h.1.ne (signed_four_cycle_next_ne i))
  rw [h.2 i] at hentry
  have hsign := signedEntry_switch (some (if i = 3 then negative else false)) _ _ hentry
  rw [q.inner_lifts]
  by_cases hi : i = 3 <;> cases negative <;> simpa [hi,SignedEntry] using hsign

theorem SignedFourCycle.lifts_unit {N : ℕ} (q : SignedFourCycle N)
    {X : Configuration 3 N} (hunit : ∀ i, ‖X i‖ = 1) (i : Fin 4) : ‖q.lifts X i‖ = 1 :=
  norm_liftedPoint hunit _

theorem SignedFourCycle.Matches.lifts_injective {N : ℕ} {q : SignedFourCycle N}
    {pattern : Fin N → Fin N → Option Bool} {negative : Bool}
    (h : q.Matches pattern negative) {X : Configuration 3 N} (hX : IsLinePacking X) :
    Function.Injective (q.lifts X) := fun _ _ heq =>
  h.1 (congrArg Prod.fst (liftedPoint_injective hX heq))

theorem SignedFourCycle.Matches.positive_diagonal {N : ℕ} {q : SignedFourCycle N}
    {pattern : Fin N → Fin N → Option Bool} (h : q.Matches pattern false)
    {X : Configuration 3 N} {c : ℝ} (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern) :
    (1+inner ℝ (q.lifts X 0) (q.lifts X 2))*(1+inner ℝ (q.lifts X 1) (q.lifts X 3)) = 4*c^2 := by
  have he := h.lifts_injective hX
  exact equilateral_quadrilateral_diagonal_identity (q.lifts X) (q.lifts_unit hX.1)
    (h.step hreal 0) (h.step hreal 1) (h.step hreal 2) (h.step hreal 3)
    (he.ne (by decide)) (he.ne (by decide))

theorem SignedFourCycle.Matches.negative_diagonal {N : ℕ} {q : SignedFourCycle N}
    {pattern : Fin N → Fin N → Option Bool} (h : q.Matches pattern true)
    {X : Configuration 3 N} {c : ℝ} (hunit : ∀ i, ‖X i‖ = 1) (hreal : RealizesSignedGraph X c pattern) :
    (1-(inner ℝ (q.lifts X 0) (q.lifts X 2))^2)*(1-(inner ℝ (q.lifts X 1) (q.lifts X 3))^2) =
      4*c^2*(1-c^2) :=
  negative_quadrilateral_diagonal_identity (q.lifts X) (q.lifts_unit hunit)
    (h.step hreal 0) (h.step hreal 1) (h.step hreal 2) (h.step hreal 3)

theorem SignedFourCycle.Matches.negative_diagonal_bounds {N : ℕ} {q : SignedFourCycle N}
    {pattern : Fin N → Fin N → Option Bool} (h : q.Matches pattern true)
    {X : Configuration 3 N} {c : ℝ} (hunit : ∀ i, ‖X i‖ = 1) (hreal : RealizesSignedGraph X c pattern) :
    |inner ℝ (q.lifts X 0) (q.lifts X 2)| ≤ 1-2*c^2 ∧
    |inner ℝ (q.lifts X 1) (q.lifts X 3)| ≤ 1-2*c^2 :=
  negative_quadrilateral_abs_diagonal_le (q.lifts X) (q.lifts_unit hunit)
    (h.step hreal 0) (h.step hreal 1) (h.step hreal 2) (h.step hreal 3)

theorem SignedFourCycle.Matches.reflection_inner {N : ℕ} {q : SignedFourCycle N}
    {pattern : Fin N → Fin N → Option Bool} (h : q.Matches pattern false)
    {X : Configuration 3 N} {c : ℝ} (hX : IsLinePacking X) (hreal : RealizesSignedGraph X c pattern)
    (k : Fin N) :
    (1+inner ℝ (q.lifts X 0) (q.lifts X 2)) * (inner ℝ (q.lifts X 1) (X k) + inner ℝ (q.lifts X 3) (X k)) =
    (2*c) * (inner ℝ (q.lifts X 0) (X k) + inner ℝ (q.lifts X 2) (X k)) := by
  have he := h.lifts_injective hX
  exact equilateral_quadrilateral_reflection_inner (q.lifts X) (q.lifts_unit hX.1)
    (h.step hreal 0) (h.step hreal 1) (h.step hreal 2) (h.step hreal 3)
    (he.ne (by decide)) (he.ne (by decide)) (X k)

end LinePackings
