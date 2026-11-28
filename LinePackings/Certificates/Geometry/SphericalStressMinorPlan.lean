module

public import LinePackings.Certificates.Geometry.SphericalStressMinorModel
public import LinePackings.Certificates.Geometry.SphericalStressKernel
public import LinePackings.Geometry.SpatialDeterminant
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! # A sign certificate for a maximal mixed stress minor

The packed partition gives the common indices followed by two disjoint
ordered triples. Their determinant signs calibrate the sign of the mixed
minor independently of the choice of ambient orientation.
-/

@[expose] public section
namespace LinePackings.Certificates.StressMinor
open Matrix Schur

structure Plan where
  partition : ℕ
  partners : ℕ
  negA : Bool
  negB : Bool

def label (word n i : ℕ) [NeZero n] : Fin n := Fin.ofNat n ((word >>> (4*i))%16)

def Plan.common (P : Plan) (n k : ℕ) [NeZero n] (i : Fin k) := label P.partition n i.val

def Plan.a (P : Plan) (n k : ℕ) [NeZero n] (i : Fin 3) := label P.partition n (k+i.val)

def Plan.b (P : Plan) (n k : ℕ) [NeZero n] (i : Fin 3) := label P.partition n (k+3+i.val)

def markedTriple {n N : ℕ} (known : Marks N) (f : Fin n → Fin N) (t : Fin 3 → Fin n) (neg : Bool) :=
  known (f (t 0)) (f (t 1)) (f (t 2)) neg

noncomputable def Plan.check {n N : ℕ} [NeZero n] (P : Plan) (k : ℕ) (f : Fin n → Fin N)
    (p : Fin n → Fin n → Option Bool) (known : Marks N) : Bool :=
  let a := P.a n k
  let b := P.b n k
  let v := P.common n k
  decide (Function.Bijective (Sum.elim v (Sum.elim a b))) &&
    (markedTriple known f a P.negA && (markedTriple known f b P.negB &&
      hasSign (!(P.negA.xor P.negB)) (k+3) (fun i j =>
        entryExpr p P.partners (Fin.append v a i) (Fin.append v b j))))

private theorem reindex_det {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin k → Fin n) (a b : Fin 3 → Fin n) :
    (M.submatrix (Sum.elim v a) (Sum.elim v b)).det = (M.submatrix (Fin.append v a) (Fin.append v b)).det := by
  have e : (M.submatrix (Fin.append v a) (Fin.append v b)).submatrix finSumFinEquiv finSumFinEquiv =
      M.submatrix (Sum.elim v a) (Sum.elim v b) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        Fin.append_left,Fin.append_right,Sum.elim_inl,Sum.elim_inr]
  rw [← e, Matrix.det_submatrix_equiv_self]

private theorem sign_product {a b d : ℝ} (s t o : Bool)
    (ha : 0 < signValue s * (signValue o * a)) (hb : 0 < signValue t * (signValue o * b))
    (hd : if !(s.xor t) then d < 0 else 0 < d) : 0 < -d*b*a := by
  have hs : 0 < -d * signValue t * signValue s := by
    cases s <;> cases t <;> simpa [signValue] using hd
  have h := mul_pos hs (mul_pos hb ha)
  have sq (r : Bool) : (signValue r)^2 = 1 := by cases r <;> norm_num [signValue]
  have e : (-d * signValue t * signValue s) *
      ((signValue t * (signValue o*b)) * (signValue s * (signValue o*a))) =
      (-d*b*a) * (signValue s)^2 * (signValue t)^2 * (signValue o)^2 := by ring
  rwa [e,sq,sq,sq,mul_one,mul_one,mul_one] at h

/-- The numerical certificate delivers both the partition and the calibrated
strict determinant inequality needed by the complementary-minor argument. -/
theorem Plan.sound {n N : ℕ} [NeZero n] (P : Plan) (k : ℕ) (hn : n ≤ 12)
    (Y : Configuration 3 N) (f : Fin n → Fin N) (M : Matrix (Fin n) (Fin n) ℝ)
    (sym : M.IsSymm) (diag : ∀ i, 0 < M i i) (dom : ∀ i j, i ≠ j → |M i j| < M i i)
    (p : Fin n → Fin n → Option Bool) (edges : ∀ i j, i ≠ j → match p i j with
      | none => M i j = 0 | some s => signValue s * M i j < 0)
    (known : Marks N) {o : Bool}
    (signs : ∀ i j l s, known i j l s = true →
      0 < signValue s * (signValue o * tripleDet (Y i) (Y j) (Y l)))
    (h : P.check k f p known = true) :
    let v := P.common n k
    let a := P.a n k
    let b := P.b n k
    Function.Bijective (Sum.elim v (Sum.elim a b)) ∧
      0 < -(M.submatrix (Sum.elim v a) (Sum.elim v b)).det *
        tripleDet (Y (f (b 0))) (Y (f (b 1))) (Y (f (b 2))) *
        tripleDet (Y (f (a 0))) (Y (f (a 1))) (Y (f (a 2))) := by
  simp only [Plan.check, Bool.and_eq_true_iff,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  rw [reindex_det]
  exact sign_product P.negA P.negB o (signs _ _ _ _ h.2.1) (signs _ _ _ _ h.2.2.1)
    (sign_of_minor hn M sym diag dom p edges P.partners _ _ _ h.2.2.2)

noncomputable def Plan.shiftedCheck {n N : ℕ} [NeZero n] (P : Plan) (k : ℕ) (f : Fin n → Fin N)
    (p : Fin n → Fin n → Option Bool) (S : Fin n → Finset (Fin n)) (known : Marks N) : Bool :=
  let a := P.a n k
  let b := P.b n k
  let v := P.common n k
  decide (Function.Bijective (Sum.elim v (Sum.elim a b))) &&
    (markedTriple known f a P.negA && (markedTriple known f b P.negB &&
      hasSign (!(P.negA.xor P.negB)) (k+3) (fun i j =>
        shiftedEntryExpr p S (Fin.append v a i) (Fin.append v b j))))

theorem Plan.shifted_sound {n N : ℕ} [NeZero n] (P : Plan) (k : ℕ) (hn : n ≤ 12)
    (Y : Configuration 3 N) (f : Fin n → Fin N) (M : Matrix (Fin n) (Fin n) ℝ)
    (sym : M.IsSymm) (p : Fin n → Fin n → Option Bool) (S : Fin n → Finset (Fin n))
    (edges : ∀ i j, i ≠ j → match p i j with
      | none => M i j = 0 | some s => signValue s * M i j < 0)
    (valid : ∀ i j, j ∈ S i → i ≠ j ∧ (p i j).isSome)
    (slack : ∀ i, (∑ j ∈ S i, |M i j|) < M i i)
    (known : Marks N) {o : Bool}
    (signs : ∀ i j l s, known i j l s = true →
      0 < signValue s * (signValue o * tripleDet (Y i) (Y j) (Y l)))
    (h : P.shiftedCheck k f p S known = true) :
    let v := P.common n k
    let a := P.a n k
    let b := P.b n k
    Function.Bijective (Sum.elim v (Sum.elim a b)) ∧
      0 < -(M.submatrix (Sum.elim v a) (Sum.elim v b)).det *
        tripleDet (Y (f (b 0))) (Y (f (b 1))) (Y (f (b 2))) *
        tripleDet (Y (f (a 0))) (Y (f (a 1))) (Y (f (a 2))) := by
  simp only [Plan.shiftedCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rw [reindex_det]
  exact sign_product P.negA P.negB o (signs _ _ _ _ h.2.1) (signs _ _ _ _ h.2.2.1)
    (sign_of_minor_of_shifts hn M sym p edges S valid slack _ _ _ h.2.2.2)

end LinePackings.Certificates.StressMinor
