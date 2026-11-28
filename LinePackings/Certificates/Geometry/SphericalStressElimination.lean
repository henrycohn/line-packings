module

public import LinePackings.Certificates.Geometry.SphericalStressMask
public import LinePackings.Certificates.Geometry.SphericalStressPivots
public import LinePackings.Certificates.Geometry.SphericalStressOrientations
public import LinePackings.Certificates.Geometry.SphericalStressRestrictionDarts
import LinePackings.Geometry.Circles.TwoCircleReconstruction
import Mathlib.Tactic.FinCases

/-! # The Schur program for one positive dart support

Only the occupied vertices enter the matrix. The initial off-diagonal
signs are those of their actual weighted contacts. For a non-cycle support
the certificate includes three independent vectors and eliminates all but
three rows.
-/

@[expose] public section
namespace LinePackings.Certificates.Schur
open Matrix Census.PackedDisk

private theorem bitMask_testBit {m : ℕ} (f : Fin m → Bool) (j : ℕ) :
    (bitMask f).testBit j = if hj : j < m then f ⟨j,hj⟩ else false := by
  have small (i : Fin m) : (f i).toNat < 2^1 := by cases f i <;> decide
  simpa only [bitMask, one_mul, Nat.add_zero, Nat.testBit_bool_toNat, decide_true, Bool.true_and,
    Bool.and_true] using Lanes.testBit_packWith (fun i => (f i).toNat) small j 0 (by decide)

private theorem bitMask_lt {m : ℕ} (f : Fin m → Bool) : bitMask f < 2^m := by
  apply Nat.lt_pow_two_of_testBit _ ?_
  intro i hi
  simp [bitMask_testBit, Nat.not_lt.mpr hi]

theorem initialState_models {m : ℕ} (hm : m ≤ 12) (M : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → Fin m → Option Bool) (diag : ∀ i, 0 < M i i)
    (edges : ∀ i j, i ≠ j → match p i j with
      | none => M i j = 0 | some b => signValue b * M i j < 0) :
    (initialState p).Models M := by
  have bit (b : Bool) (i j : Fin m) :
      (signMatrix p b).testBit (16*i.val+j.val) = (p i j == some b) := by
    have small (v : Fin m) : bitMask (fun j => p v j == some b) < 2^16 :=
      (bitMask_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [signMatrix, Lanes.testBit_pack _ small i.val j.val (by omega), dite_eq_left i.isLt,
      bitMask_testBit, dite_eq_left j.isLt]
  refine ⟨?_, fun i _ _ => diag i, fun i j hij _ _ => ?_⟩
  · intro i hi
    simp only [initialState, Nat.testBit_two_pow_sub_one, i.isLt, decide_true] at hi
    contradiction
  · change Signed ((signMatrix p false).testBit _) ((signMatrix p true).testBit _) (-M i j)
    rw [bit,bit]
    have he := edges i j hij
    cases eq : p i j with
    | none => simp only [eq] at he; simp [he, Signed]
    | some b => cases b <;> simp_all [Signed, signValue]

theorem Elimination.checkCore_sound {m N : ℕ} [NeZero m] [NeZero N] (hm : m ≤ 12)
    (E : Elimination) (X : Configuration 3 N) (f : Fin m → Fin N) (p : Fin m → Fin m → Option Bool)
    (M : Matrix (Fin m) (Fin m) ℝ) (symm : M.IsSymm)
    (edges : ∀ i j, i ≠ j → match p i j with
      | none => M i j = 0 | some b => signValue b * M i j < 0) (diag : ∀ i, 0 < M i i)
    (ker : LinearMap.range (positionColumnMap (X ∘ f)) ≤ LinearMap.ker M.mulVecLin)
    (K : Marks N) {o : Bool}
    (known : ∀ a b v s, K a b v s = true →
      0 < signValue s * (signValue o * tripleDet (X a) (X b) (X v)))
    (checked : E.checkCore f p K = true) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap (X ∘ f)) := by
  simp only [checkCore, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at checked
  let Y := X ∘ f
  let d := E.seed m
  have hd : tripleDet (Y (d 0)) (Y (d 1)) (Y (d 2)) ≠ 0 := by
    intro zero
    rcases checked.1.1 with h | h <;> have hh := known _ _ _ _ h <;>
      change 0 < signValue _ * (signValue o * tripleDet (Y (d 0)) (Y (d 1)) (Y (d 2))) at hh <;>
      rw [zero,mul_zero,mul_zero] at hh <;> exact lt_irrefl _ hh
  have hspan := (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).mpr
    (isUnit_iff_ne_zero.mpr hd)).2
  have hseed : ![Y (d 0),Y (d 1),Y (d 2)] = Y ∘ d := by funext i; fin_cases i <;> rfl
  rw [hseed] at hspan
  let H (a b : Fin N) (i : Fin m) := signValue o * tripleDet (X a) (X b) (Y i)
  have harmonic a b : H a b ∈ LinearMap.ker M.mulVecLin := by
    apply ker
    refine ⟨signValue o • spaceCross (X a) (X b),?_⟩
    funext i
    rw [positionColumnMap_apply, real_inner_smul_right, inner_spaceCross_eq_tripleDet, tripleDet_cyclic]
  apply posSemidef_and_ker_eq_of_positivePivots M symm _ ker _ _ checked.1.2
  · rw [LinearMap.finrank_range_of_inj (positionColumnMap_injective_of_span d hspan)]
    simp only [Space, finrank_euclideanSpace, Fintype.card_fin, List.length_map,
      Elimination.program, Elimination.steps, List.length_finRange]
    omega
  · apply checkPivots_sound hm f K H _ _ _ _ (initialState_models hm M p diag edges) symm harmonic checked.2
    · rintro a b j (h | h) <;> simp only [H,Y,Function.comp_apply,h,tripleDet_self_left,
        tripleDet_self_right,mul_zero]
    · intro a b j hj
      simpa [H, Y, signValue] using known a b (f j) false hj
    · intro a b j hj
      have hh := known a b (f j) true hj
      rw [show signValue true = -1 from rfl, neg_one_mul, neg_pos] at hh
      exact hh

end LinePackings.Certificates.Schur
