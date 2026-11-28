module

public import LinePackings.Geometry.Topology.CyclicIntervalParameters
import LinePackings.Geometry.ClosedSequenceCycles
import Mathlib.Tactic.NormNum

/-! # Literal cyclic shifts of all closed interval coordinates -/

public section

namespace LinePackings

theorem addCircle_nat_mod (m n : ℕ) :
    (((m%n : ℕ) : ℝ) : AddCircle (n : ℝ)) = ((m : ℝ) : AddCircle (n : ℝ)) := by
  have hm : m%n+(m/n)*n = m := by simpa only [Nat.mul_comm] using Nat.mod_add_div m n
  have hr : ((m%n : ℕ) : ℝ)+((m/n : ℕ) : ℝ)*(n : ℝ) = (m : ℝ) := by exact_mod_cast hm
  have hz : ((((m/n : ℕ) : ℝ)*(n : ℝ) : ℝ) : AddCircle (n : ℝ)) = 0 := by
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul,AddCircle.coe_period,smul_zero]
  calc
    _ = (((m%n : ℕ) : ℝ) : AddCircle (n : ℝ)) +
        ((((m/n : ℕ) : ℝ)*(n : ℝ) : ℝ) : AddCircle (n : ℝ)) := by rw [hz,add_zero]
    _ = ((((m%n : ℕ) : ℝ)+((m/n : ℕ) : ℝ)*(n : ℝ) : ℝ) : AddCircle (n : ℝ)) :=
      (AddCircle.coe_add (n : ℝ) _ _).symm
    _ = _ := congrArg (fun x : ℝ => (x : AddCircle (n : ℝ))) hr

theorem cyclicIntervalPoint_finCycle {n : ℕ} (a i : Fin n) (t : unitInterval) :
    cyclicIntervalPoint (finCycle a i) t =
      cyclicIntervalPoint i t + ((a.val : ℝ) : AddCircle (n : ℝ)) := by
  unfold cyclicIntervalPoint
  rw [AddCircle.coe_add,AddCircle.coe_add,finCycle_apply,Fin.val_add,addCircle_nat_mod,
    Nat.cast_add,AddCircle.coe_add]
  exact add_right_comm _ _ _

theorem finCycle_finRotate_commute {n : ℕ} (a i : Fin n) :
    finCycle a (finRotate n i) = finRotate n (finCycle a i) := by
  let : NeZero n := i.neZero
  rw [finCycle_apply,finRotate_apply,finRotate_apply,finCycle_apply]
  exact add_right_comm _ _ _

theorem finRotate_pow_val {n : ℕ} (i : Fin n) (k : ℕ) :
    (((finRotate n)^k) i).val = (i.val+k)%n := by
  induction k with
  | zero => simp only [pow_zero,Equiv.Perm.one_apply,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_val_eq_mod,ih]
    simp only [Nat.mod_add_mod,Nat.add_assoc]

theorem cyclicIntervalPoint_rotate_pow {n : ℕ} (i : Fin n) (k : ℕ) (t : unitInterval) :
    cyclicIntervalPoint (((finRotate n)^k) i) t =
      cyclicIntervalPoint i t + ((k : ℝ) : AddCircle (n : ℝ)) := by
  unfold cyclicIntervalPoint
  rw [AddCircle.coe_add,AddCircle.coe_add,finRotate_pow_val,addCircle_nat_mod,
    Nat.cast_add,AddCircle.coe_add]
  exact add_right_comm _ _ _

theorem finRotate_pow_commute {n : ℕ} (i : Fin n) (k : ℕ) :
    ((finRotate n)^k) (finRotate n i) = finRotate n (((finRotate n)^k) i) :=
  ((Function.Commute.refl (finRotate n)).iterate_left k) i

end LinePackings
