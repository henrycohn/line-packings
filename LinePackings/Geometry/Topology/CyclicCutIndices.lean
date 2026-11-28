module

public import LinePackings.Geometry.Topology.CyclicIntervalTranslations
import LinePackings.Geometry.ClosedSequenceCycles
import Mathlib.Tactic.NormNum

/-! # The exact forward index of a cyclic cut

The inverse cyclic translation gives a literal forward distance. A diagonal
between nonadjacent original marks leaves at least two old edges on each side.
The old circle point and every cyclic wrap are retained.
-/

public section

namespace LinePackings

/-- The number of forward cyclic steps from j to k, between zero and n-1. -/
@[expose] def cyclicIndexDistance {n : ℕ} (j k : Fin n) : ℕ :=
  ((finCycle j).symm k).val

theorem cyclicIndexDistance_lt {n : ℕ} (j k : Fin n) : cyclicIndexDistance j k < n :=
  ((finCycle j).symm k).isLt

theorem cyclicIndexDistance_spec {n : ℕ} (j k : Fin n) :
    finCycle j ⟨cyclicIndexDistance j k,cyclicIndexDistance_lt j k⟩ = k :=
  (finCycle j).apply_symm_apply k

theorem cyclicIntervalPoint_cyclicIndexDistance {n : ℕ} (j k : Fin n) :
    cyclicIntervalPoint k 0 =
      (((cyclicIndexDistance j k : ℕ) : ℝ) : AddCircle (n : ℝ))+cyclicIntervalPoint j 0 := by
  have h := cyclicIntervalPoint_finCycle j ((finCycle j).symm k) 0
  simpa only [(finCycle j).apply_symm_apply,cyclicIntervalPoint_zero,cyclicIndexDistance] using h

theorem cyclicIndexDistance_bounds {n : ℕ} (hn : 4 ≤ n) (j k : Fin n)
    (hjk : j ≠ k) (hnextjk : finRotate n j ≠ k) (hnextkj : finRotate n k ≠ j) :
    2 ≤ cyclicIndexDistance j k ∧ cyclicIndexDistance j k+2 ≤ n := by
  let : NeZero n := j.neZero
  let r := (finCycle j).symm k
  have hkr : finCycle j r = k := (finCycle j).apply_symm_apply k
  have h0 : r.val ≠ 0 := by
    intro h
    have hr : r = 0 := Fin.ext h
    rw [hr,finCycle_apply,zero_add] at hkr
    exact hjk hkr
  have h1 : r.val ≠ 1 := by
    intro h
    have hr : r = 1 := Fin.ext (by
      simpa only [Fin.coe_ofNat_eq_mod,Nat.mod_eq_of_lt (by omega : 1 < n)] using h)
    have heq : finCycle j (1 : Fin n) = finRotate n j := by
      rw [finCycle_apply,finRotate_apply,add_comm]
    rw [hr,heq] at hkr
    exact hnextjk hkr
  change 2 ≤ r.val ∧ r.val+2 ≤ n
  constructor
  · omega
  · by_contra hbad
    have hlast : r.val+1 = n := by omega
    have hrnext : finRotate n r = 0 := Fin.ext (by
      rw [finRotate_val_eq_mod,hlast,Nat.mod_self]
      rfl)
    apply hnextkj
    calc
      finRotate n k = finRotate n (finCycle j r) := congrArg (finRotate n) hkr.symm
      _ = finCycle j (finRotate n r) := (finCycle_finRotate_commute j r).symm
      _ = j := by rw [hrnext,finCycle_apply,zero_add]

end LinePackings
