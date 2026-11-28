module

public import LinePackings.Geometry.Topology.CyclicCutIndices
import Mathlib.Data.Nat.Find

/-! # The first departing edge and first positive boundary return

The first edge is an old boundary edge. A first nonboundary edge starts at
an old visit, and its first return occurs before the original closing seam.
Every internal visit and every entire selected edge is excluded from the
old boundary. All choices are actual minima on the original finite clock.
-/

public section

namespace LinePackings

theorem finCycle_eq_finRotate_pow {n : ℕ} (r i : Fin n) :
    finCycle r i = ((finRotate n)^i.val) r := by
  let : NeZero n := i.neZero
  apply Fin.ext
  rw [finCycle_apply,Fin.val_add,finRotate_pow_val]
  exact congrArg (fun k : ℕ => k%n) (Nat.add_comm _ _)

theorem finRotate_apply_pow {n : ℕ} (r : Fin n) (k : ℕ) :
    finRotate n (((finRotate n)^k) r) = ((finRotate n)^(k+1)) r := by
  rw [pow_succ',Equiv.Perm.mul_apply]

theorem exists_first_nonboundary_arc_indices {n : ℕ} (hn : 0 < n)
    (H E : Fin n → Prop) (hE0 : E ⟨0,hn⟩)
    (hEH : ∀ i, E i → H i ∧ H (finRotate n i)) (hex : ∃ i, ¬ E i) :
    ∃ r : Fin n, ∃ m : ℕ, 0 < r.val ∧ 0 < m ∧ m < n ∧ r.val+m ≤ n ∧
      H r ∧ ¬ E r ∧ H (((finRotate n)^m) r) ∧
      (∀ k, 0 < k → k < m → ¬ H (((finRotate n)^k) r)) ∧
      (∀ k, k < r.val → E (((finRotate n)^k) ⟨0,hn⟩)) ∧
      ∀ k, k < m → ¬ E (((finRotate n)^k) r) := by
  classical
  let z : Fin n := ⟨0,hn⟩
  have hshift (i : Fin n) : ((finRotate n)^i.val) z = i := by
    apply Fin.ext
    rw [finRotate_pow_val]
    change (0+i.val)%n = i.val
    rw [zero_add,Nat.mod_eq_of_lt i.isLt]
  obtain ⟨i,hi⟩ := hex
  have hDi : ¬ E (((finRotate n)^i.val) z) := (hshift i).symm ▸ hi
  have hexN : ∃ k : ℕ, ¬ E (((finRotate n)^k) z) := ⟨i.val,hDi⟩
  let dr := Nat.find hexN
  have hdr : dr < n := (Nat.find_min' hexN hDi).trans_lt i.isLt
  have hD : ¬ E (((finRotate n)^dr) z) := Nat.find_spec hexN
  have hdr0 : 0 < dr := by
    by_contra hbad
    have hzero : dr = 0 := by omega
    rw [hzero,pow_zero,Equiv.Perm.one_apply] at hD
    exact hD hE0
  have hbefore (k : ℕ) (hk : k < dr) : E (((finRotate n)^k) z) := by
    by_contra hnot
    exact Nat.find_min hexN hk hnot
  let r : Fin n := ⟨dr,hdr⟩
  have hrclock : ((finRotate n)^dr) z = r := hshift r
  have hrnot : ¬ E r := by
    intro hrE
    exact hD (hrclock.symm ▸ hrE)
  have hrH : H r := by
    have hp := (hEH _ (hbefore (dr-1) (Nat.sub_lt hdr0 (by decide : 0 < 1)))).2
    have hstep : finRotate n (((finRotate n)^(dr-1)) z) = r := by
      rw [finRotate_apply_pow,Nat.sub_add_cancel hdr0]
      exact hrclock
    exact hstep ▸ hp
  have hk0 : 0 < n-dr := by omega
  have hklt : n-dr < n := by omega
  have hzero : ((finRotate n)^(n-dr)) r = z := by
    apply Fin.ext
    rw [finRotate_pow_val]
    change (dr+(n-dr))%n = 0
    have hsum : dr+(n-dr) = n := by omega
    rw [hsum,Nat.mod_self]
  have hreturn : H (((finRotate n)^(n-dr)) r) := hzero.symm ▸ (hEH z hE0).1
  have hexRet : ∃ k : ℕ, 0 < k ∧ H (((finRotate n)^k) r) := ⟨n-dr,hk0,hreturn⟩
  let m := Nat.find hexRet
  have hm0 : 0 < m := (Nat.find_spec hexRet).1
  have hmH : H (((finRotate n)^m) r) := (Nat.find_spec hexRet).2
  have hmle : m ≤ n-dr := Nat.find_min' hexRet ⟨hk0,hreturn⟩
  have hmlt : m < n := hmle.trans_lt hklt
  have hnoH (k : ℕ) (hk0 : 0 < k) (hkm : k < m) : ¬ H (((finRotate n)^k) r) := by
    intro hkH
    exact Nat.find_min hexRet hkm ⟨hk0,hkH⟩
  refine ⟨r,m,hdr0,hm0,hmlt,?_,hrH,hrnot,hmH,hnoH,hbefore,?_⟩
  · change dr+m ≤ n
    omega
  · intro k hkm
    by_cases hk0 : k = 0
    · rw [hk0,pow_zero,Equiv.Perm.one_apply]
      exact hrnot
    · intro hkE
      exact hnoH k (by omega) hkm (hEH _ hkE).1

end LinePackings
