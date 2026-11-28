module

public import LinePackings.Geometry.Topology.CyclicFirstReturn

/-! # Forward cyclic distances and the component retaining the original root

All distances use the literal original cyclic permutation. If a forward
interval goes from a positive position to a later position or the closing
root, the complementary interval contains the entire original root edge.
-/

public section

namespace LinePackings

theorem cyclicIndexDistance_finCycle {n : ℕ} (a i j : Fin n) :
    cyclicIndexDistance (finCycle a i) (finCycle a j) = cyclicIndexDistance i j := by
  let : NeZero n := a.neZero
  change (((j+a)-(i+a) : Fin n)).val = ((j-i : Fin n)).val
  rw [add_sub_add_right_eq_sub]

theorem cyclicIndexDistance_self {n : ℕ} (i : Fin n) : cyclicIndexDistance i i = 0 := by
  let : NeZero n := i.neZero
  change ((i-i : Fin n)).val = 0
  rw [sub_self]
  rfl

theorem cyclicIndexDistance_zero_left {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cyclicIndexDistance ⟨0,hn⟩ i = i.val := by
  let : NeZero n := i.neZero
  change ((i-0 : Fin n)).val = i.val
  rw [sub_zero]

theorem cyclicIndexDistance_of_le {n : ℕ} (j k : Fin n) (hjk : j ≤ k) :
    cyclicIndexDistance j k = k.val-j.val := by
  let : NeZero n := j.neZero
  let i : Fin n := ⟨k.val-j.val,by omega⟩
  have h : finCycle j i = k := by
    apply Fin.ext
    rw [finCycle_apply,Fin.val_add]
    change ((k.val-j.val)+j.val)%n = k.val
    rw [Nat.sub_add_cancel hjk,Nat.mod_eq_of_lt k.isLt]
  exact congrArg Fin.val ((finCycle j).injective ((cyclicIndexDistance_spec j k).trans h.symm))

theorem cyclicIndexDistance_of_gt {n : ℕ} (j k : Fin n) (hkj : k < j) :
    cyclicIndexDistance j k = n-j.val+k.val := by
  let : NeZero n := j.neZero
  let i : Fin n := ⟨n-j.val+k.val,by omega⟩
  have h : finCycle j i = k := by
    apply Fin.ext
    rw [finCycle_apply,Fin.val_add]
    change ((n-j.val+k.val)+j.val)%n = k.val
    have hsum : n-j.val+k.val+j.val = n+k.val := by omega
    rw [hsum,Nat.add_mod_left,Nat.mod_eq_of_lt k.isLt]
  exact congrArg Fin.val ((finCycle j).injective ((cyclicIndexDistance_spec j k).trans h.symm))

theorem cyclicIndexDistance_rotate_pow {n : ℕ} (a : Fin n) (k : ℕ) (hk : k < n) :
    cyclicIndexDistance a (((finRotate n)^k) a) = k := by
  change ((finCycle a).symm (((finRotate n)^k) a)).val = k
  rw [← finCycle_eq_finRotate_pow a ⟨k,hk⟩,(finCycle a).symm_apply_apply]

theorem cyclicIndexDistance_root_complement_lt {n : ℕ} (a j k : Fin n)
    (hj : 0 < cyclicIndexDistance a j)
    (hk : cyclicIndexDistance a k = 0 ∨ cyclicIndexDistance a j < cyclicIndexDistance a k) :
    cyclicIndexDistance k a < n-cyclicIndexDistance j k := by
  let : NeZero n := a.neZero
  let J := (finCycle a).symm j
  let K := (finCycle a).symm k
  let z : Fin n := ⟨0,a.pos⟩
  have hJ : finCycle a J = j := (finCycle a).apply_symm_apply j
  have hK : finCycle a K = k := (finCycle a).apply_symm_apply k
  have hz : finCycle a z = a := by
    rw [finCycle_apply]
    change (0 : Fin n)+a = a
    exact zero_add a
  have hdjk := cyclicIndexDistance_finCycle a J K
  rw [hJ,hK] at hdjk
  have hdka := cyclicIndexDistance_finCycle a K z
  rw [hK,hz] at hdka
  have hJpos : 0 < J.val := hj
  have hKorder : K.val = 0 ∨ J.val < K.val := hk
  rw [hdka,hdjk]
  rcases hKorder with hzero | hlt
  · have hKz : K = z := Fin.ext hzero
    rw [hKz,cyclicIndexDistance_self,cyclicIndexDistance_of_gt J z (show z < J from hJpos)]
    change 0 < n-(n-J.val+0)
    have hJn := J.isLt
    omega
  · rw [cyclicIndexDistance_of_le J K (show J ≤ K from hlt.le),
      cyclicIndexDistance_of_gt K z (show z < K from lt_trans hJpos hlt)]
    change n-K.val+0 < n-(K.val-J.val)
    have hKn := K.isLt
    omega


theorem cyclicIndexDistance_add_reverse {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    cyclicIndexDistance j k+cyclicIndexDistance k j = n := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [cyclicIndexDistance_of_le j k hlt.le,cyclicIndexDistance_of_gt k j hlt]
    have hkn := k.isLt
    omega
  · rw [cyclicIndexDistance_of_gt j k hgt,cyclicIndexDistance_of_le k j hgt.le]
    have hjn := j.isLt
    omega

end LinePackings
