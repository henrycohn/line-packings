module

public import LinePackings.Geometry.DirectedCyclePrefixes
public import LinePackings.Geometry.Topology.CyclicDistanceOrder

/-! # Rooted cyclic boundary words used during actual face peeling

Every current dart is on the retained face prefix or the original parent
suffix. A simple cycle of length at least three never uses the reverse of
one of its darts. All root offsets use the original cyclic permutation.
-/

public section

namespace LinePackings

theorem directed_cycle_dart_ne_symm {V : Type*} (G : SimpleGraph V) {L : ℕ}
    (hL : 3 ≤ L) (f : Fin L → G.Dart)
    (hhead : ∀ i, (f i).snd = (f (finRotate L i)).fst)
    (hinj : Function.Injective (fun i => (f i).fst)) (i j : Fin L) : f i ≠ (f j).symm := by
  intro h
  have hi : i = finRotate L j := hinj
    ((congrArg (fun e : G.Dart => e.fst) h).trans (hhead j))
  have hj : finRotate L i = j := hinj
    ((hhead i).symm.trans (congrArg (fun e : G.Dart => e.snd) h))
  have htwice : ((finRotate L)^2) j = j := by
    have h := (congrArg (finRotate L) hi).symm.trans hj
    simpa only [pow_succ',pow_one,pow_zero,Equiv.Perm.one_apply,Equiv.Perm.mul_apply] using h
  have hval := finRotate_pow_val j 2
  rw [htwice] at hval
  by_cases hsmall : j.val+2 < L
  · rw [Nat.mod_eq_of_lt hsmall] at hval
    omega
  · have hle : L ≤ j.val+2 := by omega
    have hrem : j.val+2-L < L := by have := j.isLt; omega
    rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt hrem] at hval
    omega

theorem cyclicIndexDistance_rotate_back {m : ℕ} (root : Fin m) (t : ℕ)
    (ht0 : 0 < t) (ht : t ≤ m) :
    cyclicIndexDistance (((finRotate m)^t) root) root = m-t := by
  by_cases heq : t = m
  · rw [heq,finRotate_pow_period,cyclicIndexDistance_self,Nat.sub_self]
  · have hlt : t < m := by omega
    have hforward := cyclicIndexDistance_rotate_pow root t hlt
    have hne : root ≠ ((finRotate m)^t) root := by
      intro h
      rw [← h,cyclicIndexDistance_self] at hforward
      omega
    have hsum := cyclicIndexDistance_add_reverse root (((finRotate m)^t) root) hne
    rw [hforward] at hsum
    omega

theorem cyclic_family_prefix_suffix_cases {α : Type*} {m n L R J : ℕ}
    (root : Fin m) (d : Fin n → α) (f : Fin L → α) (g : Fin m → α)
    (hR : R ≤ L) (hJ : J ≤ n) (hm : m = R+(n-J))
    (hprefix : ∀ k, ∀ hk : k < R, g (((finRotate m)^k) root) = f ⟨k,hk.trans_le hR⟩)
    (hsuffix : ∀ k, ∀ hk : k < n-J,
      g (((finRotate m)^(R+k)) root) = d ⟨J+k,by omega⟩) (i : Fin m) :
    (∃ k : Fin L, k.val < R ∧ g i = f k) ∨
      (∃ j : Fin n, J ≤ j.val ∧ g i = d j) := by
  let k := cyclicIndexDistance root i
  have hkm : k < m := cyclicIndexDistance_lt root i
  have hclock : ((finRotate m)^k) root = i := by
    rw [← finCycle_eq_finRotate_pow root ⟨k,hkm⟩]
    exact cyclicIndexDistance_spec root i
  by_cases hkr : k < R
  · exact Or.inl ⟨⟨k,hkr.trans_le hR⟩,hkr,hclock ▸ hprefix k hkr⟩
  · have htail : k-R < n-J := by omega
    have hsum : R+(k-R) = k := by omega
    have h := hsuffix (k-R) htail
    rw [hsum,hclock] at h
    exact Or.inr ⟨⟨J+(k-R),by omega⟩,(by change J ≤ J+(k-R); omega),h⟩

end LinePackings
