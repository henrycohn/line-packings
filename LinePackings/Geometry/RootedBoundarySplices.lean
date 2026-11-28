module

public import LinePackings.Geometry.Topology.CyclicCutWords

/-! # Literal rooted boundary words after one actual forward face cut

The parent word is a face prefix followed by an original boundary suffix.
The gap's old darts are the original intervening darts. Rooting the second
child at its retained original root enlarges precisely the face prefix.
The one-old-edge case changes neither the period nor the dart family.
-/

public section

namespace LinePackings

theorem cut_gap_original_prefix {α : Type*} {m n R J K l : ℕ}
    (root : Fin m) (d : Fin n → α) (g : Fin m → α)
    (hJK : J ≤ K) (hKn : K ≤ n)
    (hsuffix : ∀ k, ∀ hk : k < n-J,
      g (((finRotate m)^(R+k)) root) = d ⟨J+k,by omega⟩)
    (gap : Fin (K-J+l) → α)
    (hold : ∀ i, i.val < K-J → gap i = g (((finRotate m)^i.val) (((finRotate m)^R) root))) :
    ∀ i : Fin (K-J+l), ∀ hi : i.val < K-J, gap i = d ⟨J+i.val,by omega⟩ := by
  intro i hi
  have htail : i.val < n-J := by omega
  exact (hold i hi).trans ((congrArg g (finRotate_pow_add_apply root R i.val)).trans (hsuffix i.val htail))

theorem rooted_boundary_splice {α : Type*} {m n L R J K l m2 : ℕ}
    (root : Fin m) (d : Fin n → α) (f : Fin L → α) (g : Fin m → α)
    (hR0 : 0 < R) (hRL : R+l ≤ L) (hJK : J < K) (hKn : K ≤ n)
    (hm : m = R+(n-J)) (hm2 : m2 = R+(n-K))
    (hprefix : ∀ k, ∀ hk : k < R, g (((finRotate m)^k) root) = f ⟨k,by omega⟩)
    (hsuffix : ∀ k, ∀ hk : k < n-J, g (((finRotate m)^(R+k)) root) = d ⟨J+k,by omega⟩)
    (child : Fin (m2+l) → α)
    (hold : ∀ i, i.val < m2 → child i = g (((finRotate m)^i.val) (((finRotate m)^(R+(K-J))) root)))
    (hclose : ∀ i : Fin l, child ⟨m2+i.val,by omega⟩ = f ⟨R+i.val,by omega⟩)
    (newRoot : Fin (m2+l)) (hnewRoot : newRoot.val = n-K) :
    m2+l = R+l+(n-K) ∧
      (∀ k, ∀ hk : k < R+l, child (((finRotate (m2+l))^k) newRoot) = f ⟨k,hk.trans_le hRL⟩) ∧
      ∀ k, ∀ hk : k < n-K,
        child (((finRotate (m2+l))^(R+l+k)) newRoot) = d ⟨K+k,by omega⟩ := by
  have hsize : m2+l = R+l+(n-K) := by omega
  refine ⟨hsize,?_,?_⟩
  · intro k hk
    have hval : (((finRotate (m2+l))^k) newRoot).val = n-K+k := by
      rw [finRotate_pow_val,hnewRoot,Nat.mod_eq_of_lt (by omega : n-K+k < m2+l)]
    by_cases hkr : k < R
    · have hOld := hold (((finRotate (m2+l))^k) newRoot) (by rw [hval]; omega)
      rw [hval] at hOld
      have hclock : ((finRotate m)^(n-K+k)) (((finRotate m)^(R+(K-J))) root) =
          ((finRotate m)^k) root := by
        calc
          _ = ((finRotate m)^(R+(K-J)+(n-K+k))) root :=
            finRotate_pow_add_apply root (R+(K-J)) (n-K+k)
          _ = ((finRotate m)^(m+k)) root := congrArg (fun t : ℕ => ((finRotate m)^t) root) (by omega)
          _ = _ := by rw [← finRotate_pow_add_apply root m k,finRotate_pow_period]
      exact hOld.trans ((congrArg g hclock).trans (hprefix k hkr))
    · let i : Fin l := ⟨k-R,by omega⟩
      have hindex : ((finRotate (m2+l))^k) newRoot = (⟨m2+i.val,by omega⟩ : Fin (m2+l)) := by
        apply Fin.ext
        rw [hval]
        change n-K+k = m2+(k-R)
        omega
      rw [hindex,hclose]
      apply congrArg f
      apply Fin.ext
      change R+(k-R) = k
      omega
  · intro k hk
    have hval : (((finRotate (m2+l))^(R+l+k)) newRoot).val = k := by
      rw [finRotate_pow_val,hnewRoot]
      have hs : n-K+(R+l+k) = (m2+l)+k := by omega
      rw [hs,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : k < m2+l)]
    have hOld := hold (((finRotate (m2+l))^(R+l+k)) newRoot) (by rw [hval]; omega)
    rw [hval] at hOld
    have hclock : ((finRotate m)^k) (((finRotate m)^(R+(K-J))) root) =
        ((finRotate m)^(R+((K-J)+k))) root := by
      rw [finRotate_pow_add_apply]
      exact congrArg (fun t : ℕ => ((finRotate m)^t) root) (Nat.add_assoc _ _ _)
    have htail : (K-J)+k < n-J := by omega
    refine hOld.trans ((congrArg g hclock).trans ((hsuffix ((K-J)+k) htail).trans ?_))
    apply congrArg d
    apply Fin.ext
    change J+((K-J)+k) = K+k
    omega

theorem rooted_boundary_old_edge {α : Type*} {m n L R J : ℕ}
    (root : Fin m) (d : Fin n → α) (f : Fin L → α) (g : Fin m → α)
    (hR : R < L) (hJ : J < n) (hm : m = R+(n-J))
    (hprefix : ∀ k, ∀ hk : k < R, g (((finRotate m)^k) root) = f ⟨k,hk.trans hR⟩)
    (hsuffix : ∀ k, ∀ hk : k < n-J,
      g (((finRotate m)^(R+k)) root) = d ⟨J+k,by omega⟩)
    (hedge : f ⟨R,hR⟩ = d ⟨J,hJ⟩) :
    m = (R+1)+(n-(J+1)) ∧
      (∀ k, ∀ hk : k < R+1, g (((finRotate m)^k) root) = f ⟨k,by omega⟩) ∧
      ∀ k, ∀ hk : k < n-(J+1),
        g (((finRotate m)^(R+1+k)) root) = d ⟨J+1+k,by omega⟩ := by
  refine ⟨by omega,?_,?_⟩
  · intro k hk
    by_cases hkr : k < R
    · exact hprefix k hkr
    · have hkeq : k = R := by omega
      subst k
      have h := hsuffix 0 (by omega : 0 < n-J)
      simpa only [Nat.add_zero] using h.trans hedge.symm
  · intro k hk
    have h := hsuffix (k+1) (by omega : k+1 < n-J)
    have hleft : R+(k+1) = R+1+k := by omega
    have hright : J+(k+1) = J+1+k := by omega
    rw [hleft] at h
    exact h.trans (congrArg d (Fin.ext hright))

end LinePackings
