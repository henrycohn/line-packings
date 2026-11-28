module

public import LinePackings.Geometry.Topology.CyclicCutWords
public import LinePackings.Geometry.Topology.CyclicPrefixArcs

/-! # Exact root-relative coordinates of a forward return cut

The old forward gap length and the new root offset are original cyclic
distances. The endpoint formula retains the natural closing clock before
casting to the original real circle period.
-/

public section

namespace LinePackings

theorem rooted_return_cyclic_distances {m R d : ℕ} (root : Fin m)
    (hR : 0 < R) (hd : 0 < d) (hbound : R+d ≤ m) :
    cyclicIndexDistance (((finRotate m)^R) root) (((finRotate m)^(R+d)) root) = d ∧
      cyclicIndexDistance (((finRotate m)^(R+d)) root) root = m-(R+d) := by
  constructor
  · rw [← finRotate_pow_add_apply root R d]
    exact cyclicIndexDistance_rotate_pow (((finRotate m)^R) root) d (by omega)
  · exact cyclicIndexDistance_rotate_back root (R+d) (by omega) hbound

theorem cyclicPrefixArc_one_nat {X : Type*} {L : ℕ}
    (F : AddCircle (L : ℝ) → X) (l : ℕ) (r : Fin L) :
    cyclicPrefixArc F l r 1 = F (((r.val+l : ℕ) : ℝ) : AddCircle (L : ℝ)) := by
  rw [cyclicPrefixArc_one,cyclicIntervalPoint_zero]
  apply congrArg F
  rw [Nat.cast_add,AddCircle.coe_add]
  exact add_comm _ _

theorem cyclicIntervalPoint_nat_mod {n : ℕ} (hn : 0 < n) (k : ℕ) :
    cyclicIntervalPoint (⟨k%n,Nat.mod_lt k hn⟩ : Fin n) 0 = ((k : ℝ) : AddCircle (n : ℝ)) := by
  rw [cyclicIntervalPoint_zero]
  exact addCircle_nat_mod k n

end LinePackings
