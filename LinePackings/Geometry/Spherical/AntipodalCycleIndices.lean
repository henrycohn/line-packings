module

public import LinePackings.Geometry.Spherical.AntipodalCycles
public import LinePackings.Geometry.Topology.CyclicIntervalTranslations

/-! # Both halves and both joins of the literal doubled walk

The half-turn formula holds at every cyclic index, including the closing
edge. It is rotation by the original path length, without a new cycle.
-/

public section

namespace LinePackings

theorem antipodalDoubleWalk_getVert_first {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    {i : ℕ} (hi : i ≤ p.length) : (antipodalDoubleWalk p).getVert i = p.getVert i := by
  unfold antipodalDoubleWalk
  rw [SimpleGraph.Walk.getVert_append',ite_eq_left hi]

theorem antipodalDoubleWalk_half_turn_mod {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (i : Fin (2*p.length)) :
    (antipodalDoubleWalk p).getVert ((i.val+p.length)%(2*p.length)) =
      liftedAntipode ((antipodalDoubleWalk p).getVert i.val) := by
  by_cases hi : i.val < p.length
  · rw [Nat.mod_eq_of_lt (by omega : i.val+p.length < 2*p.length)]
    exact antipodalDoubleWalk_half_turn p hi
  · have hj : i.val-p.length < p.length := by omega
    have he : i.val-p.length+p.length = i.val := by omega
    have hmod : (i.val+p.length)%(2*p.length) = i.val-p.length := by
      rw [show i.val+p.length = (i.val-p.length)+2*p.length by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : i.val-p.length < 2*p.length)]
    rw [hmod]
    have h := antipodalDoubleWalk_half_turn p hj
    rw [he] at h
    rw [h,liftedAntipode_involutive]

theorem antipodalDoubleWalk_half_turn_rotate {d N : ℕ} {X : Configuration d N}
    {u : LiftedVertex N} (p : (liftedContactGraph X).Walk u (liftedAntipode u))
    (i : Fin (2*p.length)) :
    (antipodalDoubleWalk p).getVert (((finRotate (2*p.length))^p.length) i).val =
      liftedAntipode ((antipodalDoubleWalk p).getVert i.val) := by
  rw [finRotate_pow_val]
  exact antipodalDoubleWalk_half_turn_mod p i

end LinePackings
