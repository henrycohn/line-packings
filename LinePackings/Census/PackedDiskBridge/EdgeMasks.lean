module

public import LinePackings.Census.PackedDiskBridge.RowsReach

/-! # Target masks for inserting an edge in an open face path -/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

/-- A previously adjacent target or one already at maximum degree. -/
def blockedTargets (p : Par) (q : PS) : Nat :=
  (row q.P q.u ||| row q.M q.u) ||| full q.V p.D

/-- Targets on either sheet which would close a shorter negative walk. -/
noncomputable def blockedByWalk (p : Par) (q : PS) : Nat :=
  let r := reach q.P q.M (rowSeed q.P q.M q.u) p.r1
  ((r >>> (16 * (1 - q.sa))) &&& 4095) ||| (((r >>> (16 * q.sa)) &&& 4095) <<< 16)

theorem blockedTargets_testBit (p : Par) (q : PS) {v : Nat} (hd : p.D ≤ 16) (hv : v < 12) :
    (blockedTargets p q).testBit v = true ↔
      q.P.testBit (16*q.u+v) ∨ q.M.testBit (16*q.u+v) ∨ p.D ≤ field 4 q.V v := by
  simp only [blockedTargets, Nat.testBit_or, Bool.or_eq_true, row_testBit hv, full_testBit hd hv, or_assoc]

/-- A raw nonedge with spare degree at its target survives this mask. -/
theorem blockedTargets_clear (p : Par) (q : PS) (es : List SignedEdge) {v : Nat}
    (hd : p.D ≤ 16) (hu : q.u < 12) (hv : v < 12)
    (hP : q.P = edgeMask false es) (hM : q.M = edgeMask true es)
    (hdeg : field 4 q.V v < p.D)
    (hnew : ∀ e ∈ es, orderedPair e.first e.second ≠ orderedPair q.u v) :
    (blockedTargets p q).testBit v = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have choices := (blockedTargets_testBit p q hd hv).mp bad
  rw [hP, hM, edgeMask_testBit _ _ (by omega) (by omega),
    edgeMask_testBit _ _ (by omega) (by omega)] at choices
  have disjoint (e : SignedEdge) (he : e ∈ es) :
      ¬ ((q.u = e.first ∧ v = e.second) ∨ (q.u = e.second ∧ v = e.first)) := by
    intro h
    apply hnew e he
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · simp only [ha, hb, orderedPair, Nat.min_comm, Nat.max_comm]
  rcases choices with ⟨e, he, _, hab⟩ | ⟨e, he, _, hab⟩ | h
  · exact disjoint e he hab
  · exact disjoint e he hab
  · exact (Nat.not_le_of_gt hdeg) h

private theorem low_lane (x y : Nat) {v : Nat} (hv : v < 12) :
    ((x &&& 4095) ||| ((y &&& 4095) <<< 16)).testBit v = x.testBit v := by
  change ((x &&& (2^12-1)) ||| ((y &&& (2^12-1)) <<< 16)).testBit v = _
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hv, decide_true,
    Bool.and_true, Nat.testBit_shiftLeft, show ¬16 ≤ v by omega, decide_false, Bool.false_and, Bool.or_false]

private theorem high_lane (x y : Nat) {v : Nat} (hv : v < 12) :
    ((x &&& 4095) ||| ((y &&& 4095) <<< 16)).testBit (16+v) = y.testBit v := by
  change ((x &&& (2^12-1)) ||| ((y &&& (2^12-1)) <<< 16)).testBit (16+v) = _
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, show ¬16+v < 12 by omega,
    decide_false, Bool.and_false, Nat.testBit_shiftLeft, Nat.le_add_right, decide_true, Bool.true_and,
    Nat.add_sub_cancel_left, hv, Bool.and_true, Bool.false_or]

private theorem swapped_reach_bit (r : Nat) (s t : Bool) {v : Nat} (hv : v < 12) :
    (((r >>> (16*(1-s.toNat))) &&& 4095) ||| (((r >>> (16*s.toNat)) &&& 4095) <<< 16)).testBit
      (sheetBit (v,t)) = r.testBit (sheetBit (v,!(s.xor t))) := by
  cases s <;> cases t <;> simp [sheetBit, low_lane _ _ hv, high_lane _ _ hv, Nat.testBit_shiftRight]

/-- Inserting the signed edge from sheet `s` to sheet `t` tests for an old walk
to the opposite sign. This is the same bounded walk used by `Census.addEdge`. -/
theorem blockedByWalk_testBit (p : Par) (q : PS) (es : List SignedEdge)
    (he : ∀ e ∈ es, e.first < 12 ∧ e.second < 12) (hu : q.u < 12)
    (hP : q.P = edgeMask false es) (hM : q.M = edgeMask true es)
    (s t : Bool) (hs : q.sa = s.toNat) {v : Nat} (hv : v < 12) :
    (blockedByWalk p q).testBit (sheetBit (v,t)) =
      pathWithin es (p.r1 + 1) (q.u,false) (v,!(s.xor t)) := by
  rw [blockedByWalk, hP, hM, hs, swapped_reach_bit _ s t hv]
  exact reach_rowSeed_eq_pathWithin he hu _ _ hv

end LinePackings.Census.PackedDiskBridge
