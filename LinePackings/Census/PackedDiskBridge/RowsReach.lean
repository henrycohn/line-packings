module

public import LinePackings.Census.PackedDiskBridge.Rows
public import LinePackings.Census.PackedDiskBridge.Encoding
public import LinePackings.Census.LiftedPathMasks

/-! # Packed reachability and signed contact walks

The positive sheet occupies bits 0–11 and the negative sheet bits 16–27.
The seed used by the packed census contains its starting vertex and both
signed one-step neighborhoods. Each application of `reachStep` adds one
edge, with the old vertices retained to represent walks of at most the bound.
-/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge

open PackedDisk LiftedNeighborhoods

/-- Position in the two-sheet mask used by the packed disk search. -/
def sheetBit (v : Nat × Bool) := 16*v.2.toNat + v.1

private theorem neighbors_lt (a s b t : Nat) : neighbors a s b t < 4096 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 4095 < 4096)

private theorem hi_lt {s : Nat} (hs : s < 2^28) : s >>> 16 < 4096 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem step_lt {p m s : Nat} (hs : s < 2^28) : reachStep p m s < 2^28 := by
  apply Nat.or_lt_two_pow hs
  have hp := neighbors_lt p (s &&& 4095) m (s >>> 16)
  have hm := neighbors_lt m (s &&& 4095) p (s >>> 16)
  change neighbors p (s &&& 4095) m (s >>> 16) + (neighbors m (s &&& 4095) p (s >>> 16) <<< 16) < 2^28
  rw [Nat.shiftLeft_eq]
  omega

private theorem reach_lt {p m s : Nat} (hs : s < 2^28) (k : Nat) : reach p m s k < 2^28 := by
  induction k with
  | zero => exact hs
  | succ k ih => exact step_lt ih

private theorem low_testBit (s : Nat) {j : Nat} (hj : j < 12) :
    (s &&& 4095).testBit j = s.testBit j := by
  change (s &&& (2^12-1)).testBit j = _
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and]

/-- One step, decoded on both sheets, includes the old mask and all adjacent vertices. -/
theorem reachStep_testBit {p m s : Nat} (hs : s < 2^28) (v : Nat × Bool) (hv : v.1 < 12) :
    (reachStep p m s).testBit (sheetBit v) = true ↔ s.testBit (sheetBit v) ∨
      ∃ w : Nat × Bool, w.1 < 12 ∧ s.testBit (sheetBit w) ∧
        (if w.2 = v.2 then p else m).testBit (16*v.1+w.1) := by
  let lo := s &&& 4095
  let hi := s >>> 16
  have hl : lo < 4096 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hh : hi < 4096 := hi_lt hs
  let even := neighbors p lo m hi
  let odd := neighbors m lo p hi
  have h₀ : even < 2^16 := by have := neighbors_lt p lo m hi; omega
  change (s ||| (even + (odd <<< 16))).testBit (sheetBit v) = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.add_comm even, Nat.mul_comm odd,
    Nat.testBit_two_pow_mul_add _ h₀]
  apply or_congr_right
  obtain ⟨v, sign⟩ := v
  change v < 12 at hv
  have lo_bit {j : Nat} (hj : j < 12) : lo.testBit j = s.testBit (sheetBit (j,false)) := by
    simpa only [sheetBit, Bool.toNat_false, Nat.mul_zero, Nat.zero_add] using low_testBit s hj
  have hi_bit (j : Nat) : hi.testBit j = s.testBit (sheetBit (j,true)) := by
    simpa only [sheetBit, Bool.toNat_true, Nat.mul_one] using Nat.testBit_shiftRight s (i := 16) (j := j)
  cases sign with
  | false =>
    change (if 0+v < 16 then even.testBit (0+v) else odd.testBit ((0+v)-16)) = true ↔ _
    rw [Nat.zero_add, ite_eq_left (by omega : v < 16), neighbors_testBit hl hh hv]
    constructor
    · rintro ⟨j, hj, ⟨he, hbit⟩ | ⟨he, hbit⟩⟩
      · exact ⟨(j,false), hj, (lo_bit hj).symm.trans hbit, he⟩
      · exact ⟨(j,true), hj, (hi_bit j).symm.trans hbit, he⟩
    · rintro ⟨⟨j,t⟩,hj,hs',he⟩
      cases t
      · exact ⟨j,hj,Or.inl ⟨he,(lo_bit hj).trans hs'⟩⟩
      · exact ⟨j,hj,Or.inr ⟨he,(hi_bit j).trans hs'⟩⟩
  | true =>
    change (if 16+v < 16 then even.testBit (16+v) else odd.testBit ((16+v)-16)) = true ↔ _
    rw [ite_eq_right (by omega : ¬16+v < 16), Nat.add_sub_cancel_left, neighbors_testBit hl hh hv]
    constructor
    · rintro ⟨j, hj, ⟨he, hbit⟩ | ⟨he, hbit⟩⟩
      · exact ⟨(j,false), hj, (lo_bit hj).symm.trans hbit, he⟩
      · exact ⟨(j,true), hj, (hi_bit j).symm.trans hbit, he⟩
    · rintro ⟨⟨j,t⟩,hj,hs',he⟩
      cases t
      · exact ⟨j,hj,Or.inl ⟨he,(lo_bit hj).trans hs'⟩⟩
      · exact ⟨j,hj,Or.inr ⟨he,(hi_bit j).trans hs'⟩⟩

private theorem edgeMask_neighbor {edges : List SignedEdge} (u v : Nat × Bool)
    (hu : u.1 < 12) (hv : v.1 < 12) :
    (if u.2 = v.2 then edgeMask false edges else edgeMask true edges).testBit (16*v.1+u.1) = true ↔
      v ∈ liftNeighbors edges u := by
  rw [mem_liftNeighbors_iff]
  obtain ⟨u,s⟩ := u
  obtain ⟨v,t⟩ := v
  change u < 12 at hu
  change v < 12 at hv
  cases s <;> cases t <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
    edgeMask_testBit _ _ (by omega : v < 16) (by omega : u < 16)] <;>
    apply exists_congr <;> intro e <;> apply and_congr_right <;> intro _ <;>
    cases e.negative <;> simp only [Bool.false_xor, Bool.true_xor, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false,
      true_and, and_true] <;> grind

private theorem advance {edges : List SignedEdge} {s start d : Nat}
    (hs : s < 2^28)
    (modeled : ∀ v : Nat × Bool, v.1 < 12 → (s.testBit (sheetBit v) = true ↔
      Walk (closedAdj edges) 24 d start (liftIndex v))) (v : Nat × Bool) (hv : v.1 < 12) :
    (reachStep (edgeMask false edges) (edgeMask true edges) s).testBit (sheetBit v) = true ↔
      Walk (closedAdj edges) 24 (d+1) start (liftIndex v) := by
  rw [reachStep_testBit hs v hv]
  change _ ↔ ∃ z < 24, Walk (closedAdj edges) 24 d start z ∧ closedAdj edges z (liftIndex v)
  constructor
  · rintro (h | ⟨w,hw,hs',he⟩)
    · exact ⟨liftIndex v,liftIndex_lt.mpr hv,(modeled v hv).mp h,Or.inl rfl⟩
    · exact ⟨liftIndex w,liftIndex_lt.mpr hw,(modeled w hw).mp hs',Or.inr
        (by simpa only [indexLift_liftIndex] using (edgeMask_neighbor w v hw hv).mp he)⟩
  · rintro ⟨z,hz,hw,he⟩
    rcases he with he | he
    · exact Or.inl ((modeled v hv).mpr (he ▸ hw))
    · let w := indexLift z
      have hw' : w.1 < 12 := liftIndex_lt.mp (by simpa only [w,liftIndex_indexLift] using hz)
      refine Or.inr ⟨w,hw',(modeled w hw').mpr ?_,(edgeMask_neighbor w v hw' hv).mpr ?_⟩
      · simpa only [w,liftIndex_indexLift] using hw
      · simpa only [indexLift_liftIndex,w] using he

/-- The starting mask in `kidsF` includes the start and its one-edge neighbors. -/
def rowSeed (p m u : Nat) := ((1 <<< u) ||| row p u) ||| (row m u <<< 16)

private theorem row_lt (p u : Nat) : row p u < 4096 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 4095 < 4096)

private theorem seed_lt (p m : Nat) {u : Nat} (hu : u < 12) : rowSeed p m u < 2^28 := by
  apply Nat.or_lt_two_pow
  · apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_of_lt (by decide) (by omega)
    · have := row_lt p u
      omega
  · have := row_lt m u
    rw [Nat.shiftLeft_eq]
    omega

private theorem mask_symm (es : List SignedEdge) (t : Bool) {a b : Nat}
    (ha : a < 12) (hb : b < 12) :
    (edgeMask t es).testBit (16*a+b) = (edgeMask t es).testBit (16*b+a) := by
  apply Bool.eq_iff_iff.mpr
  rw [edgeMask_testBit _ _ (by omega : a < 16) (by omega : b < 16),
    edgeMask_testBit _ _ (by omega : b < 16) (by omega : a < 16)]
  grind

private theorem oneEdge {edges : List SignedEdge} {u : Nat} (hu : u < 12)
    (v : Nat × Bool) (hv : v.1 < 12) :
    (rowSeed (edgeMask false edges) (edgeMask true edges) u).testBit (sheetBit v) = true ↔
      Walk (closedAdj edges) 24 1 (liftIndex (u,false)) (liftIndex v) := by
  have hstart : liftIndex (u,false) < 24 := (liftIndex_lt (v := (u,false)) (order := 12)).mpr hu
  rw [walk_one hstart]
  simp only [closedAdj, liftIndex_eq_iff, indexLift_liftIndex,
    ← edgeMask_neighbor (u,false) v hu hv, rowSeed, Nat.testBit_or, Bool.or_eq_true]
  rcases v with ⟨v,t⟩
  change v < 12 at hv
  cases t with
  | false =>
    simp only [sheetBit, Bool.toNat_false, Nat.mul_zero, Nat.zero_add,
      Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, and_true, ite_true,
      show ¬16 ≤ v by omega, false_and, or_false, row_testBit hv, mask_symm _ _ hu hv]
    apply or_congr_left
    omega
  | true =>
    have hzero {p : Nat} : (row p u).testBit (16+v) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (row_lt p u) (Nat.pow_le_pow_of_le
        (by decide : 1 < 2) (by omega : 12 ≤ 16+v)))
    simp only [sheetBit, Bool.toNat_true, Nat.mul_one, Nat.testBit_shiftLeft,
      Bool.and_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq, hzero,
      Bool.false_eq_true, Prod.mk.injEq, and_false, false_or, or_false, ite_false,
      Nat.le_add_right, true_and, Nat.add_sub_cancel_left, row_testBit hv, mask_symm _ _ hu hv]
    simp only [show ¬(16+v ≥ u ∧ 16+v-u = 0) by omega, false_or]

/-- This is the exact signed bounded-walk test used for a new edge in the packed census.
The low sheet of the seed is positive. Its one-edge neighborhood accounts for the extra
step on the right-hand side. -/
theorem reach_rowSeed_eq_pathWithin {edges : List SignedEdge}
    (he : ∀ e ∈ edges, e.first < 12 ∧ e.second < 12)
    {u : Nat} (hu : u < 12) (k : Nat) (v : Nat × Bool) (hv : v.1 < 12) :
    (reach (edgeMask false edges) (edgeMask true edges)
      (rowSeed (edgeMask false edges) (edgeMask true edges) u) k).testBit (sheetBit v) =
      pathWithin edges (k+1) (u,false) v := by
  apply Bool.eq_iff_iff.mpr
  rw [pathWithin_iff_walk (order := 12) he _ hu hv]
  induction k generalizing v with
  | zero => exact oneEdge hu v hv
  | succ k ih => exact advance (reach_lt (seed_lt _ _ hu) k) ih v hv

end LinePackings.Census.PackedDiskBridge
