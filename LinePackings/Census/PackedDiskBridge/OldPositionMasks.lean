module

public import LinePackings.Census.PackedDiskBridge.OldPositions
public import LinePackings.Census.PackedDiskBridge.EdgeMasks
public import LinePackings.Census.PackedDiskBridge.FreshEncoding
import LinePackings.Census.PackedDiskBridge.PositionHit
import Mathlib.Data.Nat.Bitwise

/-! # The old boundary positions admitted by the packed path extension

A boundary vertex has two disk labels if it belongs to the cut cycle
and one otherwise. Expand the vertex masks in this labeling, then use
the position mask to read the tests at the actual vertex of the disk.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge

open PackedDisk

/-- The first K labels, their opposite lifts, and the remaining vertex
labels use the indicated three mask sources. -/
private def diskMask (K first opposite interior : ℕ) : ℕ :=
  let low := 2^K-1
  ((first &&& low) ||| ((interior >>> K) <<< (2*K))) ||| ((opposite &&& low) <<< K)

private theorem diskMask_bit (K first opposite interior v : ℕ) :
    (diskMask K first opposite interior).testBit v =
      if v < K then first.testBit v else
        if v < 2*K then opposite.testBit (v-K) else interior.testBit (v-K) := by
  simp only [diskMask,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  by_cases h : v < K
  · simp only [h,ite_true,decide_true,Bool.and_true,Nat.not_le.mpr h,decide_false,
      show ¬2*K ≤ v by omega,Bool.false_and,Bool.or_false]
  · by_cases h' : v < 2*K
    · simp only [h,h',ite_false,ite_true,decide_false,decide_true,Bool.and_false,Bool.false_or,
        Nat.not_le.mpr h',Bool.false_and,Nat.le_of_not_gt h,Bool.true_and,
        show v-K < K by omega,Bool.and_true]
    · simp only [h,h',ite_false,decide_false,Bool.and_false,Bool.false_or,Nat.le_of_not_gt h',
        decide_true,Bool.true_and,Nat.le_of_not_gt h,show ¬v-K < K by omega,Bool.or_false,
        show K+(v-2*K) = v-K by omega]

private theorem diskMask_lt {K last : ℕ} (hK : K ≤ 12) (first opposite : ℕ) (hl : last < 2^12) :
    diskMask K first opposite last < 2^24 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [diskMask_bit,ite_eq_right (show ¬i < K by omega),ite_eq_right (show ¬i<2*K by omega)]
  exact Nat.testBit_lt_two_pow (hl.trans_le (Nat.pow_le_pow_of_le (by decide) (by omega)))

private theorem repeatedTargets_bit (K s v : ℕ) :
    (diskMask K s s s).testBit v = s.testBit (quotient K v) := by
  rw [diskMask_bit,quotient]
  split <;> simp_all

/-- The packed walk mask tests exactly the sheet and quotient vertex of the disk label. -/
theorem blockedLifts_testBit (K br v : ℕ) (hv : quotient K v < 12) :
    (blockedLifts K (2^K-1) br).testBit v = br.testBit (sheetBit (quotient K v,sheet K v)) := by
  change (diskMask K br (br >>> 16) (br &&& 0xfff)).testBit v = _
  rw [diskMask_bit,quotient,sheet,sheetBit]
  by_cases hlo : v < K
  · simp only [hlo,ite_true,Nat.not_le.mpr hlo,false_and,decide_false,Bool.toNat_false,
      Nat.mul_zero,Nat.zero_add]
  · by_cases hhi : v < 2*K
    · simp only [hlo,hhi,ite_false,ite_true,Nat.le_of_not_gt hlo,and_self,decide_true,
        Bool.toNat_true,Nat.mul_one,Nat.testBit_shiftRight]
    · have hq : v-K < 12 := by simpa only [quotient,hlo,ite_false] using hv
      change (if v < K then _ else if v < 2*K then _ else (br &&& (2^12-1)).testBit (v-K)) = _
      simp only [hlo,hhi,ite_false,and_false,decide_false,Bool.toNat_false,Nat.mul_zero,
        Nat.zero_add,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hq,decide_true,Bool.and_true]

private theorem later_bit {j a n : ℕ} (hj : j<n) :
    ((1 <<< n) - (1 <<< a)).testBit j = decide (a ≤ j) := by
  rw [Nat.one_shiftLeft,Nat.one_shiftLeft]
  by_cases ha : a ≤ n
  · have hp := Nat.two_pow_pos a
    have hab := Nat.pow_le_pow_of_le (by decide : 1 < 2) ha
    have hd : 2^n-2^a = 2^n-((2^a-1)+1) := by omega
    rw [hd,Nat.testBit_two_pow_sub_succ (by omega),Nat.testBit_two_pow_sub_one]
    simp only [hj,decide_true,Bool.true_and]
    by_cases h : a ≤ j <;> simp [h,show (j<a) ↔ ¬a≤j by omega]
  · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_of_le (by decide) (Nat.le_of_not_ge ha))]
    simp only [Nat.zero_testBit,show ¬a≤j by omega,decide_false]

private theorem blockedTargets_lt (p : Par) (q : PS) : blockedTargets p q < 2^12 := by
  apply Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_)
  all_goals exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 4095 < 2^12)

/-- At a position of the boundary, the packed old-vertex mask gives the
four individual tests of the raw recursion. -/
theorem oldCandidateMask_testBit (p : Par) (q : PS) (boundary : List ℕ) (j : ℕ)
    (hK : p.K ≤ 12) (hLow : p.lowK = 2^p.K-1) (hH : q.H = markers boundary)
    (hL : q.L = boundary.length) (hsize : boundary.length ≤ 24)
    (hnames : ∀ v ∈ boundary, v < 24) (hseen : q.seenN < 2^24)
    (hj : j < boundary.length) (hv : quotient p.K boundary[j] < 12) :
    (oldCandidateMask p q).testBit j = true ↔
      q.lo < j ∧ q.seenN.testBit boundary[j] = false ∧
      (blockedTargets p q).testBit (quotient p.K boundary[j]) = false ∧
      (blockedByWalk p q).testBit (sheetBit (quotient p.K boundary[j],sheet p.K boundary[j])) = false := by
  let base := blockedTargets p q
  let br := blockedByWalk p q
  let targets := diskMask p.K base base base
  let walks := blockedLifts p.K (2^p.K-1) br
  let rawTargets low := ((base &&& low) ||| ((base >>> p.K) <<< (2*p.K))) ||| ((base &&& low) <<< p.K)
  have hw : walks < 2^24 := diskMask_lt hK br (br >>> 16)
    (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 4095 < 2^12))
  have ht : q.seenN ||| targets < 2^24 := Nat.or_lt_two_pow hseen (diskMask_lt hK base base (blockedTargets_lt p q))
  have mask : oldCandidateMask p q = (((1 <<< boundary.length) - (1 <<< (q.lo+1))) &&&
      (0xffffff ^^^ hit (markers boundary) (q.seenN ||| targets))) &&&
      (0xffffff ^^^ hit (markers boundary) walks) := by
    change (((1 <<< q.L)-(1 <<< (q.lo+1))) &&& (0xffffff ^^^ hit q.H (q.seenN ||| rawTargets p.lowK))) &&&
      (0xffffff ^^^ hit q.H (blockedLifts p.K p.lowK br)) = _
    rw [hH,hL,hLow]
    rfl
  have baseBit : targets.testBit boundary[j] = base.testBit (quotient p.K boundary[j]) := repeatedTargets_bit ..
  have brBit : walks.testBit boundary[j] = br.testBit (sheetBit (quotient p.K boundary[j],sheet p.K boundary[j])) :=
    blockedLifts_testBit _ _ _ hv
  rw [mask,Nat.testBit_and,Nat.testBit_and,later_bit hj,Nat.testBit_xor,Nat.testBit_xor,
    hit_markers_testBit hsize hnames ht j,hit_markers_testBit hsize hnames hw j,dite_eq_left hj,
    dite_eq_left hj,Nat.testBit_or,baseBit,brBit]
  have hj24 : j < 24 := lt_of_lt_of_le hj hsize
  rw [show 0xffffff = 2^24-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true hj24]
  simp only [Bool.true_xor,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_true_eq,
    Nat.succ_le_iff]
  tauto

private theorem liftMask_bit (K w v : ℕ) :
    (liftMask K w).testBit v = true ↔ w = quotient K v := by
  rw [liftMask,Nat.testBit_or,Bool.or_eq_true]
  by_cases hw : w < K <;> by_cases hv : v < K <;>
    simp only [hw,hv,hot,quotient,ite_true,ite_false,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq,Nat.zero_testBit,Bool.false_eq_true,or_false] <;> omega

/-- Seeing a disk label is equivalent to having used its projective vertex. -/
theorem PathEncoding.seenNames_testBit {K q path fresh} (h : PathEncoding K q path fresh) (v : ℕ) :
    q.seenN.testBit v = true ↔ quotient K v ∈ path.map (quotient K) := by
  rw [h.seenNames,pathMask_testBit,List.mem_map]
  simp only [liftMask_bit]

theorem PathEncoding.seenNames_lt {K q path fresh} (h : PathEncoding K q path fresh)
    (hK : K ≤ 12) (hv : ∀ v ∈ path, quotient K v < 12) : q.seenN < 2^24 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨v,hmem,eq⟩ := List.mem_map.mp ((h.seenNames_testBit _).mp bad)
  have small := hv v hmem
  rw [show quotient K i = i-K by rw [quotient,ite_eq_right (by omega : ¬i<K)]] at eq
  omega

/-- Qualification of an old path visit using the raw unseen list and
the edge and walk clearance of the proposed destination. -/
theorem oldCandidateMask_of_path {N K : ℕ} {q : PS} {boundary path fresh : List ℕ} {j : ℕ}
    (enc : PathEncoding K q path fresh) (hK : K ≤ 12)
    (hH : q.H = markers boundary) (hL : q.L = boundary.length)
    (hsize : boundary.length ≤ 24) (hnames : ∀ v ∈ boundary, v < 24)
    (hpath : ∀ v ∈ path, quotient K v < 12) (hj : j < boundary.length)
    (hv : quotient K boundary[j] < 12) (hlater : q.lo < j)
    (hunseen : quotient K boundary[j] ∉ path.map (quotient K))
    (hbase : (blockedTargets (mkPar N K) q).testBit (quotient K boundary[j]) = false)
    (hwalk : (blockedByWalk (mkPar N K) q).testBit (sheetBit (quotient K boundary[j],sheet K boundary[j])) = false) :
    (oldCandidateMask (mkPar N K) q).testBit j = true := by
  apply (oldCandidateMask_testBit (mkPar N K) q boundary j hK (by change (1 <<< K)-1 = 2^K-1; rw [Nat.one_shiftLeft])
    hH hL hsize hnames (enc.seenNames_lt hK hpath) hj hv).mpr
  exact ⟨hlater,Bool.eq_false_iff.mpr (fun seen => hunseen ((enc.seenNames_testBit _).mp seen)),hbase,hwalk⟩

end LinePackings.Census.PackedDiskBridge
