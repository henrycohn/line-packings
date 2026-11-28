module

public import LinePackings.Census.PackedDiskBridge.FreshBranch
public import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Factorization.Basic

/-! # Enumerating the allowed old boundary positions

The candidate mask has at most 24 bits. Each iteration selects the least
remaining bit with a de Bruijn lookup and subtracts it. Thus 24 iterations
visit every enabled position. Only the 32 possible isolated bits require
a numerical check.
-/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

private theorem isolate_lowest_bit (k m : ℕ) :
    let x := 2^(k+1)*m + 2^k
    x &&& (x ^^^ (x-1)) = 2^k := by
  dsimp only
  have hlo : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have hpos := Nat.two_pow_pos k
  have hp : 2^(k+1)*m + 2^k - 1 = 2^(k+1)*m + (2^k-1) := by omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [hp, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hlo,
    Nat.testBit_two_pow_mul_add _ (by omega : 2^k-1 < 2^(k+1))]
  by_cases hj : j < k+1
  · by_cases he : k = j <;> simp [hj, he, Nat.testBit_two_pow_sub_one]
  · have he : k ≠ j := by omega
    simp [hj, he]

/-- For a nonzero 32-bit mask the bit decoder returns the head of its
increasing list of set positions. Removing the bit gives exactly the tail. -/
theorem bitIndices_lowbit {mask : ℕ} (hn : mask ≠ 0) (hb : mask < 2^32) :
    mask.bitIndices = lowbit mask :: (mask - (1 <<< lowbit mask)).bitIndices := by
  obtain ⟨k, _, ⟨m, rfl⟩, hm⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hform : mask = 2^(k+1)*m + 2^k := by rw [hm, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  have hk : k < 32 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_left _ _).trans_lt (hform ▸ hb) : 2^k < 2^32)
  have table : ∀ j : Fin 32,
      (DBT >>> (5 * (((2^j.val * DB) &&& 0xFFFFFFFF) >>> 27))) &&& 31 = j.val := by decide +kernel
  have hlow : lowbit mask = k := by
    change (DBT >>> (5 * ((((mask &&& (mask ^^^ (mask-1))) * DB) &&& 0xFFFFFFFF) >>> 27))) &&& 31 = k
    rw [hform, isolate_lowest_bit]
    exact table ⟨k,hk⟩
  have hdrop : mask - 2^k = 2^k * (2*m) := by
    rw [hm,Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]
  rw [hlow, Nat.one_shiftLeft, hdrop, hm, Nat.bitIndices_two_pow_mul, Nat.bitIndices_two_pow_mul,
    Nat.bitIndices_two_mul_add_one, Nat.bitIndices_two_mul, List.map_cons, Nat.zero_add]

private theorem bitIndices_length_le {mask width : ℕ} (h : mask < 2^width) :
    mask.bitIndices.length ≤ width := by
  rw [← List.length_range (n := width)]
  apply Nat.bitIndices_nodup.length_le_of_subset
  intro j hj
  exact List.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.two_pow_le_of_mem_bitIndices hj).trans_lt h))

/-- The new edge to the old vertex at boundary position `j`. The extra
eleven-line check can suppress this child. -/
@[expose] noncomputable def oldAt (p : Par) (q : PS) (j : ℕ) (tail : List PS) : List PS :=
  candKid p q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.u q.sa q.lo q.fr q.frH
    q.frn q.kr q.nx q.seen q.seenN q.faces tail j ((q.B >>> (5*j)) &&& 31)

private noncomputable def oldLoop (p : Par) (q : PS) (tail : List PS) : ℕ → ℕ → List PS :=
  candLoop p q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.u q.sa q.lo q.fr q.frH
    q.frn q.kr q.nx q.seen q.seenN q.faces tail

private theorem oldAt_append (p : Par) (q : PS) (j : ℕ) (tail : List PS) :
    oldAt p q j tail = oldAt p q j [] ++ tail := by
  have prepend (b : Bool) (x : PS) :
      Bool.rec (motive := fun _ => List PS) tail (x::tail) b =
        Bool.rec (motive := fun _ => List PS) [] [x] b ++ tail := by cases b <;> rfl
  unfold oldAt candKid candKid2 candKid3
  exact prepend _ _

private theorem oldLoop_succ {mask : ℕ} (hm : mask ≠ 0) (p : Par) (q : PS)
    (tail : List PS) (fuel : ℕ) :
    oldLoop p q tail (fuel+1) mask = oldAt p q (lowbit mask)
      (oldLoop p q tail fuel (mask - (1 <<< lowbit mask))) := by
  change Bool.rec (motive := fun _ => List PS)
    (oldAt p q (lowbit mask) (oldLoop p q tail fuel (mask - (1 <<< lowbit mask))))
    tail (Nat.beq mask 0) = _
  rw [show Nat.beq mask 0 = false from beq_eq_false_iff_ne.mpr hm]

private theorem mem_oldLoop {p : Par} {q child : PS} {tail : List PS} {j : ℕ}
    (hchild : child ∈ oldAt p q j []) {fuel mask : ℕ} (hb : mask < 2^32)
    (hsize : mask.bitIndices.length ≤ fuel) (hj : j ∈ mask.bitIndices) :
    child ∈ oldLoop p q tail fuel mask := by
  induction fuel generalizing mask with
  | zero =>
    have hh := List.eq_nil_of_length_eq_zero (by omega : mask.bitIndices.length = 0)
    simp only [hh, List.not_mem_nil] at hj
  | succ n ih =>
    have h0 : mask ≠ 0 := by rintro rfl; simp at hj
    have h := bitIndices_lowbit h0 hb
    rw [oldLoop_succ h0, oldAt_append]
    rw [h, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact List.mem_append_left _ hchild
    · apply List.mem_append_right _ (ih ((Nat.sub_le ..).trans_lt hb) ?_ hj)
      rw [h, List.length_cons] at hsize
      omega

/-- Collect the disk labels obstructed by a short walk in the lift. The
low and high halves of `br` refer to the two sheets. -/
@[expose] def blockedLifts (K low br : ℕ) : ℕ :=
  ((br &&& low) ||| (((br &&& 0xFFF) >>> K) <<< (2*K))) ||| (((br >>> 16) &&& low) <<< K)

/-- The positions after the last boundary visit which pass the repeated
vertex, adjacency and degree checks. -/
@[expose] noncomputable def candidatePositions (p : Par) (q : PS) (base : ℕ) : ℕ :=
  let blocked := ((base &&& p.lowK) ||| ((base >>> p.K) <<< (2*p.K))) |||
    ((base &&& p.lowK) <<< p.K)
  ((1 <<< q.L) - (1 <<< (q.lo+1))) &&& (0xFFFFFF ^^^ hit q.H (q.seenN ||| blocked))

/-- The set bit selecting an actual old-position branch in the literal search. -/
theorem mem_kidsN2_of_old_bit (p : Par) (q child : PS) (base br j : ℕ)
    (hL : q.L ≤ 24) (hroom : q.plen < p.F) (hchild : child ∈ oldAt p q j [])
    (hbit : ((candidatePositions p q base) &&&
      (0xFFFFFF ^^^ hit q.H (blockedLifts p.K p.lowK br))).testBit j = true) :
    child ∈ kidsN2 p q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.u q.sa q.lo q.fr q.frH
      q.frn q.kr q.nx q.seen q.seenN q.faces base br := by
  let cand := candidatePositions p q base
  let mask := cand &&& (0xFFFFFF ^^^ hit q.H (blockedLifts p.K p.lowK br))
  have hc : cand ≠ 0 := by
    intro hz
    have h : mask.testBit j = true := hbit
    simp only [mask, hz, Nat.zero_and, Nat.zero_testBit, Bool.false_eq_true] at h
  have hw : mask < 2^24 := by
    apply Nat.lt_of_le_of_lt Nat.and_le_left
    apply Nat.lt_of_le_of_lt Nat.and_le_left
    have hlen := Nat.pow_le_pow_of_le (by decide : 1 < 2) hL
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
    have hpos := Nat.two_pow_pos (q.lo+1)
    omega
  have inPart (tail : List PS) :
      child ∈ candPart p q.P q.M q.V q.B q.H q.L q.rest q.path q.plen q.u q.sa q.lo
        q.fr q.frH q.frn q.kr q.nx q.seen q.seenN q.faces br tail cand := by
    unfold candPart
    rw [show Nat.beq cand 0 = false from beq_eq_false_iff_ne.mpr hc]
    exact mem_oldLoop (tail := tail) hchild (hw.trans (by decide : 2^24 < 2^32))
      (bitIndices_length_le hw) (Nat.mem_bitIndices.mpr hbit)
  unfold kidsN2
  rw [show Nat.beq q.plen p.F = false from beq_eq_false_iff_ne.mpr hroom.ne]
  cases Nat.ble 3 q.plen
  · exact mem_reuse_tail (inPart _)
  · exact mem_close_tail (mem_reuse_tail (inPart _))

/-- The candidate word used in `kidsF` with paths of the opposite sign. -/
@[expose] noncomputable def oldCandidateMask (p : Par) (q : PS) : ℕ :=
  let base := (row q.P q.u ||| row q.M q.u) ||| full q.V p.D
  let start := ((1 <<< q.u) ||| row q.P q.u) ||| (row q.M q.u <<< 16)
  let r := reach q.P q.M start p.r1
  let br := ((r >>> (16*(1-q.sa))) &&& 0xFFF) ||| (((r >>> (16*q.sa)) &&& 0xFFF) <<< 16)
  candidatePositions p q base &&& (0xFFFFFF ^^^ hit q.H (blockedLifts p.K p.lowK br))

theorem mem_kidsX_of_old_bit (p : Par) (q child : PS) (j : ℕ)
    (hL : q.L ≠ 0) (hwidth : q.L ≤ 24) (hdegree : ((q.V >>> (16*q.u)) &&& 15) < p.D)
    (hroom : q.plen < p.F) (hchild : child ∈ oldAt p q j [])
    (hbit : (oldCandidateMask p q).testBit j = true) : child ∈ kidsX p q := by
  obtain ⟨P,M,V,B,H,L,rest,path,l,u,sa,lo,fr,frH,frn,kr,nx,seen,seenN,faces⟩ := q
  have hstop : Nat.beq L 0 = false := beq_eq_false_iff_ne.mpr hL
  have hopen : Nat.beq (Nat.land (Nat.shiftRight V (Nat.mul 16 u)) 15) p.D = false :=
    beq_eq_false_iff_ne.mpr hdegree.ne
  simp only [kidsX, kidsF, hstop, hopen, kidsN]
  exact mem_kidsN2_of_old_bit _ _ _ _ _ j hwidth hroom hchild hbit

end LinePackings.Census.PackedDiskBridge
