module

public import LinePackings.Census.PackedDiskBridge.Regions
import LinePackings.Census.PackedDiskBridge.Rows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise

/-! # Reading all positions of a boundary in parallel

Each boundary position has a 32-bit field with one bit marking its
vertex. Intersecting with the repeated vertex mask and adding 2²⁴−1
sets bit 24 exactly at the positions hit. Multiplication by C31
collects these flags in the consecutive bits starting at bit 713.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge

open PackedDisk
open PackedDisk.Lanes (packWith)

private abbrev word32 (f : Fin 24 → ℕ) := packWith 32 24 f

private theorem pack_sum (w n : ℕ) (f : Fin n → ℕ) :
    packWith w n f = ∑ i, 2^(w*i.val)*f i := by
  induction n with
  | zero => simp [packWith]
  | succ n ih =>
    rw [packWith, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero,Nat.mul_zero,pow_zero,one_mul,Fin.val_succ,Nat.mul_succ,
      pow_add,Nat.mul_comm (2^(w*_)) (2^w),Nat.mul_assoc,← Finset.mul_sum]
    exact Nat.add_comm _ _

private def bandBase (i : Fin 24) := 2^(32*i.val)*C31
private def loBand (i : Fin 24) := bandBase i % 2^713
private def hiBand (i : Fin 24) := bandBase i / 2^737

private theorem slice_middle {l m h b w : ℕ} (hl : l < 2^b) (hm : m < 2^w) :
    ((l + 2^b*(m + 2^w*h)) >>> b) &&& (2^w-1) = m := by
  rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hl,
    Nat.zero_add,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]

/-- In the window [713,737), multiplier row i has just its i-th bit.
Even using all 24 rows at once causes no carry into this window. -/
private theorem collect_flags (f : Fin 24 → Bool) :
    ((word32 (fun i => (f i).toNat) * C31) >>> 713) &&& 0xffffff =
      packWith 1 24 (fun i => (f i).toNat) := by
  have bands : ∀ i : Fin 24, bandBase i =
      loBand i + 2^713*(2^i.val + 2^24*hiBand i) := by decide +kernel
  have lowCap : (∑ i : Fin 24, loBand i) < 2^713 := by decide +kernel
  have midCap : (∑ i : Fin 24, 2^i.val) < 2^24 := by decide +kernel
  let scale (g : Fin 24 → ℕ) := ∑ i, g i * (f i).toNat
  have bound (g : Fin 24 → ℕ) : scale g ≤ ∑ i, g i :=
    Finset.sum_le_sum fun i _ => by cases f i <;> simp
  have low := (bound loBand).trans_lt lowCap
  have mid := (bound fun i => 2^i.val).trans_lt midCap
  have split : word32 (fun i => (f i).toNat) * C31 = scale loBand +
      2^713 * (scale (fun i => 2^i.val) + 2^24 * scale hiBand) := by
    rw [word32,pack_sum,Finset.sum_mul]
    calc
      _ = ∑ i : Fin 24, (loBand i + 2^713*(2^i.val + 2^24*hiBand i))*(f i).toNat := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← bands i,bandBase]
        ac_rfl
      _ = _ := by
        simp only [scale,Nat.add_mul,Nat.mul_assoc,Nat.mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [split,show 0xffffff = 2^24-1 by decide,slice_middle low mid,pack_sum]
  simp only [scale,Nat.one_mul]

private theorem header_eq : ONEP = word32 (fun _ => 1) := by decide +kernel

private theorem broadcast_eq (s : ℕ) : s * ONEP = word32 (fun _ => s) := by
  rw [header_eq,Lanes.mul_packWith]
  simp only [Nat.mul_one]

private theorem select_headers (a : ℕ) :
    a &&& ONEP = word32 (fun i => (a.testBit (32*i.val)).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k/32
  let b := k%32
  have hb : b < 32 := Nat.mod_lt _ (by decide)
  have hk : k = 32*i+b := (Nat.div_add_mod k 32).symm
  have small (j : Fin 24) : (a.testBit (32*j.val)).toNat < 2^32 := by
    cases a.testBit (32*j.val) <;> decide
  rw [hk,Nat.testBit_and,header_eq,Lanes.testBit_packWith _ (fun _ => by decide) i b hb,
    Lanes.testBit_packWith _ small i b hb]
  have hone : (1 : ℕ).testBit b = decide (b=0) := Bool.eq_iff_iff.mpr
    (by rw [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq])
  by_cases hi : i < 24
  · simp only [hi,dite_true,hone,Nat.testBit_bool_toNat]
    by_cases hz : b=0 <;> simp [hz]
  · simp only [hi,dite_false,Bool.and_false]

private def digit (d : ℕ → ℕ) (b : List ℕ) (i : ℕ) := ((b[i]?).map d).getD 0

private theorem padded_fields (w : ℕ) (d : ℕ → ℕ) (n : ℕ) (b : List ℕ) (h : b.length ≤ n) :
    fields w d b = packWith w n (fun i => digit d b i.val) := by
  induction n generalizing b with
  | zero =>
    have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    subst b
    rfl
  | succ n ih =>
    cases b with
    | nil =>
      have zero := ih [] (Nat.zero_le _)
      simpa [packWith,digit,fields] using zero.symm
    | cons v vs =>
      have ht : vs.length ≤ n := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using h
      rw [fields,ih vs ht,packWith]
      simp only [digit,Fin.val_zero,Fin.val_succ,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Option.map_some,Option.getD_some,Nat.add_comm (d v)]

private theorem and_words (a b : Fin 24 → ℕ) (ha : ∀ i, a i < 2^32) (hb : ∀ i, b i < 2^32) :
    word32 a &&& word32 b = word32 (fun i => a i &&& b i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← Nat.div_add_mod k 32,Nat.testBit_and,Lanes.testBit_packWith _ ha _ _ (Nat.mod_lt _ (by decide)),
    Lanes.testBit_packWith _ hb _ _ (Nat.mod_lt _ (by decide)),
    Lanes.testBit_packWith _ (fun i => Nat.lt_of_le_of_lt Nat.and_le_right (hb i)) _ _ (Nat.mod_lt _ (by decide))]
  split <;> simp only [Nat.testBit_and,Bool.and_self]

private def flag (boundary : List ℕ) (S i : ℕ) : Bool :=
  if hi : i < boundary.length then S.testBit boundary[i] else false

private theorem hit_word {boundary : List ℕ} {S : ℕ} (hL : boundary.length ≤ 24)
    (hV : ∀ v ∈ boundary, v < 24) (hS : S < 2^24) :
    hit (markers boundary) S = packWith 1 24 (fun i => (flag boundary S i.val).toNat) := by
  let f (i : Fin 24) := digit hot boundary i.val
  have small i : f i < 2^32 := by
    unfold f digit
    cases h : boundary[i.val]? with
    | none => decide
    | some v =>
      have hv := hV v (List.mem_of_getElem? h)
      simp only [Option.map_some,Option.getD_some,hot,Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  let g (i : Fin 24) := (f i &&& S) + 0xffffff
  have gsmall i : g i < 2^25 := by
    have hu : (f i &&& S) < 2^24 := Nat.lt_of_le_of_lt Nat.and_le_right hS
    dsimp only [g]
    omega
  have carry (i : Fin 24) : (g i).testBit 24 = flag boundary S i.val := by
    apply Bool.eq_iff_iff.mpr
    rw [low_carry (gsmall i)]
    unfold flag g f digit
    by_cases hi : i.val < boundary.length
    · rw [dite_eq_left hi,List.getElem?_eq_getElem hi]
      simp only [Option.map_some,Option.getD_some,hot,Nat.one_shiftLeft,Nat.two_pow_and]
      have hp := Nat.two_pow_pos boundary[i.val]
      cases S.testBit boundary[i.val] <;> simp
      omega
    · rw [dite_eq_right hi,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      simp only [Option.map_none,Option.getD_none,Nat.zero_and,Nat.zero_add,Bool.false_eq_true,iff_false]
      decide
  have broadcastSmall : S < 2^32 := Nat.lt_trans hS (by decide)
  have masked : markers boundary &&& (S*ONEP) = word32 (fun i => f i &&& S) := by
    rw [markers,padded_fields 32 hot 24 boundary hL,broadcast_eq,and_words _ _ small (fun _ => broadcastSmall)]
  have allOnes : FFP = word32 (fun _ => 0xffffff) := by decide +kernel
  change ((((((markers boundary &&& (S*ONEP)) + FFP) >>> 24) &&& ONEP) * C31) >>> 713) &&& 0xffffff = _
  rw [masked,allOnes,Lanes.packWith_add]
  change (((((word32 g >>> 24) &&& ONEP) * C31) >>> 713) &&& 0xffffff) = _
  rw [select_headers,collect_flags]
  congr 1
  funext i
  apply congrArg Bool.toNat
  rw [Nat.testBit_shiftRight,Nat.add_comm 24 (32*i.val),
    Lanes.testBit_packWith _ (fun j => Nat.lt_trans (gsmall j) (by decide)) i.val 24 (by decide),
    dite_eq_left i.isLt]
  exact carry i

/-- The bit for each visited boundary position records membership of its
vertex in the mask. All positions beyond the end of the list have bit zero. -/
theorem hit_markers_testBit {boundary : List ℕ} {S : ℕ} (hL : boundary.length ≤ 24)
    (hV : ∀ v ∈ boundary, v < 24) (hS : S < 2^24) (j : ℕ) :
    (hit (markers boundary) S).testBit j =
      if hj : j < boundary.length then S.testBit boundary[j] else false := by
  rw [hit_word hL hV hS]
  have small (i : Fin 24) : (flag boundary S i.val).toNat < 2^1 := by cases flag boundary S i.val <;> decide
  have h := Lanes.testBit_packWith _ small j 0 (by decide : 0<1)
  simp only [Nat.one_mul,Nat.add_zero,Nat.testBit_bool_toNat,decide_true,Bool.true_and] at h
  rw [h]
  by_cases hj : j < 24
  · rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj,dite_eq_right (show ¬j < boundary.length by omega)]

theorem hit_markers_lt {boundary : List ℕ} {S : ℕ} (hL : boundary.length ≤ 24)
    (hV : ∀ v ∈ boundary, v < 24) (hS : S < 2^24) :
    hit (markers boundary) S < 2^boundary.length := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [hit_markers_testBit hL hV hS,dite_eq_right (Nat.not_lt.mpr hj)]

end LinePackings.Census.PackedDiskBridge
