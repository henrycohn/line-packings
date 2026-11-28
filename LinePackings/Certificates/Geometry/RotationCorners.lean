module

public import LinePackings.Census.PackedDisk.Statement
public import LinePackings.Census.PackedDiskBridge.Encoding
public import LinePackings.Certificates.Map.Sound

/-! # Reading the rotations certified at a disk leaf

A checked leaf identifies each corner by its incoming or outgoing dart. The
choice is reversed on the opposite sheet, and can be reversed globally.
The mask accounts for all darts, while the five-bit fields give their actual
successors. Both are read from the very same catalogue entry.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk

/-- Code of the projected dart from lift `a` towards lift `b`. -/
def dartBetween (a b : ℕ) : ℕ := 24 * (a / 2) + (b ^^^ (a % 2))

private theorem exchanged (a b p : ℕ) : (b ^^^ p) ^^^ (a ^^^ b) = a ^^^ p := by
  calc
    _ = (b ^^^ b) ^^^ (a ^^^ p) := by ac_rfl
    _ = _ := by simp

private theorem exchanged_zero (a b : ℕ) : b ^^^ (a ^^^ b) = a := by
  simpa only [Nat.xor_zero] using exchanged a b 0

/-- For the reference orientation at a given lift, the outgoing neighbour
precedes the incoming neighbour. On the other sheet their order switches. -/
theorem cE_eq_dartBetween {o : ℕ} (ho : o ≤ 1) (a b c : ℕ) :
    cE o a b c = if b % 2 = o then dartBetween b c else dartBetween b a := by
  change 24 * (b >>> 1) + ((c ^^^ (b &&& 1)) ^^^ (((b &&& 1) ^^^ o) * (a ^^^ c))) = _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.pow_one]
  have ho' : o = 0 ∨ o = 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one b with hs | hs <;> rcases ho' with rfl | rfl <;>
    simp [dartBetween,hs,exchanged,exchanged_zero]

theorem cB_eq_neighbor {o : ℕ} (ho : o ≤ 1) (a b c : ℕ) :
    cB o a b c = (if b % 2 = o then a else c) ^^^ (b % 2) := by
  change ((a ^^^ (b &&& 1)) ^^^ (((b &&& 1) ^^^ o) * (a ^^^ c))) = _
  rw [Nat.and_one_is_mod,Nat.xor_comm a c]
  have ho' : o = 0 ∨ o = 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one b with hs | hs <;> rcases ho' with rfl | rfl <;>
    simp [hs,exchanged,exchanged_zero]

private theorem five_bits_below_mask {d : ℕ} (hd : d < 288) (t : ℕ) :
    ((t &&& ((1 <<< 1440)-1)) >>> (5*d)) &&& 31 = (t >>> (5*d)) &&& 31 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (((t &&& ((1 <<< 1440)-1)) >>> (5*d)) &&& (2^5-1)).testBit i =
    ((t >>> (5*d)) &&& (2^5-1)).testBit i
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 5
  · simp [hi,show 5*d+i < 1440 by omega]
  · simp [hi]

set_option exponentiation.threshold 512 in
/-- The mask and successor array decoded with the map-rule API. `j` is a
projected dart, hence its range also rules out overflow in the successor array. -/
theorem LeafIsoAt.exists_rotation {tab : List ℕ} {K : ℕ} {l : PS} {idx : ℕ}
    (h : LeafIsoAt tab K l idx) :
    ∃ o LT : ℕ, o ≤ 1 ∧
      LinePackings.Certificates.Map.nv (entry tab idx) = l.nx-K ∧
      ((LT >>> (5*K)) &&& ((1 <<< (5*K))-1)) =
        ((LT &&& ((1 <<< (5*K))-1)) ^^^ (((1 <<< (5*K))-1)/31)) ∧
      imgSum K LT (l.nx-K) = (1 <<< (l.nx-K))-1 ∧
      (∀ j, LinePackings.Certificates.Map.Dart (entry tab idx) j ↔ j ∈ (allSeq l.faces).map (cornerE o LT)) ∧
      ((allSeq l.faces).map (cornerE o LT)).Nodup ∧
      ∀ c ∈ allSeq l.faces, LinePackings.Certificates.Map.nxt (entry tab idx) (cornerE o LT c) =
        24 * (cornerE o LT c / 24) + cornerB o LT c := by
  obtain ⟨o,LT,ho,hn,hb,hp,hs,hu,hm⟩ := h
  have darts (j : ℕ) : LinePackings.Certificates.Map.Dart (entry tab idx) j ↔ j ∈ (allSeq l.faces).map (cornerE o LT) := by
    rw [← LinePackings.Certificates.Map.dmask_testBit,← hm]
    have mask (x w : ℕ) : (x &&& ((1 <<< w)-1)) = x % 2^w := by
      rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
    exact (congrArg (fun x : ℕ => x.testBit j = true) (mask (entry tab idx >>> 1440) 288).symm).to_iff
  refine ⟨o,LT,ho,hn,hb,hp,darts,hu,fun c hc => ?_⟩
  have hd := (darts _).mpr (List.mem_map_of_mem hc)
  apply congrArg (24 * (cornerE o LT c / 24) + ·)
  exact (five_bits_below_mask (LinePackings.Certificates.Map.dart_iff.mp hd).1 _).symm.trans (hs c hc)

end LinePackings.Census.PackedDisk
