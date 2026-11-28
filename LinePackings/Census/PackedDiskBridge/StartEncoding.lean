module

public import LinePackings.Census.PackedDiskBridge.FreshEncoding
public import LinePackings.Census.PackedDiskBridge.RowsInitial

/-! # Starting the first edge of a packed disk region

The region record supplies both disk names of the first edge. The parameter
table projects these names to the signed graph. The path starts with these
two vertices, both seen masks are installed, and the fresh run is empty.
-/

public section

namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

/-- Read one five-bit disk label below the marker fields of a region. -/
theorem region_label (vs : List ℕ) (hn : vs.length ≤ 24) (hv : ∀ v ∈ vs, v < 32)
    (i : ℕ) (hi : i < 24) : (region vs >>> (5+5*i)) &&& 31 = vs.getD i 0 := by
  rw [← packWord_digit vs hv i, ← (region_fields vs hn hv).2.1, Nat.shiftRight_add]
  apply Nat.eq_of_testBit_eq
  intro j
  have hm : M120 = 2^120-1 := by decide +kernel
  by_cases hj : j < 5
  · have hpos : 5*i+j < 120 := by omega
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, show (31:ℕ) = 2^5-1 by decide,
      hm, Nat.testBit_two_pow_sub_one, hj, hpos, decide_true, Bool.and_true]
  · simp only [Nat.testBit_and, show (31:ℕ) = 2^5-1 by decide, Nat.testBit_two_pow_sub_one,
      hj, decide_false, Bool.and_false]

private theorem region_first_pair {a b : ℕ} {vs : List ℕ} (hn : (a::b::vs).length ≤ 24)
    (hv : ∀ v ∈ a::b::vs, v < 32) : (region (a::b::vs) >>> 5) &&& 1023 = packWord [a,b] := by
  have h := congrArg (fun w => w &&& 1023) (region_fields _ hn hv).2.1
  rw [Nat.and_assoc, show M120 &&& 1023 = 1023 by decide +kernel] at h
  have he : packWord (a::b::vs) = packWord [a,b] + 1024 * packWord vs := by
    simp only [packWord, Nat.mul_zero, Nat.add_zero, Nat.mul_add]
    omega
  have small : packWord [a,b] < 1024 := by
    have ha := hv a List.mem_cons_self
    have hb := hv b (List.mem_cons_of_mem a List.mem_cons_self)
    simp only [packWord, Nat.mul_zero, Nat.add_zero]
    omega
  apply h.trans
  rw [show (1023:ℕ) = 2^10-1 by decide, Nat.and_two_pow_sub_one_eq_mod, he,
    show (2:ℕ)^10 = 1024 by decide]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

/-- Exact initial path and seen masks when a queued region is opened. -/
theorem PathEncoding.startR {N K a b : ℕ} {vs : List ℕ} (hn : (a::b::vs).length ≤ 24)
    (hv : ∀ v ∈ a::b::vs, v < 32) (P M V : ℕ) (rest : List ℕ) (nx : ℕ) (faces : List ℕ) :
    PathEncoding K (PackedDisk.startR (mkPar N K) P M V (region (a::b::vs)) rest nx faces
      (quotient K a) (quotient K b)) [a,b] [] := by
  refine ⟨region_first_pair hn hv,rfl,rfl,rfl,rfl,?_,?_⟩
  · change hot (quotient K a) ||| hot (quotient K b) = _
    simp only [pathMask, Nat.or_zero]
  · let A := quotient K a
    let B := quotient K b
    change (hot (A+K) ||| (hot A &&& ((1 <<< K)-1))) |||
      (hot (B+K) ||| (hot B &&& ((1 <<< K)-1))) = liftMask K A ||| (liftMask K B ||| 0)
    rw [hot_and_low,hot_and_low,Nat.or_zero]
    rfl

/-- The actual region dispatcher obtains both projected endpoints from its tables. -/
theorem start_region_eq {N K a b : ℕ} {vs : List ℕ} (hk : 3 ≤ K) (hK : K ≤ 12)
    (hn : (a::b::vs).length ≤ 24) (hv : ∀ v ∈ a::b::vs, v < 24)
    (P M V : ℕ) (rest : List ℕ) (nx : ℕ) (faces : List ℕ) :
    PackedDisk.start (mkPar N K) P M V (region (a::b::vs)::rest) nx faces =
      PackedDisk.startR (mkPar N K) P M V (region (a::b::vs)) rest nx faces
        (quotient K a) (quotient K b) := by
  let f := a::b::vs
  have labels v (h : v ∈ f) : v < 32 := Nat.lt_trans (hv _ h) (by decide)
  have h0 : (region f >>> 5) &&& 31 = a := region_label f hn labels 0 (by decide)
  have h1 : (region f >>> 10) &&& 31 = b := region_label f hn labels 1 (by decide)
  have ha := (mkPar_label N hk hK (hv _ List.mem_cons_self)).1
  have hb := (mkPar_label N hk hK (hv _ (List.mem_cons_of_mem a List.mem_cons_self))).1
  change PackedDisk.startR (mkPar N K) P M V (region f) rest nx faces
    (((mkPar N K).qt >>> (5*((region f >>> 5) &&& 31))) &&& 31)
    (((mkPar N K).qt >>> (5*((region f >>> 10) &&& 31))) &&& 31) = _
  rw [h0,h1,ha,hb]

theorem PathEncoding.start {N K a b : ℕ} {vs : List ℕ} (hk : 3 ≤ K) (hK : K ≤ 12)
    (hn : (a::b::vs).length ≤ 24) (hv : ∀ v ∈ a::b::vs, v < 24)
    (P M V : ℕ) (rest : List ℕ) (nx : ℕ) (faces : List ℕ) :
    PathEncoding K (PackedDisk.start (mkPar N K) P M V (region (a::b::vs)::rest) nx faces)
      [a,b] [] := by
  rw [start_region_eq hk hK hn hv]
  exact PathEncoding.startR hn (fun v h => Nat.lt_trans (hv v h) (by decide)) P M V rest nx faces

/-- The cycle seed opens its first disk on the edge with labels zero and one. -/
theorem PathEncoding.root (N : ℕ) {K : ℕ} (hk : 3 ≤ K) (hK : K ≤ 12) :
    PathEncoding K (PackedDisk.root (mkPar N K)) [0,1] [] := by
  let vs := (List.range (2*K)).drop 2
  have pair : (List.range (2*K)).take 2 = [0,1] := by
    rw [List.take_range, Nat.min_eq_left (by omega)]
    rfl
  have init : 0::1::vs = List.range (2*K) :=
    (congrArg (· ++ vs) pair.symm).trans (List.take_append_drop ..)
  change PathEncoding K (PackedDisk.start (mkPar N K) _ _ _
    [2*K+32*rootWalk (2*K)] (2*K) []) [0,1] []
  rw [rootWalk_region, ← init]
  apply PathEncoding.start hk hK
  · rw [init,List.length_range]
    omega
  · intro v hv
    rw [init] at hv
    exact Nat.lt_of_lt_of_le (List.mem_range.mp hv) (by omega)

end LinePackings.Census.PackedDiskBridge
