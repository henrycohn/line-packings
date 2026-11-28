module

public import Mathlib.Data.List.Basic

/-! # Natural-number rows for kernel evaluation

Small entries occupy consecutive 32-bit fields in a natural number. An entry
can grow arbitrarily large: on overflow the table switches to an ordinary
function. Reads and writes have the same semantics in both representations.
-/

@[expose] public section
namespace LinePackings.Census.PackedRows

def digit (bits i : ℕ) := (bits >>> (32*i)) % (2^32)

def putDigit (bits i n : ℕ) :=
  bits ^^^ (((digit bits i ^^^ n) % (2^32)) <<< (32*i))

theorem digit_put (bits i j n : ℕ) :
    digit (putDigit bits i n) j = if j = i then n % (2^32) else digit bits j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases he : j = i
  · subst j
    simp only [ite_true, digit, putDigit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.le_add_right, decide_true, Bool.true_and,
      Nat.add_sub_cancel_left]
    by_cases hk : k < 32 <;> simp [hk]
  · simp only [he, ite_false, digit, putDigit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_xor, Nat.testBit_shiftLeft]
    by_cases hk : k < 32
    · rcases Nat.lt_or_gt_of_ne he with hl | hl
      · have h : ¬ 32*i ≤ 32*j+k := by omega
        simp [h]
      · have h : ¬ 32*j+k-32*i < 32 := by omega
        simp [h]
    · simp [hk]

inductive Values where
  | packed (bits : ℕ)
  | wide (value : ℕ → ℕ)

structure Rows where
  size : ℕ
  values : Values

def Values.get (v : Values) (i : ℕ) : ℕ :=
  match v with
  | .packed bits => digit bits i
  | .wide f => f i

def Values.set (v : Values) (i n : ℕ) : Values :=
  match v with
  | .packed bits =>
    if n < 2^32 then .packed (putDigit bits i n)
    else .wide fun j => if j = i then n else digit bits j
  | .wide f => .wide fun j => if j = i then n else f j

theorem Values.get_set (v : Values) (i n j : ℕ) :
    (v.set i n).get j = if j = i then n else v.get j := by
  cases v with
  | packed bits =>
    by_cases h : n < 2^32 <;> simp [set, get, h, digit_put, Nat.mod_eq_of_lt]
  | wide f => rfl

def Rows.zeros (size : ℕ) : Rows := ⟨size, .packed 0⟩

def Rows.get (rows : Rows) (i : ℕ) : ℕ :=
  if i < rows.size then rows.values.get i else 0

def Rows.setIfInBounds (rows : Rows) (i n : ℕ) : Rows :=
  { rows with values := if i < rows.size then rows.values.set i n else rows.values }

@[simp] theorem Rows.size_zeros (size : ℕ) : (zeros size).size = size := rfl

@[simp] theorem Rows.size_setIfInBounds (rows : Rows) (i n : ℕ) :
    (rows.setIfInBounds i n).size = rows.size := rfl

@[simp] theorem Rows.get_zeros (size i : ℕ) : (zeros size).get i = 0 := by
  simp [get, zeros, Values.get, digit]

theorem Rows.get_setIfInBounds {rows : Rows} {i j : ℕ} (n : ℕ) (hj : j < rows.size) :
    (rows.setIfInBounds i n).get j = if j = i then n else rows.get j := by
  simp only [get, hj, ite_true, setIfInBounds]
  by_cases hi : i < rows.size
  · simp [hi, Values.get_set]
  · have hne : j ≠ i := by omega
    simp [hi, hne]

end LinePackings.Census.PackedRows
