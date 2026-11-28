module

public import Mathlib.Data.Nat.Basic

/-! # Arithmetic on packed rows

A word contains consecutive base-`2^width` digits. The census uses 16 bits
per matrix row, 15-bit spacing to spread a vertex mask, and ordinary
one-bit fields for sets. Arithmetic applies to all digits in parallel
when the bounds on those digits prevent carries or borrows.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk.Lanes

def packWith (width : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 2^width * packWith width n (fun i => f i.succ) + f 0

abbrev pack := packWith 16

theorem testBit_packWith {n width : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 2^width)
    (i j : ℕ) (hj : j < width) :
    (packWith width n f).testBit (width*i+j) = if h : i < n then (f ⟨i,h⟩).testBit j else false := by
  induction n generalizing i with
  | zero => simp [packWith]
  | succ n ih =>
    rw [packWith, Nat.testBit_two_pow_mul_add _ (hf 0)]
    cases i with
    | zero => simp [hj]
    | succ i =>
      have h₁ : ¬ width*(i+1)+j < width := by rw [Nat.mul_succ]; omega
      have h₂ : width*(i+1)+j-width = width*i+j := by rw [Nat.mul_succ]; omega
      rw [ite_eq_right h₁, h₂, ih (fun k => f k.succ) (fun k => hf k.succ) i]
      split <;> rename_i h <;> simp [h]

theorem testBit_pack {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < 2^16)
    (i j : ℕ) (hj : j < 16) :
    (pack n f).testBit (16*i+j) = if h : i < n then (f ⟨i,h⟩).testBit j else false :=
  testBit_packWith f hf i j hj

theorem packWith_add {n : ℕ} (width : ℕ) (f g : Fin n → ℕ) :
    packWith width n f + packWith width n g = packWith width n (fun i => f i + g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packWith, packWith, packWith, ← ih (fun i => f i.succ) (fun i => g i.succ), Nat.mul_add]
    omega

theorem pack_add {n : ℕ} (f g : Fin n → ℕ) :
    pack n f + pack n g = pack n (fun i => f i + g i) :=
  packWith_add 16 f g

theorem pack_sub {n : ℕ} (f g : Fin n → ℕ) (h : ∀ i, g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  simp only [Nat.sub_add_cancel (h _)]

theorem mul_packWith {n : ℕ} (width a : ℕ) (f : Fin n → ℕ) :
    a * packWith width n f = packWith width n (fun i => a * f i) := by
  induction n with
  | zero => exact Nat.mul_zero _
  | succ n ih =>
    simp only [packWith, Nat.mul_add, Nat.mul_left_comm a (2^width), ih]

theorem mul_pack {n : ℕ} (a : ℕ) (f : Fin n → ℕ) :
    a * pack n f = pack n (fun i => a * f i) :=
  mul_packWith 16 a f

theorem pack_and {n : ℕ} (f g : Fin n → ℕ) (hf : ∀ i, f i < 2^16) (hg : ∀ i, g i < 2^16) :
    pack n f &&& pack n g = pack n (fun i => f i &&& g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← Nat.div_add_mod k 16, Nat.testBit_and, testBit_pack _ hf _ _ (Nat.mod_lt _ (by decide)),
    testBit_pack _ hg _ _ (Nat.mod_lt _ (by decide)),
    testBit_pack _ (fun i => Nat.and_lt_two_pow _ (hg i)) _ _ (Nat.mod_lt _ (by decide))]
  split <;> simp only [Nat.testBit_and, Bool.and_self]

theorem pack_or {n : ℕ} (f g : Fin n → ℕ) (hf : ∀ i, f i < 2^16) (hg : ∀ i, g i < 2^16) :
    pack n f ||| pack n g = pack n (fun i => f i ||| g i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← Nat.div_add_mod k 16, Nat.testBit_or, testBit_pack _ hf _ _ (Nat.mod_lt _ (by decide)),
    testBit_pack _ hg _ _ (Nat.mod_lt _ (by decide)),
    testBit_pack _ (fun i => Nat.or_lt_two_pow (hf i) (hg i)) _ _ (Nat.mod_lt _ (by decide))]
  split <;> simp only [Nat.testBit_or, Bool.or_self]

end LinePackings.Census.PackedDisk.Lanes
