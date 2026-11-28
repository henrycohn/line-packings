module

public import LinePackings.Census.PackedRows

/-! # Addition and union in a packed row without rebuilding its field -/

@[expose] public section
namespace LinePackings.Census.PackedRows

private theorem div_add_without_carry (x n r : ℕ) (hr : 0 < r) (h : x % r + n < r) :
    (x+n)/r = x/r := by
  have hx := Nat.mod_add_div x r
  calc
    (x+n)/r = ((x%r+n) + r*(x/r))/r := by congr 1; omega
    _ = (x%r+n)/r + x/r := Nat.add_mul_div_left _ _ hr
    _ = x/r := by rw [Nat.div_eq_of_lt h, Nat.zero_add]

private theorem add_digit (r x i j n : ℕ) (hr : 0 < r) (h : (x / r^i) % r + n < r) :
    ((x + n*r^i) / r^j) % r = if j = i then (x / r^j) % r + n else (x / r^j) % r := by
  rcases Nat.lt_trichotomy j i with hj | rfl | hj
  · let k := i-(j+1)
    have hi : i = j+(k+1) := by dsimp [k]; omega
    have hs : n*r^i = (n*r^k*r)*r^j := by rw [hi, Nat.pow_add, Nat.pow_succ]; ac_rfl
    simp only [Nat.ne_of_lt hj, ite_false]
    rw [hs, Nat.add_mul_div_right _ _ (Nat.pow_pos hr), Nat.add_mul_mod_self_right]
  · have hn : n < r := by omega
    simp only [ite_true]
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hr), Nat.add_mod,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h]
  · let k := j-(i+1)
    have hsum : j = (i+1)+k := by dsimp [k]; omega
    have hs : r^j = (r^i*r)*r^k := by rw [hsum, Nat.pow_add, Nat.pow_succ]
    simp only [Nat.ne_of_gt hj, ite_false, hs, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hr), div_add_without_carry _ _ _ hr h]

private theorem digit_add (x i j n : ℕ) (h : digit x i+n < 2^32) :
    digit (x+(n <<< (32*i))) j = if j=i then digit x j+n else digit x j := by
  simp only [digit, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_mul] at h ⊢
  exact add_digit _ _ _ _ _ (by decide) h

private theorem digit_or (x i j m : ℕ) :
    digit (x ||| ((m % 2^32) <<< (32*i))) j =
      if j = i then digit x j ||| (m % 2^32) else digit x j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases he : j = i
  · subst j
    simp only [ite_true, digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_shiftLeft, Nat.le_add_right, decide_true, Bool.true_and,
      Nat.add_sub_cancel_left]
    by_cases hk : k < 32 <;> simp [hk]
  · simp only [he, ite_false, digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hk : k < 32
    · rcases Nat.lt_or_gt_of_ne he with hl | hl
      · have h : ¬ 32*i ≤ 32*j+k := by omega
        simp [h]
      · have h : ¬ 32*j+k-32*i < 32 := by omega
        simp [h]
    · simp [hk]

def Values.addAt (v : Values) (i amount : ℕ) : Values :=
  match v with
  | .packed bits =>
    if digit bits i + amount < 2^32 then .packed (bits + (amount <<< (32*i)))
    else v.set i (v.get i + amount)
  | .wide f => .wide fun j => if j = i then f i + amount else f j

def Values.orAt (v : Values) (i mask : ℕ) : Values :=
  match v with
  | .packed bits =>
    if mask < 2^32 then .packed (bits ||| (mask <<< (32*i)))
    else v.set i (v.get i ||| mask)
  | .wide f => .wide fun j => if j = i then f i ||| mask else f j

private theorem Values.get_addAt (v : Values) (i n j : ℕ) :
    (v.addAt i n).get j = if j = i then v.get j+n else v.get j := by
  cases v with
  | packed bits =>
    by_cases h : digit bits i+n < 2^32
    · simp only [addAt, h, ite_true, get, digit_add _ _ _ _ h]
    · by_cases he : j=i <;> simp only [addAt, h, ite_false, get_set, he, ite_true]
  | wide f => by_cases he : j=i <;> simp [addAt, get, he]

private theorem Values.get_orAt (v : Values) (i m j : ℕ) :
    (v.orAt i m).get j = if j = i then v.get j ||| m else v.get j := by
  cases v with
  | packed bits =>
    by_cases h : m < 2^32
    · simpa only [orAt, h, ite_true, get, Nat.mod_eq_of_lt h] using digit_or bits i j m
    · by_cases he : j=i <;> simp only [orAt, h, ite_false, get_set, he, ite_true]
  | wide f => by_cases he : j=i <;> simp [orAt, get, he]

def Rows.addAt (r : Rows) (i n : ℕ) : Rows :=
  {r with values := if i < r.size then r.values.addAt i n else r.values}

def Rows.orAt (r : Rows) (i mask : ℕ) : Rows :=
  {r with values := if i < r.size then r.values.orAt i mask else r.values}

theorem Rows.get_addAt {r : Rows} (i n j : ℕ) (hj : j < r.size) :
    (r.addAt i n).get j = if j = i then r.get j+n else r.get j := by
  by_cases hi : i < r.size
  · simp [addAt, get, hi, hj, Values.get_addAt]
  · have he : j ≠ i := by omega
    simp [addAt, get, hi, hj, he]

theorem Rows.get_orAt {r : Rows} (i m j : ℕ) (hj : j < r.size) :
    (r.orAt i m).get j = if j = i then r.get j ||| m else r.get j := by
  by_cases hi : i < r.size
  · simp [orAt, get, hi, hj, Values.get_orAt]
  · have he : j ≠ i := by omega
    simp [orAt, get, hi, hj, he]

end LinePackings.Census.PackedRows
