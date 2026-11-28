module

public import LinePackings.Certificates.Map.OrientSound
public import LinePackings.Certificates.Angles.Rows
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The rule of the angle systems: soundness of the test

`angleB_sound`: if the test `angleB P t h` of `LinePackings.Certificates.Map.AngleKernel` accepts a hint, then no numbers satisfy
the angle system `AngleSat P t` of `LinePackings.Certificates.Map.AngleStatement` (`Infeasible P t`).

**The proof.** Fix numbers `a`, `x` with `AngleSat P t a x`. A row of the test is a number whose fields hold the
coefficients of an inequality. We describe a row by a list of *terms* `(j, c)`, a coefficient `c` in the field
`j`: the row is `pack ts + sumc ts * BB ^ 581`, where `pack` is the sum of the `c * BB ^ j` and `sumc` the sum of
the `c`. The *value* `val` of a list of terms is the left side minus the right side of its inequality at `a`,
`x`. Every row that the test forms has a description whose value is at most `0`, and negative if the row is
strict (`RowOk`; `rowB_ok`). Sums and multiples of descriptions describe sums and multiples, so that the sum of
the rows with their weights has such a description (`sumGo_false`).

The last step reads the fields of the sum (`final_false`). The sum is `Σ g l * BB ^ l` with the coefficients
`g l` of the description (`pack_eq_sum`). The field `581` of the sum is at least `g 581`, the sum of all other
coefficients; the test finds it below `BB`, so that all `g l` are digits to the base `BB`. Digits are unique
(`sum_inj`): the test of the fields therefore shows that the coefficients of every unknown cancel and what the
right side is. The value of the description is then the right side with the opposite sign, which the test found
positive, or zero for a strict row: a contradiction.

The file uses Mathlib for the real numbers and for finite sums.
-/

set_option exponentiation.threshold 30000

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Census.PackedDisk (nthN)
open Finset

/-! ## Terms -/

/-- The base of the fields of a row. -/
def BB : Nat := 2 ^ 96

theorem BB_pos : 0 < BB := Nat.two_pow_pos 96

/-- The number with the coefficients of the terms in their fields. -/
def pack : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ts => p.2 * BB ^ p.1 + pack ts

/-- The sum of the coefficients. -/
def sumc : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ts => p.2 + sumc ts

/-- The coefficient of the field `l`. -/
def coef (l : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ts => (if p.1 = l then p.2 else 0) + coef l ts

/-- The value of a list of terms if the field `j` stands for the number `u j`. -/
def val (u : Nat → ℝ) : List (Nat × Nat) → ℝ
  | [] => 0
  | p :: ts => p.2 * u p.1 + val u ts

/-- The terms with their coefficients multiplied by `w`. -/
def scale (w : Nat) (ts : List (Nat × Nat)) : List (Nat × Nat) := ts.map fun p => (p.1, w * p.2)

theorem pack_append (s ts : List (Nat × Nat)) : pack (s ++ ts) = pack s + pack ts := by
  induction s with
  | nil => simp [pack]
  | cons p s ih => simp only [List.cons_append, pack, ih]; omega

theorem sumc_append (s ts : List (Nat × Nat)) : sumc (s ++ ts) = sumc s + sumc ts := by
  induction s with
  | nil => simp [sumc]
  | cons p s ih => simp only [List.cons_append, sumc, ih]; omega

theorem coef_append (l : Nat) (s ts : List (Nat × Nat)) : coef l (s ++ ts) = coef l s + coef l ts := by
  induction s with
  | nil => simp [coef]
  | cons p s ih => simp only [List.cons_append, coef, ih]; omega

theorem val_append (u : Nat → ℝ) (s ts : List (Nat × Nat)) : val u (s ++ ts) = val u s + val u ts := by
  induction s with
  | nil => simp [val]
  | cons p s ih => simp only [List.cons_append, val, ih]; ring

theorem pack_scale (w : Nat) (ts : List (Nat × Nat)) : pack (scale w ts) = w * pack ts := by
  induction ts with
  | nil => simp [scale, pack]
  | cons p ts ih =>
    have e : scale w (p :: ts) = (p.1, w * p.2) :: scale w ts := rfl
    rw [e]; simp only [pack, ih]; ring

theorem sumc_scale (w : Nat) (ts : List (Nat × Nat)) : sumc (scale w ts) = w * sumc ts := by
  induction ts with
  | nil => simp [scale, sumc]
  | cons p ts ih =>
    have e : scale w (p :: ts) = (p.1, w * p.2) :: scale w ts := rfl
    rw [e]; simp only [sumc, ih]; ring

theorem coef_scale (l w : Nat) (ts : List (Nat × Nat)) : coef l (scale w ts) = w * coef l ts := by
  induction ts with
  | nil => simp [scale, coef]
  | cons p ts ih =>
    have e : scale w (p :: ts) = (p.1, w * p.2) :: scale w ts := rfl
    rw [e]; simp only [coef, ih]
    by_cases h : p.1 = l
    · simp [h, Nat.mul_add]
    · simp [h]

theorem val_scale (u : Nat → ℝ) (w : Nat) (ts : List (Nat × Nat)) : val u (scale w ts) = w * val u ts := by
  induction ts with
  | nil => simp [scale, val]
  | cons p ts ih =>
    have e : scale w (p :: ts) = (p.1, w * p.2) :: scale w ts := rfl
    rw [e]; simp only [val, ih]; push_cast; ring

theorem scale_index {w : Nat} {ts : List (Nat × Nat)} {n : Nat} (h : ∀ p ∈ ts, p.1 < n) :
    ∀ p ∈ scale w ts, p.1 < n := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem coef_le_sumc (l : Nat) (ts : List (Nat × Nat)) : coef l ts ≤ sumc ts := by
  induction ts with
  | nil => simp [coef, sumc]
  | cons p ts ih =>
    simp only [coef, sumc]
    by_cases h : p.1 = l
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]; omega

/-! ## Digits -/

theorem sum_lt {g : Nat → Nat} : ∀ n : Nat, (∀ l, l < n → g l < BB) → ∑ l ∈ range n, g l * BB ^ l < BB ^ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun l hl => h l (Nat.lt_succ_of_lt hl))
    have h2 : g n + 1 ≤ BB := h n (Nat.lt_succ_self n)
    have h3 : (g n + 1) * BB ^ n ≤ BB * BB ^ n := Nat.mul_le_mul_right _ h2
    have h4 : (g n + 1) * BB ^ n = g n * BB ^ n + BB ^ n := by ring
    have h5 : BB ^ n * BB = BB * BB ^ n := by ring
    omega

theorem sum_split (g : Nat → Nat) (a b : Nat) :
    ∑ l ∈ range (a + b), g l * BB ^ l
      = ∑ l ∈ range a, g l * BB ^ l + BB ^ a * ∑ l ∈ range b, g (a + l) * BB ^ l := by
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [pow_add]; ring

theorem sum_mod {g : Nat → Nat} (a b : Nat) (h : ∀ l, l < a → g l < BB) :
    (∑ l ∈ range (a + b), g l * BB ^ l) % BB ^ a = ∑ l ∈ range a, g l * BB ^ l := by
  rw [sum_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sum_lt a h)]

theorem sum_div {g : Nat → Nat} (a b : Nat) (h : ∀ l, l < a → g l < BB) :
    (∑ l ∈ range (a + b), g l * BB ^ l) / BB ^ a = ∑ l ∈ range b, g (a + l) * BB ^ l := by
  rw [sum_split, Nat.add_mul_div_left _ _ (Nat.pow_pos BB_pos), Nat.div_eq_of_lt (sum_lt a h), Nat.zero_add]

/-- The field `j` of a number with digits `g`. -/
theorem sum_field {g : Nat → Nat} (j b : Nat) (h : ∀ l, l < j + (1 + b) → g l < BB) :
    (∑ l ∈ range (j + (1 + b)), g l * BB ^ l) / BB ^ j % BB = g j := by
  rw [sum_div j (1 + b) (fun l hl => h l (by omega))]
  have e := sum_mod (g := fun l => g (j + l)) 1 b (fun l hl => h (j + l) (by omega))
  rw [pow_one] at e
  rw [e]
  simp

/-- Digits are unique. -/
theorem sum_inj {g g' : Nat → Nat} : ∀ n : Nat, (∀ l, l < n → g l < BB) → (∀ l, l < n → g' l < BB) →
    ∑ l ∈ range n, g l * BB ^ l = ∑ l ∈ range n, g' l * BB ^ l → ∀ l, l < n → g l = g' l := by
  intro n
  induction n with
  | zero => intro _ _ _ l hl; exact absurd hl (Nat.not_lt_zero l)
  | succ n ih =>
    intro h h' e l hl
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at e
    have b1 := sum_lt n (fun l hl => h l (Nat.lt_succ_of_lt hl))
    have b2 := sum_lt n (fun l hl => h' l (Nat.lt_succ_of_lt hl))
    have top : g n = g' n := by
      have e1 : (∑ l ∈ range n, g l * BB ^ l + g n * BB ^ n) / BB ^ n
          = (∑ l ∈ range n, g' l * BB ^ l + g' n * BB ^ n) / BB ^ n := by rw [e]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos BB_pos), Nat.add_mul_div_right _ _ (Nat.pow_pos BB_pos),
        Nat.div_eq_of_lt b1, Nat.div_eq_of_lt b2, Nat.zero_add, Nat.zero_add] at e1
      exact e1
    have low : ∑ l ∈ range n, g l * BB ^ l = ∑ l ∈ range n, g' l * BB ^ l := by
      rw [top] at e; exact Nat.add_right_cancel e
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | hl'
    · exact ih (fun l hl => h l (Nat.lt_succ_of_lt hl)) (fun l hl => h' l (Nat.lt_succ_of_lt hl)) low l hl'
    · rw [hl']; exact top

/-- A number with terms in the fields below `n` is the sum of its coefficients in their fields. -/
theorem pack_eq_sum (n : Nat) : ∀ ts : List (Nat × Nat), (∀ p ∈ ts, p.1 < n) →
    pack ts = ∑ l ∈ range n, coef l ts * BB ^ l := by
  intro ts
  induction ts with
  | nil => intro _; simp [pack, coef]
  | cons p ts ih =>
    intro h
    have hp : p.1 < n := h p List.mem_cons_self
    have e := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [pack, coef]
    rw [e]
    simp only [Nat.add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hp) hnot

/-- The value of a list of terms is the sum over the fields. -/
theorem val_eq_sum (u : Nat → ℝ) (n : Nat) : ∀ ts : List (Nat × Nat), (∀ p ∈ ts, p.1 < n) →
    val u ts = ∑ l ∈ range n, (coef l ts : ℝ) * u l := by
  intro ts
  induction ts with
  | nil => intro _; simp [val, coef]
  | cons p ts ih =>
    intro h
    have hp : p.1 < n := h p List.mem_cons_self
    have e := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [val, coef]
    rw [e]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hp) hnot

/-! ## The fields of the kernel -/

theorem sh_eq (c j : Nat) : sh c j = c * BB ^ j := by
  show c <<< (96 * j) = c * (2 ^ 96) ^ j
  rw [Nat.shiftLeft_eq, Nat.pow_mul]

theorem shr96 (E j : Nat) : Nat.shiftRight E (Nat.mul 96 j) = E / BB ^ j := by
  show E >>> (96 * j) = E / (2 ^ 96) ^ j
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem pow96 (j : Nat) : Nat.pow 2 (Nat.mul 96 j) = BB ^ j := by
  show 2 ^ (96 * j) = (2 ^ 96) ^ j
  exact Nat.pow_mul 2 96 j

theorem fld96 (E j : Nat) : fld E (Nat.mul 96 j) 96 = E / BB ^ j % BB := by
  show (E >>> (96 * j)) &&& (1 <<< 96 - 1) = E / (2 ^ 96) ^ j % 2 ^ 96
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

/-! ## The unknowns -/

/-- The number for which a field stands: the unknown for the field of its positive coefficient, its negative for
the field of its negative coefficient, `-1` and `1` for the two parts of the right side, and `0` for the mark. -/
noncomputable def uOf (a : ℝ) (x : Nat → ℝ) (j : Nat) : ℝ :=
  if j = 0 then a else if j < 289 then x (j - 1) else if j = 289 then -a else if j < 578 then -x (j - 290)
  else if j = 578 then -1 else if j = 579 then 1 else 0

theorem uOf_zero (a : ℝ) (x : Nat → ℝ) : uOf a x 0 = a := by simp [uOf]

theorem uOf_289 (a : ℝ) (x : Nat → ℝ) : uOf a x 289 = -a := by simp [uOf]

theorem uOf_578 (a : ℝ) (x : Nat → ℝ) : uOf a x 578 = -1 := by simp [uOf]

theorem uOf_579 (a : ℝ) (x : Nat → ℝ) : uOf a x 579 = 1 := by simp [uOf]

theorem uOf_580 (a : ℝ) (x : Nat → ℝ) : uOf a x 580 = 0 := by simp [uOf]

theorem uOf_pos (a : ℝ) (x : Nat → ℝ) {c : Nat} (hc : c < 288) : uOf a x (1 + c) = x c := by
  unfold uOf
  rw [ite_eq_right (by omega : ¬ 1 + c = 0), ite_eq_left (by omega : 1 + c < 289), Nat.add_sub_cancel_left]

theorem uOf_minus (a : ℝ) (x : Nat → ℝ) {c : Nat} (hc : c < 288) : uOf a x (290 + c) = -x c := by
  unfold uOf
  rw [ite_eq_right (by omega : ¬ 290 + c = 0), ite_eq_right (by omega : ¬ 290 + c < 289), ite_eq_right (by omega : ¬ 290 + c = 289),
    ite_eq_left (by omega : 290 + c < 578), Nat.add_sub_cancel_left]

theorem uOf_neg (a : ℝ) (x : Nat → ℝ) {l : Nat} (hl : l < 289) : uOf a x (289 + l) = -uOf a x l := by
  by_cases h0 : l = 0
  · subst h0
    rw [uOf_zero]; exact uOf_289 a x
  · obtain ⟨c, rfl⟩ : ∃ c, l = 1 + c := ⟨l - 1, by omega⟩
    have hc : c < 288 := by omega
    rw [uOf_pos a x hc, ← uOf_minus a x hc]
    congr 1
    omega

/-! ## The last step -/

/-- The digits of a row with the description `ts`: the coefficients, and in the field `581` their sum. -/
def gOf (ts : List (Nat × Nat)) (l : Nat) : Nat := if l = 581 then sumc ts else coef l ts

theorem gOf_581 (ts : List (Nat × Nat)) : gOf ts 581 = sumc ts := ite_eq_left rfl

theorem gOf_ne (ts : List (Nat × Nat)) {l : Nat} (h : l ≠ 581) : gOf ts l = coef l ts := ite_eq_right h

theorem final_false {a : ℝ} {x : Nat → ℝ} {ts : List (Nat × Nat)} {acc : Nat}
    (hi : ∀ p ∈ ts, p.1 < 581) (hacc : acc = pack ts + sumc ts * BB ^ 581)
    (hv : val (uOf a x) ts ≤ 0) (hs : 0 < coef 580 ts → val (uOf a x) ts < 0)
    (hb : finalB acc = true) : False := by
  -- the digits of the sum
  generalize hg : gOf ts = g
  have g581 : g 581 = sumc ts := by rw [← hg]; exact gOf_581 ts
  have glt : ∀ l, l ≠ 581 → g l = coef l ts := by intro l hl; rw [← hg]; exact gOf_ne ts hl
  have hsum : acc = ∑ l ∈ range 582, g l * BB ^ l := by
    have e1 : ∑ l ∈ range 582, g l * BB ^ l = ∑ l ∈ range 581, g l * BB ^ l + g 581 * BB ^ 581 :=
      Finset.sum_range_succ (fun l => g l * BB ^ l) 581
    have e2 : ∑ l ∈ range 581, g l * BB ^ l = ∑ l ∈ range 581, coef l ts * BB ^ l := by
      apply Finset.sum_congr rfl
      intro l hl
      have hl' : l ≠ 581 := Nat.ne_of_lt (Finset.mem_range.mp hl)
      rw [glt l hl']
    rw [e1, e2, g581, hacc, pack_eq_sum 581 ts hi]
  -- the tests
  unfold finalB at hb
  obtain ⟨h1, h23⟩ := band_true hb
  obtain ⟨h2, h3⟩ := band_true h23
  have h1' := Nat.le_of_ble_eq_true h1
  rw [shr96] at h1'
  have h1'' : acc / BB ^ 581 + 1 ≤ BB := h1'
  have h2' := Nat.eq_of_beq_eq_true h2
  rw [shr96, pow96] at h2'
  have h2'' : acc % BB ^ 289 = acc / BB ^ 289 % BB ^ 289 := h2'
  -- no field has overflowed
  have htot : sumc ts < BB := by
    have : sumc ts * BB ^ 581 ≤ acc := by rw [hacc]; exact Nat.le_add_left _ _
    have := (Nat.le_div_iff_mul_le (Nat.pow_pos BB_pos)).mpr this
    omega
  have gB : ∀ l, g l < BB := by
    intro l
    by_cases hl : l = 581
    · rw [hl, g581]; exact htot
    · rw [glt l hl]; exact Nat.lt_of_le_of_lt (coef_le_sumc l ts) htot
  -- the coefficients of the unknowns cancel
  have hsum1 : acc = ∑ l ∈ range (289 + 293), g l * BB ^ l := hsum
  have hP : acc % BB ^ 289 = ∑ l ∈ range 289, g l * BB ^ l := by
    rw [hsum1]; exact sum_mod 289 293 (fun l _ => gB l)
  have hQ : acc / BB ^ 289 = ∑ l ∈ range (289 + 4), g (289 + l) * BB ^ l := by
    rw [hsum1]; exact sum_div 289 293 (fun l _ => gB l)
  have hM : acc / BB ^ 289 % BB ^ 289 = ∑ l ∈ range 289, g (289 + l) * BB ^ l := by
    rw [hQ]; exact sum_mod (g := fun l => g (289 + l)) 289 4 (fun l _ => gB (289 + l))
  have hcancel : ∀ l, l < 289 → g l = g (289 + l) := by
    apply sum_inj 289 (fun l _ => gB l) (fun l _ => gB (289 + l))
    rw [← hP, ← hM]; exact h2''
  -- the right side and the mark
  have f578 : fld acc (Nat.mul 96 578) 96 = g 578 := by
    rw [fld96, hsum]; exact sum_field 578 3 (fun l _ => gB l)
  have f579 : fld acc (Nat.mul 96 579) 96 = g 579 := by
    rw [fld96, hsum]; exact sum_field 579 2 (fun l _ => gB l)
  have f580 : fld acc (Nat.mul 96 580) 96 = g 580 := by
    rw [fld96, hsum]; exact sum_field 580 1 (fun l _ => gB l)
  rw [f578, f579, f580, glt 578 (by omega), glt 579 (by omega), glt 580 (by omega)] at h3
  -- the value
  have hval : val (uOf a x) ts = (coef 579 ts : ℝ) - coef 578 ts := by
    rw [val_eq_sum (uOf a x) 581 ts hi]
    have e1 : ∑ l ∈ range 581, (coef l ts : ℝ) * uOf a x l
        = ∑ l ∈ range (289 + (289 + 3)), (coef l ts : ℝ) * uOf a x l := rfl
    rw [e1, Finset.sum_range_add, Finset.sum_range_add]
    have e2 : ∑ l ∈ range 289, (coef (289 + l) ts : ℝ) * uOf a x (289 + l)
        = - ∑ l ∈ range 289, (coef l ts : ℝ) * uOf a x l := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := Finset.mem_range.mp hl
      have e := hcancel l hl'
      rw [glt l (by omega), glt (289 + l) (by omega)] at e
      rw [uOf_neg a x hl', ← e]; ring
    have e3 : ∑ l ∈ range 3, (coef (289 + (289 + l)) ts : ℝ) * uOf a x (289 + (289 + l))
        = (coef 579 ts : ℝ) - coef 578 ts := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have e578 : 289 + (289 + 0) = 578 := rfl
      have e579 : 289 + (289 + 1) = 579 := rfl
      have e580 : 289 + (289 + 2) = 580 := rfl
      rw [e578, e579, e580, uOf_578, uOf_579, uOf_580]; ring
    rw [e2, e3]; ring
  rcases bor_true h3 with h | h
  · have h' : coef 578 ts + 1 ≤ coef 579 ts := Nat.le_of_ble_eq_true h
    have h'' : (coef 578 ts : ℝ) + 1 ≤ coef 579 ts := by exact_mod_cast h'
    rw [hval] at hv
    linarith
  · obtain ⟨he, hst⟩ := band_true h
    have he' : coef 578 ts = coef 579 ts := Nat.eq_of_beq_eq_true he
    have hst' : 1 ≤ coef 580 ts := Nat.le_of_ble_eq_true hst
    have := hs hst'
    rw [hval, he'] at this
    linarith

/-! ## Rows -/

/-- The number `r` is a row with a description whose value at `a`, `x` is at most `0`, and negative if the row is
strict. -/
def RowOk (a : ℝ) (x : Nat → ℝ) (r : Nat) : Prop :=
  ∃ ts : List (Nat × Nat), (∀ p ∈ ts, p.1 < 581) ∧ r = pack ts + sumc ts * BB ^ 581 ∧
    val (uOf a x) ts ≤ 0 ∧ (0 < coef 580 ts → val (uOf a x) ts < 0)

theorem sumP_nil (L : Nat) : sumP L [] = 0 := rfl

theorem sumP_cons (L c : Nat) (cs : List Nat) : sumP L (c :: cs) = sh L (1 + c) + sumP L cs := rfl

theorem sumM_nil (L : Nat) : sumM L [] = 0 := rfl

theorem sumM_cons (L c : Nat) (cs : List Nat) : sumM L (c :: cs) = sh L (290 + c) + sumM L cs := rfl

/-- The terms of the positive coefficients of the corners. -/
def tP (L : Nat) (cs : List Nat) : List (Nat × Nat) := cs.map fun c => (1 + c, L)

/-- The terms of the negative coefficients of the corners. -/
def tM (L : Nat) (cs : List Nat) : List (Nat × Nat) := cs.map fun c => (290 + c, L)

theorem tP_facts (a : ℝ) (x : Nat → ℝ) (L : Nat) : ∀ cs : List Nat, (∀ c ∈ cs, c < 288) →
    pack (tP L cs) = sumP L cs ∧ sumc (tP L cs) = L * cs.length ∧ coef 580 (tP L cs) = 0 ∧
    val (uOf a x) (tP L cs) = L * angSum x cs ∧ ∀ p ∈ tP L cs, p.1 < 581 := by
  intro cs
  induction cs with
  | nil => intro _; simp [tP, pack, sumc, coef, val, angSum, sumP_nil]
  | cons c cs ih =>
    intro h
    have hc : c < 288 := h c List.mem_cons_self
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have e : tP L (c :: cs) = (1 + c, L) :: tP L cs := rfl
    have e' : angSum x (c :: cs) = x c + angSum x cs := by simp [angSum]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e, sumP_cons, sh_eq]; simp only [pack, i1]
    · rw [e]; simp only [sumc, i2, List.length_cons]; ring
    · rw [e]; simp only [coef, i3]
      rw [ite_eq_right (by omega : ¬ 1 + c = 580)]
    · rw [e, e']; simp only [val, i4]; rw [uOf_pos a x hc]; ring
    · intro p hp
      rw [e] at hp
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]; show 1 + c < 581; omega
      · exact i5 p hp

theorem tM_facts (a : ℝ) (x : Nat → ℝ) (L : Nat) : ∀ cs : List Nat, (∀ c ∈ cs, c < 288) →
    pack (tM L cs) = sumM L cs ∧ sumc (tM L cs) = L * cs.length ∧ coef 580 (tM L cs) = 0 ∧
    val (uOf a x) (tM L cs) = -(L * angSum x cs) ∧ ∀ p ∈ tM L cs, p.1 < 581 := by
  intro cs
  induction cs with
  | nil => intro _; simp [tM, pack, sumc, coef, val, angSum, sumM_nil]
  | cons c cs ih =>
    intro h
    have hc : c < 288 := h c List.mem_cons_self
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have e : tM L (c :: cs) = (290 + c, L) :: tM L cs := rfl
    have e' : angSum x (c :: cs) = x c + angSum x cs := by simp [angSum]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e, sumM_cons, sh_eq]; simp only [pack, i1]
    · rw [e]; simp only [sumc, i2, List.length_cons]; ring
    · rw [e]; simp only [coef, i3]
      rw [ite_eq_right (by omega : ¬ 290 + c = 580)]
    · rw [e, e']; simp only [val, i4]; rw [uOf_minus a x hc]; ring
    · intro p hp
      rw [e] at hp
      rcases List.mem_cons.mp hp with hp | hp
      · rw [hp]; show 290 + c < 581; omega
      · exact i5 p hp

/-- A row from its parts: the coefficients `pa` and `na` of `a`, the coefficient `kp` of the corners `Pc` and
`km` of the corners `Mc`, the two parts `bp`, `bm` of the right side and the mark `s`. The inequality
`pa a + kp Σ x(Pc) + bm ≤ na a + km Σ x(Mc) + bp` holds, strictly if `s > 0`. -/
theorem rowOk_mk {a : ℝ} {x : Nat → ℝ} (pa na kp km bp bm s : Nat) (Pc Mc : List Nat)
    (hP : ∀ c ∈ Pc, c < 288) (hM : ∀ c ∈ Mc, c < 288)
    (hle : (pa : ℝ) * a + kp * angSum x Pc + bm ≤ na * a + km * angSum x Mc + bp)
    (hlt : 0 < s → (pa : ℝ) * a + kp * angSum x Pc + bm < na * a + km * angSum x Mc + bp) :
    RowOk a x (pa + sumP kp Pc + sh na 289 + sumM km Mc + sh bp 578 + sh bm 579 + sh s 580
      + sh (pa + kp * Pc.length + na + km * Mc.length + bp + bm + s) 581) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := tP_facts a x kp Pc hP
  obtain ⟨m1, m2, m3, m4, m5⟩ := tM_facts a x km Mc hM
  refine ⟨[(0, pa), (289, na), (578, bp), (579, bm), (580, s)] ++ (tP kp Pc ++ tM km Mc), ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases List.mem_append.mp hp with hp | hp
      · exact p5 p hp
      · exact m5 p hp
  · rw [pack_append, pack_append, sumc_append, sumc_append, p1, p2, m1, m2]
    simp only [pack, sumc, sh_eq]
    ring
  · rw [val_append, val_append, p4, m4]
    simp only [val, uOf_zero, uOf_289, uOf_578, uOf_579, uOf_580]
    linarith
  · intro h
    rw [coef_append, coef_append, p3, m3] at h
    simp only [coef] at h
    have hs : 0 < s := by
      simpa using h
    have := hlt hs
    rw [val_append, val_append, p4, m4]
    simp only [val, uOf_zero, uOf_289, uOf_578, uOf_579, uOf_580]
    linarith

/-! ## Faces and corners -/

theorem rev_lt {i : Nat} (h : i < 288) : rev i < 288 := by
  show 24 * (i % 24 / 2) + 2 * (i / 24) + i % 2 < 288
  omega

theorem crnB_eq (D E : Nat) : crnB D E = crn D E := by
  show (Nat.rec (motive := fun _ => Nat) (E % 288) (fun _ _ => rev (D % 288)) (E / 288) : Nat)
    = if E / 288 = 0 then E % 288 else rev (D % 288)
  cases E / 288 with
  | zero => rfl
  | succ n => rfl

theorem crn_lt (D E : Nat) : crn D E < 288 := by
  unfold crn
  by_cases h : E / 288 = 0
  · rw [ite_eq_left h]; exact Nat.mod_lt _ (by decide)
  · rw [ite_eq_right h]; exact rev_lt (Nat.mod_lt _ (by decide))

theorem cornersB_eq : ∀ (l : List Nat) (D : Nat), cornersB l D = cornersFrom D l := by
  intro l
  induction l with
  | nil => intro D; rfl
  | cons E l ih =>
    intro D
    show List.cons (crnB D E) (cornersB l E) = crn D E :: cornersFrom E l
    rw [crnB_eq, ih]

theorem cornersFrom_lt : ∀ (l : List Nat) (D : Nat), ∀ c ∈ cornersFrom D l, c < 288 := by
  intro l
  induction l with
  | nil => intro D c hc; cases hc
  | cons E l ih =>
    intro D c hc
    rcases List.mem_cons.mp hc with hc | hc
    · rw [hc]; exact crn_lt D E
    · exact ih E c hc

theorem cornersFrom_length : ∀ (l : List Nat) (D : Nat), (cornersFrom D l).length = l.length := by
  intro l
  induction l with
  | nil => intro D; rfl
  | cons E l ih => intro D; simp [cornersFrom, ih]

theorem cornersOf_lt (f : List Nat) : ∀ c ∈ cornersOf f, c < 288 := cornersFrom_lt f (lastN f)

theorem cornersOf_length (f : List Nat) : (cornersOf f).length = f.length := cornersFrom_length f (lastN f)

theorem nodupB_true : ∀ {l : List Nat}, nodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons D l ih =>
    intro h
    obtain ⟨h1, h2⟩ := band_true (h : band (allL l (fun E => bnot (Nat.beq E D))) (nodupB l) = true)
    refine List.nodup_cons.mpr ⟨?_, ih h2⟩
    intro hD
    have := bnot_true (allL_true h1 D hD)
    rw [Nat.beq_refl] at this
    cases this

theorem faceB_true {t : Nat} {f : List Nat} (h : faceB t f = true) : Face t f := by
  obtain ⟨h1, h23⟩ := band_true h
  obtain ⟨h2, h3⟩ := band_true h23
  have h1' := Nat.le_of_ble_eq_true h1
  rw [len_eq] at h1'
  exact ⟨h1', walkB_true h2, nodupB_true h3⟩

theorem nthL_cornersAll : ∀ (fs : List (List Nat)) (i : Nat),
    nthL (cornersAll fs) i = cornersOf (nthL fs i) := by
  intro fs
  induction fs with
  | nil => intro i; rfl
  | cons f fs ih =>
    intro i
    cases i with
    | zero =>
      show cornersB f (lastN f) = cornersOf f
      rw [cornersB_eq]; rfl
    | succ j => exact ih j

theorem mem_cornersAll : ∀ {fs : List (List Nat)} {cs : List Nat}, cs ∈ cornersAll fs →
    ∃ f ∈ fs, cs = cornersOf f := by
  intro fs
  induction fs with
  | nil => intro cs h; cases h
  | cons f fs ih =>
    intro cs h
    have h' : cs ∈ cornersB f (lastN f) :: cornersAll fs := h
    rcases List.mem_cons.mp h' with h1 | h1
    · refine ⟨f, List.mem_cons_self, ?_⟩
      rw [h1, cornersB_eq]; rfl
    · obtain ⟨g, hg, e⟩ := ih h1
      exact ⟨g, List.mem_cons_of_mem _ hg, e⟩

theorem nthN_mem : ∀ {l : List Nat} {i : Nat}, i < l.length → nthN l i ∈ l := by
  intro l
  induction l with
  | nil => intro i h; exact absurd h (Nat.not_lt_zero i)
  | cons x l ih =>
    intro i h
    cases i with
    | zero => exact List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem _ (ih (Nat.lt_of_succ_lt_succ h))

theorem sel_cases {Q : Nat → Prop} {b : Bool} {u v : Nat} (h1 : b = true → Q u) (h2 : b = false → Q v) :
    Q (sel b u v) := by
  cases b with
  | true => exact h1 rfl
  | false => exact h2 rfl

theorem b2n_pos {b : Bool} (h : 0 < b2n b) : b = true := by
  cases b with
  | true => rfl
  | false => exact absurd h (Nat.lt_irrefl 0)

theorem zero_row {a : ℝ} {x : Nat → ℝ} : (0 : Nat) < 0 → RowOk a x 0 := fun h => absurd h (Nat.lt_irrefl 0)

/-- The face and the corners of an entry: the face with the index `fi` of the hint, if it has at least one dart. -/
theorem face_of {t : Nat} {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f) {fi : Nat}
    (h : 1 ≤ (nthL fs fi).length) : Face t (nthL fs fi) := by
  apply hF
  apply nthL_mem
  intro e
  rw [e] at h
  exact absurd h (by decide)

/-! ## The rows of the kinds -/

section Rows

variable {P : Par} {t : Nat} {a : ℝ} {x : Nat → ℝ}

theorem angSum_one (x : Nat → ℝ) (c : Nat) : angSum x [c] = x c := by simp [angSum]

theorem angSum_two (x : Nat → ℝ) (c d : Nat) : angSum x [c, d] = x c + x d := by simp [angSum]

theorem angSum_nil (x : Nat → ℝ) : angSum x [] = 0 := by simp [angSum]

theorem one_lt {c : Nat} (hc : c < 288) : ∀ d ∈ [c], d < 288 := by
  intro d hd
  rw [List.mem_singleton.mp hd]; exact hc

theorem nil_lt : ∀ d ∈ ([] : List Nat), d < 288 := by
  intro d hd; cases hd

theorem rowPi2_ok {k pos c : Nat} (hx : 5 ≤ k → pos < k → x c < 1 ∧ c < 288) :
    0 < rowPi2 k pos c → RowOk a x (rowPi2 k pos c) := by
  unfold rowPi2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  obtain ⟨hlt, hc⟩ := hx (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
  have key := rowOk_mk (a := a) (x := x) 0 0 1 0 1 0 1 [c] [] (one_lt hc) nil_lt
    (by rw [angSum_one, angSum_nil]; push_cast; linarith) (by intro _; rw [angSum_one, angSum_nil]; push_cast; linarith)
  have e : Nat.add (Nat.add (Nat.add (sh 1 (Nat.add 1 c)) (sh 1 578)) (sh 1 580)) (sh 3 581)
      = 0 + sumP 1 [c] + sh 0 289 + sumM 0 [] + sh 1 578 + sh 0 579 + sh 1 580
        + sh (0 + 1 * [c].length + 0 + 0 * ([] : List Nat).length + 1 + 0 + 1) 581 := by
    simp only [sumP_cons, sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_cons, List.length_nil]
    ring
  rw [e]; exact key

theorem rowGe2_ok {k pos c : Nat} (hx : 4 ≤ k → pos < k → a < x c ∧ c < 288) :
    0 < rowGe2 k pos c → RowOk a x (rowGe2 k pos c) := by
  unfold rowGe2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  obtain ⟨hlt, hc⟩ := hx (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
  have key := rowOk_mk (a := a) (x := x) 1 0 0 1 0 0 1 [] [c] nil_lt (one_lt hc)
    (by rw [angSum_one, angSum_nil]; push_cast; linarith) (by intro _; rw [angSum_one, angSum_nil]; push_cast; linarith)
  have e : Nat.add (Nat.add (Nat.add 1 (sh 1 (Nat.add 290 c))) (sh 1 580)) (sh 3 581)
      = 1 + sumP 0 [] + sh 0 289 + sumM 1 [c] + sh 0 578 + sh 0 579 + sh 1 580
        + sh (1 + 0 * ([] : List Nat).length + 0 + 1 * [c].length + 0 + 0 + 1) 581 := by
    simp only [sumM_cons, sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_cons, List.length_nil]
    ring
  rw [e]; exact key

theorem rowTle2_ok {k pos c : Nat} (hx : k = 3 → pos < k → x c = a ∧ c < 288) :
    0 < rowTle2 k pos c → RowOk a x (rowTle2 k pos c) := by
  unfold rowTle2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  obtain ⟨heq, hc⟩ := hx (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h2)
  have key := rowOk_mk (a := a) (x := x) 0 1 1 0 0 0 0 [c] [] (one_lt hc) nil_lt
    (by rw [angSum_one, angSum_nil]; push_cast; linarith) (by intro h; exact absurd h (Nat.lt_irrefl 0))
  have e : Nat.add (Nat.add (sh 1 (Nat.add 1 c)) (sh 1 289)) (sh 2 581)
      = 0 + sumP 1 [c] + sh 1 289 + sumM 0 [] + sh 0 578 + sh 0 579 + sh 0 580
        + sh (0 + 1 * [c].length + 1 + 0 * ([] : List Nat).length + 0 + 0 + 0) 581 := by
    simp only [sumP_cons, sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_cons, List.length_nil]
    ring
  rw [e]; exact key

theorem rowTge2_ok {k pos c : Nat} (hx : k = 3 → pos < k → x c = a ∧ c < 288) :
    0 < rowTge2 k pos c → RowOk a x (rowTge2 k pos c) := by
  unfold rowTge2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  obtain ⟨heq, hc⟩ := hx (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h2)
  have key := rowOk_mk (a := a) (x := x) 1 0 0 1 0 0 0 [] [c] nil_lt (one_lt hc)
    (by rw [angSum_one, angSum_nil]; push_cast; linarith) (by intro h; exact absurd h (Nat.lt_irrefl 0))
  have e : Nat.add (Nat.add 1 (sh 1 (Nat.add 290 c))) (sh 2 581)
      = 1 + sumP 0 [] + sh 0 289 + sumM 1 [c] + sh 0 578 + sh 0 579 + sh 0 580
        + sh (1 + 0 * ([] : List Nat).length + 0 + 1 * [c].length + 0 + 0 + 0) 581 := by
    simp only [sumM_cons, sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_cons, List.length_nil]
    ring
  rw [e]; exact key

theorem rowOpp2_ok {k pos c c' : Nat} (hx : k = 4 → pos < k → x c ≤ x c' ∧ c < 288 ∧ c' < 288) :
    0 < rowOpp2 k pos c c' → RowOk a x (rowOpp2 k pos c c') := by
  unfold rowOpp2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  obtain ⟨hle, hc, hc'⟩ := hx (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h2)
  have key := rowOk_mk (a := a) (x := x) 0 0 1 1 0 0 0 [c] [c'] (one_lt hc) (one_lt hc')
    (by rw [angSum_one, angSum_one]; push_cast; linarith) (by intro h; exact absurd h (Nat.lt_irrefl 0))
  have e : Nat.add (Nat.add (sh 1 (Nat.add 1 c)) (sh 1 (Nat.add 290 c'))) (sh 2 581)
      = 0 + sumP 1 [c] + sh 0 289 + sumM 1 [c'] + sh 0 578 + sh 0 579 + sh 0 580
        + sh (0 + 1 * [c].length + 0 + 1 * [c'].length + 0 + 0 + 0) 581 := by
    simp only [sumP_cons, sumM_cons, sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_cons, List.length_nil]
    ring
  rw [e]; exact key

theorem row2a2_ok {k pos c : Nat} (hx : k = 4 → pos < k → x c < 2 * a ∧ c < 288) :
    0 < row2a2 k pos c → RowOk a x (row2a2 k pos c) := by
  unfold row2a2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  obtain ⟨hlt, hc⟩ := hx (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h2)
  have key := rowOk_mk (a := a) (x := x) 0 2 1 0 0 0 1 [c] [] (one_lt hc) nil_lt
    (by rw [angSum_one, angSum_nil]; push_cast; linarith) (by intro _; rw [angSum_one, angSum_nil]; push_cast; linarith)
  have e : Nat.add (Nat.add (Nat.add (sh 1 (Nat.add 1 c)) (sh 2 289)) (sh 1 580)) (sh 4 581)
      = 0 + sumP 1 [c] + sh 2 289 + sumM 0 [] + sh 0 578 + sh 0 579 + sh 1 580
        + sh (0 + 1 * [c].length + 2 + 0 * ([] : List Nat).length + 0 + 0 + 1) 581 := by
    simp only [sumP_cons, sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_cons, List.length_nil]
    ring
  rw [e]; exact key

theorem rowPair2_ok {k pos c c' : Nat} (hx : k = 4 → pos < k → 3 * a < x c + x c' ∧ c < 288 ∧ c' < 288) :
    0 < rowPair2 k pos c c' → RowOk a x (rowPair2 k pos c c') := by
  unfold rowPair2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  obtain ⟨hlt, hc, hc'⟩ := hx (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h2)
  have hcc : ∀ d ∈ [c, c'], d < 288 := by
    intro d hd
    rcases List.mem_cons.mp hd with hd | hd
    · rw [hd]; exact hc
    · rw [List.mem_singleton.mp hd]; exact hc'
  have key := rowOk_mk (a := a) (x := x) 3 0 0 1 0 0 1 [] [c, c'] nil_lt hcc
    (by rw [angSum_two, angSum_nil]; push_cast; linarith) (by intro _; rw [angSum_two, angSum_nil]; push_cast; linarith)
  have e : Nat.add (Nat.add (Nat.add (Nat.add 3 (sh 1 (Nat.add 290 c))) (sh 1 (Nat.add 290 c'))) (sh 1 580)) (sh 6 581)
      = 3 + sumP 0 [] + sh 0 289 + sumM 1 [c, c'] + sh 0 578 + sh 0 579 + sh 1 580
        + sh (3 + 0 * ([] : List Nat).length + 0 + 1 * [c, c'].length + 0 + 0 + 1) 581 := by
    simp only [sumM_cons, sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_cons, List.length_nil]
    ring
  rw [e]; exact key

theorem rowSec2_ok {k : Nat} {cs : List Nat} {e : Sec} (hcs : ∀ c ∈ cs, c < 288) (hk : cs.length = k)
    (hx : 3 ≤ k → e.k = k → Le e.strict (e.L * angSum x cs + k * e.In) (k * e.S * a + k * e.Ip)) :
    0 < rowSec2 k cs e → RowOk a x (rowSec2 k cs e) := by
  unfold rowSec2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  obtain ⟨hle, hlt⟩ := hx (Nat.le_of_ble_eq_true h1) (Nat.eq_of_beq_eq_true h2)
  have key := rowOk_mk (a := a) (x := x) 0 (k * e.S) e.L 0 (k * e.Ip) (k * e.In) (b2n e.strict) cs [] hcs nil_lt
    (by rw [angSum_nil]; push_cast; linarith)
    (by intro hs; have := hlt (b2n_pos hs); rw [angSum_nil]; push_cast; linarith)
  have e' : Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (sumP e.L cs) (sh (Nat.mul k e.S) 289)) (sh (Nat.mul k e.Ip) 578))
        (sh (Nat.mul k e.In) 579)) (sh (b2n e.strict) 580))
        (sh (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e.L k) (Nat.mul k e.S)) (Nat.mul k e.Ip)) (Nat.mul k e.In))
          (b2n e.strict)) 581)
      = 0 + sumP e.L cs + sh (k * e.S) 289 + sumM 0 [] + sh (k * e.Ip) 578 + sh (k * e.In) 579 + sh (b2n e.strict) 580
        + sh (0 + e.L * cs.length + k * e.S + 0 * ([] : List Nat).length + k * e.Ip + k * e.In + b2n e.strict) 581 := by
    rw [hk]
    simp only [sumM_nil, sh_eq, Nat.add_eq, Nat.mul_eq, List.length_nil]
    ring
  rw [e']; exact key

theorem rowArea2_ok {k : Nat} {cs : List Nat} (hcs : ∀ c ∈ cs, c < 288) (hk : cs.length = k)
    (hx : 5 ≤ k → (k : ℝ) - 2 < angSum x cs) :
    0 < rowArea2 k cs → RowOk a x (rowArea2 k cs) := by
  unfold rowArea2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  have h5 : 5 ≤ k := Nat.le_of_ble_eq_true hb
  have hlt := hx h5
  have hsub : ((k - 2 : Nat) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  have key := rowOk_mk (a := a) (x := x) 0 0 0 1 0 (k - 2) 1 [] cs nil_lt hcs
    (by rw [angSum_nil, hsub]; push_cast; linarith) (by intro _; rw [angSum_nil, hsub]; push_cast; linarith)
  have e : Nat.add (Nat.add (Nat.add (sumM 1 cs) (sh (Nat.sub k 2) 579)) (sh 1 580))
        (sh (Nat.add (Nat.add k (Nat.sub k 2)) 1) 581)
      = 0 + sumP 0 [] + sh 0 289 + sumM 1 cs + sh 0 578 + sh (k - 2) 579 + sh 1 580
        + sh (0 + 0 * ([] : List Nat).length + 0 + 1 * cs.length + 0 + (k - 2) + 1) 581 := by
    rw [hk]
    simp only [sumP_nil, sh_eq, Nat.add_eq, Nat.sub_eq, List.length_nil]
    ring
  rw [e]; exact key

theorem rowCap2_ok {k : Nat} {cs : List Nat} (hcs : ∀ c ∈ cs, c < 288) (hk : cs.length = k)
    (hx : 3 ≤ k → (k ≤ 5 ∨ nv t = P.N) → Le P.strictC (P.C * ((k : ℝ) - 2)) (P.D * angSum x cs)) :
    0 < rowCap2 P t k cs → RowOk a x (rowCap2 P t k cs) := by
  unfold rowCap2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  have h3 : 3 ≤ k := Nat.le_of_ble_eq_true h1
  have hor : k ≤ 5 ∨ nv t = P.N := by
    rcases bor_true h2 with h | h
    · exact Or.inl (Nat.le_of_ble_eq_true h)
    · exact Or.inr (Nat.eq_of_beq_eq_true h)
  obtain ⟨hle, hlt⟩ := hx h3 hor
  have hsub : ((k - 2 : Nat) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  have key := rowOk_mk (a := a) (x := x) 0 0 0 P.D 0 (P.C * (k - 2)) (b2n P.strictC) [] cs nil_lt hcs
    (by rw [angSum_nil]; push_cast; rw [hsub]; linarith)
    (by intro hs; have := hlt (b2n_pos hs); rw [angSum_nil]; push_cast; rw [hsub]; linarith)
  have e : Nat.add (Nat.add (Nat.add (sumM P.D cs) (sh (Nat.mul P.C (Nat.sub k 2)) 579)) (sh (b2n P.strictC) 580))
        (sh (Nat.add (Nat.add (Nat.mul P.D k) (Nat.mul P.C (Nat.sub k 2))) (b2n P.strictC)) 581)
      = 0 + sumP 0 [] + sh 0 289 + sumM P.D cs + sh 0 578 + sh (P.C * (k - 2)) 579 + sh (b2n P.strictC) 580
        + sh (0 + 0 * ([] : List Nat).length + 0 + P.D * cs.length + 0 + P.C * (k - 2) + b2n P.strictC) 581 := by
    rw [hk]
    simp only [sumP_nil, sh_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, List.length_nil]
    ring
  rw [e]; exact key

theorem rowLo_ok (hx : Le P.strictA (P.loN : ℝ) (P.loD * a)) : RowOk a x (rowLo P) := by
  obtain ⟨hle, hlt⟩ := hx
  have key := rowOk_mk (a := a) (x := x) 0 P.loD 0 0 0 P.loN (b2n P.strictA) [] [] nil_lt nil_lt
    (by rw [angSum_nil]; push_cast; linarith)
    (by intro hs; have := hlt (b2n_pos hs); rw [angSum_nil]; push_cast; linarith)
  have e : rowLo P
      = 0 + sumP 0 [] + sh P.loD 289 + sumM 0 [] + sh 0 578 + sh P.loN 579 + sh (b2n P.strictA) 580
        + sh (0 + 0 * ([] : List Nat).length + P.loD + 0 * ([] : List Nat).length + 0 + P.loN + b2n P.strictA) 581 := by
    unfold rowLo
    simp only [sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_nil]
    ring
  rw [e]; exact key

theorem rowHi_ok {n d : Nat} (hx : Le P.strictA (d * a) (n : ℝ)) : RowOk a x (rowHi P n d) := by
  obtain ⟨hle, hlt⟩ := hx
  have key := rowOk_mk (a := a) (x := x) d 0 0 0 n 0 (b2n P.strictA) [] [] nil_lt nil_lt
    (by rw [angSum_nil]; push_cast; linarith)
    (by intro hs; have := hlt (b2n_pos hs); rw [angSum_nil]; push_cast; linarith)
  have e : rowHi P n d
      = d + sumP 0 [] + sh 0 289 + sumM 0 [] + sh n 578 + sh 0 579 + sh (b2n P.strictA) 580
        + sh (d + 0 * ([] : List Nat).length + 0 + 0 * ([] : List Nat).length + n + 0 + b2n P.strictA) 581 := by
    unfold rowHi
    simp only [sumP_nil, sumM_nil, sh_eq, Nat.add_eq, List.length_nil]
    ring
  rw [e]; exact key

/-! ### The rows of a vertex -/

theorem mem_vDarts {v d : Nat} : ∀ {codes : List Nat}, d ∈ vDarts v codes ↔ ∃ y ∈ codes, d = 24 * v + y := by
  intro codes
  induction codes with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨y, hy, _⟩; cases hy
  | cons y codes ih =>
    have e : vDarts v (y :: codes) = (24 * v + y) :: vDarts v codes := rfl
    rw [e, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨z, hz, h⟩)
      · exact ⟨y, List.mem_cons_self, h⟩
      · exact ⟨z, List.mem_cons_of_mem _ hz, h⟩
    · rintro ⟨z, hz, h⟩
      rcases List.mem_cons.mp hz with hz | hz
      · left; rw [h, hz]
      · right; exact ⟨z, hz, h⟩

theorem vDarts_length (v : Nat) : ∀ codes : List Nat, (vDarts v codes).length = codes.length := by
  intro codes
  induction codes with
  | nil => rfl
  | cons y codes ih =>
    have e : vDarts v (y :: codes) = (24 * v + y) :: vDarts v codes := rfl
    rw [e, List.length_cons, List.length_cons, ih]

theorem incB_sound (v : Nat) : ∀ (codes : List Nat) (lo : Nat), incB codes lo = true →
    (∀ y ∈ codes, lo ≤ y) ∧ (vDarts v codes).Nodup := by
  intro codes
  induction codes with
  | nil =>
    intro lo _
    exact ⟨fun y hy => absurd hy List.not_mem_nil, List.nodup_nil⟩
  | cons y codes ih =>
    intro lo h
    obtain ⟨h1, h2⟩ := band_true (h : band (Nat.ble lo y) (incB codes (Nat.add y 1)) = true)
    obtain ⟨i1, i2⟩ := ih (y + 1) h2
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · rw [hz]; exact Nat.le_of_ble_eq_true h1
      · have := i1 z hz
        have := Nat.le_of_ble_eq_true h1
        omega
    · have e : vDarts v (y :: codes) = (24 * v + y) :: vDarts v codes := rfl
      rw [e]
      refine List.nodup_cons.mpr ⟨?_, i2⟩
      intro hmem
      obtain ⟨z, hz, hd⟩ := mem_vDarts.mp hmem
      have := i1 z hz
      omega

theorem rowV2_ok_on {allows} (hS : AngleSatOn P t a x allows) {ge : Bool} {v : Nat} {codes : List Nat} :
    0 < rowV2 ge t v codes → RowOk a x (rowV2 ge t v codes) := by
  unfold rowV2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h234⟩ := band_true hb
  obtain ⟨h2, h34⟩ := band_true h234
  obtain ⟨h3, h4⟩ := band_true h34
  have hv : v < 12 := Nat.le_of_ble_eq_true h1
  have hlen : 1 ≤ codes.length := by have := Nat.le_of_ble_eq_true h2; rw [len_eq] at this; exact this
  obtain ⟨_, hnd⟩ := incB_sound v codes 0 h3
  have hmask : orBits codes = vmask t v := Nat.eq_of_beq_eq_true h4
  have hcode : ∀ y ∈ codes, y < 24 ∧ Dart t (24 * v + y) := by
    intro y hy
    have hbit : (vmask t v).testBit y = true := by rw [← hmask]; exact orBits_mem.mpr hy
    have hy24 : y < 24 := by
      apply Classical.byContradiction
      intro hn
      have hlt : vmask t v < 2 ^ y := by
        have h1 : vmask t v < 2 ^ 24 := Nat.mod_lt _ (by decide)
        have h2 : 2 ^ 24 ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [Nat.testBit_lt_two_pow hlt] at hbit
      cases hbit
    exact ⟨hy24, (vmask_testBit hv hy24).mp hbit⟩
  have hl : ∀ d ∈ vDarts v codes, d < 288 := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := mem_vDarts.mp hd
    have := (hcode y hy).1
    omega
  have hne : vDarts v codes ≠ [] := by
    intro e
    have := vDarts_length v codes
    rw [e] at this
    simp at this
    omega
  have hiff : ∀ d, d ∈ vDarts v codes ↔ Dart t d ∧ d / 24 = v := by
    intro d
    constructor
    · intro hd
      obtain ⟨y, hy, rfl⟩ := mem_vDarts.mp hd
      obtain ⟨hy24, hD⟩ := hcode y hy
      exact ⟨hD, by omega⟩
    · rintro ⟨hD, hdv⟩
      have hd288 : d < 288 := (dart_iff.mp hD).1
      have hd : d = 24 * v + d % 24 := by omega
      have hw : d % 24 < 24 := Nat.mod_lt _ (by decide)
      rw [hd] at hD
      have hbit := (vmask_testBit hv hw).mpr hD
      rw [← hmask] at hbit
      exact mem_vDarts.mpr ⟨d % 24, orBits_mem.mp hbit, hd⟩
  have hsum := hS.vertex v (vDarts v codes) hne hnd hiff
  have hlen' : (vDarts v codes).length = len codes := by rw [vDarts_length, len_eq]
  cases ge with
  | true =>
    have key := rowOk_mk (a := a) (x := x) 0 0 0 1 0 2 0 [] (vDarts v codes) nil_lt hl
      (by rw [angSum_nil, hsum]; push_cast; linarith) (by intro h; exact absurd h (Nat.lt_irrefl 0))
    have e : Nat.add (Nat.add (sumM 1 (vDarts v codes)) (sh 2 579)) (sh (Nat.add (len codes) 2) 581)
        = 0 + sumP 0 [] + sh 0 289 + sumM 1 (vDarts v codes) + sh 0 578 + sh 2 579 + sh 0 580
          + sh (0 + 0 * ([] : List Nat).length + 0 + 1 * (vDarts v codes).length + 0 + 2 + 0) 581 := by
      rw [hlen']
      simp only [sumP_nil, sh_eq, Nat.add_eq, List.length_nil]
      ring
    show RowOk a x (Nat.add (Nat.add (sumM 1 (vDarts v codes)) (sh 2 579)) (sh (Nat.add (len codes) 2) 581))
    rw [e]; exact key
  | false =>
    have key := rowOk_mk (a := a) (x := x) 0 0 1 0 2 0 0 (vDarts v codes) [] hl nil_lt
      (by rw [angSum_nil, hsum]; push_cast; linarith) (by intro h; exact absurd h (Nat.lt_irrefl 0))
    have e : Nat.add (Nat.add (sumP 1 (vDarts v codes)) (sh 2 578)) (sh (Nat.add (len codes) 2) 581)
        = 0 + sumP 1 (vDarts v codes) + sh 0 289 + sumM 0 [] + sh 2 578 + sh 0 579 + sh 0 580
          + sh (0 + 1 * (vDarts v codes).length + 0 + 0 * ([] : List Nat).length + 2 + 0 + 0) 581 := by
      rw [hlen']
      simp only [sumM_nil, sh_eq, Nat.add_eq, List.length_nil]
      ring
    show RowOk a x (Nat.add (Nat.add (sumP 1 (vDarts v codes)) (sh 2 578)) (sh (Nat.add (len codes) 2) 581))
    rw [e]; exact key

/-! ### All faces with at least six sides -/

theorem app_eq : ∀ (l m : List Nat), app l m = l ++ m := by
  intro l m
  induction l with
  | nil => rfl
  | cons y l ih =>
    show List.cons y (app l m) = y :: l ++ m
    rw [ih]; rfl

/-- The faces with at least six sides of a list. -/
def bigF : List (List Nat) → List (List Nat)
  | [] => []
  | f :: fs => if 6 ≤ f.length then f :: bigF fs else bigF fs

theorem bigF_mem : ∀ {fs : List (List Nat)} {f : List Nat}, f ∈ bigF fs ↔ f ∈ fs ∧ 6 ≤ f.length := by
  intro fs
  induction fs with
  | nil => intro f; simp [bigF]
  | cons g fs ih =>
    intro f
    by_cases h : 6 ≤ g.length
    · simp only [bigF, ite_eq_left h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · simp only [bigF, ite_eq_right h, List.mem_cons, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 h
        · exact ⟨h1, h2⟩

theorem bigC_eq : ∀ fs : List (List Nat), bigC (cornersAll fs) = ((bigF fs).map cornersOf).flatten := by
  intro fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have e1 : cornersB f (lastN f) = cornersOf f := by rw [cornersB_eq]; rfl
    have e2 : len (cornersOf f) = f.length := by rw [len_eq, cornersOf_length]
    show (Bool.rec (motive := fun _ => List Nat) (bigC (cornersAll fs))
      (app (cornersB f (lastN f)) (bigC (cornersAll fs))) (Nat.ble 6 (len (cornersB f (lastN f)))) : List Nat) = _
    rw [e1, e2, ih]
    by_cases h : 6 ≤ f.length
    · rw [Nat.ble_eq_true_of_le h]
      simp only [bigF, ite_eq_left h, List.map_cons, List.flatten_cons]
      exact app_eq _ _
    · have hb : Nat.ble 6 f.length = false := by
        cases hh : Nat.ble 6 f.length with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hh) h
      rw [hb]
      simp only [bigF, ite_eq_right h]

theorem bigK_eq : ∀ fs : List (List Nat), bigK (cornersAll fs) = ((bigF fs).map fun f => f.length - 2).sum := by
  intro fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have e1 : cornersB f (lastN f) = cornersOf f := by rw [cornersB_eq]; rfl
    have e2 : len (cornersOf f) = f.length := by rw [len_eq, cornersOf_length]
    show (Bool.rec (motive := fun _ => Nat) (bigK (cornersAll fs))
      (Nat.add (Nat.sub (len (cornersB f (lastN f))) 2) (bigK (cornersAll fs)))
      (Nat.ble 6 (len (cornersB f (lastN f)))) : Nat) = _
    rw [e1, e2, ih]
    by_cases h : 6 ≤ f.length
    · rw [Nat.ble_eq_true_of_le h]
      simp only [bigF, ite_eq_left h, List.map_cons, List.sum_cons]
      rfl
    · have hb : Nat.ble 6 f.length = false := by
        cases hh : Nat.ble 6 f.length with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hh) h
      rw [hb]
      simp only [bigF, ite_eq_right h]

theorem rowCb_ok_on {allows} (hS : AngleSatOn P t a x allows) (huse : allows 15 0 = true) {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f) :
    0 < rowCb P t (cornersAll fs) → RowOk a x (rowCb P t (cornersAll fs)) := by
  unfold rowCb rowCb2
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hb => ?_) (fun _ => zero_row)
  intro _
  obtain ⟨h1, h2⟩ := band_true hb
  have hmask : orAll (cornersAll fs) = dmask t := Nat.eq_of_beq_eq_true h1
  have hnd := nodupB_true h2
  rw [bigC_eq] at hnd
  have hbig : ∀ f ∈ bigF fs, Face t f ∧ 6 ≤ f.length := by
    intro f hf
    obtain ⟨h1, h2⟩ := bigF_mem.mp hf
    exact ⟨hF f h1, h2⟩
  have hcover : ∀ c, Dart t c → c ∈ ((bigF fs).map cornersOf).flatten ∨
      ∃ g, Face t g ∧ g.length ≤ 5 ∧ c ∈ cornersOf g := by
    intro c hc
    have hbit := (dmask_testBit t c).mpr hc
    rw [← hmask] at hbit
    obtain ⟨cs, hcs, hmem⟩ := orAll_mem hbit
    obtain ⟨f, hf, rfl⟩ := mem_cornersAll hcs
    by_cases h6 : 6 ≤ f.length
    · left
      exact List.mem_flatten.mpr ⟨cornersOf f, List.mem_map.mpr ⟨f, bigF_mem.mpr ⟨hf, h6⟩, rfl⟩, hmem⟩
    · right
      exact ⟨f, hF f hf, by omega, hmem⟩
  have hall := hS.capAll huse (bigF fs) hbig hnd hcover
  have hlt : ∀ c ∈ ((bigF fs).map cornersOf).flatten, c < 288 := by
    intro c hc
    obtain ⟨cs, hcs, hmem⟩ := List.mem_flatten.mp hc
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hcs
    exact cornersOf_lt f c hmem
  have key := rowOk_mk (a := a) (x := x) 0 0 0 P.D 0
    (P.C * ((bigF fs).map fun f => f.length - 2).sum + 2 * (P.C - P.D) * (P.N - nv t)) 0 []
    (((bigF fs).map cornersOf).flatten) nil_lt hlt
    (by rw [angSum_nil]; push_cast at hall ⊢; linarith) (by intro h; exact absurd h (Nat.lt_irrefl 0))
  have e : Nat.add (Nat.add (sumM P.D (bigC (cornersAll fs)))
        (sh (Nat.add (Nat.mul P.C (bigK (cornersAll fs))) (Nat.mul (Nat.mul 2 (Nat.sub P.C P.D)) (Nat.sub P.N (nv t)))) 579))
        (sh (Nat.add (Nat.mul P.D (len (bigC (cornersAll fs))))
          (Nat.add (Nat.mul P.C (bigK (cornersAll fs))) (Nat.mul (Nat.mul 2 (Nat.sub P.C P.D)) (Nat.sub P.N (nv t))))) 581)
      = 0 + sumP 0 [] + sh 0 289 + sumM P.D (((bigF fs).map cornersOf).flatten) + sh 0 578
        + sh (P.C * ((bigF fs).map fun f => f.length - 2).sum + 2 * (P.C - P.D) * (P.N - nv t)) 579 + sh 0 580
        + sh (0 + 0 * ([] : List Nat).length + 0 + P.D * (((bigF fs).map cornersOf).flatten).length + 0
          + (P.C * ((bigF fs).map fun f => f.length - 2).sum + 2 * (P.C - P.D) * (P.N - nv t)) + 0) 581 := by
    rw [len_eq, bigC_eq, bigK_eq]
    simp only [sumP_nil, sh_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, List.length_nil]
    ring
  rw [e]; exact key

/-! ### The row of an entry -/

theorem nthS_mem : ∀ {l : List Sec} {i : Nat}, (nthS l i).k ≠ 0 → nthS l i ∈ l := by
  intro l
  induction l with
  | nil => intro i h; exact absurd rfl h
  | cons e l ih =>
    intro i h
    cases i with
    | zero => exact List.mem_cons_self
    | succ j => exact List.mem_cons_of_mem _ (ih h)

theorem rowB_ok_on {allows} (hS : AngleSatOn P t a x allows) {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f) (E : Nat)
    (huse : rowAllowed allows (fld E 0 4) (nthL fs (fld E 68 6)).length = true) :
    0 < rowB P t fs (cornersAll fs) E → RowOk a x (rowB P t fs (cornersAll fs) E) := by
  show 0 < (sel _ _ _) → RowOk a x (sel _ _ _)
  -- the face of the entry, its corners and the corner at its place
  rw [nthL_cornersAll fs (fld E 68 6)]
  have face0 : 1 ≤ (nthL fs (fld E 68 6)).length → Face t (nthL fs (fld E 68 6)) := face_of hF
  generalize nthL fs (fld E 68 6) = f at face0 huse ⊢
  generalize fld E 74 4 = pos
  rw [len_eq f]
  have face : 3 ≤ f.length → Face t f := fun h => face0 (by omega)
  have clt : ∀ c ∈ cornersOf f, c < 288 := cornersOf_lt f
  have clen : (cornersOf f).length = f.length := cornersOf_length f
  have cmem : pos < f.length → nthN (cornersOf f) pos ∈ cornersOf f := fun h => nthN_mem (by rw [clen]; exact h)
  -- a quadrilateral
  have quad : f.length = 4 → ∃ c0 c1 c2 c3, cornersOf f = [c0, c1, c2, c3] := by
    intro h4
    have hl := clen
    rw [h4] at hl
    match hc : cornersOf f, hl with
    | [c0, c1, c2, c3], _ => exact ⟨c0, c1, c2, c3, rfl⟩
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => rowV2_ok_on hS) (fun _ => ?_)
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => rowV2_ok_on hS) (fun _ => ?_)
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => rowPi2_ok (fun h5 hp => ?_)) (fun _ => ?_)
  · exact ⟨hS.lePi f (face (by omega)) h5 _ (cmem hp), clt _ (cmem hp)⟩
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => rowGe2_ok (fun h4 hp => ?_)) (fun _ => ?_)
  · exact ⟨hS.ge f (face (by omega)) h4 _ (cmem hp), clt _ (cmem hp)⟩
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => rowTle2_ok (fun h3 hp => ?_)) (fun _ => ?_)
  · exact ⟨hS.tri f (face (by omega)) h3 _ (cmem hp), clt _ (cmem hp)⟩
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => rowTge2_ok (fun h3 hp => ?_)) (fun _ => ?_)
  · exact ⟨hS.tri f (face (by omega)) h3 _ (cmem hp), clt _ (cmem hp)⟩
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => rowOpp2_ok (fun h4 hp => ?_)) (fun _ => ?_)
  · obtain ⟨c0, c1, c2, c3, hq⟩ := quad h4
    obtain ⟨o1, o2⟩ := hS.opp f (face (by omega)) c0 c1 c2 c3 hq
    have b : ∀ c ∈ [c0, c1, c2, c3], c < 288 := by rw [← hq]; exact clt
    have b0 := b c0 (by simp)
    have b1 := b c1 (by simp)
    have b2 := b c2 (by simp)
    have b3 := b c3 (by simp)
    rw [hq]
    rw [h4] at hp
    have hcase : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨le_of_eq o1, b0, b2⟩
    · exact ⟨le_of_eq o2, b1, b3⟩
    · exact ⟨le_of_eq o1.symm, b2, b0⟩
    · exact ⟨le_of_eq o2.symm, b3, b1⟩
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hk => rowSec2_ok clt clen (fun h3 he => ?_)) (fun _ => ?_)
  · have hmem : nthS P.secs (fld E 78 4) ∈ P.secs := nthS_mem (by rw [he]; omega)
    exact hS.sec f (face h3) _ hmem he (by simpa [rowAllowed, Nat.eq_of_beq_eq_true hk] using huse)
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => row2a2_ok (fun h4 hp => ?_)) (fun _ => ?_)
  · exact ⟨hS.le2 f (face (by omega)) h4 _ (cmem hp), clt _ (cmem hp)⟩
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ => rowPair2_ok (fun h4 hp => ?_)) (fun _ => ?_)
  · obtain ⟨c0, c1, c2, c3, hq⟩ := quad h4
    obtain ⟨o1, o2⟩ := hS.opp f (face (by omega)) c0 c1 c2 c3 hq
    have p := hS.pair f (face (by omega)) c0 c1 c2 c3 hq
    have b : ∀ c ∈ [c0, c1, c2, c3], c < 288 := by rw [← hq]; exact clt
    have b0 := b c0 (by simp)
    have b1 := b c1 (by simp)
    have b2 := b c2 (by simp)
    have b3 := b c3 (by simp)
    rw [hq]
    rw [h4] at hp
    have hcase : pos = 0 ∨ pos = 1 ∨ pos = 2 ∨ pos = 3 := by omega
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨p, b0, b1⟩
    · exact ⟨by show 3 * a < x c1 + x c2; linarith, b1, b2⟩
    · exact ⟨by show 3 * a < x c2 + x c3; linarith, b2, b3⟩
    · exact ⟨by show 3 * a < x c3 + x c0; linarith, b3, b0⟩
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ _ => rowHi_ok hS.hi) (fun _ => ?_)
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun _ _ => rowLo_ok hS.lo) (fun _ => ?_)
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hk => rowCap2_ok clt clen (fun h3 hor => ?_)) (fun _ => ?_)
  · exact hS.cap f (face h3) hor (by simpa [rowAllowed, Nat.eq_of_beq_eq_true hk] using huse)
  refine sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hk => rowArea2_ok clt clen (fun h5 => ?_)) (fun _ => ?_)
  · exact hS.area f (face (by omega)) h5 (by simpa [rowAllowed, Nat.eq_of_beq_eq_true hk] using huse)
  exact sel_cases (Q := fun r => 0 < r → RowOk a x r) (fun hk => rowCb_ok_on hS (by simpa [rowAllowed, Nat.eq_of_beq_eq_true hk] using huse) hF) (fun _ _ => rowHi_ok hS.hi2)

theorem rowV2_ok (hS : AngleSat P t a x) {ge : Bool} {v : Nat} {codes : List Nat} :
    0 < rowV2 ge t v codes → RowOk a x (rowV2 ge t v codes) :=
  rowV2_ok_on (hS.onRows (fun _ _ => true))

theorem rowCb_ok (hS : AngleSat P t a x) {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f) :
    0 < rowCb P t (cornersAll fs) → RowOk a x (rowCb P t (cornersAll fs)) :=
  rowCb_ok_on (hS.onRows (fun _ _ => true)) rfl hF

theorem rowB_ok (hS : AngleSat P t a x) {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f) (E : Nat) :
    0 < rowB P t fs (cornersAll fs) E → RowOk a x (rowB P t fs (cornersAll fs) E) :=
  rowB_ok_on (hS.onRows (fun _ _ => true)) hF E rfl

end Rows

/-! ## The sum of the rows -/

theorem sumGo_false_on {P : Par} {t : Nat} {a : ℝ} {x : Nat → ℝ} {fs : List (List Nat)} {X : Nat}
    {allows : Nat → Nat → Bool} (hS : AngleSatOn P t a x allows) (hF : ∀ f ∈ fs, Face t f) :
    ∀ (m : Nat), (∀ i < m, let E := fld X (112*i) 112
      rowAllowed allows (fld E 0 4) (nthL fs (fld E 68 6)).length = true) →
      ∀ (acc : Nat) (ts : List (Nat × Nat)), (∀ p ∈ ts, p.1 < 581) → acc = pack ts + sumc ts * BB ^ 581 →
      val (uOf a x) ts ≤ 0 → (0 < coef 580 ts → val (uOf a x) ts < 0) →
      sumGo P t fs (cornersAll fs) X m acc = true → False := by
  intro m
  induction m with
  | zero =>
    intro huse acc ts hi hacc hv hs hb
    exact final_false hi hacc hv hs hb
  | succ i ih =>
    intro huse acc ts hi hacc hv hs hb
    obtain ⟨h1, h23⟩ := band_true (hb : band (Nat.ble 1 (fld (fld X (Nat.mul 112 i) 112) 4 64))
      (band (Nat.ble 1 (rowB P t fs (cornersAll fs) (fld X (Nat.mul 112 i) 112)))
        (sumGo P t fs (cornersAll fs) X i
          (Nat.add acc (Nat.mul (fld (fld X (Nat.mul 112 i) 112) 4 64)
            (rowB P t fs (cornersAll fs) (fld X (Nat.mul 112 i) 112)))))) = true)
    obtain ⟨h2, h3⟩ := band_true h23
    generalize fld (fld X (Nat.mul 112 i) 112) 4 64 = w at h1 h3
    have hw : 1 ≤ w := Nat.le_of_ble_eq_true h1
    obtain ⟨ts', hi', hr, hv', hs'⟩ := rowB_ok_on hS hF (fld X (Nat.mul 112 i) 112) (huse i (Nat.lt_succ_self i)) (Nat.le_of_ble_eq_true h2)
    generalize rowB P t fs (cornersAll fs) (fld X (Nat.mul 112 i) 112) = r at hr h3
    have hwr : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have hwr1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    refine ih (fun j hj => huse j (Nat.lt_succ_of_lt hj)) (Nat.add acc (Nat.mul w r)) (ts ++ scale w ts') ?_ ?_ ?_ ?_ h3
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hi p hp
      · exact scale_index hi' p hp
    · show acc + w * r = _
      rw [pack_append, sumc_append, pack_scale, sumc_scale, hacc, hr]
      ring
    · rw [val_append, val_scale]
      have : (w : ℝ) * val (uOf a x) ts' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwr hv'
      linarith
    · intro h
      rw [coef_append, coef_scale] at h
      rw [val_append, val_scale]
      have hmul : (w : ℝ) * val (uOf a x) ts' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwr hv'
      by_cases h0 : 0 < coef 580 ts
      · have := hs h0
        linarith
      · have h580 : 0 < coef 580 ts' := by
          apply Nat.pos_of_ne_zero
          intro e
          rw [e] at h
          omega
        have hneg := hs' h580
        have : (w : ℝ) * val (uOf a x) ts' ≤ 1 * val (uOf a x) ts' := by
          apply mul_le_mul_of_nonpos_right hwr1 (le_of_lt hneg)
        linarith

theorem sumGo_false {P : Par} {t : Nat} {a : ℝ} {x : Nat → ℝ} {fs : List (List Nat)} {X : Nat}
    (hS : AngleSat P t a x) (hF : ∀ f ∈ fs, Face t f) :
    ∀ (m acc : Nat) (ts : List (Nat × Nat)), (∀ p ∈ ts, p.1 < 581) → acc = pack ts + sumc ts * BB ^ 581 →
      val (uOf a x) ts ≤ 0 → (0 < coef 580 ts → val (uOf a x) ts < 0) →
      sumGo P t fs (cornersAll fs) X m acc = true → False :=
  fun m => sumGo_false_on (hS.onRows (fun _ _ => true)) hF m (fun _ _ => rfl)

/-! ## The theorems -/

/-- **Soundness of the test of the angle systems.** If the test accepts a hint for the map `t`, then no numbers
`a`, `x` satisfy the angle system of `t` with the parameters `P`. -/
theorem angleB_sound {P : Par} {t h : Nat} (hb : angleB P t h = true) : Infeasible P t := by
  rintro ⟨a, x, hS⟩
  obtain ⟨hf, hs⟩ := band_true (hb : band (allL (facesOf8 (fld h 0 6) (Nat.shiftRight h 16)) (fun f => faceB t f))
    (sumGo P t (facesOf8 (fld h 0 6) (Nat.shiftRight h 16))
      (cornersAll (facesOf8 (fld h 0 6) (Nat.shiftRight h 16)))
      (Nat.shiftRight h (Nat.add 16 (Nat.mul 84 (fld h 0 6)))) (fld h 6 10) 0) = true)
  have hF : ∀ f ∈ facesOf8 (fld h 0 6) (Nat.shiftRight h 16), Face t f := fun f hf' => faceB_true (allL_true hf f hf')
  exact sumGo_false hS hF _ 0 [] (fun p hp => by cases hp) (by simp [pack, sumc]) (by simp [val])
    (by intro h; simp [coef] at h) hs

/-- A positive-weight hint needs only the face rows whose kinds and side
counts occur in its instruction stream. -/
theorem angleB_sound_on {P : Par} {t h : Nat} {allows : Nat → Nat → Bool}
    (hb : angleB P t h = true) (hu : usesOnlyRows allows h = true) {a : ℝ} {x : Nat → ℝ}
    (hsat : AngleSatOn P t a x allows) : False := by
  let fs := facesOf8 (fld h 0 6) (Nat.shiftRight h 16)
  let X := Nat.shiftRight h (16 + 84 * fld h 0 6)
  obtain ⟨hf,hs⟩ := band_true (hb : band (allL fs (fun f => faceB t f))
    (sumGo P t fs (cornersAll fs) X (fld h 6 10) 0) = true)
  have hF : ∀ f ∈ fs, Face t f := fun f hmem => faceB_true (allL_true hf f hmem)
  exact sumGo_false_on hsat hF _ (fun i hi => List.all_eq_true.mp hu i (List.mem_range.mpr hi))
    0 [] (by simp) (by simp [pack,sumc]) (by simp [val]) (by simp [coef]) hs

/-- The angle systems of the maps with the indices `is` of a table have no solutions. -/
theorem angleChunk_sound {P : Par} {tab is hs : List Nat} (h : angleChunk P tab is hs = true) :
    ∀ i ∈ is, Infeasible P (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => angleB P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact angleB_sound hh

end LinePackings.Certificates.Map
