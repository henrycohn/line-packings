module

public import LinePackings.Certificates.Map.AngleSound
public import LinePackings.Certificates.Map.GramStatement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-!
# Trees for inner products: soundness of the test

`gramB_sound`: if the test `gramB P t h` of `LinePackings.Certificates.Map.GramKernel` accepts a hint, then no numbers satisfy
the system `GramSat P t` of `LinePackings.Certificates.Map.GramStatement` (`GramInfeasible P t`).

**The proof.** Fix `c` and `g` with `GramSat P t c g`. A range `R` of the test *encloses* a real number `x` if
`lo ≤ 2^48 x + 2^49 ≤ hi` for its two ends (`Enc`). The leaves cover the range of `c`, hence `c` lies in the
range of a leaf (`gleaves_sound`). The invariant of the derivation of this leaf is that every slot of the state
encloses the inner product of its pair (`SInv`): it holds at the start (`ginit_inv`), and an accepted claim
preserves it (`sinv_upd`), since the claim encloses the inner product of its pair. For the latter, every kind is
a relation `± T = P Q / R - Z` of the system with positive `P` and `R`; the comparison of products of the test
holds at all points of the ranges if it holds at the end points that the signs select (`prodB_sound`), and it
gives the two bounds of the claim (`claimB_sound`). A contradiction of a derivation is an empty claim, a
reflection that fails for `g_kk = 1` (`conB_false`), or a negative minor (`minorB_false`).
-/

set_option exponentiation.threshold 30000

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Census.PackedDisk (nthN)

/-! ## Numbers -/

/-- The scale as a real number. -/
noncomputable def DR : ℝ := 281474976710656

theorem DR_pos : 0 < DR := by unfold DR; norm_num

theorem DN_cast : ((DN : Nat) : ℝ) = DR := by unfold DN DR; norm_num

theorem B1_cast : ((B1 : Nat) : ℝ) = 2 * DR := by unfold B1 DR; norm_num

theorem B2_cast : ((B2 : Nat) : ℝ) = 4 * DR := by unfold B2 DR; norm_num

theorem W52_eq : W52 = 2 ^ 52 := by unfold W52; norm_num

theorem M104_eq : M104 = 2 ^ 104 - 1 := by unfold M104; norm_num

theorem M104_lt : M104 < 2 ^ 104 := by unfold M104; norm_num

/-- The difference of natural numbers is at least the difference of the real numbers. -/
theorem cast_tsub_ge (a b : Nat) : (a : ℝ) - b ≤ ((a - b : Nat) : ℝ) := by
  rcases Nat.le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    push_cast
    linarith

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ble_false_lt {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  rcases Nat.lt_or_ge b a with h' | h'
  · exact h'
  · rw [Nat.ble_eq_true_of_le h'] at h
    cases h

theorem minN_eq (u v : Nat) : minN u v = min u v := by
  unfold minN
  cases h : Nat.ble u v with
  | true => exact (Nat.min_eq_left (Nat.le_of_ble_eq_true h)).symm
  | false => exact (Nat.min_eq_right (Nat.le_of_lt (ble_false_lt h))).symm

theorem maxN_eq (u v : Nat) : maxN u v = max u v := by
  unfold maxN
  cases h : Nat.ble u v with
  | true => exact (Nat.max_eq_right (Nat.le_of_ble_eq_true h)).symm
  | false => exact (Nat.max_eq_left (Nat.le_of_lt (ble_false_lt h))).symm

/-- A product of two numbers in intervals is at least one of the four products of the end points. -/
theorem mul_lower {a b c d X Y : ℝ} (h1 : a ≤ X) (h2 : X ≤ b) (h3 : c ≤ Y) (h4 : Y ≤ d) :
    ∃ p q, (p = a ∨ p = b) ∧ (q = c ∨ q = d) ∧ p * q ≤ X * Y := by
  rcases le_total 0 Y with hY | hY
  · have e1 : a * Y ≤ X * Y := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hY]
    rcases le_total 0 a with ha | ha
    · exact ⟨a, c, Or.inl rfl, Or.inl rfl, by nlinarith [mul_nonneg ha (sub_nonneg.mpr h3)]⟩
    · exact ⟨a, d, Or.inl rfl, Or.inr rfl, by nlinarith [mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr h4)]⟩
  · have e1 : b * Y ≤ X * Y := by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (neg_nonneg.mpr hY)]
    rcases le_total 0 b with hb | hb
    · exact ⟨b, c, Or.inr rfl, Or.inl rfl, by nlinarith [mul_nonneg hb (sub_nonneg.mpr h3)]⟩
    · exact ⟨b, d, Or.inr rfl, Or.inr rfl, by nlinarith [mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr h4)]⟩

/-- A product of two numbers in intervals is at most one of the four products of the end points. -/
theorem mul_upper {a b c d X Y : ℝ} (h1 : a ≤ X) (h2 : X ≤ b) (h3 : c ≤ Y) (h4 : Y ≤ d) :
    ∃ p q, (p = a ∨ p = b) ∧ (q = c ∨ q = d) ∧ X * Y ≤ p * q := by
  rcases le_total 0 Y with hY | hY
  · have e1 : X * Y ≤ b * Y := by nlinarith [mul_nonneg (sub_nonneg.mpr h2) hY]
    rcases le_total 0 b with hb | hb
    · exact ⟨b, d, Or.inr rfl, Or.inr rfl, by nlinarith [mul_nonneg hb (sub_nonneg.mpr h4)]⟩
    · exact ⟨b, c, Or.inr rfl, Or.inl rfl, by nlinarith [mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr h3)]⟩
  · have e1 : X * Y ≤ a * Y := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr hY)]
    rcases le_total 0 a with ha | ha
    · exact ⟨a, d, Or.inl rfl, Or.inr rfl, by nlinarith [mul_nonneg ha (sub_nonneg.mpr h4)]⟩
    · exact ⟨a, c, Or.inl rfl, Or.inl rfl, by nlinarith [mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr h3)]⟩

/-! ## Signs and inner products -/

/-- `1` for `true` and `-1` for `false`. -/
noncomputable def sg (pos : Bool) : ℝ := if pos = true then 1 else -1

theorem sg_true : sg true = 1 := ite_eq_left rfl

theorem sg_false : sg false = -1 := ite_eq_right (by decide)

theorem sg_even (s : Nat) : sg (evenB s) = sgnR s := by
  unfold sgnR
  by_cases h : s % 2 = 0
  · have e : evenB s = true := by
      show Nat.beq (s % 2) 0 = true
      rw [h]; rfl
    rw [e, sg_true, ite_eq_left h]
  · have e : evenB s = false := beq_false_of_ne h
    rw [e, sg_false, ite_eq_right h]

theorem sg_bounds (pos : Bool) {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) : -1 ≤ sg pos * x ∧ sg pos * x ≤ 1 := by
  cases pos with
  | true => rw [sg_true, one_mul]; exact ⟨hx1, hx2⟩
  | false => rw [sg_false]; constructor <;> linarith

/-! ## Ranges -/

/-- The range `R` encloses the real number `x`: its ends carry the offset `2^49`. -/
def Enc (R : Nat) (x : ℝ) : Prop := (rLo R : ℝ) ≤ DR * x + 2 * DR ∧ DR * x + 2 * DR ≤ (rHi R : ℝ)

theorem slo_true (R : Nat) : slo true R = rLo R := rfl

theorem slo_false (R : Nat) : slo false R = B2 - rHi R := rfl

theorem shi_true (R : Nat) : shi true R = rHi R := rfl

theorem shi_false (R : Nat) : shi false R = B2 - rLo R := rfl

/-- The signed ends of a range enclose the signed number. -/
theorem signed_enc {R : Nat} {x : ℝ} (h : Enc R x) (hx2 : x ≤ 1) (pos : Bool) :
    (slo pos R : ℝ) ≤ DR * (sg pos * x) + 2 * DR ∧ DR * (sg pos * x) + 2 * DR ≤ (shi pos R : ℝ) := by
  have hD := DR_pos
  obtain ⟨h1, h2⟩ := h
  cases pos with
  | true => rw [slo_true, shi_true, sg_true, one_mul]; exact ⟨h1, h2⟩
  | false =>
    rw [slo_false, shi_false, sg_false]
    constructor
    · rcases Nat.le_total (rHi R) B2 with hle | hle
      · rw [Nat.cast_sub hle, B2_cast]; linarith
      · rw [Nat.sub_eq_zero_of_le hle]
        push_cast
        nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hx2)]
    · have hlt : rLo R ≤ B2 := by
        have : (rLo R : ℝ) ≤ (B2 : ℝ) := by
          rw [B2_cast]; nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hx2)]
        exact_mod_cast this
      rw [Nat.cast_sub hlt, B2_cast]; linarith

/-- A range whose signed ends enclose the signed number encloses the number. -/
theorem enc_of_signed {C : Nat} {x : ℝ} (hx2 : x ≤ 1) (pos : Bool)
    (h1 : (slo pos C : ℝ) ≤ DR * (sg pos * x) + 2 * DR) (h2 : DR * (sg pos * x) + 2 * DR ≤ (shi pos C : ℝ)) :
    Enc C x := by
  have hD := DR_pos
  cases pos with
  | true =>
    rw [slo_true, sg_true, one_mul] at h1
    rw [shi_true, sg_true, one_mul] at h2
    exact ⟨h1, h2⟩
  | false =>
    rw [slo_false, sg_false] at h1
    rw [shi_false, sg_false] at h2
    have a1 := cast_tsub_ge B2 (rHi C)
    rw [B2_cast] at a1
    constructor
    · rcases Nat.le_total (rLo C) B2 with hle | hle
      · rw [Nat.cast_sub hle, B2_cast] at h2; linarith
      · rw [Nat.sub_eq_zero_of_le hle] at h2
        push_cast at h2
        exfalso
        nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hx2)]
    · linarith

theorem rLo_one : rLo ONE2 = 844424930131968 := by decide +kernel

theorem rHi_one : rHi ONE2 = 844424930131968 := by decide +kernel

theorem enc_one : Enc ONE2 1 := by
  unfold Enc
  rw [rLo_one, rHi_one]
  unfold DR
  norm_num

theorem slo_one (st : Bool) : (slo st ONE2 : ℝ) = DR * sg st + 2 * DR := by
  cases st with
  | true => rw [slo_true, rLo_one, sg_true]; unfold DR; norm_num
  | false => rw [slo_false, rHi_one, sg_false]; unfold DR B2; norm_num

/-! ## Comparisons of products -/

/-- The comparison of the test at the selected end points holds at all points of the ranges. -/
theorem prodB_sound {strict alo ahi b clo chi e : Nat} (h : prodB strict alo ahi b clo chi e = true)
    {A B C E : ℝ} (hA1 : (alo : ℝ) ≤ A) (hA2 : A ≤ ahi) (hApos : 1 ≤ alo)
    (hC1 : (clo : ℝ) ≤ C) (hC2 : C ≤ chi) (hCpos : 1 ≤ clo)
    (hB : (b : ℝ) - 4 * DR ≤ B) (hE : E ≤ (e : ℝ) - 4 * DR) : C * E + strict ≤ A * B := by
  have hA0 : (0 : ℝ) < A := lt_of_lt_of_le (by exact_mod_cast hApos) hA1
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le (by exact_mod_cast hCpos) hC1
  obtain ⟨as, has, hsa⟩ : ∃ as : Nat, (Bool.rec (motive := fun _ => Nat) ahi alo (Nat.ble B2 b)) = as ∧
      ((b : ℝ) - 4 * DR) * as ≤ A * ((b : ℝ) - 4 * DR) := by
    cases hb : Nat.ble B2 b with
    | true =>
      refine ⟨alo, rfl, ?_⟩
      have : (B2 : ℝ) ≤ b := by exact_mod_cast Nat.le_of_ble_eq_true hb
      rw [B2_cast] at this
      nlinarith [mul_nonneg (sub_nonneg.mpr this) (sub_nonneg.mpr hA1)]
    | false =>
      refine ⟨ahi, rfl, ?_⟩
      have : (b : ℝ) < B2 := by exact_mod_cast ble_false_lt hb
      rw [B2_cast] at this
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt this)) (sub_nonneg.mpr hA2)]
  obtain ⟨cs, hcs, hsc⟩ : ∃ cs : Nat, (Bool.rec (motive := fun _ => Nat) clo chi (Nat.ble B2 e)) = cs ∧
      C * ((e : ℝ) - 4 * DR) ≤ ((e : ℝ) - 4 * DR) * cs := by
    cases he : Nat.ble B2 e with
    | true =>
      refine ⟨chi, rfl, ?_⟩
      have : (B2 : ℝ) ≤ e := by exact_mod_cast Nat.le_of_ble_eq_true he
      rw [B2_cast] at this
      nlinarith [mul_nonneg (sub_nonneg.mpr this) (sub_nonneg.mpr hC2)]
    | false =>
      refine ⟨clo, rfl, ?_⟩
      have : (e : ℝ) < B2 := by exact_mod_cast ble_false_lt he
      rw [B2_cast] at this
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt this)) (sub_nonneg.mpr hC1)]
  unfold prodB at h
  rw [has, hcs] at h
  have hn : e * cs + B2 * as + strict ≤ b * as + B2 * cs := Nat.le_of_ble_eq_true h
  have hr : ((e * cs + B2 * as + strict : Nat) : ℝ) ≤ ((b * as + B2 * cs : Nat) : ℝ) := by exact_mod_cast hn
  push_cast at hr
  rw [B2_cast] at hr
  nlinarith [mul_nonneg hC0.le (sub_nonneg.mpr hE), mul_nonneg hA0.le (sub_nonneg.mpr hB)]

/-- An accepted claim for `T` encloses `T`, given the relation `± T = P (± X ± Y) / R - (± Z)` at the scale of
the test and the ranges of its terms. -/
theorem claimB_sound {plo phi rlo rhi : Nat} {sx sy sz st : Bool} {x y z C old : Nat}
    (h : claimB plo phi rlo rhi sx sy sz st x y z C old = true) {P R X Y Z T : ℝ}
    (hP1 : (plo : ℝ) ≤ P) (hP2 : P ≤ phi) (hR1 : (rlo : ℝ) ≤ R) (hR2 : R ≤ rhi)
    (hX : Enc x X) (hX2 : X ≤ 1) (hY : Enc y Y) (hY2 : Y ≤ 1) (hZ : Enc z Z) (hZ2 : Z ≤ 1)
    (hT : Enc old T) (hT2 : T ≤ 1)
    (rel : R * (DR * (sg st * T) + DR * (sg sz * Z)) = P * (DR * (sg sx * X) + DR * (sg sy * Y))) :
    Enc C T := by
  obtain ⟨hp, h'⟩ := band_true h
  obtain ⟨hr, h''⟩ := band_true h'
  obtain ⟨hlo, hhi⟩ := band_true h''
  have hp' : 1 ≤ plo := Nat.le_of_ble_eq_true hp
  have hr' : 1 ≤ rlo := Nat.le_of_ble_eq_true hr
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by exact_mod_cast hr') hR1
  obtain ⟨x1, x2⟩ := signed_enc hX hX2 sx
  obtain ⟨y1, y2⟩ := signed_enc hY hY2 sy
  obtain ⟨z1, z2⟩ := signed_enc hZ hZ2 sz
  obtain ⟨t1, t2⟩ := signed_enc hT hT2 st
  refine enc_of_signed hT2 st ?_ ?_
  · rcases bor_true hlo with hl | hl
    · have : (slo st C : ℝ) ≤ slo st old := by exact_mod_cast Nat.le_of_ble_eq_true hl
      linarith
    · have hb : ((slo sx x + slo sy y : Nat) : ℝ) - 4 * DR ≤ DR * (sg sx * X) + DR * (sg sy * Y) := by
        push_cast; linarith
      have he : (slo st C : ℝ) - 2 * DR + DR * (sg sz * Z) ≤ ((slo st C + shi sz z : Nat) : ℝ) - 4 * DR := by
        push_cast; linarith
      have key := prodB_sound hl hP1 hP2 hp' hR1 hR2 hr' hb he
      rw [← rel] at key
      push_cast at key
      have := le_of_mul_le_mul_left (by linarith : R * ((slo st C : ℝ) - 2 * DR + DR * (sg sz * Z))
        ≤ R * (DR * (sg st * T) + DR * (sg sz * Z))) hR0
      linarith
  · rcases bor_true hhi with hl | hl
    · have : (shi st old : ℝ) ≤ shi st C := by exact_mod_cast Nat.le_of_ble_eq_true hl
      linarith
    · have hb : ((shi st C + slo sz z : Nat) : ℝ) - 4 * DR ≤ (shi st C : ℝ) - 2 * DR + DR * (sg sz * Z) := by
        push_cast; linarith
      have he : DR * (sg sx * X) + DR * (sg sy * Y) ≤ ((shi sx x + shi sy y : Nat) : ℝ) - 4 * DR := by
        push_cast; linarith
      have key := prodB_sound hl hR1 hR2 hr' hP1 hP2 hp' hb he
      rw [← rel] at key
      push_cast at key
      have := le_of_mul_le_mul_left (by linarith : R * (DR * (sg st * T) + DR * (sg sz * Z))
        ≤ R * ((shi st C : ℝ) - 2 * DR + DR * (sg sz * Z))) hR0
      linarith

/-- The relation `± 1 = P (± X ± Y) / R - (± Z)` does not hold if the test finds that it fails on the ranges. -/
theorem conB_false {plo phi rlo rhi : Nat} {sx sy sz st : Bool} {x y z : Nat}
    (h : conB plo phi rlo rhi sx sy sz st x y z = true) {P R X Y Z : ℝ}
    (hP1 : (plo : ℝ) ≤ P) (hP2 : P ≤ phi) (hR1 : (rlo : ℝ) ≤ R) (hR2 : R ≤ rhi)
    (hX : Enc x X) (hX2 : X ≤ 1) (hY : Enc y Y) (hY2 : Y ≤ 1) (hZ : Enc z Z) (hZ2 : Z ≤ 1)
    (rel : R * (DR * sg st + DR * (sg sz * Z)) = P * (DR * (sg sx * X) + DR * (sg sy * Y))) : False := by
  obtain ⟨hp, h'⟩ := band_true h
  obtain ⟨hr, h''⟩ := band_true h'
  have hp' : 1 ≤ plo := Nat.le_of_ble_eq_true hp
  have hr' : 1 ≤ rlo := Nat.le_of_ble_eq_true hr
  obtain ⟨x1, x2⟩ := signed_enc hX hX2 sx
  obtain ⟨y1, y2⟩ := signed_enc hY hY2 sy
  obtain ⟨z1, z2⟩ := signed_enc hZ hZ2 sz
  have one := slo_one st
  rcases bor_true h'' with hl | hl
  · have hb : ((slo sx x + slo sy y : Nat) : ℝ) - 4 * DR ≤ DR * (sg sx * X) + DR * (sg sy * Y) := by
      push_cast; linarith
    have he : DR * sg st + DR * (sg sz * Z) ≤ ((slo st ONE2 + shi sz z : Nat) : ℝ) - 4 * DR := by
      push_cast; linarith
    have key := prodB_sound hl hP1 hP2 hp' hR1 hR2 hr' hb he
    rw [← rel] at key
    push_cast at key
    linarith
  · have hb : ((slo st ONE2 + slo sz z : Nat) : ℝ) - 4 * DR ≤ DR * sg st + DR * (sg sz * Z) := by
      push_cast; linarith
    have he : DR * (sg sx * X) + DR * (sg sy * Y) ≤ ((shi sx x + shi sy y : Nat) : ℝ) - 4 * DR := by
      push_cast; linarith
    have key := prodB_sound hl hR1 hR2 hr' hP1 hP2 hp' hb he
    rw [← rel] at key
    push_cast at key
    linarith

/-- The claim of an edge, of a fan or of a sector: each end is that of the earlier range or passes its test. -/
theorem endsB_sound {st : Bool} {C old : Nat} {lo hi : Nat → Bool} (h : endsB st C old lo hi = true) {T : ℝ}
    (hT : Enc old T) (hT2 : T ≤ 1)
    (hlo : lo (slo st C) = true → (slo st C : ℝ) ≤ DR * (sg st * T) + 2 * DR)
    (hhi : hi (shi st C) = true → DR * (sg st * T) + 2 * DR ≤ (shi st C : ℝ)) : Enc C T := by
  obtain ⟨hl, hh⟩ := band_true h
  obtain ⟨t1, t2⟩ := signed_enc hT hT2 st
  refine enc_of_signed hT2 st ?_ ?_
  · rcases bor_true hl with hl | hl
    · have : (slo st C : ℝ) ≤ slo st old := by exact_mod_cast Nat.le_of_ble_eq_true hl
      linarith
    · exact hlo hl
  · rcases bor_true hh with hh | hh
    · have : (shi st old : ℝ) ≤ shi st C := by exact_mod_cast Nat.le_of_ble_eq_true hh
      linarith
    · exact hhi hh

/-! ## The state -/

/-- The slot of a state with the index `s`. -/
def slotI (S s : Nat) : Nat := (S >>> (104 * s)) &&& M104

theorem slot_eq (S p q : Nat) : slot S p q = slotI S (16 * p + q) := rfl

theorem M104_testBit (i : Nat) : M104.testBit i = decide (i < 104) := by
  rw [M104_eq, Nat.testBit_two_pow_sub_one]

theorem slotI_testBit (S s i : Nat) :
    (slotI S s).testBit i = (decide (i < 104) && S.testBit (104 * s + i)) := by
  unfold slotI
  rw [Nat.testBit_and, Nat.testBit_shiftRight, M104_testBit, Bool.and_comm]

theorem slotI_lt (S s : Nat) : slotI S s < 2 ^ 104 :=
  Nat.lt_of_le_of_lt Nat.and_le_right M104_lt

theorem slotI_div (S s : Nat) : slotI S s = S / 2 ^ (104 * s) % 2 ^ 104 := by
  unfold slotI
  rw [M104_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem testBit_high {C i : Nat} (hC : C < 2 ^ 104) (hi : 104 ≤ i) : C.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hC (Nat.pow_le_pow_right (by decide) hi))

theorem upd_eq (S s C : Nat) : upd S s C = S ^^^ ((slotI S s ^^^ C) <<< (104 * s)) := rfl

/-- A change of a slot changes this slot only. -/
theorem slotI_upd {S s C : Nat} (hC : C < 2 ^ 104) (s' : Nat) :
    slotI (upd S s C) s' = if s' = s then C else slotI S s' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [slotI_testBit, upd_eq, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, slotI_testBit]
  by_cases hi : i < 104
  · by_cases hs : s' = s
    · subst hs
      rw [ite_eq_left rfl]
      have e : 104 * s' + i - 104 * s' = i := by omega
      have e2 : decide (104 * s' + i ≥ 104 * s') = true := decide_eq_true (by omega)
      rw [e, e2, decide_eq_true hi]
      cases S.testBit (104 * s' + i) <;> cases C.testBit i <;> rfl
    · rw [ite_eq_right hs, slotI_testBit, decide_eq_true hi]
      rcases Nat.lt_or_gt_of_ne hs with h | h
      · have e2 : decide (104 * s' + i ≥ 104 * s) = false := decide_eq_false (by omega)
        rw [e2]
        cases S.testBit (104 * s' + i) <;> rfl
      · have e3 : decide (104 * s' + i - 104 * s < 104) = false := decide_eq_false (by omega)
        have e4 : C.testBit (104 * s' + i - 104 * s) = false := testBit_high hC (by omega)
        rw [e3, e4]
        cases S.testBit (104 * s' + i) <;> cases decide (104 * s' + i ≥ 104 * s) <;> rfl
  · have hfalse : (if s' = s then C else slotI S s').testBit i = false := by
      split
      · exact testBit_high hC (by omega)
      · rw [slotI_testBit, decide_eq_false hi]; rfl
    rw [hfalse, decide_eq_false hi]
    rfl

/-- A claim for a pair changes the two slots of this pair. -/
theorem slot_upd2 {S p q C : Nat} (hp : p < 16) (hq : q < 16) (hC : C < 2 ^ 104) {p' q' : Nat}
    (hq' : q' < 16) :
    slot (upd2 S (16 * p + q) C) p' q'
      = if (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) then C else slot S p' q' := by
  have e : upd2 S (16 * p + q) C = upd (upd S (16 * p + q) C) (16 * q + p) C := by
    show upd (upd S (16 * p + q) C) (16 * ((16 * p + q) % 16) + (16 * p + q) / 16) C = _
    have e1 : (16 * p + q) % 16 = q := by omega
    have e2 : (16 * p + q) / 16 = p := by omega
    rw [e1, e2]
  rw [e, slot_eq, slotI_upd hC, slotI_upd hC, slot_eq]
  by_cases h1 : 16 * p' + q' = 16 * q + p
  · have : p' = q ∧ q' = p := by omega
    rw [ite_eq_left h1, ite_eq_left (Or.inr this)]
  · rw [ite_eq_right h1]
    by_cases h2 : 16 * p' + q' = 16 * p + q
    · have : p' = p ∧ q' = q := by omega
      rw [ite_eq_left h2, ite_eq_left (Or.inl this)]
    · rw [ite_eq_right h2, ite_eq_right]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h2 rfl
      · exact h1 rfl

/-- The number with the digits `d 0`, …, `d (n - 1)` in the base `2^104`. -/
def repf (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => repf d n + d n * 2 ^ (104 * n)

theorem repf_lt {d : Nat → Nat} (hd : ∀ s, d s < 2 ^ 104) : ∀ n, repf d n < 2 ^ (104 * n)
  | 0 => by show 0 < 2 ^ (104 * 0); exact Nat.two_pow_pos _
  | n + 1 => by
    have ih := repf_lt hd n
    have h := hd n
    show repf d n + d n * 2 ^ (104 * n) < 2 ^ (104 * (n + 1))
    have e : 2 ^ (104 * (n + 1)) = 2 ^ 104 * 2 ^ (104 * n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [e]
    have h' : (d n + 1) * 2 ^ (104 * n) ≤ 2 ^ 104 * 2 ^ (104 * n) := Nat.mul_le_mul_right _ h
    have e' : (d n + 1) * 2 ^ (104 * n) = d n * 2 ^ (104 * n) + 2 ^ (104 * n) := by ring
    omega

theorem repf_digit {d : Nat → Nat} (hd : ∀ s, d s < 2 ^ 104) : ∀ {n s : Nat}, s < n →
    repf d n / 2 ^ (104 * s) % 2 ^ 104 = d s
  | 0, s, hs => absurd hs (Nat.not_lt_zero s)
  | n + 1, s, hs => by
    show (repf d n + d n * 2 ^ (104 * n)) / 2 ^ (104 * s) % 2 ^ 104 = d s
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
    · have ih := repf_digit hd h
      have e : d n * 2 ^ (104 * n) = (d n * 2 ^ (104 * (n - s - 1)) * 2 ^ 104) * 2 ^ (104 * s) := by
        have : 104 * n = 104 * (n - s - 1) + 104 + 104 * s := by omega
        rw [this, Nat.pow_add, Nat.pow_add]; ring
      rw [e, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right, ih]
    · subst h
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (repf_lt hd s), Nat.zero_add,
        Nat.mod_eq_of_lt (hd s)]

theorem repf_lin (a : Nat) (e o : Nat → Nat) : ∀ n, a * repf e n + repf o n = repf (fun s => a * e s + o s) n
  | 0 => rfl
  | n + 1 => by
    have ih := repf_lin a e o n
    show a * (repf e n + e n * 2 ^ (104 * n)) + (repf o n + o n * 2 ^ (104 * n))
      = repf (fun s => a * e s + o s) n + (a * e n + o n) * 2 ^ (104 * n)
    rw [← ih]; ring

theorem KOFF_eq : KOFF = repf (fun s => if s % 17 = 0 then 0 else 1) 256 := by decide +kernel

theorem KDIAG1_eq : KDIAG1 = repf (fun s => if s % 17 = 0 then ONE2 else 0) 256 := by decide +kernel

theorem ONE2_lt : ONE2 < 2 ^ 104 := by unfold ONE2; norm_num

/-- The range `[-chi, chi]`. -/
def cPat (chi : Nat) : Nat := (B1 - chi) + (B1 + chi) * W52

theorem cPat_lo (chi : Nat) : rLo (cPat chi) = B1 - chi := by
  show ((B1 - chi) + (B1 + chi) * W52) % W52 = B1 - chi
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  unfold B1 W52; omega

theorem cPat_hi (chi : Nat) : rHi (cPat chi) = B1 + chi := by
  show ((B1 - chi) + (B1 + chi) * W52) / W52 = B1 + chi
  have hW : 0 < W52 := by unfold W52; decide
  rw [Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt, Nat.zero_add]
  unfold B1 W52; omega

theorem cPat_lt {chi : Nat} (hchi : 4 * chi ≤ 3 * DN) : cPat chi < 2 ^ 104 := by
  have h1 : B1 - chi < W52 := by unfold B1 W52; omega
  have h2 : B1 + chi + 1 ≤ W52 := by unfold B1 W52; unfold DN at hchi; omega
  have h3 : (B1 + chi + 1) * W52 ≤ W52 * W52 := Nat.mul_le_mul_right _ h2
  have e : W52 * W52 = 2 ^ 104 := by unfold W52; norm_num
  have e' : (B1 + chi + 1) * W52 = (B1 + chi) * W52 + W52 := by ring
  unfold cPat
  omega

/-- The slots of the state at the start. -/
theorem ginit_slot {chi : Nat} (hchi : 4 * chi ≤ 3 * DN) {p q : Nat} (hp : p < 16) (hq : q < 16) :
    slot (ginit chi) p q = if p = q then ONE2 else cPat chi := by
  have e : ginit chi
      = repf (fun s => cPat chi * (if s % 17 = 0 then 0 else 1) + (if s % 17 = 0 then ONE2 else 0)) 256 := by
    show cPat chi * KOFF + KDIAG1 = _
    rw [KOFF_eq, KDIAG1_eq, repf_lin]
  have hd : ∀ s, cPat chi * (if s % 17 = 0 then 0 else 1) + (if s % 17 = 0 then ONE2 else 0) < 2 ^ 104 := by
    intro s
    by_cases h : s % 17 = 0
    · rw [ite_eq_left h, ite_eq_left h, Nat.mul_zero, Nat.zero_add]; exact ONE2_lt
    · rw [ite_eq_right h, ite_eq_right h, Nat.mul_one, Nat.add_zero]; exact cPat_lt hchi
  have hs : 16 * p + q < 256 := by omega
  have key := repf_digit (d := fun s => cPat chi * (if s % 17 = 0 then 0 else 1) + (if s % 17 = 0 then ONE2 else 0))
    hd hs
  rw [slot_eq, slotI_div, e, key]
  by_cases hpq : p = q
  · have h : (16 * p + q) % 17 = 0 := by omega
    show cPat chi * (if (16 * p + q) % 17 = 0 then 0 else 1) + (if (16 * p + q) % 17 = 0 then ONE2 else 0) = _
    rw [ite_eq_left hpq, ite_eq_left h, ite_eq_left h, Nat.mul_zero, Nat.zero_add]
  · have h : ¬ (16 * p + q) % 17 = 0 := by omega
    show cPat chi * (if (16 * p + q) % 17 = 0 then 0 else 1) + (if (16 * p + q) % 17 = 0 then ONE2 else 0) = _
    rw [ite_eq_right hpq, ite_eq_right h, ite_eq_right h, Nat.mul_one, Nat.add_zero]

/-! ## The invariant of a derivation -/

/-- Every slot of the state encloses the inner product of its pair. -/
def SInv (t : Nat) (g : Nat → Nat → ℝ) (S : Nat) : Prop :=
  ∀ p q, p < nv t → q < nv t → Enc (slot S p q) (gg g p q)

/-- The result of the test of an entry with the claim `C`: it is not `1`, and a result `s + 2` names a pair
of vertices whose inner product the claim encloses. -/
def StepOk (t : Nat) (g : Nat → Nat → ℝ) (C r : Nat) : Prop :=
  (r = 1 → False) ∧ ∀ s, r = s + 2 → ∃ p q, s = 16 * p + q ∧ p < nv t ∧ q < nv t ∧ Enc C (gg g p q)

theorem stepOk_zero {t : Nat} {g : Nat → Nat → ℝ} {C : Nat} : StepOk t g C 0 :=
  ⟨fun h => absurd h (by decide), fun s h => absurd h (by omega)⟩

theorem xC_lt (E : Nat) : xC E < 2 ^ 104 := Nat.lt_of_le_of_lt Nat.and_le_right M104_lt

/-- An accepted claim preserves the invariant. -/
theorem sinv_upd {t : Nat} {g : Nat → Nat → ℝ} {S p q C : Nat} (hnv : nv t ≤ 12) (hI : SInv t g S)
    (hp : p < nv t) (hq : q < nv t) (hC : C < 2 ^ 104) (henc : Enc C (gg g p q)) :
    SInv t g (upd2 S (16 * p + q) C) := by
  intro p' q' hp' hq'
  rw [slot_upd2 (by omega) (by omega) hC (by omega)]
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact henc
    · rw [gg_comm]; exact henc
  · exact hI p' q' hp' hq'

theorem verdict_ok {t : Nat} {g : Nat → Nat → ℝ} {ok : Bool} {p q C : Nat}
    (h : ok = true → p ≠ q → p < nv t ∧ q < nv t ∧ Enc C (gg g p q)) :
    StepOk t g C (verdict ok p q C) := by
  unfold verdict
  cases hpq : Nat.beq p q with
  | true => exact stepOk_zero
  | false =>
    have hne : p ≠ q := fun e => by rw [e, Nat.beq_refl] at hpq; cases hpq
    cases hok : ok with
    | false => exact stepOk_zero
    | true =>
      obtain ⟨hp, hq, henc⟩ := h hok hne
      cases hle : Nat.ble (Nat.mod C W52) (Nat.div C W52) with
      | false =>
        refine ⟨fun _ => ?_, fun s hs => ?_⟩
        · have h12 : (rLo C : ℝ) ≤ rHi C := le_trans henc.1 henc.2
          have h12' : rLo C ≤ rHi C := by exact_mod_cast h12
          have : rHi C < rLo C := ble_false_lt hle
          omega
        · have hs' : 1 = s + 2 := hs
          omega
      | true =>
        refine ⟨fun h1 => ?_, fun s hs => ⟨p, q, ?_, hp, hq, henc⟩⟩
        · have h1' : 2 + (16 * p + q) = 1 := h1
          omega
        · have hs' : 2 + (16 * p + q) = s + 2 := hs
          omega

section Kinds

variable {P : GPar} {t : Nat} {c : ℝ} {g : Nat → Nat → ℝ} {clo chi S : Nat}

/-- The bounds of all inner products of vertices. -/
theorem gg_bounds (hS : GramSat P t c g) {p q : Nat} (hp : p < nv t) (hq : q < nv t) :
    -c ≤ gg g p q ∧ gg g p q ≤ c ∨ gg g p q = 1 := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · left; rw [gg_lt g h]; exact hS.abs p q h hq
  · right; rw [h]; exact gg_self g q
  · left; rw [gg_comm, gg_lt g h]; exact hS.abs q p h hp

theorem gg_one (hS : GramSat P t c g) (hc1 : c ≤ 1) {p q : Nat} (hp : p < nv t) (hq : q < nv t) :
    -1 ≤ gg g p q ∧ gg g p q ≤ 1 := by
  rcases gg_bounds hS hp hq with ⟨h1, h2⟩ | h
  · exact ⟨by linarith, by linarith⟩
  · rw [h]; exact ⟨by norm_num, le_refl 1⟩

/-- The state at the start satisfies the invariant. -/
theorem ginit_inv (hS : GramSat P t c g) (hnv : nv t ≤ 12) (h2 : DR * c ≤ chi)
    (hchi : 4 * chi ≤ 3 * DN) : SInv t g (ginit chi) := by
  have hD := DR_pos
  intro p q hp hq
  rw [ginit_slot hchi (by omega) (by omega)]
  split
  · rename_i h
    rw [h, gg_self]; exact enc_one
  · rename_i h
    have hb : -c ≤ gg g p q ∧ gg g p q ≤ c := by
      rcases Nat.lt_or_gt_of_ne h with h' | h'
      · rw [gg_lt g h']; exact hS.abs p q h' hq
      · rw [gg_comm, gg_lt g h']; exact hS.abs q p h' hp
    have hle : chi ≤ B1 := by unfold B1; unfold DN at hchi; omega
    unfold Enc
    rw [cPat_lo, cPat_hi, Nat.cast_sub hle]
    push_cast
    rw [B1_cast]
    constructor
    · nlinarith [mul_nonneg hD.le (sub_nonneg.mpr (by linarith [hb.1] : (0 : ℝ) ≤ gg g p q + c))]
    · nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hb.2)]

/-- The range of `1 ± x` between the ends of the test. -/
theorem dbound {R : Nat} {x : ℝ} (hE : Enc R x) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (pos : Bool) :
    ((slo pos R - DN : Nat) : ℝ) ≤ DR * (1 + sg pos * x) ∧ DR * (1 + sg pos * x) ≤ ((shi pos R - DN : Nat) : ℝ) := by
  have hD := DR_pos
  obtain ⟨s1, s2⟩ := signed_enc hE hx2 pos
  obtain ⟨b1, b2⟩ := sg_bounds pos hx1 hx2
  constructor
  · rcases Nat.le_total DN (slo pos R) with h | h
    · rw [Nat.cast_sub h, DN_cast]; linarith
    · rw [Nat.sub_eq_zero_of_le h]
      push_cast
      nlinarith [mul_nonneg hD.le (by linarith : (0 : ℝ) ≤ 1 + sg pos * x)]
  · have h : DN ≤ shi pos R := by
      have : (DN : ℝ) ≤ (shi pos R : ℝ) := by
        rw [DN_cast]
        nlinarith [mul_nonneg hD.le (by linarith : (0 : ℝ) ≤ 1 + sg pos * x)]
      exact_mod_cast this
    rw [Nat.cast_sub h, DN_cast]; linarith

theorem c2_lo (h1 : (clo : ℝ) ≤ DR * c) : ((Nat.mul 2 clo : Nat) : ℝ) ≤ 2 * DR * c := by
  show ((2 * clo : Nat) : ℝ) ≤ 2 * DR * c
  push_cast; linarith

theorem c2_hi (h2 : DR * c ≤ chi) : 2 * DR * c ≤ ((Nat.mul 2 chi : Nat) : ℝ) := by
  show 2 * DR * c ≤ ((2 * chi : Nat) : ℝ)
  push_cast; linarith

/-- A positive quadrilateral of the test is one of the statement. -/
theorem quadB_true {a b tt fl : Nat} (h : quadB t a b tt fl = true) : PosQuad t a b tt fl := by
  obtain ⟨h1, h234⟩ := band_true h
  obtain ⟨h2, h34⟩ := band_true h234
  obtain ⟨h3, h4⟩ := band_true h34
  have hm : dmask t &&& qmask a b tt fl = qmask a b tt fl := Nat.eq_of_beq_eq_true h1
  have hbit : ∀ d, (qmask a b tt fl).testBit d = true → Dart t d := by
    intro d hd
    apply (dmask_testBit t d).mp
    have e := congrArg (fun m => m.testBit d) hm
    simp only [Nat.testBit_and, hd, Bool.and_true] at e
    exact e
  have qm : ∀ d, (qmask a b tt fl).testBit d
      = ((decide (a = d) || decide (b = d)) || (decide (24 * tt + 2 * hd a + (a + fl) % 2 = d)
        || decide (24 * tt + 2 * hd b + (b + fl) % 2 = d))) := by
    intro d
    show ((1 <<< a ||| 1 <<< b) ||| (1 <<< (24 * tt + 2 * hd a + (a + fl) % 2)
      ||| 1 <<< (24 * tt + 2 * hd b + (b + fl) % 2))).testBit d = _
    simp only [Nat.testBit_or, one_shl_testBit]
  refine ⟨hbit a (by rw [qm]; simp), hbit b (by rw [qm]; simp), Nat.eq_of_beq_eq_true h2, ?_, ?_, ?_, ?_⟩
  · intro e
    have := bnot_true h3
    rw [e, Nat.beq_refl] at this
    cases this
  · intro e
    have h4' : Nat.beq (a / 24) tt = false := bnot_true h4
    rw [e, Nat.beq_refl] at h4'
    cases h4'
  · have e : 24 * tt + 2 * hd a + (a % 2 + fl) % 2 = 24 * tt + 2 * hd a + (a + fl) % 2 := by omega
    rw [e]; exact hbit _ (by rw [qm]; simp)
  · have e : 24 * tt + 2 * hd b + (b % 2 + fl) % 2 = 24 * tt + 2 * hd b + (b + fl) % 2 := by omega
    rw [e]; exact hbit _ (by rw [qm]; simp)

/-- The bits of the mask of `n ≤ 12` vertices, by evaluation. -/
theorem wmask_bit : ∀ n, n < 13 → ∀ i, i < 288 → (wmask n).testBit i = true → i / 24 < n ∧ i % 24 < 2 * n := by
  decide +kernel

/-- The ends of all darts are vertices, and there are at most twelve vertices. -/
theorem wfB_true (h : wfB t = true) : nv t ≤ 12 ∧ ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t := by
  obtain ⟨h1, h2⟩ := band_true h
  have hnv : nv t ≤ 12 := Nat.le_of_ble_eq_true h1
  have hm : dmask t &&& wmask (nv t) = dmask t := Nat.eq_of_beq_eq_true h2
  refine ⟨hnv, fun i hi => ?_⟩
  have h288 : i < 288 := (dart_iff.mp hi).1
  have hbit : (dmask t).testBit i = true := (dmask_testBit t i).mpr hi
  have hb2 : (wmask (nv t)).testBit i = true := by
    have e := congrArg (fun m => m.testBit i) hm
    simp only [Nat.testBit_and, hbit, Bool.true_and] at e
    exact e
  obtain ⟨a, b⟩ := wmask_bit (nv t) (by omega) i h288 hb2
  refine ⟨a, ?_⟩
  show (i % 24) / 2 < nv t
  omega

/-- The reflection of a positive quadrilateral in each of its four forms: the function `k` of the test
receives ranges that enclose the terms of the relation `± g_pk = P (± X ± Y) / R - (± Z)`. -/
theorem reflF_spec (hS : GramSat P t c g) (hI : SInv t g S) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) {a b tt fl kk : Nat} (hq : PosQuad t a b tt fl)
    (hk : kk < nv t) (hu : hd a < nv t) (hw : hd b < nv t) (hv : a / 24 < nv t) (htt : tt < nv t) (form : Nat)
    (k : Nat → Nat → Nat → Nat → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Nat → Nat) (Φ : Nat → Prop)
    (hΦ : ∀ (plo phi rlo rhi : Nat) (sx sy sz st : Bool) (x y z p : Nat) (Pv Rv X Y Z : ℝ),
      p < nv t → (plo : ℝ) ≤ Pv → Pv ≤ phi → (rlo : ℝ) ≤ Rv → Rv ≤ rhi →
      Enc x X → X ≤ 1 → Enc y Y → Y ≤ 1 → Enc z Z → Z ≤ 1 →
      Rv * (DR * (sg st * gg g p kk) + DR * (sg sz * Z)) = Pv * (DR * (sg sx * X) + DR * (sg sy * Y)) →
      Φ (k plo phi rlo rhi sx sy sz st x y z p)) :
    Φ (reflF form clo chi S a b tt fl kk k) := by
  have R := hS.refl a b tt fl kk hq hk
  have buw := gg_one hS hc1 hu hw
  obtain ⟨d1, d2⟩ := dbound (hI (hd a) (hd b) hu hw) buw.1 buw.2 (evenB (Nat.add a b))
  have ea : sg (evenB (Nat.add a b)) = sgnR (a + b) := sg_even (a + b)
  rw [ea] at d1 d2
  have bu := gg_one hS hc1 hu hk
  have bw := gg_one hS hc1 hw hk
  have bv := gg_one hS hc1 hv hk
  have bt := gg_one hS hc1 htt hk
  have p1 := c2_lo h1
  have p2 := c2_hi h2
  unfold reflF
  cases h0 : Nat.beq form 0 with
  | true =>
    refine hΦ _ _ _ _ _ _ _ _ _ _ _ _ (2 * DR * c) (DR * (1 + sgnR (a + b) * gg g (hd a) (hd b)))
      (gg g (hd a) kk) (gg g (hd b) kk) (gg g tt kk) hv p1 p2 d1 d2 (hI _ _ hu hk) bu.2
      (hI _ _ hw hk) bw.2 (hI _ _ htt hk) bt.2 ?_
    rw [sg_even, sg_even, sg_even, sg_true, one_mul]
    linear_combination DR * DR * R
  | false =>
    cases h1' : Nat.beq form 1 with
    | true =>
      refine hΦ _ _ _ _ _ _ _ _ _ _ _ _ (2 * DR * c) (DR * (1 + sgnR (a + b) * gg g (hd a) (hd b)))
        (gg g (hd a) kk) (gg g (hd b) kk) (gg g (a / 24) kk) htt p1 p2 d1 d2 (hI _ _ hu hk) bu.2
        (hI _ _ hw hk) bw.2 (hI _ _ hv hk) bv.2 ?_
      rw [sg_even, sg_even, sg_even, sg_true, one_mul]
      linear_combination DR * DR * R
    | false =>
      cases h2' : Nat.beq form 2 with
      | true =>
        refine hΦ _ _ _ _ _ _ _ _ _ _ _ _ (DR * (1 + sgnR (a + b) * gg g (hd a) (hd b))) (2 * DR * c)
          (gg g (a / 24) kk) (gg g tt kk) (gg g (hd b) kk) hu d1 d2 p1 p2 (hI _ _ hv hk) bv.2
          (hI _ _ htt hk) bt.2 (hI _ _ hw hk) bw.2 ?_
        rw [sg_even, sg_even, sg_even, sg_true, one_mul]
        linear_combination (-(DR * DR)) * R
      | false =>
        refine hΦ _ _ _ _ _ _ _ _ _ _ _ _ (DR * (1 + sgnR (a + b) * gg g (hd a) (hd b))) (2 * DR * c)
          (gg g (a / 24) kk) (gg g tt kk) (gg g (hd a) kk) hw d1 d2 p1 p2 (hI _ _ hv hk) bv.2
          (hI _ _ htt hk) bt.2 (hI _ _ hu hk) bu.2 ?_
        rw [sg_even, sg_even, sg_even, sg_true, one_mul]
        linear_combination (-(DR * DR)) * R

/-- The vertices of a positive quadrilateral, if the ends of all darts are vertices. -/
theorem quad_vertices (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {a b tt fl : Nat}
    (hq : PosQuad t a b tt fl) : hd a < nv t ∧ hd b < nv t ∧ a / 24 < nv t ∧ tt < nv t := by
  obtain ⟨ha, hb, _, _, _, hta, _⟩ := hq
  refine ⟨(hwf a ha).2, (hwf b hb).2, (hwf a ha).1, ?_⟩
  have := (hwf _ hta).1
  have e : (24 * tt + 2 * hd a + (a % 2 + fl) % 2) / 24 = tt := by
    have : hd a = a % 24 / 2 := rfl
    omega
  rw [e] at this
  exact this

/-- Kinds 0 to 3. -/
theorem reflStep_ok (hS : GramSat P t c g) (hI : SInv t g S) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) (E : Nat) :
    StepOk t g (xC E) (reflStep t clo chi E S) := by
  unfold reflStep
  cases hc : band (quadB t (xA E) (xB E) (xT E) (xF E)) (Nat.ble (Nat.add (xK E) 1) (nv t)) with
  | false => exact stepOk_zero
  | true =>
    obtain ⟨hqB, hkB⟩ := band_true hc
    have hq := quadB_true hqB
    have hk : xK E < nv t := Nat.le_of_ble_eq_true hkB
    obtain ⟨hu, hw, hv, htt⟩ := quad_vertices hwf hq
    refine reflF_spec hS hI hc1 h1 h2 hq hk hu hw hv htt _ _ (StepOk t g (xC E)) ?_
    intro plo phi rlo rhi sx sy sz st x y z p Pv Rv X Y Z hp hP1 hP2 hR1 hR2 hX hX2 hY hY2 hZ hZ2 rel
    refine verdict_ok (fun hok _ => ⟨hp, hk, ?_⟩)
    have bT := gg_one hS hc1 hp hk
    exact claimB_sound hok hP1 hP2 hR1 hR2 hX hX2 hY hY2 hZ hZ2 (hI p (xK E) hp hk) bT.2 rel

/-- Kinds 8 to 11. -/
theorem gdiagStep_ok (hS : GramSat P t c g) (hI : SInv t g S) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) (E : Nat) :
    StepOk t g (xC E) (gdiagStep t clo chi E S) := by
  unfold gdiagStep
  cases hc : band (quadB t (xA E) (xB E) (xT E) (xF E)) (Nat.ble (Nat.add (xK E) 1) (nv t)) with
  | false => exact stepOk_zero
  | true =>
    obtain ⟨hqB, hkB⟩ := band_true hc
    have hq := quadB_true hqB
    have hk : xK E < nv t := Nat.le_of_ble_eq_true hkB
    obtain ⟨hu, hw, hv, htt⟩ := quad_vertices hwf hq
    refine reflF_spec hS hI hc1 h1 h2 hq hk hu hw hv htt _ _ (StepOk t g (xC E)) ?_
    intro plo phi rlo rhi sx sy sz st x y z p Pv Rv X Y Z hp hP1 hP2 hR1 hR2 hX hX2 hY hY2 hZ hZ2 rel
    show StepOk t g (xC E) (Bool.rec (motive := fun _ => Nat) 0 1
      (band (Nat.beq p (xK E)) (conB plo phi rlo rhi sx sy sz st x y z)))
    cases hcc : band (Nat.beq p (xK E)) (conB plo phi rlo rhi sx sy sz st x y z) with
    | false => exact stepOk_zero
    | true =>
      obtain ⟨hpk, hcon⟩ := band_true hcc
      have epk : p = xK E := Nat.eq_of_beq_eq_true hpk
      rw [epk, gg_self, mul_one] at rel
      exact (conB_false hcon hP1 hP2 hR1 hR2 hX hX2 hY hY2 hZ hZ2 rel).elim

theorem cRange_enc (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hchi : 4 * chi ≤ 3 * DN) (hle : clo ≤ chi) :
    Enc (cRange clo chi) c := by
  have e1 : rLo (cRange clo chi) = clo + B1 := by
    show ((clo + B1) + (chi + B1) * W52) % W52 = clo + B1
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    unfold B1 W52; unfold DN at hchi; omega
  have e2 : rHi (cRange clo chi) = chi + B1 := by
    show ((clo + B1) + (chi + B1) * W52) / W52 = chi + B1
    have hW : 0 < W52 := by unfold W52; decide
    rw [Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt, Nat.zero_add]
    unfold B1 W52; unfold DN at hchi; omega
  unfold Enc
  rw [e1, e2]
  push_cast
  rw [B1_cast]
  constructor <;> linarith

/-- Kind 4. -/
theorem diagStep_ok (hS : GramSat P t c g) (hI : SInv t g S) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hchi : 4 * chi ≤ 3 * DN) (hle : clo ≤ chi)
    (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) (E : Nat) :
    StepOk t g (xC E) (diagStep t clo chi E S) := by
  unfold diagStep
  refine verdict_ok (fun hok _ => ?_)
  obtain ⟨hqB, hcl⟩ := band_true hok
  have hq := quadB_true hqB
  obtain ⟨hu, hw, hv, htt⟩ := quad_vertices hwf hq
  refine ⟨hu, hw, ?_⟩
  have Q := hS.quad (xA E) (xB E) (xT E) (xF E) hq
  have bvt := gg_one hS hc1 hv htt
  obtain ⟨d1, d2⟩ := dbound (hI _ _ hv htt) bvt.1 bvt.2 (evenB (xF E))
  rw [sg_even] at d1 d2
  have bT := gg_one hS hc1 hu hw
  have hcr := cRange_enc h1 h2 hchi hle
  refine claimB_sound hcl (c2_lo h1) (c2_hi h2) d1 d2 hcr hc1 hcr hc1 enc_one (le_refl 1) (hI _ _ hu hw)
    bT.2 ?_
  have es : sg (evenB (Nat.add (xA E) (xB E))) = sgnR (xA E + xB E) := sg_even _
  rw [es, sg_true]
  linear_combination DR * DR * Q

/-- Kind 5. -/
theorem edgeStep_ok (hS : GramSat P t c g) (hI : SInv t g S) (hc1 : c ≤ 1)
    (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) (E : Nat) :
    StepOk t g (xC E) (edgeStep t clo chi E S) := by
  unfold edgeStep
  refine verdict_ok (fun hok _ => ?_)
  obtain ⟨hda, hends⟩ := band_true hok
  obtain ⟨hv, hu⟩ := hwf _ hda
  refine ⟨hv, hu, ?_⟩
  have e := hS.edge (xA E) hda
  have bT := gg_one hS hc1 hv hu
  have eT : sg (evenB (xA E)) * gg g (Nat.div (xA E) 24) (hd (xA E)) = c := by
    rw [sg_even]
    show sgnR (xA E) * gg g (xA E / 24) (hd (xA E)) = c
    rw [e, sgn_cancel]
  refine endsB_sound hends (hI _ _ hv hu) bT.2 (fun hl => ?_) (fun hh => ?_)
  · rw [eT]
    have : slo (evenB (xA E)) (xC E) ≤ clo + B1 := Nat.le_of_ble_eq_true hl
    have : ((slo (evenB (xA E)) (xC E) : Nat) : ℝ) ≤ ((clo + B1 : Nat) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [B1_cast] at this
    linarith
  · rw [eT]
    have : chi + B1 ≤ shi (evenB (xA E)) (xC E) := Nat.le_of_ble_eq_true hh
    have : ((chi + B1 : Nat) : ℝ) ≤ ((shi (evenB (xA E)) (xC E) : Nat) : ℝ) := by exact_mod_cast this
    push_cast at this
    rw [B1_cast] at this
    linarith

end Kinds

/-! ## Fans and sectors -/

/-- The fan functions increase on `[3/5, ∞)`. -/
theorem fanF_mono (j : Nat) {x y : ℝ} (hx : 3 / 5 ≤ x) (hxy : x ≤ y) : fanF j x ≤ fanF j y := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ x = 3 / 5 + s := ⟨x - 3 / 5, by linarith, by ring⟩
  obtain ⟨h, hh, rfl⟩ : ∃ h, 0 ≤ h ∧ y = 3 / 5 + s + h := ⟨y - (3 / 5 + s), by linarith, by ring⟩
  unfold fanF
  by_cases h1 : j = 1
  · rw [ite_eq_left h1, ite_eq_left h1]; linarith
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : j = 2
  · rw [ite_eq_left h2, ite_eq_left h2, div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (4 * (3 / 5 + s + h) ^ 2 - (3 / 5 + s + h) - 1) * (3 / 5 + s + 1)
        - (4 * (3 / 5 + s) ^ 2 - (3 / 5 + s) - 1) * (3 / 5 + s + h + 1)
        = h * (156 / 25 + 32 / 5 * h + 64 / 5 * s + 4 * s * h + 4 * s ^ 2) := by ring
    have pos : 0 ≤ h * (156 / 25 + 32 / 5 * h + 64 / 5 * s + 4 * s * h + 4 * s ^ 2) := by positivity
    linarith
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : j = 3
  · rw [ite_eq_left h3, ite_eq_left h3, div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (3 / 5 + s + h) * (9 * (3 / 5 + s + h) ^ 2 - 2 * (3 / 5 + s + h) - 3) * (3 / 5 + s + 1) ^ 2
        - (3 / 5 + s) * (9 * (3 / 5 + s) ^ 2 - 2 * (3 / 5 + s) - 3) * (3 / 5 + s + h + 1) ^ 2
        = h * (8064 / 625 + 4616 / 125 * h + 576 / 25 * h ^ 2 + 9232 / 125 * s + 2756 / 25 * s * h
          + 144 / 5 * s * h ^ 2 + 2756 / 25 * s ^ 2 + 432 / 5 * s ^ 2 * h + 9 * s ^ 2 * h ^ 2 + 288 / 5 * s ^ 3
          + 18 * s ^ 3 * h + 9 * s ^ 4) := by ring
    have pos : 0 ≤ h * (8064 / 625 + 4616 / 125 * h + 576 / 25 * h ^ 2 + 9232 / 125 * s + 2756 / 25 * s * h
          + 144 / 5 * s * h ^ 2 + 2756 / 25 * s ^ 2 + 432 / 5 * s ^ 2 * h + 9 * s ^ 2 * h ^ 2 + 288 / 5 * s ^ 3
          + 18 * s ^ 3 * h + 9 * s ^ 4) := by positivity
    linarith
  rw [ite_eq_right h3, ite_eq_right h3, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (16 * (3 / 5 + s + h) ^ 4 - 7 * (3 / 5 + s + h) ^ 3 - 5 * (3 / 5 + s + h) ^ 2 + 3 * (3 / 5 + s + h) + 1)
        * (3 / 5 + s + 1) ^ 3
      - (16 * (3 / 5 + s) ^ 4 - 7 * (3 / 5 + s) ^ 3 - 5 * (3 / 5 + s) ^ 2 + 3 * (3 / 5 + s) + 1)
        * (3 / 5 + s + h + 1) ^ 3
      = h * (21504 / 15625 + 193664 / 3125 * h + 79408 / 625 * h ^ 2 + 8192 / 125 * h ^ 3 + 387328 / 3125 * s
        + 61968 / 125 * s * h + 62504 / 125 * s * h ^ 2 + 3072 / 25 * s * h ^ 3 + 61968 / 125 * s ^ 2
        + 27672 / 25 * s ^ 2 * h + 15632 / 25 * s ^ 2 * h ^ 2 + 384 / 5 * s ^ 2 * h ^ 3 + 18448 / 25 * s ^ 3
        + 5024 / 5 * s ^ 3 * h + 1536 / 5 * s ^ 3 * h ^ 2 + 16 * s ^ 3 * h ^ 3 + 2512 / 5 * s ^ 4 + 384 * s ^ 4 * h
        + 48 * s ^ 4 * h ^ 2 + 768 / 5 * s ^ 5 + 48 * s ^ 5 * h + 16 * s ^ 6) := by ring
  have pos : 0 ≤ h * (21504 / 15625 + 193664 / 3125 * h + 79408 / 625 * h ^ 2 + 8192 / 125 * h ^ 3 + 387328 / 3125 * s
        + 61968 / 125 * s * h + 62504 / 125 * s * h ^ 2 + 3072 / 25 * s * h ^ 3 + 61968 / 125 * s ^ 2
        + 27672 / 25 * s ^ 2 * h + 15632 / 25 * s ^ 2 * h ^ 2 + 384 / 5 * s ^ 2 * h ^ 3 + 18448 / 25 * s ^ 3
        + 5024 / 5 * s ^ 3 * h + 1536 / 5 * s ^ 3 * h ^ 2 + 16 * s ^ 3 * h ^ 3 + 2512 / 5 * s ^ 4 + 384 * s ^ 4 * h
        + 48 * s ^ 4 * h ^ 2 + 768 / 5 * s ^ 5 + 48 * s ^ 5 * h + 16 * s ^ 6) := by positivity
  linarith

/-- The lower bounds of the sectors increase on `[3/5, ∞)`. -/
theorem lowerF_mono (o : Nat) {x y : ℝ} (hx : 3 / 5 ≤ x) (hxy : x ≤ y) : lowerF o x ≤ lowerF o y := by
  unfold lowerF
  by_cases h : 3 ≤ o
  · rw [ite_eq_left h, ite_eq_left h]; exact fanF_mono o hx hxy
  · rw [ite_eq_right h, ite_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by linarith : (0 : ℝ) ≤ x + y)]

/-- A choice among four values by the number `j`, as the test writes it. -/
theorem rec3 {α : Type} (j : Nat) (a4 a3 a2 a1 : α) :
    Bool.rec (motive := fun _ => α) (Bool.rec (motive := fun _ => α)
      (Bool.rec (motive := fun _ => α) a4 a3 (Nat.beq j 3)) a2 (Nat.beq j 2)) a1 (Nat.beq j 1)
      = if j = 1 then a1 else if j = 2 then a2 else if j = 3 then a3 else a4 := by
  by_cases h1 : j = 1
  · subst h1; rfl
  rw [ite_eq_right h1, beq_false_of_ne h1]
  by_cases h2 : j = 2
  · subst h2; rfl
  rw [ite_eq_right h2, beq_false_of_ne h2]
  by_cases h3 : j = 3
  · subst h3; rfl
  rw [ite_eq_right h3, beq_false_of_ne h3]

theorem fanP_eq (j x : Nat) : fanP j x = if j = 1 then x else if j = 2 then 4 * (x * x) else
    if j = 3 then 9 * x ^ 3 else 16 * x ^ 4 + 3 * x * DN ^ 3 + DN ^ 4 := rec3 j _ _ _ _

theorem fanM_eq (j x : Nat) : fanM j x = if j = 1 then 0 else if j = 2 then x * DN + DN * DN else
    if j = 3 then 2 * (x * x) * DN + 3 * x * (DN * DN) else 7 * x ^ 3 * DN + 5 * (x * x) * (DN * DN) :=
  rec3 j _ _ _ _

theorem fanD_eq (j x : Nat) : fanD j x = if j = 1 then 1 else if j = 2 then x + DN else
    if j = 3 then (x + DN) ^ 2 else (x + DN) ^ 3 := rec3 j _ _ _ _

/-- The numbers of the test for a fan function: its value at `x / 2^48`, at the scale of the test. -/
theorem fan_val (j x : Nat) :
    0 < (fanD j x : ℝ) ∧ (fanP j x : ℝ) - fanM j x = DR * fanF j ((x : ℝ) / DR) * fanD j x := by
  have hD := DR_pos
  have hD' : DR ≠ 0 := ne_of_gt hD
  have hx' : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hpos : 0 < (x : ℝ) + DR := by linarith
  have hne : (x : ℝ) + DR ≠ 0 := ne_of_gt hpos
  have hne' : (x : ℝ) / DR + 1 ≠ 0 := by
    have : 0 ≤ (x : ℝ) / DR := div_nonneg hx' (le_of_lt hD)
    exact ne_of_gt (by linarith)
  rw [fanP_eq, fanM_eq, fanD_eq]
  unfold fanF
  by_cases h1 : j = 1
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]
    refine ⟨by norm_num, ?_⟩
    push_cast; field_simp; ring
  rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : j = 2
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2, ite_eq_left h2]
    push_cast; rw [DN_cast]
    refine ⟨hpos, ?_⟩
    field_simp; ring
  rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : j = 3
  · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, ite_eq_left h3]
    push_cast; rw [DN_cast]
    refine ⟨by positivity, ?_⟩
    field_simp; ring
  rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3, ite_eq_right h3]
  push_cast; rw [DN_cast]
  refine ⟨by positivity, ?_⟩
  field_simp; ring

/-- The numbers of the test for the lower bound of a sector. -/
theorem low_val (o x : Nat) :
    0 < (lowD o x : ℝ) ∧ (lowP o x : ℝ) - lowM o x = DR * lowerF o ((x : ℝ) / DR) * lowD o x := by
  have hD := DR_pos
  have hD' : DR ≠ 0 := ne_of_gt hD
  unfold lowP lowM lowD lowerF
  cases h : Nat.ble 3 o with
  | true =>
    have h3 : 3 ≤ o := Nat.le_of_ble_eq_true h
    rw [ite_eq_left h3]
    exact fan_val o x
  | false =>
    have h3 : ¬ 3 ≤ o := Nat.not_le_of_lt (ble_false_lt h)
    rw [ite_eq_right h3]
    show 0 < ((DN : Nat) : ℝ) ∧ ((2 * (x * x) : Nat) : ℝ) - ((DN * DN : Nat) : ℝ)
      = DR * (2 * ((x : ℝ) / DR) ^ 2 - 1) * ((DN : Nat) : ℝ)
    push_cast; rw [DN_cast]
    refine ⟨hD, ?_⟩
    field_simp

theorem geB_sound {p m d L : Nat} {v : ℝ} (hd : 0 < (d : ℝ)) (hv : (p : ℝ) - m = v * d)
    (h : geB p m d L = true) : (L : ℝ) ≤ v + 2 * DR := by
  have hn : L * d + m ≤ p + B1 * d := Nat.le_of_ble_eq_true h
  have hr : ((L * d + m : Nat) : ℝ) ≤ ((p + B1 * d : Nat) : ℝ) := by exact_mod_cast hn
  push_cast at hr
  rw [B1_cast] at hr
  have h' : ((L : ℝ) - 2 * DR) * d ≤ v * d := by rw [← hv]; linarith
  have := le_of_mul_le_mul_right h' hd
  linarith

theorem leB_sound {p m d H : Nat} {v : ℝ} (hd : 0 < (d : ℝ)) (hv : (p : ℝ) - m = v * d)
    (h : leB p m d H = true) : v + 2 * DR ≤ (H : ℝ) := by
  have hn : p + B1 * d ≤ H * d + m := Nat.le_of_ble_eq_true h
  have hr : ((p + B1 * d : Nat) : ℝ) ≤ ((H * d + m : Nat) : ℝ) := by exact_mod_cast hn
  push_cast at hr
  rw [B1_cast] at hr
  have h' : v * d ≤ ((H : ℝ) - 2 * DR) * d := by rw [← hv]; linarith
  have := le_of_mul_le_mul_right h' hd
  linarith

/-- The codes of a vertex that the test accepts list its darts. -/
theorem vOk_darts {t v : Nat} {codes : List Nat} (h : vOk t v codes = true) :
    DartsAt t v (vDarts v codes) ∧ (vDarts v codes).length = len codes := by
  obtain ⟨h1, h234⟩ := band_true h
  obtain ⟨_, h34⟩ := band_true h234
  obtain ⟨h3, h4⟩ := band_true h34
  have hv : v < 12 := Nat.le_of_ble_eq_true h1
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
  refine ⟨⟨hnd, fun d => ⟨?_, ?_⟩⟩, by rw [vDarts_length, len_eq]⟩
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

section Fans

variable {P : GPar} {t : Nat} {c : ℝ} {g : Nat → Nat → ℝ} {clo chi S : Nat}

/-- The ends of the range of `c` of a leaf, as arguments of the fan functions. -/
theorem c_args (h35 : 3 * DN ≤ 5 * clo) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) :
    (3 : ℝ) / 5 ≤ (clo : ℝ) / DR ∧ (clo : ℝ) / DR ≤ c ∧ c ≤ (chi : ℝ) / DR := by
  have hD := DR_pos
  have h35' : ((3 * DN : Nat) : ℝ) ≤ ((5 * clo : Nat) : ℝ) := by exact_mod_cast h35
  push_cast at h35'
  rw [DN_cast] at h35'
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hD]; linarith
  · rw [div_le_iff₀ hD]; linarith
  · rw [le_div_iff₀ hD]; linarith

/-- Kind 7. -/
theorem fanStep_ok (hS : GramSat P t c g) (hI : SInv t g S) (hc1 : c ≤ 1)
    (h35 : 3 * DN ≤ 5 * clo) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi)
    (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t)
    (E : Nat) : StepOk t g (xC E) (fanStep t clo chi E S) := by
  have hD := DR_pos
  unfold fanStep
  refine verdict_ok (fun hok _ => ?_)
  obtain ⟨hj1, rest⟩ := band_true hok
  obtain ⟨hj4, rest⟩ := band_true rest
  obtain ⟨hfan, hends⟩ := band_true rest
  have F := contactFan_of_fanEdgesB hfan
  have hu : hd (xA E) < nv t := (hwf _ (F.spoke 0 (Nat.zero_le _)).1).2
  have hw := (hwf _ (F.spoke (xJ E) le_rfl).1).2
  refine ⟨hu, hw, ?_⟩
  have e := hS.fan (xA E) (xJ E) (Nat.le_of_ble_eq_true hj1) (Nat.le_of_ble_eq_true hj4) F
  have bT := gg_one hS hc1 hu hw
  have eT : sg (evenB (xA E + nxtK t (xJ E) (xA E))) * gg g (hd (xA E)) (hd (nxtK t (xJ E) (xA E)))
      = fanF (xJ E) c := by
    rw [sg_even, e]; exact sgn_cancel _ _
  obtain ⟨a1, a2, a3⟩ := c_args h35 h1 h2
  refine endsB_sound hends (hI _ _ hu hw) bT.2 (fun hl => ?_) (fun hh => ?_)
  · rw [eT]
    obtain ⟨dpos, hval⟩ := fan_val (xJ E) clo
    have := geB_sound dpos hval hl
    have m := mul_le_mul_of_nonneg_left (fanF_mono (xJ E) a1 a2) hD.le
    linarith
  · rw [eT]
    obtain ⟨dpos, hval⟩ := fan_val (xJ E) chi
    have := leB_sound dpos hval hh
    have m := mul_le_mul_of_nonneg_left (fanF_mono (xJ E) (le_trans a1 a2) a3) hD.le
    linarith

/-- Kind 6. -/
theorem secStep_ok (hS : GramSat P t c g) (hI : SInv t g S) (hc1 : c ≤ 1)
    (h35 : 3 * DN ≤ 5 * clo) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi)
    (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) (E : Nat) :
    StepOk t g (xC E) (secStep t clo chi E S) := by
  have hD := DR_pos
  unfold secStep
  refine verdict_ok (fun hok _ => ?_)
  obtain ⟨hvt, hsec⟩ := band_true hok
  obtain ⟨ho4, hends⟩ := band_true hsec
  obtain ⟨hda, v234⟩ := band_true hvt
  obtain ⟨hvok, v34⟩ := band_true v234
  obtain ⟨hj1, v4⟩ := band_true v34
  obtain ⟨hjl, hqv⟩ := band_true v4
  obtain ⟨hdarts, hlen⟩ := vOk_darts hvok
  have hu := (hwf _ hda).2
  have hw : hd (nxtK t (xJ E) (xA E)) < nv t := Nat.le_of_ble_eq_true hqv
  refine ⟨hu, hw, ?_⟩
  have hjlen : xJ E < (vDarts (Nat.div (xA E) 24) (gCodes E)).length := by
    rw [hlen]; exact Nat.le_of_ble_eq_true hjl
  have ejh : minN (xJ E) (Nat.sub (len (gCodes E)) (xJ E))
      = min (xJ E) ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - xJ E) := by
    rw [minN_eq, hlen]; rfl
  have eo : Nat.sub (len (gCodes E)) (min (xJ E) ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - xJ E))
      = (vDarts (Nat.div (xA E) 24) (gCodes E)).length
        - min (xJ E) ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - xJ E) := by
    rw [hlen]; rfl
  rw [ejh, eo] at ho4 hends
  obtain ⟨e1, e2⟩ := hS.sec (xA E) (xJ E) _ hda hdarts (Nat.le_of_ble_eq_true hj1) hjlen
    (Nat.le_of_ble_eq_true ho4)
  have bT := gg_one hS hc1 hu hw
  have es : sg (evenB (Nat.add (xA E) (nxtK t (xJ E) (xA E)))) = sgnR (xA E + nxtK t (xJ E) (xA E)) := sg_even _
  obtain ⟨a1, a2, a3⟩ := c_args h35 h1 h2
  refine endsB_sound hends (hI _ _ hu hw) bT.2 (fun hl => ?_) (fun hh => ?_)
  · rw [es]
    obtain ⟨dpos, hval⟩ := low_val
      ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - min (xJ E) ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - xJ E)) clo
    have := geB_sound dpos hval hl
    have m := mul_le_mul_of_nonneg_left (lowerF_mono
      ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - min (xJ E) ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - xJ E))
      a1 a2) hD.le
    have m' := mul_le_mul_of_nonneg_left e1 hD.le
    linarith
  · rw [es]
    obtain ⟨dpos, hval⟩ := fan_val (min (xJ E) ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - xJ E)) chi
    have := leB_sound dpos hval hh
    have m := mul_le_mul_of_nonneg_left (fanF_mono
      (min (xJ E) ((vDarts (Nat.div (xA E) 24) (gCodes E)).length - xJ E)) (le_trans a1 a2) a3) hD.le
    have m' := mul_le_mul_of_nonneg_left e2 hD.le
    linarith

end Fans

/-! ## Minors -/

theorem rLo_lt (R : Nat) : rLo R < 2 ^ 52 := by
  show R % W52 < 2 ^ 52
  rw [W52_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rHi_lt {R : Nat} (h : R < 2 ^ 104) : rHi R < 2 ^ 52 := by
  show R / W52 < 2 ^ 52
  rw [W52_eq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have : (2 : Nat) ^ 52 * 2 ^ 52 = 2 ^ 104 := by norm_num
  omega

theorem pcN_cast {x y : Nat} (hx : x < 2 ^ 52) (hy : y < 2 ^ 52) :
    (pcN x y : ℝ) = ((x : ℝ) - 2 * DR) * ((y : ℝ) - 2 * DR) + 60 * DR ^ 2 := by
  have hle : B1 * (x + y) ≤ x * y + 5070602400912917605986812821504 := by
    have h1 : x + y ≤ 2 ^ 53 := by omega
    have h2 : B1 * (x + y) ≤ B1 * 2 ^ 53 := Nat.mul_le_mul_left _ h1
    have e : B1 * 2 ^ 53 = 5070602400912917605986812821504 := by unfold B1; norm_num
    omega
  show ((x * y + 5070602400912917605986812821504 - B1 * (x + y) : Nat) : ℝ) = _
  rw [Nat.cast_sub hle]
  push_cast
  rw [B1_cast]
  unfold DR
  ring

theorem pcN_le {x y : Nat} (hx : x < 2 ^ 52) (hy : y < 2 ^ 52) : pcN x y ≤ 2 ^ 104 + 2 ^ 102 := by
  have h1 : x * y ≤ 2 ^ 52 * 2 ^ 52 := Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hy)
  have e : (2 : Nat) ^ 52 * 2 ^ 52 = 2 ^ 104 := by norm_num
  have e2 : (5070602400912917605986812821504 : Nat) = 2 ^ 102 := by norm_num
  have : pcN x y ≤ x * y + 5070602400912917605986812821504 := Nat.sub_le _ _
  omega

theorem tcN_cast {p z : Nat} (hp : p ≤ 2 ^ 104 + 2 ^ 102) (hz : z < 2 ^ 52) :
    (tcN p z : ℝ) = ((p : ℝ) - 60 * DR ^ 2) * ((z : ℝ) - 2 * DR) + 1928 * DR ^ 3 := by
  have hle : B1 * p + 4753689750855860255612637020160 * z
      ≤ p * z + 45671926166590716193865151022383844364247891968 := by
    have h1 : B1 * p ≤ B1 * (2 ^ 104 + 2 ^ 102) := Nat.mul_le_mul_left _ hp
    have h2 : 4753689750855860255612637020160 * z ≤ 4753689750855860255612637020160 * 2 ^ 52 :=
      Nat.mul_le_mul_left _ (Nat.le_of_lt hz)
    have e : B1 * (2 ^ 104 + 2 ^ 102) + 4753689750855860255612637020160 * 2 ^ 52
        ≤ 45671926166590716193865151022383844364247891968 := by unfold B1; norm_num
    omega
  show ((p * z + 45671926166590716193865151022383844364247891968
    - (B1 * p + 4753689750855860255612637020160 * z) : Nat) : ℝ) = _
  rw [Nat.cast_sub hle]
  push_cast
  rw [B1_cast]
  unfold DR
  ring

/-- The square of a number is at least the bound of the test for its range. -/
theorem msqN_le {R : Nat} {X : ℝ} (hlo : (rLo R : ℝ) ≤ X + 2 * DR) (hhi : X + 2 * DR ≤ rHi R) :
    (msqN R : ℝ) ≤ X ^ 2 := by
  show (((rLo R - B1 + (B1 - rHi R)) * (rLo R - B1 + (B1 - rHi R)) : Nat) : ℝ) ≤ X ^ 2
  push_cast
  rcases Nat.le_total B1 (rLo R) with h | h
  · have h' : B1 ≤ rHi R := by
      have : (B1 : ℝ) ≤ (rHi R : ℝ) := le_trans (by exact_mod_cast h) (le_trans hlo hhi)
      exact_mod_cast this
    rw [Nat.cast_sub h, Nat.sub_eq_zero_of_le h', B1_cast]
    have h0 : (0 : ℝ) ≤ (rLo R : ℝ) - 2 * DR := by
      have : (B1 : ℝ) ≤ (rLo R : ℝ) := by exact_mod_cast h
      rw [B1_cast] at this; linarith
    push_cast
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ X - ((rLo R : ℝ) - 2 * DR)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ X) (by linarith : (0 : ℝ) ≤ X - ((rLo R : ℝ) - 2 * DR))]
  · rw [Nat.sub_eq_zero_of_le h]
    rcases Nat.le_total (rHi R) B1 with h' | h'
    · rw [Nat.cast_sub h', B1_cast]
      have h0 : (0 : ℝ) ≤ 2 * DR - (rHi R : ℝ) := by
        have : (rHi R : ℝ) ≤ (B1 : ℝ) := by exact_mod_cast h'
        rw [B1_cast] at this; linarith
      push_cast
      nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ -X - (2 * DR - (rHi R : ℝ))),
        mul_nonneg (by linarith : (0 : ℝ) ≤ -X) (by linarith : (0 : ℝ) ≤ -X - (2 * DR - (rHi R : ℝ)))]
    · rw [Nat.sub_eq_zero_of_le h']
      push_cast
      nlinarith [sq_nonneg X]

theorem minN_le_left (u v : Nat) : minN u v ≤ u := by rw [minN_eq]; exact Nat.min_le_left u v

theorem minN_le_right (u v : Nat) : minN u v ≤ v := by rw [minN_eq]; exact Nat.min_le_right u v

theorem le_maxN_left (u v : Nat) : u ≤ maxN u v := by rw [maxN_eq]; exact Nat.le_max_left u v

theorem le_maxN_right (u v : Nat) : v ≤ maxN u v := by rw [maxN_eq]; exact Nat.le_max_right u v

/-- The least product of the end points of two ranges is at most the product of two numbers of the ranges. -/
theorem pminN_le {x y : Nat} (hx : x < 2 ^ 104) (hy : y < 2 ^ 104) {X Y : ℝ} (hX : Enc x X) (hY : Enc y Y) :
    (pminN x y : ℝ) - 60 * DR ^ 2 ≤ (DR * X) * (DR * Y) := by
  have c11 := pcN_cast (rLo_lt x) (rLo_lt y)
  have c12 := pcN_cast (rLo_lt x) (rHi_lt hy)
  have c21 := pcN_cast (rHi_lt hx) (rLo_lt y)
  have c22 := pcN_cast (rHi_lt hx) (rHi_lt hy)
  obtain ⟨X1, X2⟩ := hX
  obtain ⟨Y1, Y2⟩ := hY
  obtain ⟨p, q, hp, hq, hpq⟩ := mul_lower (a := (rLo x : ℝ) - 2 * DR) (b := (rHi x : ℝ) - 2 * DR)
    (c := (rLo y : ℝ) - 2 * DR) (d := (rHi y : ℝ) - 2 * DR) (X := DR * X) (Y := DR * Y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have m1 : (pminN x y : ℝ) ≤ pcN (rLo x) (rLo y) := by
    exact_mod_cast Nat.le_trans (minN_le_left _ _) (minN_le_left _ _)
  have m2 : (pminN x y : ℝ) ≤ pcN (rLo x) (rHi y) := by
    exact_mod_cast Nat.le_trans (minN_le_left _ _) (minN_le_right _ _)
  have m3 : (pminN x y : ℝ) ≤ pcN (rHi x) (rLo y) := by
    exact_mod_cast Nat.le_trans (minN_le_right _ _) (minN_le_left _ _)
  have m4 : (pminN x y : ℝ) ≤ pcN (rHi x) (rHi y) := by
    exact_mod_cast Nat.le_trans (minN_le_right _ _) (minN_le_right _ _)
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    linarith only [hpq, m1, m2, m3, m4, c11, c12, c21, c22]

/-- The largest product of the end points of two ranges is at least the product of two numbers of the
ranges. -/
theorem le_pmaxN {x y : Nat} (hx : x < 2 ^ 104) (hy : y < 2 ^ 104) {X Y : ℝ} (hX : Enc x X) (hY : Enc y Y) :
    (DR * X) * (DR * Y) ≤ (pmaxN x y : ℝ) - 60 * DR ^ 2 := by
  have c11 := pcN_cast (rLo_lt x) (rLo_lt y)
  have c12 := pcN_cast (rLo_lt x) (rHi_lt hy)
  have c21 := pcN_cast (rHi_lt hx) (rLo_lt y)
  have c22 := pcN_cast (rHi_lt hx) (rHi_lt hy)
  obtain ⟨X1, X2⟩ := hX
  obtain ⟨Y1, Y2⟩ := hY
  obtain ⟨p, q, hp, hq, hpq⟩ := mul_upper (a := (rLo x : ℝ) - 2 * DR) (b := (rHi x : ℝ) - 2 * DR)
    (c := (rLo y : ℝ) - 2 * DR) (d := (rHi y : ℝ) - 2 * DR) (X := DR * X) (Y := DR * Y)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have m1 : (pcN (rLo x) (rLo y) : ℝ) ≤ pmaxN x y := by
    exact_mod_cast Nat.le_trans (le_maxN_left _ _) (le_maxN_left _ _)
  have m2 : (pcN (rLo x) (rHi y) : ℝ) ≤ pmaxN x y := by
    exact_mod_cast Nat.le_trans (le_maxN_right _ _) (le_maxN_left _ _)
  have m3 : (pcN (rHi x) (rLo y) : ℝ) ≤ pmaxN x y := by
    exact_mod_cast Nat.le_trans (le_maxN_left _ _) (le_maxN_right _ _)
  have m4 : (pcN (rHi x) (rHi y) : ℝ) ≤ pmaxN x y := by
    exact_mod_cast Nat.le_trans (le_maxN_right _ _) (le_maxN_right _ _)
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    linarith only [hpq, m1, m2, m3, m4, c11, c12, c21, c22]

/-- The minor of three numbers in ranges that the test finds negative is negative. -/
theorem minorB_false {x y z : Nat} (h : minorB x y z = true) (hx : x < 2 ^ 104) (hy : y < 2 ^ 104)
    (hz : z < 2 ^ 104) {X Y Z : ℝ} (hX : Enc x X) (hY : Enc y Y) (hZ : Enc z Z)
    (hpos : 0 ≤ 1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2) : False := by
  have hD := DR_pos
  have xl := rLo_lt x
  have xh := rHi_lt hx
  have yl := rLo_lt y
  have yh := rHi_lt hy
  have zl := rLo_lt z
  have zh := rHi_lt hz
  -- the scaled numbers
  obtain ⟨X1, X2⟩ := hX
  obtain ⟨Y1, Y2⟩ := hY
  obtain ⟨Z1, Z2⟩ := hZ
  have pmin_le := pminN_le hx hy ⟨X1, X2⟩ ⟨Y1, Y2⟩ (X := X) (Y := Y)
  have pmax_ge := le_pmaxN hx hy ⟨X1, X2⟩ ⟨Y1, Y2⟩ (X := X) (Y := Y)
  -- the bounds of the products of two, for the casts of the products of three
  have pminb : pminN x y ≤ 2 ^ 104 + 2 ^ 102 :=
    Nat.le_trans (Nat.le_trans (minN_le_left _ _) (minN_le_left _ _)) (pcN_le xl yl)
  have pmaxb : pmaxN x y ≤ 2 ^ 104 + 2 ^ 102 := by
    unfold pmaxN
    rw [maxN_eq, maxN_eq, maxN_eq]
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨pcN_le xl yl, pcN_le xl yh⟩, Nat.max_le.mpr ⟨pcN_le xh yl, pcN_le xh yh⟩⟩
  have t11 := tcN_cast pminb zl
  have t12 := tcN_cast pminb zh
  have t21 := tcN_cast pmaxb zl
  have t22 := tcN_cast pmaxb zh
  have tmax_ge : (DR * X) * (DR * Y) * (DR * Z) ≤ (tmaxN x y z : ℝ) - 1928 * DR ^ 3 := by
    obtain ⟨p, q, hp, hq, hpq⟩ := mul_upper (a := (pminN x y : ℝ) - 60 * DR ^ 2) (b := (pmaxN x y : ℝ) - 60 * DR ^ 2)
      (c := (rLo z : ℝ) - 2 * DR) (d := (rHi z : ℝ) - 2 * DR) (X := (DR * X) * (DR * Y)) (Y := DR * Z)
      pmin_le pmax_ge (by linarith) (by linarith)
    have m1 : (tcN (pminN x y) (rLo z) : ℝ) ≤ tmaxN x y z := by
      exact_mod_cast Nat.le_trans (le_maxN_left _ _) (le_maxN_left _ _)
    have m2 : (tcN (pminN x y) (rHi z) : ℝ) ≤ tmaxN x y z := by
      exact_mod_cast Nat.le_trans (le_maxN_right _ _) (le_maxN_left _ _)
    have m3 : (tcN (pmaxN x y) (rLo z) : ℝ) ≤ tmaxN x y z := by
      exact_mod_cast Nat.le_trans (le_maxN_left _ _) (le_maxN_right _ _)
    have m4 : (tcN (pmaxN x y) (rHi z) : ℝ) ≤ tmaxN x y z := by
      exact_mod_cast Nat.le_trans (le_maxN_right _ _) (le_maxN_right _ _)
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      linarith only [hpq, m1, m2, m3, m4, t11, t12, t21, t22]
  -- the squares
  have sx := msqN_le (R := x) (X := DR * X) X1 X2
  have sy := msqN_le (R := y) (X := DR * Y) Y1 Y2
  have sz := msqN_le (R := z) (X := DR * Z) Z1 Z2
  -- the test
  have hn : 22300745198530623141535718272648361505980416 + 2 * tmaxN x y z + 1
      ≤ DN * (msqN x + msqN y + msqN z) + 2 * 42995836742767041416880864829666040983530242048 :=
    Nat.le_of_ble_eq_true h
  have hr : ((22300745198530623141535718272648361505980416 + 2 * tmaxN x y z + 1 : Nat) : ℝ)
      ≤ ((DN * (msqN x + msqN y + msqN z) + 2 * 42995836742767041416880864829666040983530242048 : Nat) : ℝ) := by
    exact_mod_cast hn
  push_cast at hr
  rw [DN_cast] at hr
  have e3 : (22300745198530623141535718272648361505980416 : ℝ) = DR ^ 3 := by unfold DR; norm_num
  have e4 : (85991673485534082833761729659332081967060484096 : ℝ) = 2 * (1928 * DR ^ 3) := by
    unfold DR; norm_num
  rw [e3, e4] at hr
  have hD3 : 0 < DR ^ 3 := by positivity
  have key : DR ^ 3 * (1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2) ≤ -1 := by
    have e : DR ^ 3 * (1 + 2 * X * Y * Z - X ^ 2 - Y ^ 2 - Z ^ 2)
        = DR ^ 3 + 2 * ((DR * X) * (DR * Y) * (DR * Z)) - DR * ((DR * X) ^ 2 + (DR * Y) ^ 2 + (DR * Z) ^ 2) := by
      ring
    rw [e]
    have s1 := mul_le_mul_of_nonneg_left sx hD.le
    have s2 := mul_le_mul_of_nonneg_left sy hD.le
    have s3 := mul_le_mul_of_nonneg_left sz hD.le
    linarith only [hr, tmax_ge, s1, s2, s3]
  have hfin := mul_nonneg hD3.le hpos
  linarith only [key, hfin]

/-! ## Entries, derivations and leaves -/

section Leaves

variable {P : GPar} {t : Nat} {c : ℝ} {g : Nat → Nat → ℝ} {clo chi S : Nat}

theorem slot_lt (S p q : Nat) : slot S p q < 2 ^ 104 := slotI_lt S _

/-- Kind 12. -/
theorem minorStep_ok (hS : GramSat P t c g) (hI : SInv t g S) (E : Nat) :
    StepOk t g (xC E) (minorStep t E S) := by
  unfold minorStep
  cases hc : band (Nat.ble (Nat.add (Nat.land (Nat.shiftRight E 108) 15) 1) (Nat.land (Nat.shiftRight E 112) 15))
      (band (Nat.ble (Nat.add (Nat.land (Nat.shiftRight E 112) 15) 1) (Nat.land (Nat.shiftRight E 116) 15))
        (band (Nat.ble (Nat.add (Nat.land (Nat.shiftRight E 116) 15) 1) (nv t))
          (minorB (slot S (Nat.land (Nat.shiftRight E 108) 15) (Nat.land (Nat.shiftRight E 112) 15))
            (slot S (Nat.land (Nat.shiftRight E 108) 15) (Nat.land (Nat.shiftRight E 116) 15))
            (slot S (Nat.land (Nat.shiftRight E 112) 15) (Nat.land (Nat.shiftRight E 116) 15))))) with
  | false => exact stepOk_zero
  | true =>
    obtain ⟨hij, h234⟩ := band_true hc
    obtain ⟨hjl, h34⟩ := band_true h234
    obtain ⟨hln, hm⟩ := band_true h34
    generalize Nat.land (Nat.shiftRight E 108) 15 = i at hij hm
    generalize Nat.land (Nat.shiftRight E 112) 15 = j at hij hjl hm
    generalize Nat.land (Nat.shiftRight E 116) 15 = l at hjl hln hm
    have hij' : i < j := Nat.le_of_ble_eq_true hij
    have hjl' : j < l := Nat.le_of_ble_eq_true hjl
    have hln' : l < nv t := Nat.le_of_ble_eq_true hln
    have m := hS.minor i j l hij' hjl' hln'
    have e1 := hI i j (by omega) (by omega)
    have e2 := hI i l (by omega) hln'
    have e3 := hI j l (by omega) hln'
    rw [gg_lt g hij'] at e1
    rw [gg_lt g (Nat.lt_trans hij' hjl')] at e2
    rw [gg_lt g hjl'] at e3
    exact (minorB_false hm (slot_lt _ _ _) (slot_lt _ _ _) (slot_lt _ _ _) e1 e2 e3 m).elim

/-- The test of an entry: its result is no contradiction, and an accepted claim encloses the inner product of
its pair. -/
theorem gstep_ok (hS : GramSat P t c g) (hI : SInv t g S) (hc1 : c ≤ 1)
    (h35 : 3 * DN ≤ 5 * clo) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hchi : 4 * chi ≤ 3 * DN)
    (hle : clo ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)}
    (_hF : ∀ f ∈ fs, Face t f) (E : Nat) : StepOk t g (xC E) (gstep t (cornersAll fs) clo chi E S) := by
  unfold gstep
  cases h0 : Nat.ble (Nat.land E 15) 3 with
  | true => exact reflStep_ok hS hI hc1 h1 h2 hwf E
  | false =>
    cases h4 : Nat.beq (Nat.land E 15) 4 with
    | true => exact diagStep_ok hS hI hc1 h1 h2 hchi hle hwf E
    | false =>
      cases h5 : Nat.beq (Nat.land E 15) 5 with
      | true => exact edgeStep_ok hS hI hc1 h1 h2 hwf E
      | false =>
        cases h6 : Nat.beq (Nat.land E 15) 6 with
        | true => exact secStep_ok hS hI hc1 h35 h1 h2 hwf E
        | false =>
          cases h7 : Nat.beq (Nat.land E 15) 7 with
          | true => exact fanStep_ok hS hI hc1 h35 h1 h2 hwf E
          | false =>
            cases h8 : band (Nat.ble 8 (Nat.land E 15)) (Nat.ble (Nat.land E 15) 11) with
            | true => exact gdiagStep_ok hS hI hc1 h1 h2 hwf E
            | false =>
              cases h12 : Nat.beq (Nat.land E 15) 12 with
              | true => exact minorStep_ok hS hI E
              | false => exact stepOk_zero

/-- A derivation that the test accepts from a state with the invariant is a contradiction. -/
theorem gfold_false (hS : GramSat P t c g) (hnv : nv t ≤ 12) (hc1 : c ≤ 1)
    (h35 : 3 * DN ≤ 5 * clo) (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi) (hchi : 4 * chi ≤ 3 * DN)
    (hle : clo ≤ chi) (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)}
    (hF : ∀ f ∈ fs, Face t f) :
    ∀ (m X S : Nat), SInv t g S → gfold t (cornersAll fs) clo chi m X S = true → False := by
  intro m
  induction m with
  | zero => intro X S _ h; cases h
  | succ m ih =>
    intro X S hI h
    have hr := gstep_ok hS hI hc1 h35 h1 h2 hchi hle hwf hF (Nat.land X M180)
    have h' : (Bool.rec (motive := fun _ => Bool)
        (Nat.beq (gstep t (cornersAll fs) clo chi (Nat.land X M180) S) 1)
        (gfold t (cornersAll fs) clo chi m (Nat.shiftRight X 180)
          (upd2 S (Nat.sub (gstep t (cornersAll fs) clo chi (Nat.land X M180) S) 2) (xC (Nat.land X M180))))
        (Nat.ble 2 (gstep t (cornersAll fs) clo chi (Nat.land X M180) S))) = true := h
    generalize gstep t (cornersAll fs) clo chi (Nat.land X M180) S = r at hr h'
    cases h2r : Nat.ble 2 r with
    | false =>
      rw [h2r] at h'
      exact hr.1 (Nat.eq_of_beq_eq_true h')
    | true =>
      rw [h2r] at h'
      have h2' : 2 ≤ r := Nat.le_of_ble_eq_true h2r
      obtain ⟨p, q, hs, hp, hq, henc⟩ := hr.2 (r - 2) (by omega)
      have hI' : SInv t g (upd2 S (Nat.sub r 2) (xC (Nat.land X M180))) := by
        have e : Nat.sub r 2 = 16 * p + q := hs
        rw [e]
        exact sinv_upd hnv hI hp hq (xC_lt _) henc
      exact ih _ _ hI' h'

/-- A leaf that the test accepts does not contain `c`. -/
theorem gleafB_false (hS : GramSat P t c g) (hnv : nv t ≤ 12)
    (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f)
    {clo chi X m : Nat} (h1 : (clo : ℝ) ≤ DR * c) (h2 : DR * c ≤ chi)
    (h : gleafB t (cornersAll fs) clo chi X m = true) : False := by
  have hD := DR_pos
  obtain ⟨h35, h234⟩ := band_true h
  obtain ⟨hle, h34⟩ := band_true h234
  obtain ⟨hchi, hfold⟩ := band_true h34
  have h35' : 3 * DN ≤ 5 * clo := Nat.le_of_ble_eq_true h35
  have hle' : clo ≤ chi := Nat.le_of_ble_eq_true hle
  have hchi' : 4 * chi ≤ 3 * DN := Nat.le_of_ble_eq_true hchi
  -- `c` is at most `3/4`
  have a34 : ((4 * chi : Nat) : ℝ) ≤ ((3 * DN : Nat) : ℝ) := by exact_mod_cast hchi'
  push_cast at a34
  rw [DN_cast] at a34
  have hc1 : c ≤ 1 := by
    by_contra hn
    have := mul_lt_mul_of_pos_left (not_le.mp hn) hD
    linarith
  exact gfold_false hS hnv hc1 h35' h1 h2 hchi' hle' hwf hF m X _
    (ginit_inv hS hnv h2 hchi') hfold

/-- The leaves reach beyond `c` only through a leaf that contains `c`. -/
theorem gleaves_sound (hS : GramSat P t c g) (hnv : nv t ≤ 12)
    (hwf : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t) {fs : List (List Nat)} (hF : ∀ f ∈ fs, Face t f) :
    ∀ (nl X reach : Nat), (reach : ℝ) ≤ DR * c →
      ∀ R, gleavesGo t (cornersAll fs) (nl + 1) X reach = R + 1 → (R : ℝ) < DR * c := by
  intro nl
  induction nl with
  | zero =>
    intro X reach hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0 (Nat.add (fld X 56 56) 1)
        (band (Nat.ble (fld X 0 56) reach)
          (gleafB t (cornersAll fs) (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 122) (fld X 112 10)))) = R + 1 := hR
    cases hc : band (Nat.ble (fld X 0 56) reach)
        (gleafB t (cornersAll fs) (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 122) (fld X 112 10)) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      obtain ⟨hle, hleaf⟩ := band_true hc
      have hlo : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c :=
        le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hle) hr
      have hRe : R = fld X 56 56 := by
        have : fld X 56 56 + 1 = R + 1 := hR'
        omega
      rw [hRe]
      by_contra hn
      exact gleafB_false hS hnv hwf hF hlo (not_lt.mp hn) hleaf
  | succ nl ih =>
    intro X reach hr R hR
    have hR' : (Bool.rec (motive := fun _ => Nat) 0
        (gleavesGo t (cornersAll fs) (nl + 1) (Nat.shiftRight X (Nat.add 122 (Nat.mul 180 (fld X 112 10))))
          (fld X 56 56))
        (band (Nat.ble (fld X 0 56) reach)
          (gleafB t (cornersAll fs) (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 122) (fld X 112 10)))) = R + 1 := hR
    cases hc : band (Nat.ble (fld X 0 56) reach)
        (gleafB t (cornersAll fs) (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 122) (fld X 112 10)) with
    | false =>
      rw [hc] at hR'
      have : 0 = R + 1 := hR'
      omega
    | true =>
      rw [hc] at hR'
      obtain ⟨hle, hleaf⟩ := band_true hc
      have hlo : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c :=
        le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hle) hr
      by_cases hin : DR * c ≤ ((fld X 56 56 : Nat) : ℝ)
      · exact (gleafB_false hS hnv hwf hF hlo hin hleaf).elim
      · exact ih _ _ (le_of_lt (not_le.mp hin)) R hR'

end Leaves

/-! ## The theorems -/

/-- **Soundness of the test of the trees for inner products.** If the test accepts a hint for the map `t`, then
no numbers `c`, `g` satisfy the system of `t` with the range `P` of the coherence. -/
theorem gramB_sound {P : GPar} {t h : Nat} (hb : gramB P t h = true) : GramInfeasible P t := by
  rintro ⟨c, g, hS⟩
  have hD := DR_pos
  have hb0 : gramGo P t (facesOf8 (fld h 0 6) (Nat.shiftRight h 14)) (fld h 6 8)
    (Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6)))) = true := hb
  generalize facesOf8 (fld h 0 6) (Nat.shiftRight h 14) = fs at hb0
  generalize Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6))) = X at hb0
  generalize fld h 6 8 = nl at hb0
  obtain ⟨hfaces, h234567⟩ := band_true hb0
  obtain ⟨hwfB, h34567⟩ := band_true h234567
  obtain ⟨hn, h4567⟩ := band_true h34567
  obtain ⟨h3, h567⟩ := band_true h4567
  obtain ⟨h4, h67⟩ := band_true h567
  obtain ⟨h5, h6⟩ := band_true h67
  have hF : ∀ f ∈ fs, Face t f := fun f hf => faceB_true (allL_true hfaces f hf)
  obtain ⟨hnv, hwf⟩ := wfB_true hwfB
  have hloD : (1 : ℝ) ≤ P.loD := by exact_mod_cast Nat.le_of_ble_eq_true h3
  have hhiD : (1 : ℝ) ≤ P.hiD := by exact_mod_cast Nat.le_of_ble_eq_true h4
  -- the first leaf begins at most at `c`
  have h5n : fld X 0 56 * P.loD ≤ P.loN * DN := Nat.le_of_ble_eq_true h5
  have h5' : ((fld X 0 56 * P.loD : Nat) : ℝ) ≤ ((P.loN * DN : Nat) : ℝ) := by exact_mod_cast h5n
  have hstart : ((fld X 0 56 : Nat) : ℝ) ≤ DR * c := by
    have lo := hS.lo
    push_cast at h5'
    rw [DN_cast] at h5'
    have : ((fld X 0 56 : Nat) : ℝ) * P.loD ≤ DR * c * P.loD := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  -- the leaves end beyond `c`
  obtain ⟨n, rfl⟩ : ∃ n, nl = n + 1 := ⟨nl - 1, by have := Nat.le_of_ble_eq_true hn; omega⟩
  have h6n : P.hiN * DN + P.hiD ≤ gleavesGo t (cornersAll fs) (n + 1) X (fld X 0 56) * P.hiD :=
    Nat.le_of_ble_eq_true h6
  have hpos : 1 ≤ gleavesGo t (cornersAll fs) (n + 1) X (fld X 0 56) := by
    by_contra hz
    have e0 : gleavesGo t (cornersAll fs) (n + 1) X (fld X 0 56) = 0 := by omega
    rw [e0] at h6n
    have := Nat.le_of_ble_eq_true h4
    omega
  obtain ⟨R, hR⟩ : ∃ R, gleavesGo t (cornersAll fs) (n + 1) X (fld X 0 56) = R + 1 :=
    ⟨gleavesGo t (cornersAll fs) (n + 1) X (fld X 0 56) - 1, by omega⟩
  have hlt := gleaves_sound hS hnv hwf hF n X (fld X 0 56) hstart R hR
  rw [hR] at h6n
  have h6'' : ((P.hiN * DN + P.hiD : Nat) : ℝ) ≤ (((R + 1) * P.hiD : Nat) : ℝ) := by exact_mod_cast h6n
  push_cast at h6''
  rw [DN_cast] at h6''
  have hi := hS.hi
  have : DR * c * P.hiD ≤ (R : ℝ) * P.hiD := by nlinarith
  have := le_of_mul_le_mul_right this (by linarith)
  linarith

/-- The systems of the maps with the indices `is` of a table have no solutions. -/
theorem gramChunk_sound {P : GPar} {tab is hs : List Nat} (h : gramChunk P tab is hs = true) :
    ∀ i ∈ is, GramInfeasible P (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨hint, hh⟩ := all2_true (p := fun i h => gramB P (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact gramB_sound hh

end LinePackings.Certificates.Map
