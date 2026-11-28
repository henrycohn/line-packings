module

public import LinePackings.Certificates.CatalogueAudit.CanonStatement
public import LinePackings.Certificates.Map.Sound
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.List.Nodup

/-!
# No two maps of a list are isomorphic: the soundness

* The loops of the kernel compute the walk of a root that `cnext` describes (`cstep_eq`, `crun_eq`), and a
  comparison that stops at the first symbol that differs decides the order of the codes (`geGo_sound`).
* `canonB1_sound`: a map that passes its test has the code that the test names (`CodeIs`).
* `code_iso`: an isomorphism takes the walk of a root to the walk of its image, symbol by symbol. The states of
  the two walks correspond (`Rel`): the labels are the same, the sheets differ by the switches, the darts are
  images.
* `codeIs_unique`: isomorphic maps have the same code.
* `noTwoIso_of`: a table whose maps have codes that increase strictly along a list has no two isomorphic maps.

-/

public section

namespace LinePackings.Certificates.CatalogueAudit

open LinePackings.Certificates.Map

theorem frc_eq {α : Type} (v : Nat) (F : Nat → α) : frc v F = F v := rfl

/-! ## The walk -/

/-- The state of a walk. -/
structure CS where
  lab : Nat
  vtx : Nat
  low : Nat
  cnt : Nat
  j : Nat
  i : Nat
  st : Nat

/-- One symbol of the walk: the next state and the symbol. -/
noncomputable def cnext (t tm d : Nat) (s : CS) : CS × Nat :=
  if Nat.beq s.i 511 = true then (s, 0)
  else if band (Nat.beq s.st 1) (Nat.beq s.i (firstOf s.vtx s.low s.j)) = true then
    if Nat.ble (Nat.add s.j 2) s.cnt = true then
      (⟨s.lab, s.vtx, s.low, s.cnt, Nat.add s.j 1, firstOf s.vtx s.low (Nat.add s.j 1), 0⟩, 0)
    else (⟨s.lab, s.vtx, s.low, s.cnt, s.j, 511, 0⟩, 0)
  else if Nat.beq (labOf s.lab (hd s.i)) 0 = true then
    if Nat.ble 12 s.cnt = true then (⟨s.lab, s.vtx, s.low, s.cnt, s.j, 511, 0⟩, 0)
    else (⟨Nat.lor s.lab (Nat.shiftLeft (Nat.add (Nat.mul 2 (Nat.add s.cnt 1)) (bsOf s.lab s.i))
            (Nat.mul 5 (hd s.i))),
          Nat.lor s.vtx (Nat.shiftLeft (hd s.i) (Nat.mul 4 s.cnt)),
          Nat.lor s.low (Nat.shiftLeft (Nat.mod (rev s.i) 24) (Nat.mul 5 s.cnt)),
          Nat.add s.cnt 1, s.j, nxtD t tm d s.lab s.i, 1⟩, Nat.add 13 s.cnt)
  else (⟨s.lab, s.vtx, s.low, s.cnt, s.j, nxtD t tm d s.lab s.i, 1⟩, symOld s.lab s.i)

theorem cstep_eq {α : Type} (t tm d : Nat) (s : CS) (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) :
    cstep t tm d s.lab s.vtx s.low s.cnt s.j s.i s.st F =
      F (cnext t tm d s).1.lab (cnext t tm d s).1.vtx (cnext t tm d s).1.low (cnext t tm d s).1.cnt
        (cnext t tm d s).1.j (cnext t tm d s).1.i (cnext t tm d s).1.st (cnext t tm d s).2 := by
  unfold cstep cnext
  cases h1 : Nat.beq s.i 511
  · cases h2 : band (Nat.beq s.st 1) (Nat.beq s.i (firstOf s.vtx s.low s.j))
    · cases h3 : Nat.beq (labOf s.lab (hd s.i)) 0
      · rfl
      · cases h4 : Nat.ble 12 s.cnt <;> rfl
    · cases h5 : Nat.ble (Nat.add s.j 2) s.cnt <;> rfl
  · rfl

/-- The number with the digits `P` and the next `n` symbols of the walk from the state `s`. -/
noncomputable def wcode (t tm d : Nat) : Nat → CS → Nat → Nat
  | 0, _, P => P
  | n + 1, s, P => wcode t tm d n (cnext t tm d s).1 (32 * P + (cnext t tm d s).2)

theorem cnext_dead {t tm d : Nat} {s : CS} (h : s.i = 511) : cnext t tm d s = (s, 0) := by
  have e : Nat.beq s.i 511 = true := by rw [h]; rfl
  unfold cnext
  rw [ite_eq_left e]

theorem wcode_dead (t tm d : Nat) : ∀ (n : Nat) (s : CS) (P : Nat), s.i = 511 →
    wcode t tm d n s P = P * 32 ^ n := by
  intro n
  induction n with
  | zero => intro s P _; show P = P * 32 ^ 0; simp
  | succ n ih =>
    intro s P h
    show wcode t tm d n (cnext t tm d s).1 (32 * P + (cnext t tm d s).2) = P * 32 ^ (n + 1)
    rw [cnext_dead h, ih s _ h, Nat.pow_succ]
    ring

theorem wcode_add (t tm d : Nat) : ∀ (n : Nat) (s : CS) (P : Nat),
    wcode t tm d n s P = P * 32 ^ n + wcode t tm d n s 0 := by
  intro n
  induction n with
  | zero => intro s P; show P = P * 32 ^ 0 + 0; simp
  | succ n ih =>
    intro s P
    show wcode t tm d n (cnext t tm d s).1 (32 * P + (cnext t tm d s).2) =
      P * 32 ^ (n + 1) + wcode t tm d n (cnext t tm d s).1 (32 * 0 + (cnext t tm d s).2)
    rw [ih _ (32 * P + (cnext t tm d s).2), ih _ (32 * 0 + (cnext t tm d s).2), Nat.pow_succ]
    ring

theorem crun_eq (t tm d : Nat) : ∀ (n : Nat) (s : CS) (P : Nat),
    crun t tm d n s.lab s.vtx s.low s.cnt s.j s.i s.st P = wcode t tm d n s P := by
  intro n
  induction n with
  | zero => intro s P; rfl
  | succ n ih =>
    intro s P
    have e : crun t tm d (n + 1) s.lab s.vtx s.low s.cnt s.j s.i s.st P =
        Bool.rec (motive := fun _ => Nat)
          (cstep t tm d s.lab s.vtx s.low s.cnt s.j s.i s.st (fun a b c e f g h sym =>
            frc (Nat.add (Nat.mul 32 P) sym) (fun P1 => crun t tm d n a b c e f g h P1)))
          (Nat.shiftLeft P (Nat.mul 5 (Nat.succ n))) (Nat.beq s.i 511) := rfl
    rw [e]
    cases h : Nat.beq s.i 511
    · show cstep t tm d s.lab s.vtx s.low s.cnt s.j s.i s.st _ = _
      rw [cstep_eq]
      show crun t tm d n (cnext t tm d s).1.lab (cnext t tm d s).1.vtx (cnext t tm d s).1.low
        (cnext t tm d s).1.cnt (cnext t tm d s).1.j (cnext t tm d s).1.i (cnext t tm d s).1.st
        (32 * P + (cnext t tm d s).2) = _
      rw [ih]
      rfl
    · show P <<< (5 * (n + 1)) = _
      rw [wcode_dead t tm d _ s P (Nat.eq_of_beq_eq_true h), Nat.shiftLeft_eq, Nat.pow_mul]

theorem labOf_eq (Lab y : Nat) : labOf Lab y = (Lab >>> (5 * y)) % 32 := by
  show (Lab >>> (5 * y)) &&& 31 = _
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

theorem labOf_lt (Lab y : Nat) : labOf Lab y < 32 := by
  rw [labOf_eq]; exact Nat.mod_lt _ (by decide)

theorem cnext_sym_lt (t tm d : Nat) (s : CS) : (cnext t tm d s).2 < 32 := by
  have z : (0 : Nat) < 32 := by decide
  unfold cnext
  split
  · exact z
  · split
    · split <;> exact z
    · split
      · split
        · exact z
        · rename_i h
          have h' : ¬ 12 ≤ s.cnt := fun hc => h (Nat.ble_eq_true_of_le hc)
          show 13 + s.cnt < 32
          omega
      · show symOld s.lab s.i < 32
        have hf := labOf_lt s.lab (hd s.i)
        have e : symOld s.lab s.i = (Bool.rec (motive := fun _ => Nat) 1 13
            (Nat.beq (Nat.land (labOf s.lab (hd s.i)) 1) (bsOf s.lab s.i))) + labOf s.lab (hd s.i) / 2 - 1 := by
          show _ = _ + labOf s.lab (hd s.i) >>> 1 - 1
          rfl
        rw [e]
        cases Nat.beq (Nat.land (labOf s.lab (hd s.i)) 1) (bsOf s.lab s.i)
        · show 1 + labOf s.lab (hd s.i) / 2 - 1 < 32
          omega
        · show 13 + labOf s.lab (hd s.i) / 2 - 1 < 32
          omega

theorem wcode_lt (t tm d : Nat) : ∀ (n : Nat) (s : CS), wcode t tm d n s 0 < 32 ^ n := by
  intro n
  induction n with
  | zero => intro s; show 0 < 32 ^ 0; simp
  | succ n ih =>
    intro s
    show wcode t tm d n (cnext t tm d s).1 (32 * 0 + (cnext t tm d s).2) < 32 ^ (n + 1)
    rw [wcode_add, Nat.pow_succ]
    have h1 := cnext_sym_lt t tm d s
    have h2 := ih (cnext t tm d s).1
    have h3 : (32 * 0 + (cnext t tm d s).2) * 32 ^ n ≤ 31 * 32 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

theorem digit_eq (c n : Nat) : Nat.land (Nat.shiftRight c (Nat.mul 5 n)) 31 = c / 32 ^ n % 32 := by
  show (c >>> (5 * n)) &&& 31 = _
  rw [Nat.and_two_pow_sub_one_eq_mod _ 5, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem mod_split (c n : Nat) : c % 32 ^ (n + 1) = c / 32 ^ n % 32 * 32 ^ n + c % 32 ^ n := by
  rw [Nat.mod_pow_succ]
  ring

/-- **The comparison.** If the comparison of the walk with the digits of `c` ends with `true`, the number of the
last `n` digits of `c` is at most the number of the next `n` symbols of the walk. -/
theorem geGo_sound (t tm d c : Nat) : ∀ (n : Nat) (s : CS),
    geGo t tm d c n s.lab s.vtx s.low s.cnt s.j s.i s.st = true → c % 32 ^ n ≤ wcode t tm d n s 0 := by
  intro n
  induction n with
  | zero => intro s _; simp [Nat.mod_one]
  | succ n ih =>
    intro s h
    have e : geGo t tm d c (n + 1) s.lab s.vtx s.low s.cnt s.j s.i s.st =
        Bool.rec (motive := fun _ => Bool)
          (cstep t tm d s.lab s.vtx s.low s.cnt s.j s.i s.st (fun a b e f g h k sym =>
            frc (Nat.land (Nat.shiftRight c (Nat.mul 5 n)) 31) (fun dg =>
              Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) (geGo t tm d c n a b e f g h k) false
                  (Nat.ble (Nat.add sym 1) dg))
                true (Nat.ble (Nat.add dg 1) sym))))
          (Nat.beq (Nat.mod c (Nat.pow 32 (Nat.succ n))) 0) (Nat.beq s.i 511) := rfl
    rw [e] at h
    cases hd : Nat.beq s.i 511
    · rw [hd] at h
      have h' : cstep t tm d s.lab s.vtx s.low s.cnt s.j s.i s.st (fun a b e f g h k sym =>
            frc (Nat.land (Nat.shiftRight c (Nat.mul 5 n)) 31) (fun dg =>
              Bool.rec (motive := fun _ => Bool)
                (Bool.rec (motive := fun _ => Bool) (geGo t tm d c n a b e f g h k) false
                  (Nat.ble (Nat.add sym 1) dg))
                true (Nat.ble (Nat.add dg 1) sym))) = true := h
      rw [cstep_eq, frc_eq, digit_eq] at h'
      show c % 32 ^ (n + 1) ≤ wcode t tm d n (cnext t tm d s).1 (32 * 0 + (cnext t tm d s).2)
      rw [wcode_add, mod_split]
      have hc : c % 32 ^ n < 32 ^ n := Nat.mod_lt _ (Nat.pow_pos (by decide))
      cases h1 : Nat.ble (Nat.add (c / 32 ^ n % 32) 1) (cnext t tm d s).2
      · rw [h1] at h'
        cases h2 : Nat.ble (Nat.add (cnext t tm d s).2 1) (c / 32 ^ n % 32)
        · rw [h2] at h'
          have h3 := ih _ h'
          have ha : ¬ c / 32 ^ n % 32 + 1 ≤ (cnext t tm d s).2 := fun hx => by
            rw [Nat.ble_eq_true_of_le hx] at h1; cases h1
          have hb : ¬ (cnext t tm d s).2 + 1 ≤ c / 32 ^ n % 32 := fun hx => by
            rw [Nat.ble_eq_true_of_le hx] at h2; cases h2
          have he : (cnext t tm d s).2 = c / 32 ^ n % 32 := by omega
          rw [he, Nat.mul_zero, Nat.zero_add]
          omega
        · rw [h2] at h'
          cases h'
      · have hlt : c / 32 ^ n % 32 + 1 ≤ (cnext t tm d s).2 := Nat.le_of_ble_eq_true h1
        have hm : (c / 32 ^ n % 32 + 1) * 32 ^ n ≤ (32 * 0 + (cnext t tm d s).2) * 32 ^ n :=
          Nat.mul_le_mul_right _ (by omega)
        have hx : (c / 32 ^ n % 32 + 1) * 32 ^ n = c / 32 ^ n % 32 * 32 ^ n + 32 ^ n := by ring
        omega
    · rw [hd] at h
      have h' : Nat.beq (c % 32 ^ (n + 1)) 0 = true := h
      rw [Nat.eq_of_beq_eq_true h']
      exact Nat.zero_le _

/-- The first state of the walk of the root dart `i0`. -/
def cinit (i0 : Nat) : CS := ⟨Nat.shiftLeft 2 (Nat.mul 5 (Nat.div i0 24)), Nat.div i0 24, Nat.mod i0 24, 1, 0, i0, 0⟩

theorem codeM_eq (t tm i0 d : Nat) : codeM t tm i0 d = wcode t tm d 72 (cinit i0) 0 :=
  crun_eq t tm d 72 (cinit i0) 0

theorem codeM_lt (t tm i0 d : Nat) : codeM t tm i0 d < 32 ^ 72 := by
  rw [codeM_eq]; exact wcode_lt t tm d 72 _

theorem geB_sound {t tm c i0 d : Nat} (h : geB t tm c i0 d = true) : c % 32 ^ 72 ≤ codeM t tm i0 d := by
  rw [codeM_eq]
  exact geGo_sound t tm d c 72 (cinit i0) h

/-! ## Fields of packed numbers -/

/-- A field of `w` bits after a number below `2 ^ w` has been joined to the field number `y`. -/
theorem fld_or (w T v y z : Nat) (hv : v < 2 ^ w) :
    ((T ||| (v <<< (w * y))) >>> (w * z)) % 2 ^ w =
      if z = y then ((T >>> (w * y)) % 2 ^ w) ||| v else (T >>> (w * z)) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hzy : z = y
  · subst hzy
    rw [ite_eq_left rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hb : b < w
    · have h1 : w * z + b ≥ w * z := Nat.le_add_right _ _
      have h2 : w * z + b - w * z = b := by omega
      simp [hb, h1, h2]
    · have h3 : v.testBit b = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hb, h3]
  · rw [ite_eq_right hzy, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hb : b < w
    · have h4 : (decide (w * z + b ≥ w * y) && v.testBit (w * z + b - w * y)) = false := by
        by_cases hlt : z < y
        · have h5 : w * (z + 1) ≤ w * y := Nat.mul_le_mul_left _ hlt
          rw [Nat.mul_succ] at h5
          have h6 : ¬ (w * z + b ≥ w * y) := by omega
          simp [h6]
        · have hgt : y < z := by omega
          have h5 : w * (y + 1) ≤ w * z := Nat.mul_le_mul_left _ hgt
          rw [Nat.mul_succ] at h5
          have h6 : v.testBit (w * z + b - w * y) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [h6]
      simp [hb, h4]
    · simp [hb]

/-- The vertex with the label `k`. -/
noncomputable def vtxOf (Vtx k : Nat) : Nat := (Vtx >>> (4 * k)) % 16

/-- The dart at which the walk begins at the vertex with the label `k`, without its vertex. -/
noncomputable def lowOf (Low k : Nat) : Nat := (Low >>> (5 * k)) % 32

theorem firstOf_eq (Vtx Low k : Nat) : firstOf Vtx Low k = 24 * vtxOf Vtx k + lowOf Low k := by
  show 24 * ((Vtx >>> (4 * k)) &&& 15) + ((Low >>> (5 * k)) &&& 31) = _
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4, Nat.and_two_pow_sub_one_eq_mod _ 5]
  rfl

theorem labOf_or (Lab v y z : Nat) (hv : v < 32) :
    labOf (Lab ||| (v <<< (5 * y))) z = if z = y then labOf Lab y ||| v else labOf Lab z := by
  rw [labOf_eq, labOf_eq, labOf_eq]
  exact fld_or 5 Lab v y z hv

theorem vtxOf_or (Vtx v y z : Nat) (hv : v < 16) :
    vtxOf (Vtx ||| (v <<< (4 * y))) z = if z = y then vtxOf Vtx y ||| v else vtxOf Vtx z :=
  fld_or 4 Vtx v y z hv

theorem lowOf_or (Low v y z : Nat) (hv : v < 32) :
    lowOf (Low ||| (v <<< (5 * y))) z = if z = y then lowOf Low y ||| v else lowOf Low z :=
  fld_or 5 Low v y z hv

/-! ## The walk in arithmetic -/

theorem xor_bits (a b : Nat) : Nat.xor (a % 2) (b % 2) = (a % 2 + b % 2) % 2 := by
  have key : ∀ x, x < 2 → ∀ y, y < 2 → Nat.xor x y = (x + y) % 2 := by decide
  exact key _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))

theorem bxOf_eq (Lab i : Nat) : bxOf Lab i = labOf Lab (i / 24) % 2 := by
  show labOf Lab (i / 24) &&& 1 = _
  exact Nat.and_one_is_mod _

theorem bsOf_eq (Lab i : Nat) : bsOf Lab i = (labOf Lab (i / 24) % 2 + i % 2) % 2 := by
  show Nat.xor (bxOf Lab i) (i &&& 1) = _
  rw [bxOf_eq, Nat.and_one_is_mod, ← xor_bits]

theorem bsOf_lt (Lab i : Nat) : bsOf Lab i < 2 := by
  rw [bsOf_eq]; exact Nat.mod_lt _ (by decide)

theorem nxtD_eq (t tm d Lab i : Nat) (hd : d < 2) :
    nxtD t tm d Lab i = if (labOf Lab (i / 24) % 2 + d) % 2 = 0 then nxt t i else nxt tm i := by
  have e : Nat.xor (bxOf Lab i) d = (labOf Lab (i / 24) % 2 + d) % 2 := by
    rw [bxOf_eq]
    have hd' : d % 2 = d := Nat.mod_eq_of_lt hd
    have := xor_bits (labOf Lab (i / 24)) d
    rw [hd'] at this
    exact this
  show Bool.rec (motive := fun _ => Nat) (nxt tm i) (nxt t i) (Nat.beq (Nat.xor (bxOf Lab i) d) 0) = _
  rw [e]
  by_cases h : (labOf Lab (i / 24) % 2 + d) % 2 = 0
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h]
    have hb : Nat.beq ((labOf Lab (i / 24) % 2 + d) % 2) 0 = false := by
      cases hx : Nat.beq ((labOf Lab (i / 24) % 2 + d) % 2) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hx) h
    rw [hb]

theorem symOld_eq (Lab i : Nat) :
    symOld Lab i = (if labOf Lab (hd i) % 2 = bsOf Lab i then 13 else 1) + labOf Lab (hd i) / 2 - 1 := by
  have e : symOld Lab i = (Bool.rec (motive := fun _ => Nat) 1 13
      (Nat.beq (labOf Lab (hd i) % 2) (bsOf Lab i))) + labOf Lab (hd i) / 2 - 1 := by
    show (Bool.rec (motive := fun _ => Nat) 1 13 (Nat.beq (labOf Lab (hd i) &&& 1) (bsOf Lab i))) +
      labOf Lab (hd i) >>> 1 - 1 = _
    rw [Nat.and_one_is_mod]
    rfl
  rw [e]
  by_cases h : labOf Lab (hd i) % 2 = bsOf Lab i
  · rw [ite_eq_left h, h, Nat.beq_refl]
  · rw [ite_eq_right h]
    have hb : Nat.beq (labOf Lab (hd i) % 2) (bsOf Lab i) = false := by
      cases hx : Nat.beq (labOf Lab (hd i) % 2) (bsOf Lab i)
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hx) h
    rw [hb]

theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-- The step of the walk with its conditions as propositions. -/
theorem cnext_def (t tm d : Nat) (s : CS) : cnext t tm d s =
    if s.i = 511 then (s, 0)
    else if s.st = 1 ∧ s.i = firstOf s.vtx s.low s.j then
      if s.j + 2 ≤ s.cnt then (⟨s.lab, s.vtx, s.low, s.cnt, s.j + 1, firstOf s.vtx s.low (s.j + 1), 0⟩, 0)
      else (⟨s.lab, s.vtx, s.low, s.cnt, s.j, 511, 0⟩, 0)
    else if labOf s.lab (hd s.i) = 0 then
      if 12 ≤ s.cnt then (⟨s.lab, s.vtx, s.low, s.cnt, s.j, 511, 0⟩, 0)
      else (⟨s.lab ||| ((2 * (s.cnt + 1) + bsOf s.lab s.i) <<< (5 * hd s.i)),
            s.vtx ||| (hd s.i <<< (4 * s.cnt)), s.low ||| ((rev s.i % 24) <<< (5 * s.cnt)),
            s.cnt + 1, s.j, nxtD t tm d s.lab s.i, 1⟩, 13 + s.cnt)
    else (⟨s.lab, s.vtx, s.low, s.cnt, s.j, nxtD t tm d s.lab s.i, 1⟩, symOld s.lab s.i) := by
  unfold cnext
  simp only [band_eq, Bool.and_eq_true, beq_iff, Nat.ble_eq]
  rfl

/-! ## The image of a dart -/

theorem hd_def (i : Nat) : hd i = i % 24 / 2 := rfl

theorem rev_def (i : Nat) : rev i = 24 * (i % 24 / 2) + 2 * (i / 24) + i % 2 := rfl

theorem imD_def (π σ : Nat → Nat) (i : Nat) :
    imD π σ i = 24 * π (i / 24) + 2 * π (hd i) + (i % 2 + σ (i / 24) + σ (hd i)) % 2 := rfl

theorem imD_div {π σ : Nat → Nat} {i : Nat} (h : π (hd i) < 12) : imD π σ i / 24 = π (i / 24) := by
  rw [imD_def]; omega

theorem imD_hd {π σ : Nat → Nat} {i : Nat} (h : π (hd i) < 12) : hd (imD π σ i) = π (hd i) := by
  rw [hd_def (imD π σ i), imD_def]; omega

theorem imD_mod {π σ : Nat → Nat} {i : Nat} :
    imD π σ i % 2 = (i % 2 + σ (i / 24) + σ (hd i)) % 2 := by
  rw [imD_def]; omega

theorem imD_lt {π σ : Nat → Nat} {i : Nat} (h1 : π (i / 24) < 12) (h2 : π (hd i) < 12) : imD π σ i < 288 := by
  rw [imD_def]; omega

theorem imD_rev {π σ : Nat → Nat} {i : Nat} (hi : i / 24 < 12) (h2 : π (hd i) < 12) :
    rev (imD π σ i) = imD π σ (rev i) := by
  have e1 : rev i / 24 = hd i := by rw [rev_def, hd_def]; omega
  have e2 : hd (rev i) = i / 24 := by rw [hd_def (rev i), rev_def]; omega
  have e3 : rev i % 2 = i % 2 := by rw [rev_def]; omega
  have r : rev (imD π σ i) = 24 * hd (imD π σ i) + 2 * (imD π σ i / 24) + imD π σ i % 2 := rfl
  rw [r, imD_hd h2, imD_div h2, imD_mod, imD_def π σ (rev i), e1, e2, e3]
  omega

theorem imD_inj {π σ : Nat → Nat} {n i i' : Nat} (hn : n ≤ 12) (hlt : ∀ v, v < n → π v < n)
    (hinj : ∀ v w, v < n → w < n → π v = π w → v = w) (a1 : i / 24 < n) (a2 : hd i < n) (b1 : i' / 24 < n)
    (b2 : hd i' < n) (h : imD π σ i = imD π σ i') : i = i' := by
  have p2 := hlt _ a2
  have q2 := hlt _ b2
  have c1 : π (i / 24) = π (i' / 24) := by
    rw [← imD_div (σ := σ) (by omega : π (hd i) < 12), ← imD_div (σ := σ) (by omega : π (hd i') < 12), h]
  have c2 : π (hd i) = π (hd i') := by
    rw [← imD_hd (σ := σ) (by omega : π (hd i) < 12), ← imD_hd (σ := σ) (by omega : π (hd i') < 12), h]
  have c3 : (i % 2 + σ (i / 24) + σ (hd i)) % 2 = (i' % 2 + σ (i' / 24) + σ (hd i')) % 2 := by
    rw [← imD_mod (π := π), ← imD_mod (π := π), h]
  have x := hinj _ _ a1 b1 c1
  have y := hinj _ _ a2 b2 c2
  rw [x, y] at c3
  rw [hd_def, hd_def] at y
  omega

theorem iso_dart {t t' : Nat} {π σ : Nat → Nat} {o tm : Nat} (h : Iso t t' π σ o) (hr : Rot t tm) {i : Nat}
    (hi : Dart t i) : Dart t' (imD π σ i) :=
  (h.dart i (hr.lt i hi).1 (hr.lt i hi).2).mp hi

/-- The dart that the walk passes after a dart, at the image. -/
theorem adv_iso {t t' tm tm' : Nat} {π σ : Nat → Nat} {o : Nat} (h : Iso t t' π σ o) (hr : Rot t tm)
    (hr' : Rot t' tm') {i : Nat} (hi : Dart t i) {e e' : Nat} (he : e' % 2 = (e + o + σ (i / 24)) % 2) :
    (if e' % 2 = 0 then nxt t' (imD π σ i) else nxt tm' (imD π σ i)) =
      imD π σ (if e % 2 = 0 then nxt t i else nxt tm i) := by
  have hrot := h.rot i hi
  by_cases h0 : e % 2 = 0
  · rw [ite_eq_left h0]
    by_cases hp : (o + σ (i / 24)) % 2 = 0
    · rw [ite_eq_left (by omega)]
      exact hrot.1 hp
    · rw [ite_eq_right (by omega)]
      have r := hrot.2 (by omega)
      have dj := iso_dart h hr (hr.nxtd i hi).1
      have := (hr'.prv _ dj).2.2.2
      rw [r] at this
      exact this
  · rw [ite_eq_right h0]
    have pj := hr.prv i hi
    have hrj := h.rot _ pj.1
    rw [pj.2.1, pj.2.2.1] at hrj
    by_cases hp : (o + σ (i / 24)) % 2 = 0
    · rw [ite_eq_right (by omega)]
      have r := hrj.1 hp
      have dj := iso_dart h hr pj.1
      have := (hr'.prv _ dj).2.2.2
      rw [r] at this
      exact this
    · rw [ite_eq_left (by omega)]
      exact hrj.2 (by omega)

/-! ## The walks of a root and of its image -/

/-- A field of the labels after the sheet has changed by `c`. -/
def flipL (f c : Nat) : Nat := if f = 0 then 0 else 2 * (f / 2) + (f % 2 + c) % 2

theorem flipL_eq_zero {f c : Nat} (h1 : f ≠ 1) : flipL f c = 0 ↔ f = 0 := by
  unfold flipL
  split <;> omega

theorem flipL_mod {f c : Nat} (h : f ≠ 0) : flipL f c % 2 = (f % 2 + c) % 2 := by
  unfold flipL
  rw [ite_eq_right h]; omega

theorem flipL_div {f c : Nat} (h : f ≠ 0) : flipL f c / 2 = f / 2 := by
  unfold flipL
  rw [ite_eq_right h]; omega

/-- The states of the walk of a root of `t` and of the walk of its image correspond: the numbers of the labels
and the present labels agree, the present darts and the first darts are images, and the sheets of a vertex and of
its image differ by the switches of the vertex and of the first vertex `v0`. -/
structure Rel (t : Nat) (π σ : Nat → Nat) (v0 : Nat) (s s' : CS) : Prop where
  cnt : s'.cnt = s.cnt
  j : s'.j = s.j
  st : s'.st = s.st
  i : (s.i = 511 ∧ s'.i = 511) ∨ (Dart t s.i ∧ s'.i = imD π σ s.i ∧ labOf s.lab (s.i / 24) ≠ 0)
  lab : ∀ y, y < nv t → labOf s'.lab (π y) = flipL (labOf s.lab y) (σ y + σ v0)
  lab1 : ∀ y, labOf s.lab y ≠ 1
  fst : ∀ k, k < s.cnt → Dart t (firstOf s.vtx s.low k) ∧
    firstOf s'.vtx s'.low k = imD π σ (firstOf s.vtx s.low k) ∧ labOf s.lab (firstOf s.vtx s.low k / 24) ≠ 0
  zero : ∀ k, s.cnt ≤ k → vtxOf s.vtx k = 0 ∧ lowOf s.low k = 0 ∧ vtxOf s'.vtx k = 0 ∧ lowOf s'.low k = 0
  cle : s.cnt ≤ 12
  jlt : s.j < s.cnt

theorem rel_step {t t' tm tm' : Nat} {π σ : Nat → Nat} {o d v0 : Nat} (h : Iso t t' π σ o) (hr : Rot t tm)
    (hr' : Rot t' tm') (hd2 : d < 2) {s s' : CS} (R : Rel t π σ v0 s s') :
    Rel t π σ v0 (cnext t tm d s).1 (cnext t' tm' ((d + o + σ v0) % 2) s').1 ∧
      (cnext t' tm' ((d + o + σ v0) % 2) s').2 = (cnext t tm d s).2 := by
  have hn := hr.nle
  rcases R.i with ⟨hi, hi'⟩ | ⟨hi, hi', hl⟩
  · rw [cnext_dead hi, cnext_dead hi']
    exact ⟨R, rfl⟩
  · obtain ⟨lab', vtx', low', cnt', j', i', st'⟩ := s'
    have Rc : cnt' = s.cnt := R.cnt
    have Rj : j' = s.j := R.j
    have Rs : st' = s.st := R.st
    have Ri : i' = imD π σ s.i := hi'
    subst Rc Rj Rs Ri
    have hlt := hr.lt _ hi
    have px := h.lt _ hlt.1
    have py := h.lt _ hlt.2
    have i288 : s.i < 288 := (dart_iff.mp hi).1
    have i'288 : imD π σ s.i < 288 := imD_lt (by omega) (by omega)
    have n1 : s.i ≠ 511 := by omega
    have n1' : imD π σ s.i ≠ 511 := by omega
    have hfj := R.fst _ R.jlt
    have Rlab : ∀ y, y < nv t → labOf lab' (π y) = flipL (labOf s.lab y) (σ y + σ v0) := R.lab
    have Rfst : ∀ k, k < s.cnt → Dart t (firstOf s.vtx s.low k) ∧
        firstOf vtx' low' k = imD π σ (firstOf s.vtx s.low k) ∧ labOf s.lab (firstOf s.vtx s.low k / 24) ≠ 0 :=
      R.fst
    have Rzero : ∀ k, s.cnt ≤ k → vtxOf s.vtx k = 0 ∧ lowOf s.low k = 0 ∧ vtxOf vtx' k = 0 ∧ lowOf low' k = 0 :=
      R.zero
    have erow : (s.st = 1 ∧ imD π σ s.i = firstOf vtx' low' s.j) ↔ (s.st = 1 ∧ s.i = firstOf s.vtx s.low s.j) := by
      rw [(Rfst _ R.jlt).2.1]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨a, imD_inj hn h.lt h.inj hlt.1 hlt.2 (hr.lt _ hfj.1).1 (hr.lt _ hfj.1).2 b⟩
      · rintro ⟨a, b⟩
        exact ⟨a, congrArg (imD π σ) b⟩
    rw [cnext_def, cnext_def]
    dsimp only
    rw [ite_eq_right n1, ite_eq_right n1']
    by_cases hrow : s.st = 1 ∧ s.i = firstOf s.vtx s.low s.j
    · rw [ite_eq_left hrow, ite_eq_left (erow.mpr hrow)]
      by_cases hnext : s.j + 2 ≤ s.cnt
      · rw [ite_eq_left hnext, ite_eq_left hnext]
        have hk := Rfst (s.j + 1) (by omega)
        exact ⟨⟨rfl, rfl, rfl, Or.inr ⟨hk.1, hk.2.1, hk.2.2⟩, Rlab, R.lab1, Rfst, Rzero, R.cle, by
          show s.j + 1 < s.cnt
          omega⟩, rfl⟩
      · rw [ite_eq_right hnext, ite_eq_right hnext]
        exact ⟨⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Rlab, R.lab1, Rfst, Rzero, R.cle, R.jlt⟩, rfl⟩
    · rw [ite_eq_right hrow, ite_eq_right (fun hx => hrow (erow.mp hx))]
      have hy' : hd (imD π σ s.i) = π (hd s.i) := imD_hd (by omega)
      have hx' : imD π σ s.i / 24 = π (s.i / 24) := imD_div (by omega)
      have el : labOf lab' (hd (imD π σ s.i)) = flipL (labOf s.lab (hd s.i)) (σ (hd s.i) + σ v0) := by
        rw [hy']; exact Rlab _ hlt.2
      have ex : labOf lab' (imD π σ s.i / 24) = flipL (labOf s.lab (s.i / 24)) (σ (s.i / 24) + σ v0) := by
        rw [hx']; exact Rlab _ hlt.1
      have enx : nxtD t' tm' ((d + o + σ v0) % 2) lab' (imD π σ s.i) = imD π σ (nxtD t tm d s.lab s.i) := by
        rw [nxtD_eq _ _ _ _ _ (Nat.mod_lt _ (by decide)), nxtD_eq _ _ _ _ _ hd2, ex]
        have key := adv_iso h hr hr' hi (e := labOf s.lab (s.i / 24) % 2 + d)
          (e' := flipL (labOf s.lab (s.i / 24)) (σ (s.i / 24) + σ v0) % 2 + (d + o + σ v0) % 2)
          (by rw [Nat.add_mod, Nat.mod_mod, flipL_mod hl]; omega)
        exact key
      have dnx : Dart t (nxtD t tm d s.lab s.i) ∧ nxtD t tm d s.lab s.i / 24 = s.i / 24 := by
        rw [nxtD_eq _ _ _ _ _ hd2]
        split
        · exact hr.nxtd _ hi
        · exact ⟨(hr.prv _ hi).1, (hr.prv _ hi).2.1⟩
      have bs' : bsOf lab' (imD π σ s.i) = (bsOf s.lab s.i + σ (hd s.i) + σ v0) % 2 := by
        rw [bsOf_eq, bsOf_eq, ex, flipL_mod hl, imD_mod]; omega
      have hb := bsOf_lt s.lab s.i
      by_cases hf : labOf s.lab (hd s.i) = 0
      · have hf' : labOf lab' (hd (imD π σ s.i)) = 0 := by rw [el, hf]; rfl
        rw [ite_eq_left hf, ite_eq_left hf']
        by_cases hc : 12 ≤ s.cnt
        · rw [ite_eq_left hc, ite_eq_left hc]
          exact ⟨⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩, Rlab, R.lab1, Rfst, Rzero, R.cle, R.jlt⟩, rfl⟩
        · rw [ite_eq_right hc, ite_eq_right hc]
          have hx_ne : s.i / 24 ≠ hd s.i := fun hxy => hl (by rw [hxy]; exact hf)
          have val_lt : 2 * (s.cnt + 1) + bsOf s.lab s.i < 32 := by omega
          have val'_lt : 2 * (s.cnt + 1) + bsOf lab' (imD π σ s.i) < 32 := by
            have := bsOf_lt lab' (imD π σ s.i); omega
          have hy16 : hd s.i < 16 := by omega
          have hy16' : hd (imD π σ s.i) < 16 := by rw [hy']; omega
          have rv : rev s.i % 24 < 32 := by omega
          have rv' : rev (imD π σ s.i) % 24 < 32 := by omega
          refine ⟨⟨rfl, rfl, rfl, Or.inr ⟨dnx.1, enx, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
          · dsimp only
            rw [dnx.2, labOf_or _ _ _ _ val_lt, ite_eq_right hx_ne]
            exact hl
          · intro y hy
            dsimp only
            rw [labOf_or _ _ _ _ val'_lt, labOf_or _ _ _ _ val_lt, hy']
            by_cases hyy : y = hd s.i
            · subst hyy
              rw [ite_eq_left rfl, ite_eq_left rfl, hf, ← hy', hf', Nat.zero_or, Nat.zero_or, bs']
              unfold flipL
              rw [ite_eq_right (by omega)]
              omega
            · rw [ite_eq_right (fun e => hyy (h.inj _ _ hy hlt.2 e)), ite_eq_right hyy]
              exact Rlab y hy
          · intro y
            dsimp only
            rw [labOf_or _ _ _ _ val_lt]
            split
            · rw [hf, Nat.zero_or]; omega
            · exact R.lab1 y
          · intro k hk
            dsimp only
            rw [firstOf_eq, firstOf_eq, vtxOf_or _ _ _ _ hy16, lowOf_or _ _ _ _ rv, vtxOf_or _ _ _ _ hy16',
              lowOf_or _ _ _ _ rv']
            by_cases hkc : k = s.cnt
            · have z := Rzero s.cnt (Nat.le_refl _)
              rw [ite_eq_left hkc, ite_eq_left hkc, ite_eq_left hkc, ite_eq_left hkc, z.1, z.2.1, z.2.2.1, z.2.2.2, Nat.zero_or,
                Nat.zero_or, Nat.zero_or, Nat.zero_or]
              have e : 24 * hd s.i + rev s.i % 24 = rev s.i := by rw [rev_def, hd_def]; omega
              have e' : 24 * hd (imD π σ s.i) + rev (imD π σ s.i) % 24 = rev (imD π σ s.i) := by
                rw [rev_def, hd_def]; omega
              rw [e, e']
              refine ⟨hr.revd _ hi, imD_rev (by omega) (by omega), ?_⟩
              have e2 : rev s.i / 24 = hd s.i := by rw [rev_def, hd_def]; omega
              rw [e2, labOf_or _ _ _ _ val_lt, ite_eq_left rfl, hf, Nat.zero_or]
              omega
            · have hk' : k < s.cnt := by
                have : k < s.cnt + 1 := hk
                omega
              have old := Rfst k hk'
              rw [firstOf_eq, firstOf_eq] at old
              rw [ite_eq_right hkc, ite_eq_right hkc, ite_eq_right hkc, ite_eq_right hkc]
              refine ⟨old.1, old.2.1, ?_⟩
              rw [labOf_or _ _ _ _ val_lt]
              split
              · rw [hf, Nat.zero_or]; omega
              · exact old.2.2
          · intro k hk
            have hk' : s.cnt + 1 ≤ k := hk
            dsimp only
            rw [vtxOf_or _ _ _ _ hy16, lowOf_or _ _ _ _ rv, vtxOf_or _ _ _ _ hy16', lowOf_or _ _ _ _ rv',
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            exact Rzero k (by omega)
          · show s.cnt + 1 ≤ 12
            omega
          · exact R.jlt.trans (Nat.lt_succ_self _)
      · have hf' : labOf lab' (hd (imD π σ s.i)) ≠ 0 := by
          rw [el]; exact fun hz => hf ((flipL_eq_zero (R.lab1 _)).mp hz)
        rw [ite_eq_right hf, ite_eq_right hf']
        refine ⟨⟨rfl, rfl, rfl, Or.inr ⟨dnx.1, enx, by dsimp only; rw [dnx.2]; exact hl⟩, Rlab, R.lab1, Rfst,
          Rzero, R.cle, R.jlt⟩, ?_⟩
        show symOld lab' (imD π σ s.i) = symOld s.lab s.i
        rw [symOld_eq, symOld_eq, el, bs', flipL_mod hf, flipL_div hf]
        by_cases hq : labOf s.lab (hd s.i) % 2 = bsOf s.lab s.i
        · rw [ite_eq_left hq, ite_eq_left (by omega)]
        · rw [ite_eq_right hq, ite_eq_right (by omega)]

theorem wcode_iso {t t' tm tm' : Nat} {π σ : Nat → Nat} {o d v0 : Nat} (h : Iso t t' π σ o) (hr : Rot t tm)
    (hr' : Rot t' tm') (hd2 : d < 2) : ∀ (n : Nat) (s s' : CS) (P : Nat), Rel t π σ v0 s s' →
    wcode t' tm' ((d + o + σ v0) % 2) n s' P = wcode t tm d n s P := by
  intro n
  induction n with
  | zero => intro s s' P _; rfl
  | succ n ih =>
    intro s s' P R
    have st := rel_step h hr hr' hd2 R
    show wcode t' tm' ((d + o + σ v0) % 2) n (cnext t' tm' ((d + o + σ v0) % 2) s').1
        (32 * P + (cnext t' tm' ((d + o + σ v0) % 2) s').2) =
      wcode t tm d n (cnext t tm d s).1 (32 * P + (cnext t tm d s).2)
    rw [st.2]
    exact ih _ _ _ st.1

theorem labOf_zero (y : Nat) : labOf 0 y = 0 := by
  rw [labOf_eq, Nat.zero_shiftRight]

theorem labOf_init (v y : Nat) : labOf (Nat.shiftLeft 2 (Nat.mul 5 v)) y = if y = v then 2 else 0 := by
  have e : Nat.shiftLeft 2 (Nat.mul 5 v) = 0 ||| (2 <<< (5 * v)) := by rw [Nat.zero_or]; rfl
  rw [e, labOf_or _ _ _ _ (by decide), labOf_zero, labOf_zero, Nat.zero_or]

theorem vtxOf_small {V k : Nat} (hV : V < 16) : vtxOf V k = if k = 0 then V else 0 := by
  unfold vtxOf
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    show (V >>> 0) % 16 = V
    rw [Nat.shiftRight_zero]
    exact Nat.mod_eq_of_lt hV
  · rw [ite_eq_right hk, Nat.shiftRight_eq_div_pow]
    have h1 : 2 ^ 4 ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : V / 2 ^ (4 * k) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h2]

theorem lowOf_small {L k : Nat} (hL : L < 32) : lowOf L k = if k = 0 then L else 0 := by
  unfold lowOf
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left rfl]
    show (L >>> 0) % 32 = L
    rw [Nat.shiftRight_zero]
    exact Nat.mod_eq_of_lt hL
  · rw [ite_eq_right hk, Nat.shiftRight_eq_div_pow]
    have h1 : 2 ^ 5 ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : L / 2 ^ (5 * k) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h2]

theorem rel_init {t t' tm : Nat} {π σ : Nat → Nat} {o i0 : Nat} (h : Iso t t' π σ o) (hr : Rot t tm)
    (hi : Dart t i0) : Rel t π σ (i0 / 24) (cinit i0) (cinit (imD π σ i0)) := by
  have hn := hr.nle
  have hlt := hr.lt _ hi
  have px := h.lt _ hlt.1
  have py := h.lt _ hlt.2
  have ed : imD π σ i0 / 24 = π (i0 / 24) := imD_div (by omega)
  have f0 : firstOf (i0 / 24) (i0 % 24) 0 = i0 := by
    rw [firstOf_eq, vtxOf_small (by omega), lowOf_small (by omega), ite_eq_left rfl, ite_eq_left rfl]
    omega
  have f0' : firstOf (imD π σ i0 / 24) (imD π σ i0 % 24) 0 = imD π σ i0 := by
    rw [firstOf_eq, vtxOf_small (by omega), lowOf_small (by omega), ite_eq_left rfl, ite_eq_left rfl]
    omega
  have l0 : labOf (Nat.shiftLeft 2 (Nat.mul 5 (i0 / 24))) (i0 / 24) ≠ 0 := by
    rw [labOf_init, ite_eq_left rfl]; decide
  refine ⟨rfl, rfl, rfl, Or.inr ⟨hi, rfl, l0⟩, ?_, ?_, ?_, ?_, (by decide : (1 : Nat) ≤ 12),
    (by decide : (0 : Nat) < 1)⟩
  · intro y hy
    show labOf (Nat.shiftLeft 2 (Nat.mul 5 (imD π σ i0 / 24))) (π y) =
      flipL (labOf (Nat.shiftLeft 2 (Nat.mul 5 (i0 / 24))) y) (σ y + σ (i0 / 24))
    rw [labOf_init, labOf_init, ed]
    by_cases hy0 : y = i0 / 24
    · subst hy0
      rw [ite_eq_left rfl, ite_eq_left rfl]
      unfold flipL
      rw [ite_eq_right (by decide)]
      omega
    · rw [ite_eq_right (fun e => hy0 (h.inj _ _ hy hlt.1 e)), ite_eq_right hy0]
      rfl
  · intro y
    show labOf (Nat.shiftLeft 2 (Nat.mul 5 (i0 / 24))) y ≠ 1
    rw [labOf_init]
    split <;> decide
  · intro k hk
    have hk0 : k = 0 := by
      have : k < 1 := hk
      omega
    subst hk0
    show Dart t (firstOf (i0 / 24) (i0 % 24) 0) ∧
      firstOf (imD π σ i0 / 24) (imD π σ i0 % 24) 0 = imD π σ (firstOf (i0 / 24) (i0 % 24) 0) ∧
      labOf (Nat.shiftLeft 2 (Nat.mul 5 (i0 / 24))) (firstOf (i0 / 24) (i0 % 24) 0 / 24) ≠ 0
    rw [f0, f0']
    exact ⟨hi, rfl, l0⟩
  · intro k hk
    have hk1 : 1 ≤ k := hk
    show vtxOf (i0 / 24) k = 0 ∧ lowOf (i0 % 24) k = 0 ∧ vtxOf (imD π σ i0 / 24) k = 0 ∧
      lowOf (imD π σ i0 % 24) k = 0
    rw [vtxOf_small (by omega), lowOf_small (by omega), vtxOf_small (by omega), lowOf_small (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **An isomorphism takes the code of a root to the code of its image.** -/
theorem code_iso {t t' tm tm' : Nat} {π σ : Nat → Nat} {o i0 d : Nat} (h : Iso t t' π σ o) (hr : Rot t tm)
    (hr' : Rot t' tm') (hi : Dart t i0) (hd2 : d < 2) :
    codeM t' tm' (imD π σ i0) ((d + o + σ (i0 / 24)) % 2) = codeM t tm i0 d := by
  rw [codeM_eq, codeM_eq]
  exact wcode_iso h hr hr' hd2 72 _ _ 0 (rel_init h hr hi)

/-- **Isomorphic maps have the same code.** -/
theorem codeIs_unique {t t' c c' : Nat} (h : CodeIs t c) (h' : CodeIs t' c') (hiso : Isomorphic t t') :
    c = c' := by
  obtain ⟨tm, hr, h2, hc, hmin⟩ := h
  obtain ⟨tm', hr', h2', hc', hmin'⟩ := h'
  obtain ⟨π, σ, o, hi⟩ := hiso
  have hn := hr.nle
  apply Nat.le_antisymm
  · -- the root `(2, 0)` of `t'` is the image of a root of `t`
    have l2 := hr'.lt 2 h2'
    rw [hi.nveq] at l2
    have l0 : 0 < nv t := by
      have : (2 : Nat) / 24 < nv t := l2.1
      omega
    have l1 : 1 < nv t := l2.2
    obtain ⟨v, hv, ev⟩ := hi.surj 0 l0
    obtain ⟨w, hw, ew⟩ := hi.surj 1 l1
    have a1 : (24 * v + 2 * w + (σ v + σ w) % 2) / 24 = v := by omega
    have a2 : hd (24 * v + 2 * w + (σ v + σ w) % 2) = w := by rw [hd_def]; omega
    have ei : imD π σ (24 * v + 2 * w + (σ v + σ w) % 2) = 2 := by
      rw [imD_def, a1, a2, ev, ew]
      omega
    have di : Dart t (24 * v + 2 * w + (σ v + σ w) % 2) :=
      (hi.dart _ (by rw [a1]; exact hv) (by rw [a2]; exact hw)).mpr (by rw [ei]; exact h2')
    have key := code_iso hi hr hr' di (d := (o + σ v) % 2) (Nat.mod_lt _ (by decide))
    rw [ei, a1] at key
    have e0 : ((o + σ v) % 2 + o + σ v) % 2 = 0 := by omega
    rw [e0] at key
    rw [← hc', key]
    exact hmin _ _ di (Nat.mod_lt _ (by decide))
  · -- the image of the root `(2, 0)` of `t` is a root of `t'`
    have key := code_iso hi hr hr' h2 (d := 0) (by decide)
    rw [← hc, ← key]
    exact hmin' _ _ (iso_dart hi hr h2) (Nat.mod_lt _ (by decide))

/-! ## The tests -/

theorem rotB_sound {t tm : Nat} {ds : List Nat} (h : rotB t tm ds = true) :
    Rot t tm ∧ ∀ i, Dart t i → i ∈ ds := by
  have h1 := band_true h
  have h2 := band_true h1.2
  have hm : orBits ds = dmask t := Nat.eq_of_beq_eq_true h2.1
  have mem : ∀ i, Dart t i → i ∈ ds := by
    intro i hi
    rw [← orBits_mem, hm]
    exact (dmask_testBit t i).mpr hi
  have all := allL_true h2.2
  have one : ∀ i, Dart t i → rotB1 t tm i = true := fun i hi => all i (mem i hi)
  have parts : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t ∧ Dart t (rev i) ∧ Dart t (nxt t i) ∧
      nxt t i / 24 = i / 24 ∧ Dart t (nxt tm i) ∧ nxt tm i / 24 = i / 24 ∧ nxt t (nxt tm i) = i ∧
      nxt tm (nxt t i) = i := by
    intro i hi
    have b1 := band_true (one i hi)
    have b2 := band_true b1.2
    have b3 := band_true b2.2
    have b4 := band_true b3.2
    have b5 := band_true b4.2
    have b6 := band_true b5.2
    have b7 := band_true b6.2
    have b8 := band_true b7.2
    exact ⟨Nat.le_of_ble_eq_true b1.1, Nat.le_of_ble_eq_true b2.1, b3.1, b4.1, Nat.eq_of_beq_eq_true b5.1,
      b6.1, Nat.eq_of_beq_eq_true b7.1, Nat.eq_of_beq_eq_true b8.1, Nat.eq_of_beq_eq_true b8.2⟩
  refine ⟨⟨Nat.le_of_ble_eq_true h1.1, fun i hi => ⟨(parts i hi).1, (parts i hi).2.1⟩,
    fun i hi => (parts i hi).2.2.1, fun i hi => ⟨(parts i hi).2.2.2.1, (parts i hi).2.2.2.2.1⟩,
    fun i hi => ⟨(parts i hi).2.2.2.2.2.1, (parts i hi).2.2.2.2.2.2.1, (parts i hi).2.2.2.2.2.2.2.1,
      (parts i hi).2.2.2.2.2.2.2.2⟩⟩, mem⟩

/-- **Soundness of the test of a canonical map.** -/
theorem canonB1_sound {t : Nat} {ds : List Nat} {c : Nat} (h : canonB1 t ds c = true) : CodeIs t c := by
  have h1 := band_true (show band (rotB t (mirL t ds) ds) (band (dartB t 2)
    (band (Nat.beq (codeM t (mirL t ds) 2 0) c) (allL ds (fun i =>
      band (geB t (mirL t ds) (codeM t (mirL t ds) 2 0) i 0) (geB t (mirL t ds) (codeM t (mirL t ds) 2 0) i 1)))))
    = true from h)
  have h2 := band_true h1.2
  have h3 := band_true h2.2
  obtain ⟨hr, mem⟩ := rotB_sound h1.1
  have hc : codeM t (mirL t ds) 2 0 = c := Nat.eq_of_beq_eq_true h3.1
  refine ⟨mirL t ds, hr, h2.1, hc, ?_⟩
  intro i d hi hd2
  have hb := band_true (allL_true h3.2 i (mem i hi))
  have lt := codeM_lt t (mirL t ds) 2 0
  have ge : codeM t (mirL t ds) 2 0 % 32 ^ 72 ≤ codeM t (mirL t ds) i d := by
    have hd' : d = 0 ∨ d = 1 := by omega
    rcases hd' with rfl | rfl
    · exact geB_sound hb.1
    · exact geB_sound hb.2
  rw [Nat.mod_eq_of_lt lt, hc] at ge
  exact ge

theorem incrP_sound : ∀ {ps : List Nat} {prev : Nat}, incrP ps prev = true →
    (ps.map (· / 65536)).Pairwise (· < ·) ∧ ∀ p ∈ ps, prev / 65536 < p / 65536 := by
  intro ps
  induction ps with
  | nil => intro prev _; exact ⟨List.Pairwise.nil, fun p hp => by cases hp⟩
  | cons a ps ih =>
    intro prev h
    have e : incrP (a :: ps) prev = Bool.rec (motive := fun _ => Bool) false (incrP ps a)
        (Nat.ble (Nat.add (Nat.shiftRight prev 16) 1) (Nat.shiftRight a 16)) := rfl
    rw [e] at h
    cases hx : Nat.ble (Nat.add (Nat.shiftRight prev 16) 1) (Nat.shiftRight a 16) with
    | false => rw [hx] at h; cases h
    | true =>
      rw [hx] at h
      have hlt : prev / 65536 < a / 65536 := by
        have := Nat.le_of_ble_eq_true hx
        have e1 : Nat.shiftRight prev 16 = prev / 65536 := Nat.shiftRight_eq_div_pow prev 16
        have e2 : Nat.shiftRight a 16 = a / 65536 := Nat.shiftRight_eq_div_pow a 16
        rw [e1, e2] at this
        exact this
      obtain ⟨hp, hall⟩ := ih h
      refine ⟨?_, ?_⟩
      · show List.Pairwise (· < ·) (a / 65536 :: ps.map (· / 65536))
        refine List.Pairwise.cons ?_ hp
        intro q hq
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hq
        exact hall p hp'
      · intro p hp'
        cases hp' with
        | head => exact hlt
        | tail _ hp'' => exact Nat.lt_trans hlt (hall p hp'')

theorem testBit_idxMask (ps : List Nat) (i : Nat) : (idxMask ps).testBit i = true ↔ ∃ p ∈ ps, p % 65536 = i := by
  induction ps with
  | nil =>
    show (0 : Nat).testBit i = true ↔ _
    rw [Nat.zero_testBit]
    constructor
    · intro h; exact ff h
    · rintro ⟨p, hp, _⟩; cases hp
  | cons a ps ih =>
    show ((1 <<< (a &&& 65535)) ||| idxMask ps).testBit i = true ↔ _
    rw [Nat.testBit_or, one_shl_testBit, Bool.or_eq_true, decide_eq_true_eq, ih,
      show a &&& 65535 = a % 65536 from Nat.and_two_pow_sub_one_eq_mod a 16]
    constructor
    · rintro (h | ⟨p, hp, h⟩)
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · exact ⟨p, List.mem_cons.mpr (Or.inr hp), h⟩
    · rintro ⟨p, hp, h⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl h
      · exact Or.inr ⟨p, hp, h⟩

theorem coverP_sound {n : Nat} {ps : List Nat} (h : coverP n ps = true) :
    ∀ i, i < n → ∃ p ∈ ps, p % 65536 = i := by
  intro i hi
  have hm : idxMask ps = 2 ^ n - 1 := by
    rw [Nat.eq_of_beq_eq_true h]
    show (1 <<< n) - 1 = _
    rw [Nat.one_shiftLeft]
  rw [← testBit_idxMask, hm, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hi

/-- **No two maps of a table are isomorphic.** The numbers `ps` name the maps of the table with their codes,
their indices are all indices below `n`, and their codes increase strictly. -/
theorem noTwoIso_of {n : Nat} {tab ps : List Nat}
    (hc : ∀ p ∈ ps, CodeIs (LinePackings.Census.PackedDisk.entry tab (p % 65536)) (p / 65536))
    (hi : incrP ps 0 = true) (hv : coverP n ps = true) : NoTwoIso n tab := by
  intro i j hin hjn hiso
  obtain ⟨p, hp, ep⟩ := coverP_sound hv i hin
  obtain ⟨q, hq, eq⟩ := coverP_sound hv j hjn
  have cp := hc p hp
  have cq := hc q hq
  rw [ep] at cp
  rw [eq] at cq
  have ec := codeIs_unique cp cq hiso
  have nd : (ps.map (· / 65536)).Nodup := (incrP_sound hi).1.imp (fun h => Nat.ne_of_lt h)
  have : p = q := List.inj_on_of_nodup_map nd hp hq ec
  rw [← ep, ← eq, this]

end LinePackings.Certificates.CatalogueAudit
