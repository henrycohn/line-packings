module

public import LinePackings.Certificates.Map.Statement

/-!
# Soundness of the finite tests of maps

For each test of `LinePackings.Certificates.Map.Kernel` a theorem derives the statement of `LinePackings.Certificates.Map.Statement` from the
value `true`: `perimB_true`, `isoB_true`, `stress1B_true`, and for the lists of maps `perimChunk_sound`,
`isoChunk_sound`, `stress1Chunk_sound`. The hints are witnesses, and no property of the function that reads
them is used.

The theorems `dart_iff`, `ldart_iff` and `fstep_iff` state the atomic relations in arithmetic.

The file uses no library beyond the core of Lean.
-/

set_option exponentiation.threshold 1024

public section

namespace LinePackings.Certificates.Map

/-! ## Booleans, loops and lists -/

theorem ff {P : Prop} (h : false = true) : P := nomatch h

theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl

theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl

theorem band_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  rw [band_eq, Bool.and_eq_true] at h
  exact h

theorem bor_true {a b : Bool} (h : bor a b = true) : a = true ∨ b = true := by
  rw [bor_eq, Bool.or_eq_true] at h
  exact h

theorem bnot_true {a : Bool} (h : bnot a = true) : a = false := by
  cases a with
  | false => rfl
  | true => exact ff h

theorem allLt_true {n : Nat} {p : Nat → Bool} (h : allLt n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    have h' : band (p n) (allLt n p) = true := h
    have h2 := band_true h'
    intro i hi
    by_cases h1 : i = n
    · rw [h1]; exact h2.1
    · exact ih h2.2 i (by omega)

theorem allL_true {α : Type} {l : List α} {p : α → Bool} (h : allL l p = true) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a l ih =>
    have h' : band (p a) (allL l p) = true := h
    have h2 := band_true h'
    intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · rw [h1]; exact h2.1
    · exact ih h2.2 x h1

theorem anyL_true {α : Type} {l : List α} {p : α → Bool} (h : anyL l p = true) : ∃ x ∈ l, p x = true := by
  induction l with
  | nil => exact ff h
  | cons a l ih =>
    have h' : bor (p a) (anyL l p) = true := h
    rcases bor_true h' with h1 | h1
    · exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, hp⟩ := ih h1
      exact ⟨x, List.mem_cons_of_mem a hx, hp⟩

theorem memN_true {x : Nat} {l : List Nat} (h : memN x l = true) : x ∈ l := by
  obtain ⟨y, hy, hxy⟩ := anyL_true (p := fun y => Nat.beq x y) h
  have e : x = y := Nat.eq_of_beq_eq_true hxy
  rw [e]; exact hy

theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Nat.add (len l) 1 = l.length + 1
    rw [ih]

theorem all2_true {p : Nat → Nat → Bool} {is : List Nat} :
    ∀ {hs : List Nat}, all2 p is hs = true → ∀ i ∈ is, ∃ h, p i h = true := by
  induction is with
  | nil => intro hs _ i hi; cases hi
  | cons a is ih =>
    intro hs h i hi
    cases hs with
    | nil => exact ff h
    | cons b hs =>
      have h' : band (p a b) (all2 p is hs) = true := h
      have h2 := band_true h'
      rcases List.mem_cons.mp hi with h1 | h1
      · rw [h1]; exact ⟨b, h2.1⟩
      · exact ih h2.2 i h1

/-- A property of the entries of two lists holds for the entries of their concatenation. -/
theorem forall_append {P : Nat → Prop} {a b : List Nat} (ha : ∀ i ∈ a, P i) (hb : ∀ i ∈ b, P i) :
    ∀ i ∈ a ++ b, P i := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact ha i h
  · exact hb i h

/-! ## The atomic relations in arithmetic -/

/-- A dart is a number below `288` whose bit in the mask of the map is set. -/
theorem dart_iff {t i : Nat} : Dart t i ↔ i < 288 ∧ (t >>> (1440 + i)) % 2 = 1 := by
  constructor
  · intro h
    have h2 := band_true (show band (Nat.ble (Nat.add i 1) 288)
      (Nat.beq (Nat.land (Nat.shiftRight t (Nat.add 1440 i)) 1) 1) = true from h)
    refine ⟨Nat.le_of_ble_eq_true h2.1, ?_⟩
    have e : (t >>> (1440 + i)) &&& 1 = 1 := Nat.eq_of_beq_eq_true h2.2
    rw [Nat.and_one_is_mod] at e
    exact e
  · intro h
    show band (Nat.ble (Nat.add i 1) 288) (Nat.beq (Nat.land (Nat.shiftRight t (Nat.add 1440 i)) 1) 1) = true
    have e : (t >>> (1440 + i)) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact h.2
    have e1 : Nat.ble (Nat.add i 1) 288 = true := Nat.ble_eq_true_of_le h.1
    have e2 : Nat.beq (Nat.land (Nat.shiftRight t (Nat.add 1440 i)) 1) 1 = true := by
      show Nat.beq ((t >>> (1440 + i)) &&& 1) 1 = true
      rw [e]; rfl
    rw [e1, e2]; rfl

/-- A dart of the cover is a number below `576` whose remainder modulo `288` is a dart. -/
theorem ldart_iff {t D : Nat} : LDart t D ↔ D < 576 ∧ Dart t (D % 288) := by
  constructor
  · intro h
    have h2 := band_true (show band (Nat.ble (Nat.add D 1) 576) (dartB t (Nat.mod D 288)) = true from h)
    exact ⟨Nat.le_of_ble_eq_true h2.1, h2.2⟩
  · intro h
    show band (Nat.ble (Nat.add D 1) 576) (dartB t (Nat.mod D 288)) = true
    have e1 : Nat.ble (Nat.add D 1) 576 = true := Nat.ble_eq_true_of_le h.1
    have e2 : dartB t (Nat.mod D 288) = true := h.2
    rw [e1, e2]; rfl

/-- The two lifted darts of a face step, the sheet transition and the rotation
condition on the new sheet. -/
theorem fstep_iff {t D E : Nat} : FStep t D E ↔
    LDart t D ∧ LDart t E ∧ E / 288 = (D / 288 + D) % 2 ∧
    (if E / 288 = 0 then nxt t (E % 288) = rev (D % 288)
     else E % 288 = nxt t (rev (D % 288))) := by
  by_cases he : E / 288 = 0 <;>
    simp only [FStep, stepB, LDart, he, ite_true, ite_false, Bool.and_eq_true,
      beq_iff_eq, and_assoc]

/-! ## Bits -/

theorem tb_iff (a i : Nat) : tb a i = true ↔ a.testBit i = true := by
  have e : (a >>> i) &&& 1 = a / 2 ^ i % 2 := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← e]
  constructor
  · intro h; exact Nat.eq_of_beq_eq_true h
  · intro h
    show Nat.beq ((a >>> i) &&& 1) 1 = true
    rw [h]; rfl

theorem one_shl_testBit (x D : Nat) : (1 <<< x).testBit D = decide (x = D) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- The bits of `orBits l` are the entries of `l`. -/
theorem orBits_mem {l : List Nat} {D : Nat} : (orBits l).testBit D = true ↔ D ∈ l := by
  induction l with
  | nil =>
    show (0 : Nat).testBit D = true ↔ D ∈ []
    rw [Nat.zero_testBit]
    constructor
    · intro h; exact ff h
    · intro h; cases h
  | cons x l ih =>
    show ((1 <<< x) ||| orBits l).testBit D = true ↔ D ∈ x :: l
    rw [Nat.testBit_or, one_shl_testBit, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · intro h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr h

theorem orAll_mem {fs : List (List Nat)} {D : Nat} (h : (orAll fs).testBit D = true) : ∃ f ∈ fs, D ∈ f := by
  induction fs with
  | nil =>
    have h' : (0 : Nat).testBit D = true := h
    rw [Nat.zero_testBit] at h'
    exact ff h'
  | cons f fs ih =>
    have h' : (orBits f ||| orAll fs).testBit D = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · exact ⟨f, List.mem_cons_self, orBits_mem.mp h1⟩
    · obtain ⟨g, hg, hD⟩ := ih h1
      exact ⟨g, List.mem_cons_of_mem f hg, hD⟩

/-- The bits of the mask of a map are its darts. -/
theorem dmask_testBit (t i : Nat) : (dmask t).testBit i = true ↔ Dart t i := by
  have e : dmask t = (t >>> 1440) % 2 ^ 288 := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq,
    dart_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftRight_eq_div_pow]

/-- The mask of a map on both sheets has the bits of the darts of the cover. -/
theorem cover_testBit {t D : Nat} (h : LDart t D) : (dmask t ||| (dmask t <<< 288)).testBit D = true := by
  obtain ⟨hlt, hd⟩ := ldart_iff.mp h
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases h1 : D < 288
  · left
    rw [Nat.mod_eq_of_lt h1] at hd
    exact (dmask_testBit t D).mpr hd
  · right
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h1)
    have hk288 : k < 288 := by omega
    rw [hk, Nat.add_mod_left, Nat.mod_eq_of_lt hk288] at hd
    rw [hk, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right 288 k, (dmask_testBit t k).mpr hd⟩

/-- The bits of the mask of a vertex are its darts. -/
theorem vmask_testBit {t v w : Nat} (hv : v < 12) (hw : w < 24) :
    (vmask t v).testBit w = true ↔ Dart t (24 * v + w) := by
  have e : vmask t v = (t >>> (1440 + 24 * v)) % 2 ^ 24 := rfl
  rw [e, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq,
    dart_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftRight_eq_div_pow, Nat.add_assoc]
  constructor
  · intro h; exact ⟨by omega, h.2⟩
  · intro h; exact ⟨hw, h.2⟩

/-! ## The perimeter -/

theorem walkB_true {t : Nat} {l : List Nat} : ∀ {D : Nat}, walkB t l D = true → WalkFrom t D l := by
  induction l with
  | nil => intro D _; exact True.intro
  | cons E l ih =>
    intro D h
    have h2 := band_true (show band (stepB t D E) (walkB t l E) = true from h)
    show FStep t D E ∧ WalkFrom t E l
    exact ⟨h2.1, ih h2.2⟩

theorem longB_true {t : Nat} {ds : List Nat} (h : longB t ds = true) : LongFace t := by
  cases ds with
  | nil => exact ff h
  | cons D l =>
    have h1 := band_true (show band (ldartB t D) (band (Nat.beq (len l) 7)
      (band (walkB t l D) (allL l (fun E => bnot (Nat.beq E D))))) = true from h)
    have h2 := band_true h1.2
    have h3 := band_true h2.2
    refine ⟨D, l, h1.1, ?_, walkB_true h3.1, ?_⟩
    · rw [← len_eq]; exact Nat.eq_of_beq_eq_true h2.1
    · intro E hE heq
      have h4 : bnot (Nat.beq E D) = true := allL_true h3.2 E hE
      have h5 := bnot_true h4
      rw [heq, Nat.beq_refl] at h5
      exact ff h5.symm

theorem neg4B_true {t a b c d : Nat} (h : neg4B t a b c d = true) : NegCycle4 t := by
  have h1 := band_true h
  have h2 := band_true h1.2
  have h3 := band_true h2.2
  have h4 := band_true h3.2
  have h5 := band_true h4.2
  have h6 := band_true h5.2
  have h7 := band_true h6.2
  have h8 := band_true h7.2
  exact ⟨a, b, c, d, h1.1, h2.1, h3.1, h4.1, Nat.eq_of_beq_eq_true h5.1, Nat.eq_of_beq_eq_true h6.1,
    Nat.eq_of_beq_eq_true h7.1, Nat.eq_of_beq_eq_true h8.1, Nat.eq_of_beq_eq_true h8.2⟩

/-- The test of the perimeter is sound. -/
theorem perimB_true {N t hint : Nat} (h : perimB N t hint = true) : Perimeter N t := by
  have h1 := band_true h
  refine ⟨longB_true h1.1, fun hN => ?_⟩
  rcases bor_true h1.2 with h2 | h2
  · exact absurd (Nat.le_of_ble_eq_true h2) (Nat.not_le_of_gt hN)
  · exact neg4B_true h2

/-! ## Isolated faces -/

theorem shortB_true {t : Nat} {fs : List (List Nat)} (h : shortB t fs = true) :
    ∀ D, LDart t D → ∃ f : List Nat, D ∈ f ∧ f.length ≤ 5 ∧ WalkFrom t (lastN f) f := by
  have h1 := band_true h
  have hc : orAll fs = dmask t ||| (dmask t <<< 288) := Nat.eq_of_beq_eq_true h1.2
  intro D hD
  have hb : (orAll fs).testBit D = true := by rw [hc]; exact cover_testBit hD
  obtain ⟨f, hf, hm⟩ := orAll_mem hb
  have h5 : band (Nat.ble (len f) 5) (walkB t f (lastN f)) = true := allL_true h1.1 f hf
  have h6 := band_true h5
  refine ⟨f, hm, ?_, walkB_true h6.2⟩
  rw [← len_eq]; exact Nat.le_of_ble_eq_true h6.1

/-- The test of the isolated faces is sound. -/
theorem isoB_true {N t hint : Nat} (h : isoB N t hint = true) : IsoFace N t := by
  have h1 := band_true h
  exact ⟨Nat.le_of_ble_eq_true h1.1, shortB_true h1.2⟩

/-! ## Positive stress -/

theorem trivB_true {t v x y z : Nat} (hv : v < 12) (h : trivB t v x y z = true) : Triv t v := by
  have h1 := band_true h
  have h2 := band_true h1.2
  have h3 := band_true h2.2
  have e : vmask t v = (1 <<< x) ||| ((1 <<< y) ||| (1 <<< z)) := Nat.eq_of_beq_eq_true h3.2
  refine ⟨x, y, z, Nat.le_of_ble_eq_true h1.1, Nat.le_of_ble_eq_true h2.1, Nat.le_of_ble_eq_true h3.1, ?_⟩
  intro w hw
  rw [← vmask_testBit hv hw, e, Nat.testBit_or, Nat.testBit_or, one_shl_testBit, one_shl_testBit, one_shl_testBit,
    Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · intro h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

theorem adjB_true {t trip i j : Nat} (h : adjB t trip i j = true) : Adj t i j := by
  have h1 := band_true h
  have hj : Dart t j := h1.1
  refine ⟨hj, ?_⟩
  rcases bor_true h1.2 with h2 | h2
  · have h3 := band_true h2
    have hlt : j < 288 := (dart_iff.mp hj).1
    have hv : j / 24 < 12 := by omega
    exact Or.inl ⟨Nat.eq_of_beq_eq_true h3.1, trivB_true hv h3.2⟩
  · exact Or.inr (Nat.eq_of_beq_eq_true h2)

/-- The darts that occurred are the entries of a list `seen` without repetition, whose bits are `acc`, and all of
them are joined to `r`. If the test accepts the remaining entries, the darts of the map are the entries of a list
without repetition of the length of `seen` plus the number of the remaining entries, all joined to `r`. -/
theorem joinB_true {t trip r : Nat} {cs : List Nat} : ∀ {acc : Nat} {seen : List Nat},
    joinB t trip cs acc = true → (∀ i, acc.testBit i = true ↔ i ∈ seen) → seen.Nodup →
    (∀ i ∈ seen, Joined t r i) →
    ∃ l : List Nat, l.Nodup ∧ (∀ i, Dart t i ↔ i ∈ l) ∧ l.length = seen.length + cs.length ∧
      ∀ i ∈ l, Joined t r i := by
  induction cs with
  | nil =>
    intro acc seen h hb hn hj
    have e : acc = dmask t := Nat.eq_of_beq_eq_true h
    refine ⟨seen, hn, ?_, rfl, hj⟩
    intro i
    rw [← dmask_testBit, ← e]
    exact hb i
  | cons c cs ih =>
    intro acc seen h hb hn hj
    have h1 := band_true (show band (tb acc (Nat.div c 288)) (band (bnot (tb acc (Nat.mod c 288)))
      (band (adjB t trip (Nat.div c 288) (Nat.mod c 288))
        (joinB t trip cs (Nat.lor acc (Nat.shiftLeft 1 (Nat.mod c 288)))))) = true from h)
    have h2 := band_true h1.2
    have h3 := band_true h2.2
    have hp : c / 288 ∈ seen := (hb _).mp ((tb_iff _ _).mp h1.1)
    have hnew : c % 288 ∉ seen := by
      intro hm
      have hbit : tb acc (c % 288) = true := (tb_iff _ _).mpr ((hb _).mpr hm)
      have hf : tb acc (c % 288) = false := bnot_true h2.1
      rw [hbit] at hf
      exact ff hf.symm
    have hb' : ∀ i, (acc ||| (1 <<< (c % 288))).testBit i = true ↔ i ∈ (c % 288) :: seen := by
      intro i
      rw [Nat.testBit_or, one_shl_testBit, Bool.or_eq_true, decide_eq_true_eq, hb i, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl h.symm
      · intro h
        rcases h with h | h
        · exact Or.inr h.symm
        · exact Or.inl h
    have hj' : ∀ i ∈ (c % 288) :: seen, Joined t r i := by
      intro i hi
      rcases List.mem_cons.mp hi with e | e
      · rw [e]; exact Joined.step (hj _ hp) (adjB_true h3.1)
      · exact hj i e
    obtain ⟨l, l1, l2, l3, l4⟩ := ih h3.2 hb' (List.nodup_cons.mpr ⟨hnew, hn⟩) hj'
    refine ⟨l, l1, l2, ?_, l4⟩
    rw [l3]
    show (seen.length + 1) + cs.length = seen.length + (cs.length + 1)
    omega

/-- The test of the positive stress is sound. -/
theorem stress1B_true {t hint : Nat} (h : stress1B t hint = true) : PosStress t := by
  have h0 := h
  unfold stress1B at h0
  generalize digits 17 (Nat.land hint 1023) (Nat.shiftRight hint 190) = l at h0
  cases l with
  | nil => exact ff h0
  | cons r cs =>
    have h1 := band_true (show band (dartB t r) (band (Nat.ble (Nat.add (Nat.add (len cs) 1) 6) (Nat.mul 4 (nv t)))
      (joinB t (fld hint 10 180) cs (Nat.shiftLeft 1 r))) = true from h0)
    have h2 := band_true h1.2
    have hb : ∀ i, (1 <<< r).testBit i = true ↔ i ∈ [r] := by
      intro i
      rw [one_shl_testBit, decide_eq_true_eq, List.mem_singleton]
      exact ⟨fun e => e.symm, fun e => e.symm⟩
    have hn : [r].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    have hj : ∀ i ∈ [r], Joined t r i := by
      intro i hi
      rw [List.mem_singleton.mp hi]; exact Joined.root
    obtain ⟨l, l1, l2, l3, l4⟩ := joinB_true h2.2 hb hn hj
    refine ⟨l, l1, l2, ?_, r, h1.1, fun i hi => l4 i ((l2 i).mp hi)⟩
    have hle : len cs + 1 + 6 ≤ 4 * nv t := Nat.le_of_ble_eq_true h2.1
    rw [len_eq] at hle
    rw [l3]
    show 1 + cs.length + 6 ≤ 4 * nv t
    omega

/-! ## Lists of maps -/


/-- If the kernel accepts the test of the perimeter for a list of maps of a table, every map of the list has the
property. -/
theorem perimChunk_sound {N : Nat} {tab is hs : List Nat} (h : perimChunk N tab is hs = true) :
    ∀ i ∈ is, Perimeter N (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨x, hx⟩ := all2_true (p := fun i h => perimB N (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact perimB_true hx

/-- If the kernel accepts the test of the isolated faces for a list of maps of a table, every map of the list has
the property. -/
theorem isoChunk_sound {N : Nat} {tab is hs : List Nat} (h : isoChunk N tab is hs = true) :
    ∀ i ∈ is, IsoFace N (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨x, hx⟩ := all2_true (p := fun i h => isoB N (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact isoB_true hx

/-- If the kernel accepts the test of the positive stress for a list of maps of a table, every map of the list
has the property. -/
theorem stress1Chunk_sound {tab is hs : List Nat} (h : stress1Chunk tab is hs = true) :
    ∀ i ∈ is, PosStress (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨x, hx⟩ := all2_true (p := fun i h => stress1B (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact stress1B_true hx

end LinePackings.Certificates.Map
