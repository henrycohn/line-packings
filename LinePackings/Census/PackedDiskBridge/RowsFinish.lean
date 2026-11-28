module

public import LinePackings.Census.PackedDiskBridge.Rows

/-! # The vertex tests on closing a packed census face

The low two nibbles of each row hold its degree and its number of corners.
The high byte holds the sum of the corner weights. The guard tests the
corners and the remaining weight capacity of each vertex on the new face.
It also tests every used vertex whose number of corners equals its degree.
-/

@[expose] public section
namespace LinePackings.Census.PackedDisk

abbrev vertexDegree (word i : Nat) := field 4 word i
abbrev vertexCorners (word i : Nat) := field 4 (word >>> 4) i
abbrev vertexWeight (word i : Nat) := field 8 (word >>> 8) i

private theorem slice {n : Nat} (rows : Fin n → Nat) (hr : ∀ j, rows j < 2^16)
    (i : Fin n) {offset bits : Nat} (h : offset+bits ≤ 16) :
    field bits (Lanes.pack n rows >>> offset) i = (rows i >>> offset) % 2^bits := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < bits
  · rw [field_testBit hj, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and,
      show offset+(16*i.val+j) = 16*i.val+(offset+j) by omega,
      Lanes.testBit_pack _ hr _ _ (by omega), dite_eq_left i.isLt]
  · simp only [field, Nat.testBit_mod_two_pow, hj, decide_false, Bool.false_and]

/-- Decode the three counts of every bounded row in the packed vertex word. -/
theorem vertexCounts_pack (d c w : Fin 12 → Nat)
    (hd : ∀ i, d i < 16) (hc : ∀ i, c i < 16) (hw : ∀ i, w i < 256) (i : Fin 12) :
    let word := Lanes.pack 12 (fun j => d j + 16*c j + 256*w j)
    vertexDegree word i = d i ∧ vertexCorners word i = c i ∧ vertexWeight word i = w i := by
  let f j := d j + 16*c j + 256*w j
  have bound (j : Fin 12) : f j < 2^16 := by
    dsimp only [f]
    have := hd j
    have := hc j
    have := hw j
    omega
  have h₀ := slice f bound i (by decide : 0+4 ≤ 16)
  have h₁ := slice f bound i (by decide : 4+4 ≤ 16)
  have h₂ := slice f bound i (by decide : 8+8 ≤ 16)
  simp only [Nat.shiftRight_zero] at h₀
  change field 4 (Lanes.pack 12 f) i = _ ∧ field 4 (Lanes.pack 12 f >>> 4) i = _ ∧
    field 8 (Lanes.pack 12 f >>> 8) i = _
  rw [h₀,h₁,h₂]
  simp only [f,Nat.shiftRight_eq_div_pow]
  have := hd i
  have := hc i
  have := hw i
  omega

private theorem field_lt (bits word i : Nat) : field bits word i < 2^bits :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem carry_bit {bits mask a offset i : Nat} (hm : mask = (2^bits-1)*ONES)
    (hb : bits < 16) (hi : i < 12) (ho : offset ≤ 2^bits) :
    (laneCarry a mask offset bits).testBit (16*i) = decide (2^bits ≤ field bits a i + offset) := by
  change (((a &&& mask) + offset*ONES) >>> bits).testBit (16*i) = _
  have small (j : Nat) : field bits a j + offset < 2^(bits+1) := by
    rw [Nat.pow_succ]
    have := field_lt bits a j
    omega
  have hpow : 2^(bits+1) ≤ 2^16 := Nat.pow_le_pow_of_le (by decide) (by omega)
  apply Bool.eq_iff_iff.mpr
  rw [hm, mask_fields a bits (Nat.le_of_lt hb), broadcast_eq_pack, Lanes.pack_add, Nat.testBit_shiftRight,
    Nat.add_comm bits (16*i), Lanes.testBit_pack _ (fun j => Nat.lt_of_lt_of_le (small j) hpow) _ _ hb,
    dite_eq_left hi, decide_eq_true_eq]
  exact low_carry (small i)

private theorem capacity_bit {word cap i : Nat} (hd : cap ≤ 5) (hi : i < 12)
    (hw : ∀ i < 12, vertexWeight word i ≤ 5*vertexCorners word i) :
    (availableWeight word cap).testBit (16*i) =
      decide (10 + 5*vertexCorners word i < vertexWeight word i + 5*cap) := by
  let val (j : Fin 12) := vertexWeight word j.val + (5*cap+245) - 5*vertexCorners word j.val
  have bounded (j : Fin 12) : val j < 2^9 := by
    have := hw j.val j.isLt
    dsimp only [val]
    omega
  have dominated (j : Fin 12) : 5*vertexCorners word j.val ≤ vertexWeight word j.val + (5*cap+245) := by
    have c : vertexCorners word j.val < 16 := field_lt 4 _ _
    omega
  have decode : availableWeight word cap = Lanes.pack 12 val >>> 8 := by
    change ((((word >>> 8) &&& FF) + (5*cap+245)*ONES) - 5*((word >>> 4) &&& F4)) >>> 8 = _
    rw [ show FF = (2^8-1)*ONES by decide, show F4 = (2^4-1)*ONES by decide,
      mask_fields _ _ (by decide : 8 ≤ 16), mask_fields _ _ (by decide : 4 ≤ 16), broadcast_eq_pack,
      Lanes.pack_add, Lanes.mul_pack, Lanes.pack_sub _ _ dominated]
  rw [decode, Nat.testBit_shiftRight, Nat.add_comm 8,
    Lanes.testBit_pack _ (fun j => Nat.lt_trans (bounded j) (by decide)) _ _ (by decide), dite_eq_left hi]
  apply Bool.eq_iff_iff.mpr
  rw [low_carry (bounded ⟨i,hi⟩), decide_eq_true_eq]
  have := dominated ⟨i,hi⟩
  change 5*vertexCorners word i ≤ vertexWeight word i + (5*cap+245) at this
  dsimp only [val]
  omega

private theorem complete_eq (word used : Nat) :
    completeVertices word used =
      (ONES &&& ((1 <<< (16*used))-1)) &&& (ONES ^^^ ((laneCarry (word ^^^ (word >>> 4)) F4 15 4) &&& ONES)) :=
  rfl

private theorem bit_header {i : Nat} (hi : i < 12) : ONES.testBit (16*i) = true := by
  simpa only [Nat.add_zero, hi, decide_true, Bool.true_and] using bit_ONES (i := i) (b := 0) (by decide)

private theorem complete_bit {word used i : Nat} (hi : i < 12) :
    (completeVertices word used).testBit (16*i) = decide (i < used ∧ vertexDegree word i = vertexCorners word i) := by
  have hd : field 4 (word ^^^ (word >>> 4)) i = vertexDegree word i ^^^ vertexCorners word i := by
    simp only [field, vertexDegree, vertexCorners, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]
  have he : vertexDegree word i ^^^ vertexCorners word i = 0 ↔ vertexDegree word i = vertexCorners word i := by
    constructor
    · intro hz
      have h := congrArg (· ^^^ vertexCorners word i) hz
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using h
    · intro he
      rw [he, Nat.xor_self]
  have hc : (laneCarry (word ^^^ (word >>> 4)) F4 15 4).testBit (16*i) =
      decide (vertexDegree word i ≠ vertexCorners word i) := by
    rw [carry_bit (by decide : F4 = (2^4-1)*ONES) (by decide) hi (by decide), hd]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have hm : (16*i < 16*used) ↔ i < used := by omega
  simp only [complete_eq, Nat.testBit_and, bit_header hi, Bool.true_and, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_xor, Bool.true_xor, Bool.and_true, hc, hm]
  by_cases h : vertexDegree word i = vertexCorners word i <;> simp [h]

private theorem faceFailures_eq (cap : Nat) (weighted : Bool) (face word : Nat) :
    faceFailures cap weighted face word =
      (laneCarry (word >>> 4) F4 (15-cap) 4 &&& face) |||
        (Bool.rec (motive := fun _ => Nat) 0 ((availableWeight word cap &&& face) ^^^ face) weighted) := rfl

private theorem completedFailures_eq (weighted : Bool) (word used : Nat) :
    completedFailures weighted word used =
      (completeVertices word used &&& Bool.rec (motive := fun _ => Nat) (laneCarry word F4 13 4)
        (laneCarry word F4 13 4 &&& laneCarry (word >>> 8) FF 245 8) weighted) ^^^ completeVertices word used :=
  rfl

private theorem finishFailures_eq (cap used : Nat) (weighted : Bool) (face word : Nat) :
    finishFailures cap used weighted face word =
      faceFailures cap weighted face word ||| completedFailures weighted word used := by cases weighted <;> rfl

/-- Scalar predicates tested by the packed face-completion guard.  Only vertices on
the face are charged new corners. A vertex with equal corner count and degree is tested
once it has been allocated. -/
structure FitsFace (cap used : Nat) (weighted : Bool) (seen word : Nat) : Prop where
  corner (i : Nat) (hi : i < 12) (onFace : seen.testBit i) : vertexCorners word i ≤ cap
  capacity (i : Nat) (hi : i < 12) (onFace : seen.testBit i) (useWeights : weighted) :
    10 < vertexWeight word i + 5*(cap - vertexCorners word i)
  completeDegree (i : Nat) (hi : i < 12) (allocated : i < used)
      (sealed : vertexDegree word i = vertexCorners word i) : 3 ≤ vertexDegree word i
  completeWeight (i : Nat) (hi : i < 12) (allocated : i < used)
      (sealed : vertexDegree word i = vertexCorners word i) (useWeights : weighted) : 10 < vertexWeight word i

private theorem no_header {i j : Nat} (out : ¬(i < 12 ∧ j = 0)) :
    (decide (i < 12) && decide (j = 0)) = false := by
  by_cases hi : i < 12
  · simp only [hi, true_and] at out
    simp only [hi, decide_true, Bool.true_and, out, decide_false]
  · simp only [hi, decide_false, Bool.false_and]

private theorem complete_off {word used k : Nat} (hk : ONES.testBit k = false) :
    (completeVertices word used).testBit k = false := by
  simp only [complete_eq, Nat.testBit_and, hk, Bool.false_and]

private theorem faceFailures_off {cap face word k : Nat} (weighted : Bool)
    (hk : face.testBit k = false) :
    (faceFailures cap weighted face word).testBit k = false := by
  cases weighted
  · simp only [faceFailures_eq, Nat.testBit_or, Nat.testBit_and, hk, Bool.and_false,
      Nat.zero_testBit, Bool.false_or]
  · simp only [faceFailures_eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hk,
      Bool.and_false, Bool.false_xor, Bool.false_or]

private theorem completedFailures_off {used word k : Nat} (weighted : Bool)
    (hk : (completeVertices word used).testBit k = false) :
    (completedFailures weighted word used).testBit k = false := by
  cases weighted <;> simp only [completedFailures_eq, Nat.testBit_xor, Nat.testBit_and, hk,
    Bool.false_and, Bool.false_xor]

private theorem finishFailures_off {cap used face word k : Nat} (weighted : Bool)
    (hf : face.testBit k = false) (hc : (completeVertices word used).testBit k = false) :
    (finishFailures cap used weighted face word).testBit k = false := by
  rw [finishFailures_eq, Nat.testBit_or, faceFailures_off weighted hf,
    completedFailures_off weighted hc]
  rfl

private theorem failures_off {cap used seen word i j : Nat} (weighted : Bool)
    (hs : seen < 4096) (hj : j < 16) (out : ¬(i < 12 ∧ j = 0)) :
    (finishFailures cap used weighted (spread seen) word).testBit (16*i+j) = false := by
  have hk := no_header out
  have hface : (spread seen).testBit (16*i+j) = false :=
    (spread_testBit hs hj).trans (by rw [hk, Bool.false_and])
  have hmask : ONES.testBit (16*i+j) = false := (bit_ONES hj).trans hk
  exact finishFailures_off weighted hface (complete_off hmask)

private theorem failures_at {cap used seen word i : Nat} (weighted : Bool) (hs : seen < 4096)
    (hd : cap ≤ 5) (hi : i < 12) (hw : ∀ j < 12, vertexWeight word j ≤ 5*vertexCorners word j) :
    (finishFailures cap used weighted (spread seen) word).testBit (16*i) = false ↔
      (seen.testBit i → vertexCorners word i ≤ cap ∧
        (weighted → 10 < vertexWeight word i + 5*(cap - vertexCorners word i))) ∧
      ((i < used ∧ vertexDegree word i = vertexCorners word i) →
        3 ≤ vertexDegree word i ∧ (weighted → 10 < vertexWeight word i)) := by
  have hsp : (spread seen).testBit (16*i) = seen.testBit i := by
    simpa only [Nat.add_zero,hi,decide_true,Bool.true_and] using spread_testBit (i := i) hs (by decide : 0 < 16)
  have cn := carry_bit (a := word >>> 4) (offset := 15-cap) (by decide : F4 = (2^4-1)*ONES) (by decide : 4 < 16) hi (by omega)
  have dg := carry_bit (a := word) (offset := 13) (by decide : F4 = (2^4-1)*ONES) (by decide : 4 < 16) hi (by decide)
  have wt := carry_bit (a := word >>> 8) (offset := 245) (by decide : FF = (2^8-1)*ONES) (by decide : 8 < 16) hi (by decide)
  cases weighted <;> simp only [finishFailures_eq,faceFailures_eq,completedFailures_eq, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_xor, complete_bit hi, hsp, capacity_bit hd hi hw, cn, dg, wt, Bool.false_eq_true,
    Nat.zero_testBit, Bool.or_false] <;>
    unfold vertexCorners vertexDegree vertexWeight at * <;>
    by_cases hf : seen.testBit i <;> by_cases hdone : i < used ∧ field 4 word i = field 4 (word >>> 4) i <;>
      simp [hf,hdone, Bool.or_eq_false_iff] <;> omega

theorem finishFailures_eq_zero_iff {cap used seen word : Nat} (weighted : Bool) (hs : seen < 4096)
    (hd : cap ≤ 5) (hw : ∀ j < 12, vertexWeight word j ≤ 5*vertexCorners word j) :
    finishFailures cap used weighted (spread seen) word = 0 ↔ FitsFace cap used weighted seen word := by
  constructor
  · intro hz
    have good (i : Nat) (hi : i < 12) :=
      (failures_at (i := i) (used := used) weighted hs hd hi hw).mp (by rw [hz, Nat.zero_testBit])
    exact ⟨fun i hi onFace => ((good i hi).1 onFace).1,
      fun i hi onFace => ((good i hi).1 onFace).2,
      fun i hi used_ sealed => ((good i hi).2 ⟨used_,sealed⟩).1,
      fun i hi used_ sealed => ((good i hi).2 ⟨used_,sealed⟩).2⟩
  · intro fit
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, ← Nat.div_add_mod k 16]
    by_cases h : k/16 < 12 ∧ k%16 = 0
    · rw [h.2, Nat.add_zero]
      exact (failures_at weighted hs hd h.1 hw).mpr
        ⟨fun hface => ⟨fit.corner _ h.1 hface,fit.capacity _ h.1 hface⟩,
         fun ⟨huse,he⟩ => ⟨fit.completeDegree _ h.1 huse he,fit.completeWeight _ h.1 huse he⟩⟩
    · exact failures_off weighted hs (Nat.mod_lt _ (by decide)) h

private theorem prepend_of_zero_iff {α : Type} (tail_ : List α) (child : α) (n : Nat) :
    Bool.rec (motive := fun _ => List α) tail_ (child :: tail_) (Nat.beq n 0) = child :: tail_ ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    change tail_ = child :: tail_ ↔ n+1 = 0
    simp

private theorem finish2_eq_cons_iff (par : Par) (p m plen path : Nat) (kr rest : List Nat) (nx : Nat)
    (faces : List Nat) (tail_ : List PS) (sp word : Nat) :
    finish2 par p m plen path kr rest nx faces tail_ sp word =
      start par p m word (revApp kr rest) nx (Nat.add plen (Nat.mul 32 path) :: faces) :: tail_ ↔
      finishFailures par.D (Nat.sub nx par.K) par.wt sp word = 0 :=
  prepend_of_zero_iff tail_ _ (finishFailures par.D (Nat.sub nx par.K) par.wt sp word)

/-- The optimized closure of a face has exactly the degree, corner and weight tests
in `FitsFace`. This also applies to the unweighted five-line census. -/
theorem finish2_accepts_iff (par : Par) (p m plen path : Nat) (kr rest : List Nat) (nx : Nat)
    (faces : List Nat) (tail_ : List PS) (seen word : Nat) (hs : seen < 4096) (hd : par.D ≤ 5)
    (hw : ∀ j < 12, vertexWeight word j ≤ 5*vertexCorners word j) :
    finish2 par p m plen path kr rest nx faces tail_ (spread seen) word =
      start par p m word (revApp kr rest) nx (Nat.add plen (Nat.mul 32 path) :: faces) :: tail_ ↔
      FitsFace par.D (nx-par.K) par.wt seen word :=
  (finish2_eq_cons_iff par p m plen path kr rest nx faces tail_ (spread seen) word).trans
    (finishFailures_eq_zero_iff par.wt hs hd hw)

end LinePackings.Census.PackedDisk
