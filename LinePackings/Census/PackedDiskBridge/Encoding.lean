module

public import LinePackings.Census.Peeling

/-! # Face words and signed edges of a packed disk

The low five bits of a face store the number of vertices. The remaining
base-32 digits give the disk labels in boundary order. Each sign has a
symmetric adjacency matrix with sixteen bits per row.
-/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge

def packWord : List ℕ → ℕ
  | [] => 0
  | v :: vs => v + 32 * packWord vs

def packFace (vs : List ℕ) : ℕ := vs.length + 32 * packWord vs

def readWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, w => w % 32 :: readWord n (w / 32)

def readFace (f : ℕ) : List ℕ := readWord (f % 32) (f / 32)

theorem readWord_packWord (vs : List ℕ) (hv : ∀ v ∈ vs, v < 32) :
    readWord vs.length (packWord vs) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h := hv v List.mem_cons_self
    simp only [List.length_cons, packWord, readWord, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by decide : 0 < 32),
      Nat.div_eq_of_lt h, Nat.zero_add, ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))]

theorem readFace_packFace (vs : List ℕ) (hn : vs.length < 32) (hv : ∀ v ∈ vs, v < 32) :
    readFace (packFace vs) = vs := by
  simpa only [readFace, packFace, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn,
    Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hn, Nat.zero_add]
    using readWord_packWord vs hv

theorem low_five (n : ℕ) : n &&& 31 = n % 32 :=
  Nat.and_two_pow_sub_one_eq_mod n 5

theorem packFace_length (vs : List ℕ) (hn : vs.length < 32) :
    packFace vs &&& 31 = vs.length := by
  rw [low_five, packFace, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]

theorem packFace_shift (vs : List ℕ) (hn : vs.length < 32) :
    packFace vs >>> 5 = packWord vs := by
  rw [Nat.shiftRight_eq_div_pow]
  change (vs.length + 32 * packWord vs) / 32 = _
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hn, Nat.zero_add]

/-- Reading a position at or after the end returns zero. -/
theorem packWord_digit (vs : List ℕ) (hv : ∀ v ∈ vs, v < 32) (i : ℕ) :
    (packWord vs >>> (5*i)) &&& 31 = vs.getD i 0 := by
  induction vs generalizing i with
  | nil => simp [packWord]
  | cons v vs ih =>
    have h := hv v List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.shiftRight_zero, low_five, packWord,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, List.getD_cons_zero]
    | succ i =>
      have hs : packWord (v::vs) >>> 5 = packWord vs := by
        rw [Nat.shiftRight_eq_div_pow]
        change (v + 32 * packWord vs) / 32 = _
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 32), Nat.div_eq_of_lt h, Nat.zero_add]
      rw [show 5*(i+1) = 5 + 5*i by omega, Nat.shiftRight_add, hs,
        ih (fun w hw => hv w (List.mem_cons_of_mem _ hw)), List.getD_cons_succ]

theorem packFace_digit (vs : List ℕ) (hn : vs.length < 32) (hv : ∀ v ∈ vs, v < 32) (i : ℕ) :
    (packFace vs >>> (5*(i+1))) &&& 31 = vs.getD i 0 := by
  rw [show 5*(i+1) = 5 + 5*i by omega, Nat.shiftRight_add, packFace_shift _ hn, packWord_digit _ hv]

/-- Both directed entries of one edge of a chosen sign. -/
def edgeBits (e : SignedEdge) (s : Bool) : ℕ :=
  if e.negative = s ∧ e.first < 16 ∧ e.second < 16 then
    (1 <<< (16 * e.first + e.second)) ||| (1 <<< (16 * e.second + e.first))
  else 0

def edgeMask (s : Bool) : List SignedEdge → ℕ
  | [] => 0
  | e :: es => edgeBits e s ||| edgeMask s es

theorem edgeBits_testBit (e : SignedEdge) (s : Bool) {u v : ℕ} (hu : u < 16) (hv : v < 16) :
    (edgeBits e s).testBit (16*u+v) = true ↔
      e.negative = s ∧ ((u = e.first ∧ v = e.second) ∨ (u = e.second ∧ v = e.first)) := by
  unfold edgeBits
  split
  next h =>
    obtain ⟨hs, ha, hb⟩ := h
    simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, hs, true_and]
    omega
  next h =>
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact h ⟨hs, by assumption, by assumption⟩

theorem edgeMask_testBit (es : List SignedEdge) (s : Bool) {u v : ℕ} (hu : u < 16) (hv : v < 16) :
    (edgeMask s es).testBit (16*u+v) = true ↔ ∃ e ∈ es, e.negative = s ∧
      ((u = e.first ∧ v = e.second) ∨ (u = e.second ∧ v = e.first)) := by
  induction es with
  | nil => simp [edgeMask]
  | cons e es ih =>
    simp only [edgeMask, Nat.testBit_or, Bool.or_eq_true, edgeBits_testBit _ _ hu hv,
      ih, List.mem_cons, exists_eq_or_imp]

end LinePackings.Census.PackedDiskBridge
