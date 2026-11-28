module

public import LinePackings.Census.PackedDisk.Kernel

/-!
# The census of signed contact maps: soundness of the test of a leaf

A leaf of the search holds the faces of a disk. Its test `leafOk2` compares them with an entry of the table of the
maps. The theorem `leafOk2_sound` states what an accepted test means.

Let `LT v = 2 V + e` be the value of the hint at the vertex `v` of the disk: `v` goes to the vertex `V` of the map
of the table, on the sheet `e`. A *corner* of a face consists of three consecutive vertices `p, v, q` of its walk.
With the values `lp, lv, lq` of `LT` at these vertices, the corner uses the entry number `cE o lp lv lq` of the
table, and this entry must hold the code `cB o lp lv lq`. For `lv = 2 V + s` and the orientation `o`: if `s = o`,
the entry is that of the neighbour `lq xor s` in the rotation at `V`, and its successor is `lp xor s`; otherwise
the two neighbours change their roles. The theorem states:

* the map of the table has as many vertices as the leaf, the two copies of a vertex of the boundary go to the two
  sheets of one vertex, and the vertices of the leaf go to distinct vertices;
* every corner of every face finds its code in its entry of the table;
* distinct corners use distinct entries, and the entries that are used are exactly those of `MASK`.

So the hint is an isomorphism of the map that the faces form onto the map of the table.

-/

set_option maxRecDepth 100000
set_option exponentiation.threshold 2048

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-! ## Bits -/

theorem xor_eq_zero_imp {a b : Nat} (h : Nat.xor a b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : (a ^^^ b).testBit i = false := by
    have e : a ^^^ b = 0 := h
    rw [e]; exact Nat.zero_testBit i
  rw [Nat.testBit_xor] at h1
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> rw [ha, hb] at h1 <;> first | rfl | cases h1

theorem testBit_of_and_two_pow {x e : Nat} (h : x &&& 2 ^ e = 0) : x.testBit e = false := by
  have h1 : (x &&& 2 ^ e).testBit e = false := by rw [h]; exact Nat.zero_testBit e
  rw [Nat.testBit_and, Nat.testBit_two_pow] at h1
  cases hx : x.testBit e with
  | false => rfl
  | true => rw [hx] at h1; simp at h1

/-- Adding a power of two whose bit is not set sets this bit and no other. -/
theorem add_two_pow_testBit (x e : Nat) (h : x &&& 2 ^ e = 0) (j : Nat) :
    (x + 2 ^ e).testBit j = (x.testBit j || decide (e = j)) := by
  have hb := testBit_of_and_two_pow h
  have hdiv : x / 2 ^ e % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    have := of_decide_eq_false hb
    omega
  have hlo : x % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)
  have hx : x = 2 ^ (e + 1) * (x / 2 ^ e / 2) + x % 2 ^ e := by
    have h1 := Nat.div_add_mod x (2 ^ e)
    have h2 := Nat.div_add_mod (x / 2 ^ e) 2
    rw [hdiv, Nat.add_zero] at h2
    have h3 : 2 ^ (e + 1) * (x / 2 ^ e / 2) = 2 ^ e * (x / 2 ^ e) := by
      rw [Nat.pow_succ, Nat.mul_assoc, h2]
    rw [h3]; exact h1.symm
  have hlt : x % 2 ^ e + 2 ^ e < 2 ^ (e + 1) := by rw [Nat.pow_succ]; omega
  have hlt' : x % 2 ^ e < 2 ^ (e + 1) := by rw [Nat.pow_succ]; omega
  have e1 : x + 2 ^ e = 2 ^ (e + 1) * (x / 2 ^ e / 2) ||| (x % 2 ^ e + 2 ^ e) := by
    rw [← Nat.two_pow_add_eq_or_of_lt hlt]
    omega
  have e2 : x % 2 ^ e + 2 ^ e = 2 ^ e * 1 ||| x % 2 ^ e := by
    rw [← Nat.two_pow_add_eq_or_of_lt hlo]
    omega
  have e3 : x = 2 ^ (e + 1) * (x / 2 ^ e / 2) ||| x % 2 ^ e := by
    rw [← Nat.two_pow_add_eq_or_of_lt hlt']
    exact hx
  rw [e1, e2, Nat.testBit_or, Nat.testBit_or, Nat.mul_one, Nat.testBit_two_pow]
  have e4 : x.testBit j = ((2 ^ (e + 1) * (x / 2 ^ e / 2)).testBit j || (x % 2 ^ e).testBit j) := by
    rw [← Nat.testBit_or, ← e3]
  rw [e4]
  cases (2 ^ (e + 1) * (x / 2 ^ e / 2)).testBit j <;> cases (x % 2 ^ e).testBit j <;> cases decide (e = j) <;> rfl

theorem shiftLeft_small {x n m : Nat} (hnm : m ≤ n) (h : x <<< n < 2 ^ m) : x = 0 := by
  rw [Nat.shiftLeft_eq] at h
  cases x with
  | zero => rfl
  | succ y =>
    have h1 : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hnm
    have h2 : 2 ^ n ≤ (y + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos y)
    omega

/-! ## Corners -/

/-- The number of the entry of the table that a corner uses; `lp`, `lv`, `lq` are the values of the hint at its
three vertices. -/
def cE (o lp lv lq : Nat) : Nat :=
  Nat.add (Nat.mul 24 (Nat.shiftRight lv 1))
    (Nat.xor (Nat.xor lq (Nat.land lv 1)) (Nat.mul (Nat.xor (Nat.land lv 1) o) (Nat.xor lp lq)))

/-- The code that this entry must hold. -/
def cB (o lp lv lq : Nat) : Nat :=
  Nat.xor (Nat.xor lp (Nat.land lv 1)) (Nat.mul (Nat.xor (Nat.land lv 1) o) (Nat.xor lp lq))

theorem corner2_eq (T o acc lp lv lq : Nat) :
    corner2 T o acc lp lv lq =
      ((acc + (1 <<< cE o lp lv lq)) + ((acc &&& (1 <<< cE o lp lv lq)) <<< 300)) +
        ((Nat.xor (Nat.land (Nat.shiftRight T (Nat.mul 5 (cE o lp lv lq))) 31) (cB o lp lv lq)) <<< 600) := rfl

/-- The walk of the face `f` with its last vertex in front and its first vertex at the end. -/
def ext (f : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight f (Nat.mul 5 (Nat.land f 31))) 31)
    (Nat.shiftLeft (Nat.shiftRight f 5) 5))
    (Nat.shiftLeft (Nat.land (Nat.shiftRight f 5) 31) (Nat.mul 5 (Nat.succ (Nat.land f 31))))

/-- The value of the hint at the vertex number `i` of a walk. -/
def ltAt (LT w i : Nat) : Nat :=
  Nat.land (Nat.shiftRight LT (Nat.mul 5 (Nat.land (Nat.shiftRight w (Nat.mul 5 i)) 31))) 31

/-- The entry of the corner number `i` of the face `f`. -/
def cornerE (o LT : Nat) (c : Nat × Nat) : Nat :=
  cE o (ltAt LT (ext c.1) c.2) (ltAt LT (ext c.1) (c.2 + 1)) (ltAt LT (ext c.1) (c.2 + 2))

/-- The code of the corner number `i` of the face `f`. -/
def cornerB (o LT : Nat) (c : Nat × Nat) : Nat :=
  cB o (ltAt LT (ext c.1) c.2) (ltAt LT (ext c.1) (c.2 + 1)) (ltAt LT (ext c.1) (c.2 + 2))

/-- One corner in the sum of `facesAcc`. -/
noncomputable def step (T o LT : Nat) (c : Nat × Nat) (acc : Nat) : Nat := corner T o LT (ext c.1) c.2 acc

theorem step_eq (T o LT : Nat) (c : Nat × Nat) (acc : Nat) :
    step T o LT c acc =
      ((acc + (1 <<< cornerE o LT c)) + ((acc &&& (1 <<< cornerE o LT c)) <<< 300)) +
        ((Nat.xor (Nat.land (Nat.shiftRight T (Nat.mul 5 (cornerE o LT c))) 31) (cornerB o LT c)) <<< 600) := rfl

theorem faceAcc_unfold (T o LT f acc : Nat) :
    faceAcc T o LT f acc =
      Nat.rec (motive := fun _ => Nat) acc (fun i ih => step T o LT (f, i) ih) (Nat.land f 31) := rfl

/- From here on the elaborator does not unfold the arithmetic of a corner. -/
seal step cornerE cornerB

/-- The corners `(f, n-1), …, (f, 0)` of a face. -/
noncomputable def faceSeqN (f : Nat) : Nat → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => List (Nat × Nat)) [] (fun i ih => (f, i) :: ih)

/-- The corners of all faces: a face `f = m + 32 * walk` has the corners `(f, i)` with `i < m`. -/
noncomputable def allSeq (faces : List Nat) : List (Nat × Nat) :=
  List.rec (motive := fun _ => List (Nat × Nat)) [] (fun f _ ih => faceSeqN f (Nat.land f 31) ++ ih) faces

theorem faceAcc_eq (T o LT f acc : Nat) :
    faceAcc T o LT f acc = (faceSeqN f (Nat.land f 31)).foldr (step T o LT) acc := by
  have key : ∀ n, Nat.rec (motive := fun _ => Nat) acc (fun i ih => step T o LT (f, i) ih) n =
      (faceSeqN f n).foldr (step T o LT) acc := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => exact congrArg (step T o LT (f, k)) ih
  rw [faceAcc_unfold]
  exact key _

theorem facesAcc_eq (T o LT : Nat) (faces : List Nat) :
    facesAcc T o LT faces = (allSeq faces).foldr (step T o LT) 0 := by
  induction faces with
  | nil => rfl
  | cons f fs ih =>
    show faceAcc T o LT f (facesAcc T o LT fs) = (faceSeqN f (Nat.land f 31) ++ allSeq fs).foldr (step T o LT) 0
    rw [List.foldr_append, ← ih, faceAcc_eq]

theorem mem_faceSeqN (f n : Nat) (c : Nat × Nat) : c ∈ faceSeqN f n ↔ c.1 = f ∧ c.2 < n := by
  induction n with
  | zero => exact ⟨fun h => (by cases h), fun h => absurd h.2 (Nat.not_lt_zero _)⟩
  | succ k ih =>
    show c ∈ (f, k) :: faceSeqN f k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl h => subst h; exact ⟨rfl, Nat.lt_succ_self _⟩
      | inr h => exact ⟨h.1, Nat.lt_succ_of_lt h.2⟩
    · intro h
      cases Nat.lt_succ_iff_lt_or_eq.mp h.2 with
      | inl hlt => exact Or.inr ⟨h.1, hlt⟩
      | inr heq => exact Or.inl (Prod.ext h.1 heq)

/-- The corners of the faces: `(f, i)` with a face `f` of the list and `i` below its length. -/
theorem mem_allSeq (faces : List Nat) (c : Nat × Nat) : c ∈ allSeq faces ↔ c.1 ∈ faces ∧ c.2 < Nat.land c.1 31 := by
  induction faces with
  | nil => exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | cons f fs ih =>
    show c ∈ faceSeqN f (Nat.land f 31) ++ allSeq fs ↔ _
    rw [List.mem_append, mem_faceSeqN, ih, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl h => exact ⟨Or.inl h.1, by rw [h.1]; exact h.2⟩
      | inr h => exact ⟨Or.inr h.1, h.2⟩
    · intro h
      cases h.1 with
      | inl h1 => exact Or.inl ⟨h1, by rw [← h1]; exact h.2⟩
      | inr h1 => exact Or.inr ⟨h1, h.2⟩

/-- If the sum of the corners stays below `2 ^ m` with `m ≤ 300`, then every corner finds its code in the table, the
corners use distinct entries, and the bits of the sum are the entries that are used. -/
theorem fold_inv (T o LT : Nat) (m : Nat) (hm : m ≤ 300) (l : List (Nat × Nat))
    (h : l.foldr (step T o LT) 0 < 2 ^ m) :
    (∀ c ∈ l, Nat.land (Nat.shiftRight T (Nat.mul 5 (cornerE o LT c))) 31 = cornerB o LT c) ∧
    (l.map (cornerE o LT)).Nodup ∧
    (∀ j, (l.foldr (step T o LT) 0).testBit j = true ↔ j ∈ l.map (cornerE o LT)) := by
  induction l with
  | nil =>
    refine ⟨fun c hc => (by cases hc), List.nodup_nil, fun j => ?_⟩
    show (0 : Nat).testBit j = true ↔ j ∈ []
    rw [Nat.zero_testBit]
    exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | cons c l ih =>
    have e : (c :: l).foldr (step T o LT) 0 = step T o LT c (l.foldr (step T o LT) 0) := rfl
    rw [e, step_eq] at h
    generalize hr : l.foldr (step T o LT) 0 = r at h ih e
    have hf : 0 < 2 ^ cornerE o LT c := Nat.two_pow_pos _
    have h1 : r < 2 ^ m := by omega
    have h2 : (r &&& (1 <<< cornerE o LT c)) = 0 := shiftLeft_small hm (by omega)
    have h3 : Nat.xor (Nat.land (Nat.shiftRight T (Nat.mul 5 (cornerE o LT c))) 31) (cornerB o LT c) = 0 :=
      shiftLeft_small (n := 600) (m := m) (by omega) (by omega)
    obtain ⟨ih1, ih2, ih3⟩ := ih h1
    have h2' : r &&& 2 ^ cornerE o LT c = 0 := by rw [← Nat.one_shiftLeft]; exact h2
    have hbit := testBit_of_and_two_pow h2'
    have hnot : cornerE o LT c ∉ l.map (cornerE o LT) := by
      intro hm
      have := (ih3 _).mpr hm
      rw [hbit] at this
      cases this
    have hval : step T o LT c r = r + 2 ^ cornerE o LT c := by
      rw [step_eq, h2, h3, Nat.one_shiftLeft]
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro c' hc'
      cases hc' with
      | head => exact xor_eq_zero_imp h3
      | tail _ hm => exact ih1 c' hm
    · exact List.nodup_cons.mpr ⟨hnot, ih2⟩
    · intro j
      rw [e, hval, add_two_pow_testBit r _ h2' j]
      show _ ↔ j ∈ cornerE o LT c :: l.map (cornerE o LT)
      rw [List.mem_cons, Bool.or_eq_true, ih3 j, decide_eq_true_eq]
      constructor
      · intro h; cases h with
        | inl h => exact Or.inr h
        | inr h => exact Or.inl h.symm
      · intro h; cases h with
        | inl h => exact Or.inr h.symm
        | inr h => exact Or.inl h

/-- **Soundness of the test of a leaf.** `T` and `MASK` are the two parts of the entry `e` of the table. -/
theorem leafOk2_sound (K nx : Nat) (faces : List Nat) (e o LT : Nat) (h : leafOk2 K nx faces e o LT = true) :
    Nat.shiftRight e 1728 = Nat.sub nx K ∧
    Nat.land (Nat.shiftRight LT (Nat.mul 5 K)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1) =
      Nat.xor (Nat.land LT (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1))
        (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1) 31) ∧
    imgSum K LT (Nat.sub nx K) = Nat.sub (Nat.shiftLeft 1 (Nat.sub nx K)) 1 ∧
    (∀ c ∈ allSeq faces,
      Nat.land (Nat.shiftRight (Nat.land e (Nat.sub (Nat.shiftLeft 1 1440) 1)) (Nat.mul 5 (cornerE o LT c))) 31 =
        cornerB o LT c) ∧
    ((allSeq faces).map (cornerE o LT)).Nodup ∧
    (∀ j, (Nat.land (Nat.shiftRight e 1440) (Nat.sub (Nat.shiftLeft 1 288) 1)).testBit j = true ↔
      j ∈ (allSeq faces).map (cornerE o LT)) := by
  have h0 := Nat.eq_of_beq_eq_true h
  have ha := Nat.add_eq_zero_iff.mp h0
  have hb := Nat.add_eq_zero_iff.mp ha.1
  have hc := Nat.add_eq_zero_iff.mp hb.1
  have h4 := xor_eq_zero_imp ha.2
  have h6 : ∀ n, Nat.sub (Nat.shiftLeft 1 n) 1 < 2 ^ n := by
    intro n
    show 1 <<< n - 1 < 2 ^ n
    rw [Nat.one_shiftLeft]
    exact Nat.sub_lt (Nat.two_pow_pos n) (by decide)
  have hlt : (allSeq faces).foldr (step (Nat.land e (Nat.sub (Nat.shiftLeft 1 1440) 1)) o LT) 0 < 2 ^ 288 := by
    rw [← facesAcc_eq, h4]
    have h5 : Nat.land (Nat.shiftRight e 1440) (Nat.sub (Nat.shiftLeft 1 288) 1) ≤ Nat.sub (Nat.shiftLeft 1 288) 1 :=
      Nat.and_le_right
    exact Nat.lt_of_le_of_lt h5 (h6 288)
  obtain ⟨g1, g2, g3⟩ := fold_inv _ o LT 288 (by decide) _ hlt
  refine ⟨xor_eq_zero_imp hc.1, xor_eq_zero_imp hc.2, xor_eq_zero_imp hb.2, g1, g2, ?_⟩
  intro j
  rw [← h4, facesAcc_eq]
  exact g3 j

end LinePackings.Census.PackedDisk
