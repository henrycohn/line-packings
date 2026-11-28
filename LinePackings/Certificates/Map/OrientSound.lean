module

public import LinePackings.Certificates.Map.Sound
public import LinePackings.Certificates.Map.OrientStatement

/-!
# The rule of the orientations: soundness of the test

`orientB_true`: if the kernel accepts a hint for a map, a triple of vertices gets both signs from the constraints
of the map (`Conflict`). The proof follows the entries of the derivation: an entry of one of the four kinds of
constraints is an instance of `OC`, and a Plücker entry is an instance of `Der.plucker`, whose five premises are
earlier entries, read in the order of the vertices that the step needs (`prem4_sound`).

The file uses no library beyond the core of Lean.
-/

public section

namespace LinePackings.Certificates.Map

open LinePackings.Census.PackedDisk (nthN)

/-! ## Lists of faces, fields -/

theorem nthL_mem {l : List (List Nat)} : ∀ {i : Nat}, nthL l i ≠ [] → nthL l i ∈ l := by
  induction l with
  | nil => intro i h; exact absurd rfl h
  | cons x l ih =>
    intro i h
    cases i with
    | zero => exact List.mem_cons_self
    | succ j =>
      have e : nthL (x :: l) (j + 1) = nthL l j := rfl
      rw [e] at h ⊢
      exact List.mem_cons_of_mem x (ih h)

/-- Every entry of a list of closed walks is a closed walk, also beyond the end of the list. -/
theorem nthL_walk {t : Nat} {fs : List (List Nat)} (hf : ∀ f ∈ fs, WalkFrom t (lastN f) f) (i : Nat) :
    WalkFrom t (lastN (nthL fs i)) (nthL fs i) := by
  cases hn : nthL fs i with
  | nil => exact True.intro
  | cons a l =>
    have hne : nthL fs i ≠ [] := by rw [hn]; exact List.cons_ne_nil a l
    have hw := hf _ (nthL_mem hne)
    rw [hn] at hw
    exact hw

theorem eS_le (E : Nat) : eS E ≤ 1 := by
  have e : Nat.sub (Nat.shiftLeft 1 1) 1 = 1 := by decide
  show Nat.land (Nat.shiftRight E 15) (Nat.sub (Nat.shiftLeft 1 1) 1) ≤ 1
  rw [e]
  exact Nat.and_le_right

/-! ## Earlier entries -/

theorem eq3_true {a b c x y z : Nat} (h : eq3 a b c x y z = true) : a = x ∧ b = y ∧ c = z := by
  have h1 := band_true h
  have h2 := band_true h1.2
  exact ⟨Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h2.1, Nat.eq_of_beq_eq_true h2.2⟩

/-- If the triple `(A, B, C)` has the sign `S` and `prem4` returns `s ≥ 1` for the triple `(a, b, c)`, then
`(a, b, c)` has the sign `s - 1`. -/
theorem prem4_sound {nc : Bool} {t A B C S a b c s : Nat} (hp : prem4 A B C S a b c = s) (h1 : 1 ≤ s)
    (h : Der nc t A B C S) : Der nc t a b c (s - 1) := by
  unfold prem4 at hp
  cases he : bor (eq3 a b c A B C) (bor (eq3 a b c B C A) (eq3 a b c C A B)) with
  | true =>
    rw [he] at hp
    have hs : S + 1 = s := hp
    have e : s - 1 = S := by rw [← hs]; exact Nat.add_sub_cancel _ _
    rw [e]
    rcases bor_true he with h2 | h2
    · obtain ⟨ea, eb, ec⟩ := eq3_true h2
      rw [ea, eb, ec]; exact h
    · rcases bor_true h2 with h3 | h3
      · obtain ⟨ea, eb, ec⟩ := eq3_true h3
        rw [ea, eb, ec]; exact Der.rot h
      · obtain ⟨ea, eb, ec⟩ := eq3_true h3
        rw [ea, eb, ec]; exact Der.rot (Der.rot h)
  | false =>
    rw [he] at hp
    cases ho : bor (eq3 a b c B A C) (bor (eq3 a b c A C B) (eq3 a b c C B A)) with
    | true =>
      rw [ho] at hp
      have hs : 2 - S = s := hp
      have e : s - 1 = 1 - S := by rw [← hs, Nat.sub_right_comm]
      rw [e]
      rcases bor_true ho with h2 | h2
      · obtain ⟨ea, eb, ec⟩ := eq3_true h2
        rw [ea, eb, ec]; exact Der.swap h
      · rcases bor_true h2 with h3 | h3
        · obtain ⟨ea, eb, ec⟩ := eq3_true h3
          rw [ea, eb, ec]; exact Der.rot (Der.swap h)
        · obtain ⟨ea, eb, ec⟩ := eq3_true h3
          rw [ea, eb, ec]; exact Der.rot (Der.rot (Der.swap h))
    | false =>
      rw [ho] at hp
      have hs : 0 = s := hp
      rw [← hs] at h1
      exact absurd h1 (by decide)

/-! ## The kinds of entries -/

/-- A repeated circuit cannot serve as a face orientation witness. -/
theorem faceE2_eq_false_of_not_nodup {f : List Nat} (hf : ¬ f.Nodup) (i j k E : Nat) :
    faceE2 f i j k E = false := by
  unfold faceE2
  rw [decide_eq_false hf]
  rfl

theorem faceE_true {nc : Bool} {t : Nat} {fs : List (List Nat)} {E : Nat}
    (hf : ∀ f ∈ fs, WalkFrom t (lastN f) f) (h : faceE fs E = true) :
    Der nc t (eA E) (eB E) (eC E) (eS E) := by
  have hw := nthL_walk hf (fld E 16 6)
  have h0 : faceE2 (nthL fs (fld E 16 6)) (fld E 22 4) (fld E 26 4) (fld E 30 4) E = true := h
  generalize nthL fs (fld E 16 6) = f at h0 hw
  generalize fld E 22 4 = i at h0
  generalize fld E 26 4 = j at h0
  generalize fld E 30 4 = k at h0
  obtain ⟨hsimple, hpos⟩ := band_true h0
  have a1 := band_true hpos
  have a2 := band_true a1.2
  have a3 := band_true a2.2
  have a4 := band_true a3.2
  have a5 := band_true a4.2
  have a6 := band_true a5.2
  have e4 : eA E = lv (nthN f i) := Nat.eq_of_beq_eq_true a4.1
  have e5 : eB E = lv (nthN f j) := Nat.eq_of_beq_eq_true a5.1
  have e6 : eC E = lv (nthN f k) := Nat.eq_of_beq_eq_true a6.1
  have e7 : eS E = (ls (nthN f i) + ls (nthN f j) + ls (nthN f k)) % 2 := Nat.eq_of_beq_eq_true a6.2
  have hk : k < f.length := by rw [← len_eq]; exact Nat.le_of_ble_eq_true a3.1
  rw [e4, e5, e6, e7]
  exact Der.init (OC.face f i j k hw (of_decide_eq_true hsimple)
    (Nat.le_of_ble_eq_true a1.1) (Nat.le_of_ble_eq_true a2.1) hk)

theorem circE_true {nc : Bool} {t E : Nat} (h : circE nc t E = true) :
    Der nc t (eA E) (eB E) (eC E) (eS E) := by
  have h0 := band_true (show band nc (circE2 t (fld E 16 9) (fld E 25 3) (fld E 28 3) (fld E 31 3) E) = true
    from h)
  have hn := h0.1
  have h1 := h0.2
  generalize fld E 16 9 = da at h1
  generalize fld E 25 3 = p at h1
  generalize fld E 28 3 = q at h1
  generalize fld E 31 3 = r at h1
  have a1 := band_true h1
  have a2 := band_true a1.2
  have a3 := band_true a2.2
  have a4 := band_true a3.2
  have a5 := band_true a4.2
  have a6 := band_true a5.2
  have a7 := band_true a6.2
  have a8 := band_true a7.2
  have a9 := band_true a8.2
  have e7 : eA E = hd da := Nat.eq_of_beq_eq_true a7.1
  have e8 : eB E = hd (nxtK t p da) := Nat.eq_of_beq_eq_true a8.1
  have e9 : eC E = hd (nxtK t (p + q) da) := Nat.eq_of_beq_eq_true a9.1
  have e10 : eS E = (da + nxtK t p da + nxtK t (p + q) da) % 2 := Nat.eq_of_beq_eq_true a9.2
  have hdeg : p + q + r = deg t (da / 24) := Nat.eq_of_beq_eq_true a5.1
  have hc : nxtK t (p + q + r) da = da := Nat.eq_of_beq_eq_true a6.1
  rw [e7, e8, e9, e10]
  exact Der.init (OC.circle da p q r hn a1.1 (Nat.le_of_ble_eq_true a2.1) (Nat.le_of_ble_eq_true a3.1)
    (Nat.le_of_ble_eq_true a4.1) hdeg hc)

theorem fiveE_true {nc : Bool} {t E : Nat} (h : fiveE t E = true) :
    Der nc t (eA E) (eB E) (eC E) (eS E) := by
  have h1 : fiveE2 t (fld E 16 9) E = true := h
  generalize fld E 16 9 = da at h1
  have a1 := band_true h1
  have a2 := band_true a1.2
  have a3 := band_true a2.2
  have a4 := band_true a3.2
  have a5 := band_true a4.2
  have e3 : eA E = da / 24 := Nat.eq_of_beq_eq_true a3.1
  have e4 : eB E = hd da := Nat.eq_of_beq_eq_true a4.1
  have e5 : eC E = hd (nxtK t 2 da) := Nat.eq_of_beq_eq_true a5.1
  have e6 : eS E = (da + nxtK t 2 da) % 2 := Nat.eq_of_beq_eq_true a5.2
  have hdeg : deg t (da / 24) = 5 := Nat.eq_of_beq_eq_true a2.1
  rw [e3, e4, e5, e6]
  exact Der.init (OC.five da a1.1 hdeg)

theorem contactFan_of_fanEdgesB {t a j : Nat} (h : fanEdgesB t a j = true) : ContactFan t a j := by
  obtain ⟨spokes, rest⟩ := band_true h
  obtain ⟨rim, distinct⟩ := band_true rest
  refine ⟨?_, allLt_true rim, ?_⟩
  · intro i hi
    obtain ⟨hd, hv⟩ := band_true (allLt_true spokes i (by omega))
    exact ⟨hd, Nat.eq_of_beq_eq_true hv⟩
  · intro i hi he
    have hne := bnot_true (allLt_true distinct i (by omega))
    change Nat.beq (hd (nxtK t i a)) (hd (nxtK t (i+2) a)) = false at hne
    rw [he, Nat.beq_refl] at hne
    exact Bool.noConfusion hne

theorem fanE_true {nc : Bool} {t E : Nat} (h : fanE t E = true) :
    Der nc t (eA E) (eB E) (eC E) (eS E) := by
  let a := fld E 16 9
  let j := fld E 25 3
  obtain ⟨hj, rest⟩ := band_true h
  obtain ⟨hfour, rest⟩ := band_true rest
  obtain ⟨hfan, rest⟩ := band_true rest
  obtain ⟨ha, rest⟩ := band_true rest
  obtain ⟨hb, rest⟩ := band_true rest
  obtain ⟨hc, hs⟩ := band_true rest
  rw [Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true hs]
  exact Der.init (.fan a j (Nat.le_of_ble_eq_true hj) (Nat.le_of_ble_eq_true hfour) (contactFan_of_fanEdgesB hfan))

theorem pluE_true {nc : Bool} {t L k E : Nat} (h : pluE L k E = true)
    (ih : ∀ j, j < k → Der nc t (eA (ent L j)) (eB (ent L j)) (eC (ent L j)) (eS (ent L j))) :
    Der nc t (eA E) (eB E) (eC E) (eS E) := by
  have h0 : pluE2 L k (eA E) (fld E 16 4) (eB E) (eC E) (fld E 20 4) (fld E 24 9) (fld E 33 9) (fld E 42 9)
      (fld E 51 9) (fld E 60 9) (eS E) = true := h
  generalize eA E = a at h0 ⊢
  generalize eB E = c at h0 ⊢
  generalize eC E = d at h0 ⊢
  generalize eS E = S at h0 ⊢
  generalize fld E 16 4 = b at h0
  generalize fld E 20 4 = e at h0
  generalize fld E 24 9 = j1 at h0
  generalize fld E 33 9 = j2 at h0
  generalize fld E 42 9 = j3 at h0
  generalize fld E 51 9 = j4 at h0
  generalize fld E 60 9 = j5 at h0
  have b1 := band_true h0
  have b2 := band_true b1.2
  have b3 := band_true b2.2
  have b4 := band_true b3.2
  have b5 := band_true b4.2
  have h6 := b5.2
  generalize hs1 : prem (ent L j1) a b c = s1 at h6
  generalize hs2 : prem (ent L j2) a d e = s2 at h6
  generalize hs3 : prem (ent L j3) a b d = s3 at h6
  generalize hs4 : prem (ent L j4) a c e = s4 at h6
  generalize hs5 : prem (ent L j5) a b e = s5 at h6
  have c1 := band_true h6
  have c2 := band_true c1.2
  have c3 := band_true c2.2
  have c4 := band_true c3.2
  have c5 := band_true c4.2
  have c6 := band_true c5.2
  have p1 : 1 ≤ s1 := Nat.le_of_ble_eq_true c1.1
  have p2 : 1 ≤ s2 := Nat.le_of_ble_eq_true c2.1
  have p3 : 1 ≤ s3 := Nat.le_of_ble_eq_true c3.1
  have p4 : 1 ≤ s4 := Nat.le_of_ble_eq_true c4.1
  have p5 : 1 ≤ s5 := Nat.le_of_ble_eq_true c5.1
  have hpar : (s1 + s2 + (s3 + s4)) % 2 = 1 := Nat.eq_of_beq_eq_true c6.1
  have hS : S = (s1 + s2 + s5) % 2 := Nat.eq_of_beq_eq_true c6.2
  have d1 : Der nc t a b c (s1 - 1) := prem4_sound hs1 p1 (ih j1 (Nat.le_of_ble_eq_true b1.1))
  have d2 : Der nc t a d e (s2 - 1) := prem4_sound hs2 p2 (ih j2 (Nat.le_of_ble_eq_true b2.1))
  have d3 : Der nc t a b d (s3 - 1) := prem4_sound hs3 p3 (ih j3 (Nat.le_of_ble_eq_true b3.1))
  have d4 : Der nc t a c e (s4 - 1) := prem4_sound hs4 p4 (ih j4 (Nat.le_of_ble_eq_true b4.1))
  have d5 : Der nc t a b e (s5 - 1) := prem4_sound hs5 p5 (ih j5 (Nat.le_of_ble_eq_true b5.1))
  -- the signs themselves: `s = 1 + k`
  obtain ⟨k1, e1⟩ := Nat.exists_eq_add_of_le p1
  obtain ⟨k2, e2⟩ := Nat.exists_eq_add_of_le p2
  obtain ⟨k3, e3⟩ := Nat.exists_eq_add_of_le p3
  obtain ⟨k4, e4⟩ := Nat.exists_eq_add_of_le p4
  obtain ⟨k5, e5⟩ := Nat.exists_eq_add_of_le p5
  rw [e1, Nat.add_sub_cancel_left] at d1
  rw [e2, Nat.add_sub_cancel_left] at d2
  rw [e3, Nat.add_sub_cancel_left] at d3
  rw [e4, Nat.add_sub_cancel_left] at d4
  rw [e5, Nat.add_sub_cancel_left] at d5
  rw [e1, e2, e3, e4] at hpar
  rw [e1, e2, e5] at hS
  have hodd : (k1 + k2 + k3 + k4) % 2 = 1 := by omega
  have e : S = (k1 + k2 + k5 + 1) % 2 := by omega
  rw [e]
  exact Der.plucker d1 d2 d3 d4 d5 hodd

/-! ## Derivations -/

theorem entryOk_sound {nc : Bool} {t : Nat} {fs : List (List Nat)} {L k : Nat}
    (hf : ∀ f ∈ fs, WalkFrom t (lastN f) f) (h : entryOk nc t fs L k = true)
    (ih : ∀ j, j < k → Der nc t (eA (ent L j)) (eB (ent L j)) (eC (ent L j)) (eS (ent L j))) :
    Der nc t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)) := by
  have h0 : entryGo nc t fs L k (ent L k) = true := h
  generalize ent L k = E at h0 ⊢
  rcases bor_true h0 with h1 | h1
  · exact faceE_true hf (band_true h1).2
  · rcases bor_true h1 with h2 | h2
    · exact circE_true (band_true h2).2
    · rcases bor_true h2 with h3 | h3
      · exact fiveE_true (band_true h3).2
      · rcases bor_true h3 with h4 | h4
        · exact fanE_true (band_true h4).2
        · exact pluE_true (band_true h4).2 ih

/-- Every entry of a derivation that the kernel accepts asserts a sign that follows from the constraints. -/
theorem entries_sound {nc : Bool} {t : Nat} {fs : List (List Nat)} {L m : Nat}
    (hf : ∀ f ∈ fs, WalkFrom t (lastN f) f) (h : allLt m (fun k => entryOk nc t fs L k) = true) :
    ∀ k, k < m → Der nc t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)) := by
  have key : ∀ n k, k < n → k < m →
      Der nc t (eA (ent L k)) (eB (ent L k)) (eC (ent L k)) (eS (ent L k)) := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      intro k hk hkm
      have hk' : entryOk nc t fs L k = true := allLt_true h k hkm
      exact entryOk_sound hf hk' (fun j hj => ih j (by omega) (by omega))
  intro k hk
  exact key (k + 1) k (Nat.lt_succ_self k) hk

theorem orientGo_true {nc : Bool} {t : Nat} {fs : List (List Nat)} {L m j1 j2 : Nat}
    (h : orientGo nc t fs L m j1 j2 = true) : Conflict nc t := by
  have h1 := band_true h
  have h2 := band_true h1.2
  have h3 := band_true h2.2
  have h4 := band_true h3.2
  have hf : ∀ f ∈ fs, WalkFrom t (lastN f) f := fun f hm =>
    walkB_true (show walkB t f (lastN f) = true from allL_true h1.1 f hm)
  have hall := entries_sound hf h2.1
  have d1 := hall j1 (Nat.le_of_ble_eq_true h3.1)
  have d2 := hall j2 (Nat.le_of_ble_eq_true h4.1)
  have hc : prem4 (eA (ent L j2)) (eB (ent L j2)) (eC (ent L j2)) (eS (ent L j2)) (eA (ent L j1))
      (eB (ent L j1)) (eC (ent L j1)) = 2 - eS (ent L j1) := Nat.eq_of_beq_eq_true h4.2
  have hS := eS_le (ent L j1)
  have d3 := prem4_sound hc (Nat.le_sub_of_add_le (Nat.add_le_add_left hS 1)) d2
  generalize eS (ent L j1) = S at d1 d3 hS
  have hcase : S = 0 ∨ S = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hS
  rcases hcase with e | e
  · rw [e] at d1 d3
    exact ⟨_, _, _, d1, d3⟩
  · rw [e] at d1 d3
    exact ⟨_, _, _, d3, d1⟩

/-- The test of the orientations is sound: a triple of vertices gets both signs. -/
theorem orientB_true {nc : Bool} {t hint : Nat} (h : orientB nc t hint = true) : Conflict nc t :=
  orientGo_true h

/-- If the kernel accepts the test of the orientations for a list of maps of a table, every map of the list has
a conflict. -/
theorem orientChunk_sound {nc : Bool} {tab is hs : List Nat} (h : orientChunk nc tab is hs = true) :
    ∀ i ∈ is, Conflict nc (LinePackings.Census.PackedDisk.entry tab i) := by
  intro i hi
  obtain ⟨x, hx⟩ := all2_true (p := fun i h => orientB nc (LinePackings.Census.PackedDisk.entry tab i) h) h i hi
  exact orientB_true hx

end LinePackings.Certificates.Map
