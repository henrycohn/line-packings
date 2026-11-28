module

public import LinePackings.Certificates.Map.CoverKernel
public import LinePackings.Certificates.Map.CoverStatement
public import LinePackings.Certificates.Map.Sound
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Dedup

/-!
# The lists of the rules cover a table: the soundness

If the kernel accepts `coverB n ls`, the lists `ls` are a partition of the numbers below `n` (`Covers`).

A bit of the number of a list is set if and only if its place is an entry of the list (`testBit_maskL`). The
union of all lists is therefore the set of the places of the bits of `2 ^ n - 1`. A list with `n` entries that
contains exactly the `n` numbers below `n` has no repetition: its list without repetitions has the same length.
-/

public section

namespace LinePackings.Certificates.Map

theorem testBit_maskL (l : List Nat) (i : Nat) : (maskL l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [maskL]
  | cons a l ih =>
    show ((1 <<< a) ||| maskL l).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    constructor
    · rintro (h | h)
      · exact List.mem_cons.mpr (Or.inl (of_decide_eq_true h).symm)
      · exact List.mem_cons.mpr (Or.inr h)
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inl (decide_eq_true h.symm)
      · exact Or.inr h

theorem testBit_maskLL (ls : List (List Nat)) (i : Nat) :
    (maskLL ls).testBit i = true ↔ ∃ l ∈ ls, i ∈ l := by
  induction ls with
  | nil => simp [maskLL]
  | cons a ls ih =>
    show (maskL a ||| maskLL ls).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, testBit_maskL]
    constructor
    · rintro (h | ⟨l, hl, h⟩)
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · exact ⟨l, List.mem_cons.mpr (Or.inr hl), h⟩
    · rintro ⟨l, hl, h⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inl h
      · exact Or.inr ⟨l, hl, h⟩

theorem lenL_eq (l : List Nat) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show Nat.succ (lenL l) = _
    rw [ih, List.length_cons]

theorem lenLL_eq (ls : List (List Nat)) : lenLL ls = ls.flatten.length := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    show lenL a + lenLL ls = _
    rw [ih, lenL_eq, List.flatten_cons, List.length_append]

/-- A list with `n` entries that contains exactly the numbers below `n` has no repetition. -/
theorem nodup_of_range {L : List Nat} {n : Nat} (hm : ∀ i, i ∈ L ↔ i < n) (hl : L.length = n) : L.Nodup := by
  have hfin : L.toFinset = Finset.range n := by
    ext i
    rw [List.mem_toFinset, hm, Finset.mem_range]
  have hcard : L.dedup.length = L.length := by
    rw [← List.card_toFinset, hfin, Finset.card_range, hl]
  exact List.dedup_eq_self.mp ((List.dedup_sublist L).eq_of_length hcard)

/-- **Soundness of the test of the cover.** -/
theorem coverB_sound {n : Nat} {ls : List (List Nat)} (h : coverB n ls = true) : Covers n ls := by
  obtain ⟨h1, h2⟩ := band_true h
  have hmask : maskLL ls = 2 ^ n - 1 := by
    rw [Nat.eq_of_beq_eq_true h1]
    show (1 <<< n) - 1 = _
    rw [Nat.one_shiftLeft]
  have hlen : ls.flatten.length = n := by
    rw [← lenLL_eq]
    exact Nat.eq_of_beq_eq_true h2
  have hc : ∀ i, i < n ↔ ∃ l ∈ ls, i ∈ l := by
    intro i
    rw [← testBit_maskLL, hmask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact ⟨hc, nodup_of_range (fun i => by rw [List.mem_flatten, hc]) hlen⟩

end LinePackings.Certificates.Map
