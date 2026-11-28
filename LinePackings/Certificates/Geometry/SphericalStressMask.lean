module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise

/-! # Vertices of the positive dart support

Bits 24i through 24i+23 encode the two possible signed contacts with
each of the twelve labels. Only occupied rows enter the stress matrix.
-/

@[expose] public section
namespace LinePackings.Certificates.Schur

def occupied (mask v : ℕ) : Bool := ((mask >>> (24*v)) % 2^24) != 0

theorem occupied_iff (mask v : ℕ) : occupied mask v = true ↔ ∃ d, d / 24 = v ∧ mask.testBit d = true := by
  rw [occupied, bne_iff_ne]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true,decide_eq_true_eq] at hi
    exact ⟨24*v+i, by omega, hi.2⟩
  · rintro ⟨d, hd, hb⟩ hz
    have he := congrArg (fun x : ℕ => x.testBit (d%24)) hz
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.mod_lt d (by decide : 0 < 24),
      decide_true, Bool.true_and] at he
    rw [← hd,Nat.div_add_mod] at he
    exact Bool.noConfusion (hb.symm.trans he)

def supportLabels (N mask : ℕ) := (List.finRange N).filter (fun i => occupied mask i.val)

def supportLabel (N mask : ℕ) : Fin (supportLabels N mask).length ↪ Fin N :=
  ⟨(supportLabels N mask).get, ((List.nodup_finRange N).filter _).injective_get⟩

theorem mem_range_supportLabel {N mask : ℕ} (i : Fin N) :
    i ∈ Set.range (supportLabel N mask) ↔ ∃ d, d / 24 = i.val ∧ mask.testBit d = true := by
  rw [← occupied_iff]
  change (∃ j, (supportLabels N mask).get j = i) ↔ _
  rw [← List.mem_iff_get]
  simp only [supportLabels, List.mem_filter, List.mem_finRange, true_and]

end LinePackings.Certificates.Schur
