module

public import LinePackings.Certificates.Map.SupportStatement
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.List.Basic

/-! # Recognizing cyclic supports in a packed dart mask -/

@[expose] public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

/-- Four distinct vertices in cyclic order, with odd sign parity. The four
forward darts and their reverses exhaust the positive support. -/
def NegativeFourSupport (S : ℕ → Prop) : Prop :=
  ∃ d : Fin 4 → ℕ, Function.Injective (fun i => d i / 24) ∧
    (∀ i, hd (d i) = d (finRotate 4 i) / 24) ∧
    (d 0 + d 1 + d 2 + d 3) % 2 = 1 ∧
    ∀ a, S a ↔ ∃ i, a = d i ∨ a = rev (d i)

/-- Every vertex touched by the support has exactly two supported darts.
Identifying which of these cycles can actually carry a stress is a separate
geometric argument. -/
def TwoRegularSupport (S : ℕ → Prop) : Prop :=
  ∀ v, (∃ a, S a ∧ a / 24 = v) → ∃ a b, a ≠ b ∧
    ∀ d, S d ∧ d / 24 = v ↔ d = a ∨ d = b

namespace SupportMask

noncomputable def fourDarts (ds : List ℕ) : Fin 4 → ℕ :=
  let next := fun a => (ds.find? fun b => b / 24 == hd a && b != rev a).getD 0
  let a := ds.headD 0
  let b := next a
  let c := next b
  ![a,b,c,next c]

noncomputable def cycleEdges (d : Fin 4 → ℕ) : List ℕ :=
  (List.finRange 4).flatMap fun i => [d i,rev (d i)]

noncomputable def negativeFourB (mask : ℕ) : Bool :=
  let ds := mask.bitIndices
  ds.length == 8 &&
    let d := fourDarts ds
    decide ((∀ i j, d i / 24 = d j / 24 → i = j) ∧
      (∀ i, hd (d i) = d (finRotate 4 i) / 24) ∧
      (d 0 + d 1 + d 2 + d 3) % 2 = 1 ∧ ds.Perm (cycleEdges d))

theorem negativeFourB_sound {mask : ℕ} {S : ℕ → Prop}
    (hS : ∀ a, S a ↔ mask.testBit a = true) (h : negativeFourB mask = true) :
    NegativeFourSupport S := by
  obtain ⟨hi,hn,hodd,cover⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  refine ⟨fourDarts mask.bitIndices, hi, hn, hodd, ?_⟩
  intro a
  rw [hS, ← Nat.mem_bitIndices, cover.mem_iff]
  simp only [cycleEdges, List.mem_flatMap, List.mem_finRange, List.mem_cons,
    List.not_mem_nil, or_false, true_and]

def twoRegularB (mask : ℕ) : Bool :=
  (List.range 12).all fun v =>
    let l := ((mask >>> (24*v)) % 2^24).bitIndices
    l.isEmpty || l.length == 2

set_option exponentiation.threshold 512 in
theorem twoRegularB_sound {mask : ℕ} {S : ℕ → Prop}
    (hl : mask < 2^288) (hS : ∀ a, S a ↔ mask.testBit a = true)
    (h : twoRegularB mask = true) : TwoRegularSupport S := by
  intro v hv
  obtain ⟨i,hi,hiv⟩ := hv
  have bound (i : ℕ) (hi : S i) : i < 288 := by
    have hb := (hS i).mp hi
    have hmod := Nat.testBit_mod_two_pow mask 288 i
    rw [Nat.mod_eq_of_lt hl, hb, Bool.and_true] at hmod
    exact of_decide_eq_true hmod.symm
  have hv12 : v < 12 := by have := bound i hi; omega
  let row := ((mask >>> (24*v)) % 2^24).bitIndices
  have mem_row (k : ℕ) : k ∈ row ↔ k < 24 ∧ S (24*v+k) := by
    rw [hS]
    simp only [row, Nat.mem_bitIndices, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Bool.and_eq_true, decide_eq_true_eq]
  have hir : i % 24 ∈ row := (mem_row _).mpr ⟨Nat.mod_lt _ (by decide),
    by rw [show 24*v+i%24 = i by omega]; exact hi⟩
  have hr := List.all_eq_true.mp h v (List.mem_range.mpr hv12)
  change (row.isEmpty || row.length == 2) = true at hr
  have len : row.length = 2 := by
    rcases Bool.or_eq_true_iff.mp hr with empty | two
    · rw [List.isEmpty_iff.mp empty] at hir
      contradiction
    · exact beq_iff_eq.mp two
  obtain ⟨a,b,hab⟩ := List.length_eq_two.mp len
  have mem (k : ℕ) : (k = a ∨ k = b) ↔ k < 24 ∧ S (24*v+k) := by
    simpa only [hab, List.mem_cons, List.not_mem_nil, or_false] using mem_row k
  have ha := (mem a).mp (Or.inl rfl)
  have hb := (mem b).mp (Or.inr rfl)
  have ne : a ≠ b := by
    have hh : row.Nodup := Nat.bitIndices_nodup
    simpa [hab] using hh
  refine ⟨24*v+a,24*v+b,by omega,?_⟩
  intro d
  constructor
  · rintro ⟨hd,hv⟩
    have he : 24*v + d%24 = d := by omega
    rcases (mem (d%24)).mpr ⟨Nat.mod_lt _ (by decide),by rwa [he]⟩ with h | h <;> omega
  · rintro (rfl | rfl)
    · exact ⟨ha.2,by omega⟩
    · exact ⟨hb.2,by omega⟩

end SupportMask
end LinePackings.Certificates
