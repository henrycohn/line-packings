module

public import LinePackings.Certificates.Direct.Subgraphs
public import LinePackings.Census.PackedDisk.Table

/-! # Packed witnesses for catalogue-wide signed subgraph exclusions

A nonzero slot selects a proved obstruction and its signed injection. Slots are
indexed by the original map number. The kernel checks the embedding against the
dart bits of that very row, including its signs.
-/

@[expose] public section

namespace LinePackings.DirectSubgraphs
open Census.PackedDisk

structure CheckedTemplate (I : ScaledIntervals.Bounds) extends Template where
  checked : obstruction.check order I = true

noncomputable def validHint {I : ScaledIntervals.Bounds} (bank : Array (CheckedTemplate I))
    (N row hint : ℕ) : Bool :=
  (bank[hint % 256]?).any fun T => T.embeds N row (hint >>> 8)

def batchSize : ℕ := 128

/-- The mask indexes covered rows. Read one packed witness for each set bit,
and require that the stream and mask end together. -/
noncomputable def checkRows {I : ScaledIntervals.Bounds} (bank : Array (CheckedTemplate I))
    (N : ℕ) (table : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, mask, words => mask == 0 && words == 0
  | k+1, first, mask, words =>
    if mask.testBit 0 then
      validHint bank N (entry table first) (words % 2^(8+5*N)) &&
        checkRows bank N table k (first+1) (mask >>> 1) (words >>> (8+5*N))
    else checkRows bank N table k (first+1) (mask >>> 1) words

structure Batch {I : ScaledIntervals.Bounds} (bank : Array (CheckedTemplate I))
    (N : ℕ) (table : List ℕ) where
  index : ℕ
  mask : ℕ
  words : ℕ
  checked : checkRows bank N table batchSize (batchSize*index) mask words = true

def covered {I : ScaledIntervals.Bounds} {bank : Array (CheckedTemplate I)} {N : ℕ}
    {table : List ℕ} (batches : Array (Batch bank N table)) (i : ℕ) : Bool :=
  (batches[i / batchSize]?).any fun g =>
    g.index == i / batchSize && g.mask.testBit (i % batchSize)

private theorem validHint_impossible {I : ScaledIntervals.Bounds} {bank : Array (CheckedTemplate I)}
    {N row hint : ℕ} (hv : validHint bank N row hint = true) {X : Configuration 3 N}
    (hX : IsLinePacking X) (hI : RationalBounds.Mem (ScaledIntervals.interval I) (coherence X)) :
    ¬ CarriesDarts row X := by
  unfold validHint at hv
  cases hT : bank[hint % 256]? with
  | none => simp only [hT, Option.any_none, Bool.false_eq_true] at hv
  | some T =>
    exact fun hd => T.toTemplate.impossible T.checked
      (by simpa only [hT, Option.any_some] using hv) hX hd hI

private theorem checkRows_impossible {I : ScaledIntervals.Bounds} {bank : Array (CheckedTemplate I)}
    {N : ℕ} {table : List ℕ} {k first mask words j : ℕ}
    (h : checkRows bank N table k first mask words = true) (hj : j < k) (hit : mask.testBit j = true)
    {X : Configuration 3 N} (hX : IsLinePacking X)
    (hI : RationalBounds.Mem (ScaledIntervals.interval I) (coherence X)) :
    ¬ CarriesDarts (entry table (first+j)) X := by
  induction k generalizing j first mask words with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      simp only [checkRows, hit, ite_true, Bool.and_eq_true] at h
      exact validHint_impossible h.1 hX hI
    | succ j =>
      have hbit : (mask >>> 1).testBit j = true := by
        simpa only [Nat.testBit_shiftRight, Nat.one_add] using hit
      rw [show first + (j+1) = (first+1)+j by omega]
      cases present : mask.testBit 0 with
      | false =>
        exact ih (by simpa only [checkRows, present, Bool.false_eq_true, ite_false] using h) (by omega) hbit
      | true =>
        simp only [checkRows, present, ite_true, Bool.and_eq_true] at h
        exact ih h.2 (by omega) hbit

theorem not_carriesDarts_of_covered {I : ScaledIntervals.Bounds} {bank : Array (CheckedTemplate I)}
    {N : ℕ} {table : List ℕ} {batches : Array (Batch bank N table)} {i : ℕ}
    (hit : covered batches i = true) {X : Configuration 3 N} (hX : IsLinePacking X)
    (hI : RationalBounds.Mem (ScaledIntervals.interval I) (coherence X)) :
    ¬ CarriesDarts (entry table i) X := by
  intro hd
  unfold covered at hit
  cases hg : batches[i / batchSize]? with
  | none => simp only [hg, Option.any_none, Bool.false_eq_true] at hit
  | some g =>
    simp only [hg, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hit
    have hoff : i % batchSize < batchSize := Nat.mod_lt _ (by decide)
    have no := checkRows_impossible g.checked hoff hit.2 hX hI
    rw [hit.1, Nat.div_add_mod] at no
    exact no hd

end LinePackings.DirectSubgraphs
