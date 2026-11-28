module

public import LinePackings.Certificates.Direct.Catalogue
public import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.List.Perm.Basic

/-! # Reading the covered source indices one batch mask at a time -/

@[expose] public section
namespace LinePackings.DirectSubgraphs

variable {I : ScaledIntervals.Bounds} {bank : Array (CheckedTemplate I)} {N : ℕ} {tab : List ℕ}

def blockIndices (b : Batch bank N tab) (k limit : ℕ) : List ℕ :=
  if b.index = k then
    (((b.mask % 2^batchSize).bitIndices).map (fun j => batchSize*k+j)).filter (· < limit)
  else []

/-- Enumerate witnesses within the source range, including its last partial batch. -/
def coveredIndices (batches : Array (Batch bank N tab)) (limit : ℕ) : List ℕ :=
  (List.finRange batches.size).flatMap (fun k => blockIndices batches[k.val] k.val limit)

private theorem mem_blockIndices_iff (b : Batch bank N tab) (k limit i : ℕ) :
    i ∈ blockIndices b k limit ↔
      i < limit ∧ b.index = k ∧ i / batchSize = k ∧ b.mask.testBit (i % batchSize) = true := by
  by_cases h : b.index = k
  · simp only [blockIndices, h, ite_true, true_and, List.mem_filter, List.mem_map,
      Nat.mem_bitIndices, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, batchSize]
    constructor
    · rintro ⟨⟨j, ⟨hj, hb⟩, rfl⟩, hi⟩
      have hdiv : (128 * k + j) / 128 = k := by omega
      have hmod : (128 * k + j) % 128 = j := by omega
      exact ⟨hi, hdiv, hmod.symm ▸ hb⟩
    · rintro ⟨hi, hk, hb⟩
      exact ⟨⟨i % 128, ⟨by omega, hb⟩, by omega⟩, hi⟩
  · simp only [blockIndices, h, ite_false, List.not_mem_nil, false_and, and_false]

theorem mem_coveredIndices_iff (batches : Array (Batch bank N tab)) {limit i : ℕ} :
    i ∈ coveredIndices batches limit ↔ i < limit ∧ covered batches i = true := by
  rw [coveredIndices, List.mem_flatMap, covered]
  by_cases hi : i/batchSize < batches.size
  · rw [Array.getElem?_eq_getElem hi, Option.any_some, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨k, _, hk⟩
      obtain ⟨hl, hb, he, hp⟩ := (mem_blockIndices_iff ..).mp hk
      have eqn : k = (⟨i/batchSize, hi⟩ : Fin batches.size) := Fin.ext he.symm
      subst k
      exact ⟨hl, hb, hp⟩
    · rintro ⟨hl, hb, hp⟩
      exact ⟨⟨i/batchSize, hi⟩, List.mem_finRange _,
        (mem_blockIndices_iff ..).mpr ⟨hl, hb, rfl, hp⟩⟩
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt hi), Option.any_none]
    constructor
    · rintro ⟨k, _, hk⟩
      exact (hi (((mem_blockIndices_iff ..).mp hk).2.2.1.symm ▸ k.isLt)).elim
    · rintro ⟨_, h⟩
      nomatch h

private theorem coveredIndices_nodup (batches : Array (Batch bank N tab)) (limit : ℕ) :
    (coveredIndices batches limit).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, (List.nodup_finRange _).imp ?_⟩
  · intro k _
    unfold blockIndices
    split
    · exact (Nat.bitIndices_nodup.map (fun _ _ h => Nat.add_left_cancel h)).filter _
    · exact List.nodup_nil
  · intro a b h i ha hb
    have eqa := ((mem_blockIndices_iff ..).mp ha).2.2.1
    have eqb := ((mem_blockIndices_iff ..).mp hb).2.2.1
    exact h (Fin.ext (eqa.symm.trans eqb))

theorem length_coveredIndices (batches : Array (Batch bank N tab)) (limit : ℕ) :
    (coveredIndices batches limit).length = (List.range limit).countP (covered batches) := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  refine (List.perm_ext_iff_of_nodup (coveredIndices_nodup batches limit) ((List.nodup_range).filter _)).mpr ?_
  intro i
  rw [mem_coveredIndices_iff, List.mem_filter, List.mem_range]

end LinePackings.DirectSubgraphs
