module

public import LinePackings.Certificates.GeometryTables.DartMaskKernel
import LinePackings.Census.OrderedPairs
import Mathlib.Data.Nat.Bitwise

/-! # Comparing a signed edge list with the packed dart mask

Each edge sets its two directed bits. Processing the list from the end
preserves the first-match convention of the catalogue's edge lookup.
-/

@[expose] public section
namespace LinePackings.Certificates.GeometryTables
open Census LinePackings.Certificates.Map

namespace DartMask

private theorem pair_bit (a b k : ℕ) (s : Bool) :
    (pair a b s).testBit k = true ↔ k = dart a b s ∨ k = dart b a s := by
  simp only [pair,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  tauto

private theorem write_bit {e : SignedEdge} {m k : ℕ} :
    (write e m).testBit k = true ↔
      (m.testBit k = true ∧ (pair e.first e.second false).testBit k = false ∧
        (pair e.first e.second true).testBit k = false) ∨
      (pair e.first e.second e.negative).testBit k = true := by
  simp only [write,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit k <;> cases (pair e.first e.second false).testBit k <;>
    cases (pair e.first e.second true).testBit k <;> simp

private theorem dart_inj {a b i j : ℕ} (hb : b < 12) (hj : j < 12) (s u : Bool) :
    dart i j u = dart a b s ↔ i = a ∧ j = b ∧ u = s := by
  cases s <;> cases u <;> simp [dart] <;> omega

private theorem pair_iff {a b i j : ℕ} (ha : a < 12) (hb : b < 12) (hj : j < 12) (s u : Bool) :
    (pair a b s).testBit (dart i j u) = true ↔ orderedPair a b = orderedPair i j ∧ u = s := by
  rw [pair_bit,dart_inj hb hj,dart_inj ha hj,orderedPair_eq_iff]
  tauto

private theorem lookup (es : List SignedEdge) (i j : ℕ) (u : Bool)
    (hends : ∀ e ∈ es, e.first < 12 ∧ e.second < 12) (hj : j < 12) :
    (ofEdges es).testBit (dart i j u) = true ↔
      (es.find? (fun e => orderedPair e.first e.second == orderedPair i j)).map SignedEdge.negative = some u := by
  induction es with
  | nil => simp [ofEdges]
  | cons e es ih =>
    obtain ⟨ha,hb⟩ := hends e List.mem_cons_self
    have he := ih (fun k hk => hends k (List.mem_cons_of_mem e hk))
    rw [ofEdges,write_bit,List.find?_cons]
    have bits (s : Bool) : (pair e.first e.second s).testBit (dart i j u) =
        decide (orderedPair e.first e.second = orderedPair i j ∧ u = s) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact pair_iff ha hb hj s u
    rw [bits, bits, bits]
    by_cases same : orderedPair e.first e.second = orderedPair i j
    · cases u <;> cases hs : e.negative <;> simp [same,hs]
    · have b : (orderedPair e.first e.second == orderedPair i j) = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h => same (beq_iff_eq.mp h)
      simpa [b,same] using he

private theorem bit_from_edge {es : List SignedEdge} {k : ℕ} (h : (ofEdges es).testBit k = true) :
    ∃ e ∈ es, k = dart e.first e.second e.negative ∨ k = dart e.second e.first e.negative := by
  induction es with
  | nil => simp [ofEdges] at h
  | cons e es ih =>
    rcases write_bit.mp h with ⟨hprev,_,_⟩ | he
    · obtain ⟨w,hw,hv⟩ := ih hprev
      exact ⟨w,List.mem_cons_of_mem e hw,hv⟩
    · exact ⟨e,List.mem_cons_self,pair_bit .. |>.mp he⟩

theorem width {N t : ℕ} {e : CatalogueRotation N} (h : check N t e = true) : N ≤ 12 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

theorem sound {N t : ℕ} {e : CatalogueRotation N} (h : check N t e = true) :
    PackedDartsAgree N t e := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hn,ht,he⟩,hbound⟩,hmask⟩ := h
  have widths (w : SignedEdge) (hw : w ∈ e.edges) := hbound w hw
  have ends {a b : ℕ} (ha : a < e.order) (hb : b < e.order) (s : Bool) :
      dart a b s / 24 < nv t ∧ hd (dart a b s) < nv t := by
    rw [ht]
    have hsmall : b < 12 := hb.trans_le (he.trans hn)
    change (24*a+2*b+s.toNat)/24 < e.order ∧ (24*a+2*b+s.toNat)%24/2 < e.order
    cases s <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  refine ⟨ht,he,?_,?_⟩
  · intro d hdart
    have bit := (dmask_testBit t d).mpr hdart
    rw [← hmask] at bit
    obtain ⟨w,hw,hf | hb⟩ := bit_from_edge bit
    · exact hf ▸ ends (widths w hw).1 (widths w hw).2 w.negative
    · exact hb ▸ ends (widths w hw).2 (widths w hw).1 w.negative
  · intro i j b
    rw [← dmask_testBit, ← hmask]
    exact lookup e.edges i.val j.val b (fun w hw =>
      ⟨(widths w hw).1.trans_le (he.trans hn),(widths w hw).2.trans_le (he.trans hn)⟩) (j.isLt.trans_le hn)

theorem agrees {N t : ℕ} {e : CatalogueRotation N} (h : check N t e = true) :
    PackedDartsAgree.check N t e = true := by
  have he := sound h
  simp only [PackedDartsAgree.check,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨he.order,he.fits⟩,fun d => he.ends d⟩,?_⟩
  intro i j b
  apply Bool.eq_iff_iff.mpr
  exact (he.dart_iff i j b).trans beq_iff_eq.symm

end DartMask
end LinePackings.Certificates.GeometryTables
