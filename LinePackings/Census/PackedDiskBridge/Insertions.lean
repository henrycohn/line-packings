module

public import LinePackings.Census.PackedDiskBridge.Encoding
public import LinePackings.Census.PackedDiskBridge.RowsBase
import LinePackings.Census.OrderedPairs
import Mathlib.Data.Nat.Bitwise

/-! # Inserting contacts in the packed disk

Inserting a new projective edge sets two fresh bits, one in each endpoint
row. It adds one to each endpoint degree. The degree, corner and weight
encoding is additive, so these updates preserve the complete vertex word.
-/

@[expose] public section

namespace LinePackings.Census.PackedDiskBridge

open PackedDisk
open PackedDisk.Lanes (pack pack_add)

private theorem or_singleton_of_clear {w j : ℕ} (h : w.testBit j = false) :
    w ||| 2^j = w + 2^j := by
  let q := w / 2^(j+1)
  let r := w % 2^(j+1)
  have hr : r < 2^(j+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hqr : 2^(j+1)*q+r = w := Nat.div_add_mod _ _
  have hrj : r.testBit j = false := by
    simp only [r, Nat.testBit_mod_two_pow, h, Bool.and_false]
  have low : r < 2^j := by
    by_contra! hn
    exact Bool.noConfusion (hrj.symm.trans (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hn hr))
  calc
    _ = (2^(j+1)*q ||| r) ||| 2^j := by rw [← Nat.two_pow_add_eq_or_of_lt hr, hqr]
    _ = 2^(j+1)*q ||| (r+2^j) := by rw [Nat.or_assoc, Nat.or_two_pow_eq_add_of_lt low]
    _ = 2^(j+1)*q+(r+2^j) :=
      (Nat.two_pow_add_eq_or_of_lt (by rw [Nat.pow_succ]; omega : r+2^j < 2^(j+1)) q).symm
    _ = _ := by rw [← Nat.add_assoc, hqr]

private theorem edgeMask_append (s : Bool) (es fs : List SignedEdge) :
    edgeMask s (es++fs) = edgeMask s es ||| edgeMask s fs := by
  induction es with
  | nil => simp only [List.nil_append, edgeMask, Nat.zero_or]
  | cons e es ih => simp only [List.cons_append, edgeMask, ih, Nat.or_assoc]

def edgeIncrement (u v : ℕ) := (1 <<< (16*u+v)) + (1 <<< (16*v+u))

private theorem edgeBits_signedEdge {u v : ℕ} (hu : u < 16) (hv : v < 16) (b s : Bool) :
    edgeBits (signedEdge u v b) s =
      if b = s then (1 <<< (16*u+v)) ||| (1 <<< (16*v+u)) else 0 := by
  rcases Nat.le_total u v with h | h
  · simp only [signedEdge, edgeBits, Nat.min_eq_left h, Nat.max_eq_right h, hu, hv, and_self, and_true]
  · simp only [signedEdge, edgeBits, Nat.min_eq_right h, Nat.max_eq_left h, hu, hv, and_self, and_true,
      Nat.or_comm (1 <<< (16*v+u)) (1 <<< (16*u+v))]

/-- Appending a new signed edge to the literal list performs exactly the
packed word update in `candKid2`, `closeN`, and `freshKid`. -/
theorem edgeMask_insert (es : List SignedEdge) {u v : ℕ} (hu : u < 16) (hv : v < 16)
    (hne : u ≠ v) (hnew : ∀ e ∈ es, orderedPair e.first e.second ≠ orderedPair u v)
    (b s : Bool) :
    edgeMask s (es ++ [signedEdge u v b]) =
      edgeMask s es + (if b = s then edgeIncrement u v else 0) := by
  have clear {i j : ℕ} (hi : i < 16) (hj : j < 16)
      (hp : orderedPair i j = orderedPair u v) : (edgeMask s es).testBit (16*i+j) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨e,he,_,hends⟩ := (edgeMask_testBit es s hi hj).mp h
    exact hnew e he (((orderedPair_eq_iff ..).mpr hends).symm.trans hp)
  have h₁ := clear hu hv rfl
  have h₂ := clear hv hu (orderedPair_comm v u)
  have hpos : 16*u+v ≠ 16*v+u := by omega
  have h₃ : (edgeMask s es ||| 2^(16*u+v)).testBit (16*v+u) = false := by
    rw [Nat.testBit_or, h₂, Nat.testBit_two_pow_of_ne hpos]
    rfl
  rw [edgeMask_append]
  simp only [edgeMask, Nat.or_zero, edgeBits_signedEdge hu hv]
  by_cases heq : b = s
  · simp only [heq, ite_true, edgeIncrement, Nat.shiftLeft_eq, Nat.one_mul]
    rw [← Nat.or_assoc, or_singleton_of_clear h₃, or_singleton_of_clear h₁, Nat.add_assoc]
  · simp only [heq, ite_false, Nat.or_zero, Nat.add_zero]

/-- The kernel uses the xor of the two sheet bits to select the updated
matrix. These are its two literal additions. -/
theorem insert_signed_words (es : List SignedEdge) {u v : ℕ} (hu : u < 16) (hv : v < 16)
    (hne : u ≠ v) (hnew : ∀ e ∈ es, orderedPair e.first e.second ≠ orderedPair u v)
    (a b : Bool) :
    let next := es ++ [signedEdge u v (a.xor b)]
    edgeMask false es + (1-(a.toNat ^^^ b.toNat))*edgeIncrement u v = edgeMask false next ∧
    edgeMask true es + (a.toNat ^^^ b.toNat)*edgeIncrement u v = edgeMask true next := by
  dsimp only
  rw [edgeMask_insert es hu hv hne hnew _ false, edgeMask_insert es hu hv hne hnew _ true]
  cases a <;> cases b <;> simp [Bool.toNat]

/-- High-order fields can be any corner and weight data. Only the degrees
change while the current face is still open. -/
def vertexWord (edges : List SignedEdge) (faceData : Fin 12 → ℕ) : ℕ :=
  pack 12 fun i => edges.countP (fun e => e.first == i.val || e.second == i.val) + 16*faceData i

private theorem endpointUnit (u : Fin 12) :
    (1 <<< (16*u.val)) = pack 12 (fun i => if i = u then 1 else 0) := by
  have h : ∀ u : Fin 12, (1 <<< (16*u.val)) = pack 12 (fun i => if i = u then 1 else 0) := by
    decide +kernel
  exact h u

theorem vertexWord_insert (es : List SignedEdge) (f : Fin 12 → ℕ)
    (u v : Fin 12) (h : u ≠ v) (s : Bool) :
    vertexWord es f + ((1 <<< (16*u.val)) + (1 <<< (16*v.val))) =
      vertexWord (es ++ [signedEdge u.val v.val s]) f := by
  rw [endpointUnit, endpointUnit, pack_add, vertexWord, pack_add, vertexWord]
  apply congrArg (pack 12)
  funext i
  rw [List.countP_append]
  have same (j : Fin 12) : (j.val == i.val) = decide (i = j) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun e => (Fin.ext e).symm, fun e => congrArg Fin.val e.symm⟩
  have hit : ((signedEdge u.val v.val s).first == i.val ||
      (signedEdge u.val v.val s).second == i.val) = (decide (i = u) || decide (i = v)) := by
    rcases Nat.le_total u.val v.val with he | he
    · simp only [signedEdge, Nat.min_eq_left he, Nat.max_eq_right he, same]
    · simp only [signedEdge, Nat.min_eq_right he, Nat.max_eq_left he, same, Bool.or_comm]
  simp only [List.countP_cons, List.countP_nil, hit]
  by_cases h₁ : i = u <;> by_cases h₂ : i = v
  · exact (h (h₁.symm.trans h₂)).elim
  all_goals simp [h₁, h₂, h, h.symm, Nat.add_comm, Nat.add_left_comm]

end LinePackings.Census.PackedDiskBridge
