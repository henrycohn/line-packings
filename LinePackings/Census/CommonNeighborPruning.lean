module

public import LinePackings.Census.CommonNeighbors
public import LinePackings.Census.CommonNeighborBits
public import LinePackings.Census.PackedDiskBridge.Encoding
import LinePackings.DimensionThree.Eleven.CoherenceBound

/-! # Correctness of the packed eleven-line pruning rule

For every partial list of true contacts, the two packed adjacency words
give zero in the census's actual `e11z` test. No condition is imposed
on the undiscovered edges.
-/

public section

namespace LinePackings.Census

open PackedDisk (row e11z)
open PackedDisk.Lanes
open PackedDiskBridge (edgeBits edgeMask edgeMask_testBit)

private theorem edgeMask_lt {X : Configuration 3 11} {edges : List SignedEdge}
    (hreal : RealizesContactEdges X edges) (s : Bool) : edgeMask s edges < 2^192 := by
  induction edges with
  | nil => exact (by decide : 0 < 2^192)
  | cons e es ih =>
    have tail : RealizesContactEdges X es := fun f hf => hreal f (List.mem_cons_of_mem e hf)
    apply Nat.or_lt_two_pow _ (ih tail)
    obtain ⟨i,j,hi,hj,_⟩ := hreal e List.mem_cons_self
    unfold edgeBits
    split
    · simp only [Nat.shiftLeft_eq, Nat.one_mul, hi, hj]
      apply Nat.or_lt_two_pow <;> apply Nat.pow_lt_pow_right (by decide) <;> omega
    · decide

private theorem endpoints_of_bit {X : Configuration 3 11} {edges : List SignedEdge}
    (hreal : RealizesContactEdges X edges) (hc : 0 < coherence X) {s : Bool} {u v : ℕ}
    (hv : v < 16) (h : (edgeMask s edges).testBit (16*u+v) = true) :
    ∃ i j : Fin 11, u = i.val ∧ v = j.val ∧ contactMatrix X i j = some s := by
  have hu : u < 16 := by
    by_contra! hlarge
    have hb := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (edgeMask_lt hreal s)
      (Nat.pow_le_pow_right (by decide) (by omega : 192 ≤ 16*u+v)))
    rw [hb] at h
    contradiction
  obtain ⟨e,he,hs,heq⟩ := (edgeMask_testBit edges s hu hv).mp h
  obtain ⟨i,j,hei,hej,hij,heval⟩ := hreal e he
  have heij : contactMatrix X i j = some s :=
    (contactMatrix_eq_some_iff X hc i j s).mpr
      ⟨hij, by simpa only [hs, gram, Matrix.gram_apply] using heval⟩
  rcases heq with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact ⟨i,j,hu.trans hei,hv.trans hej,heij⟩
  · exact ⟨j,i,hu.trans hej,hv.trans hei,(contactMatrix_symm X j i).trans heij⟩

private theorem contact_of_row_bit {X : Configuration 3 11} {edges : List SignedEdge}
    (hreal : RealizesContactEdges X edges) (hc : 0 < coherence X) {s : Bool} {u v : ℕ}
    (h : (row (edgeMask s edges) u).testBit v = true) :
    ∃ hu : u < 11, ∃ hv : v < 11, contactMatrix X ⟨u,hu⟩ ⟨v,hv⟩ = some s := by
  rw [row_testBit, Bool.and_eq_true] at h
  have hv : v < 12 := of_decide_eq_true h.2
  obtain ⟨i,j,rfl,rfl,hij⟩ := endpoints_of_bit hreal hc (by omega) h.1
  exact ⟨i.isLt,j.isLt,hij⟩

/-- The half of the bit-parallel pruning rule that follows an inserted
edge to `y`. Interchanging its endpoints gives the other half. -/
theorem RealizesContactEdges.e11z_eq_zero {X : Configuration 3 11}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    (hX : IsLinePacking X) (x : ℕ) (y : Fin 11) :
    e11z (edgeMask false edges) (edgeMask true edges) x y = 0 := by
  have hc := eleven_coherence_gt_69_div_100 X hX.1
  have hc0 := (by norm_num : (0:ℝ) < 69/100).trans hc
  let r (s : Bool) (i : ℕ) := row (edgeMask s edges) i
  let edge (i j : Fin 11) (s : Bool) := (r s i).testBit j
  let common (s : Bool) (i : Fin 12) := (r false y &&& r s i) ||| (r true y &&& r (!s) i)
  have bound s (i : Fin 12) : common s i < 2^12 := Nat.or_lt_two_pow
    (Nat.and_lt_two_pow _ (row_lt _ _)) (Nat.and_lt_two_pow _ (row_lt _ _))
  have encoded (s : Bool) : pack 12 (fun i => r s i) = edgeMask s edges := by
    apply pack_rows
    intro u v hv hb
    obtain ⟨i,j,rfl,rfl,_⟩ := endpoints_of_bit hreal hc0 hv hb
    exact ⟨by omega, by omega⟩
  have masked (a : ℕ) (ha : a < 2^12) (s : Bool) :
      (a*PackedDisk.ONES) &&& edgeMask s edges = pack 12 (fun i => a &&& r s i) :=
    (congrArg (fun w => (a*PackedDisk.ONES) &&& w) (encoded s).symm).trans
      (mask_rows a ha _ (fun i => row_lt _ _))
  let word (s : Bool) := ((r false y * PackedDisk.ONES) &&& edgeMask s edges) |||
    ((r true y * PackedDisk.ONES) &&& edgeMask (!s) edges)
  have common_word (s : Bool) : word s = pack 12 (common s) := by
    dsimp only [word]
    rw [masked _ (row_lt _ _) s, masked _ (row_lt _ _) (!s)]
    exact pack_or _ _ (fun i => Nat.lt_trans (Nat.and_lt_two_pow _ (row_lt _ _)) (by decide))
      (fun i => Nat.lt_trans (Nat.and_lt_two_pow _ (row_lt _ _)) (by decide))
  have sound (i j : Fin 11) (s : Bool) (h : edge i j s = true) :
      contactMatrix X i j = some s := (contact_of_row_bit hreal hc0 h).choose_spec.choose_spec
  have member (s : Bool) (z : Fin 12) {k : ℕ} (h : (common s z).testBit k = true) :
      ∃ hz : z.val < 11, ∃ hk : k < 11,
        (⟨k,hk⟩ : Fin 11) ∈ commonNeighbors edge y ⟨z.val,hz⟩ s := by
    simp only [common, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · obtain ⟨hi,hk,_⟩ := contact_of_row_bit hreal hc0 hz
      exact ⟨hi,hk,mem_commonNeighbors.mpr ⟨false,hy, by simpa only [Bool.xor_false] using hz⟩⟩
    · obtain ⟨hi,hk,_⟩ := contact_of_row_bit hreal hc0 hz
      exact ⟨hi,hk,mem_commonNeighbors.mpr ⟨true,hy, by simpa only [Bool.xor_true] using hz⟩⟩
  have unique (s : Bool) (z : Fin 12) (hopp : common (!s) z ≠ 0) :
      ∀ j k, (common s z).testBit j = true → (common s z).testBit k = true → j = k := by
    obtain ⟨hz,_,ho⟩ := member (!s) z (Nat.testBit_log2 hopp)
    have card := card_commonNeighbors_le_one hX hc sound (j := ⟨z.val,hz⟩) (s := s) ⟨_,ho⟩
    intro j k hj hk
    obtain ⟨_,_,h₁⟩ := member s z hj
    obtain ⟨_,_,h₂⟩ := member s z hk
    exact congrArg Fin.val (Finset.card_le_one_iff.mp card h₁ h₂)
  change PackedDisk.e11z2 _ _ _ _ (word false) (word true) = 0
  rw [common_word false, common_word true]
  apply e11z2_zero_of_singletons _ _ _ _ _ _ (bound false) (bound true)
  intro z hp hm
  exact ⟨eq_singleton_of_unique_bit (bound false z) hp (unique false z hm),
    eq_singleton_of_unique_bit (bound true z) hm (unique true z hp)⟩

end LinePackings.Census
