module

public import LinePackings.Census.CommonNeighborPruning
public import LinePackings.Census.PackedDiskBridge.Insertions

/-! # The new-edge steps of the packed search for a realized disk

The two signs and both endpoint degrees are updated from the literal edge
list. A selected packing passes the mixed-sign test at either endpoint.
-/

public section

namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

private theorem common_test {N : ℕ} {X : Configuration 3 N} {es : List SignedEdge}
    (hr : RealizesContactEdges X es) (hX : IsLinePacking X) (K : ℕ) (u v : Fin N) :
    Bool.rec (motive := fun _ => Bool) true (Nat.beq (Nat.lor
      (e11z (edgeMask false es) (edgeMask true es) u v)
      (e11z (edgeMask false es) (edgeMask true es) v u)) 0) (mkPar N K).e11 = true := by
  by_cases hn : N = 11
  · subst N
    rw [hr.e11z_eq_zero hX u v, hr.e11z_eq_zero hX v u]
    cases (mkPar 11 K).e11 <;> rfl
  · have hb : Nat.beq N 11 = false := beq_eq_false_iff_ne.mpr hn
    have hoff : (mkPar N K).e11 = false := by simp only [mkPar, hb]
    rw [hoff]

/-- Closing through a new edge passes the extra eleven-line test and
continues with the ordinary face check. -/
theorem closeNew2_of_realized {N : ℕ} {X : Configuration 3 N} {es : List SignedEdge}
    (hr : RealizesContactEdges X es) (hX : IsLinePacking X) (K : ℕ) (q : PS)
    (u v : Fin N) (tail : List PS) (V : ℕ) :
    closeNew2 (mkPar N K) q.B q.H q.L q.rest q.path q.plen u q.lo q.fr q.frH q.frn q.kr
      q.nx q.seen q.faces v tail (edgeMask false es) (edgeMask true es) V =
    finish (mkPar N K) (edgeMask false es) (edgeMask true es) V q.plen q.path q.seen
      (consGap (gap q.B q.H q.lo q.L (q.path &&& 31) q.fr q.frH q.frn) q.kr)
      q.rest q.nx q.faces tail := by
  unfold closeNew2
  rw [common_test hr hX K u v]
  rfl

/-- Visiting another old boundary vertex by a new edge produces the
updated path state, with the new signed matrices and both degrees. -/
theorem candKid2_of_realized {N : ℕ} {X : Configuration 3 N}
    (hX : IsLinePacking X) (hN : N ≤ 12) (K : ℕ) (q : PS)
    (es : List SignedEdge) (f : Fin 12 → ℕ) (u w : Fin N) (su sw : Bool)
    (hne : u ≠ w) (hnew : ∀ e ∈ es, orderedPair e.first e.second ≠ orderedPair u.val w.val)
    (hr : RealizesContactEdges X (es ++ [signedEdge u.val w.val (su.xor sw)]))
    (tail : List PS) (j v : ℕ) :
    let next := es ++ [signedEdge u.val w.val (su.xor sw)]
    candKid2 (mkPar N K) (edgeMask false es) (edgeMask true es) (vertexWord es f)
      q.B q.H q.L q.rest q.path q.plen u su.toNat q.lo q.fr q.frH q.frn q.kr
      q.nx q.seen q.seenN q.faces tail j v w sw.toNat =
    tailKid (mkPar N K) (edgeMask false next) (edgeMask true next) (vertexWord next f)
      q.B q.H q.L q.rest q.path q.plen (consGap (gap q.B q.H q.lo j v q.fr q.frH q.frn) q.kr)
      q.nx q.seen q.seenN q.faces v j w sw.toNat :: tail := by
  let u' : Fin 12 := ⟨u.val, Nat.lt_of_lt_of_le u.isLt hN⟩
  let w' : Fin 12 := ⟨w.val, Nat.lt_of_lt_of_le w.isLt hN⟩
  have h : u.val ≠ w.val := fun e => hne (Fin.ext e)
  obtain ⟨hp, hm⟩ := insert_signed_words es (by omega : u.val < 16) (by omega : w.val < 16)
    h hnew su sw
  have hV := vertexWord_insert es f u' w' (fun e => h (congrArg (Fin.val (n := 12)) e)) (su.xor sw)
  dsimp only
  unfold candKid2
  change candKid3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (edgeMask false es + (1-(su.toNat ^^^ sw.toNat))*edgeIncrement u.val w.val)
    (edgeMask true es + (su.toNat ^^^ sw.toNat)*edgeIncrement u.val w.val)
    (vertexWord es f + ((1 <<< (16*u.val)) + (1 <<< (16*w.val)))) = _
  rw [hp, hm, hV]
  unfold candKid3
  rw [common_test hr hX K u w]

end LinePackings.Census.PackedDiskBridge
