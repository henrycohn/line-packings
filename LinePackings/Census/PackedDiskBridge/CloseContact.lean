module

public import LinePackings.Census.PackedDiskBridge.CloseBranch
public import LinePackings.Census.PackedDiskBridge.ContactInsertions
public import LinePackings.Census.PackedDiskBridge.FreshEncoding
public import LinePackings.Census.PackedDiskBridge.RowsInitial

/-! # Closing the packed face with an actual signed contact -/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

/-- The first vertex of the face path supplies the projective label and sheet of its closing target. -/
theorem PathEncoding.closingLabel {N K a : Nat} {q : PS} {path fresh : List Nat}
    (enc : PathEncoding K q (a :: path) fresh) (hk : 3 ≤ K) (hK : K ≤ 12) (ha : a < 24) :
    closingVertex (mkPar N K) q = quotient K a ∧ closingSheet (mkPar N K) q = (sheet K a).toNat := by
  have first : q.path &&& 31 = a := by
    rw [enc.pathWord]
    change (a + 32*packWord path) &&& (2^5-1) = a
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change (a + 32*packWord path) % 32 = a
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨label, sign⟩ := mkPar_label N hk hK ha
  rw [closingVertex, closingSheet, first, label, ← sign]
  refine ⟨rfl, ?_⟩
  change (((mkPar N K).sh >>> a) &&& (2^1-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

/-- A new contact closing the path updates the two adjacency masks and the
degree fields. The edge realization discharges the order-eleven prune. -/
theorem closeAcross_of_realized {N K : Nat} {X : Configuration 3 N} (hX : IsLinePacking X)
    (hN : N ≤ 12) (q : PS) (es : List SignedEdge) (f : Fin 12 → Nat)
    (u v : Fin N) (su sv : Bool) (hu : q.u = u.val) (hsu : q.sa = su.toNat)
    (hv : closingVertex (mkPar N K) q = v.val) (hsv : closingSheet (mkPar N K) q = sv.toNat)
    (hP : q.P = edgeMask false es) (hM : q.M = edgeMask true es) (hV : q.V = vertexWord es f)
    (hne : u ≠ v) (hnew : ∀ e ∈ es, orderedPair e.first e.second ≠ orderedPair u.val v.val)
    (hr : RealizesContactEdges X (es ++ [signedEdge u.val v.val (su.xor sv)])) (tail : List PS) :
    let next := es ++ [signedEdge u.val v.val (su.xor sv)]
    closeAcross (mkPar N K) q tail =
      finish (mkPar N K) (edgeMask false next) (edgeMask true next) (vertexWord next f)
        q.plen q.path q.seen (consGap (gap q.B q.H q.lo q.L (q.path &&& 31) q.fr q.frH q.frn) q.kr)
        q.rest q.nx q.faces tail := by
  let u' : Fin 12 := ⟨u.val, Nat.lt_of_lt_of_le u.isLt hN⟩
  let v' : Fin 12 := ⟨v.val, Nat.lt_of_lt_of_le v.isLt hN⟩
  have distinct : u.val ≠ v.val := fun h => hne (Fin.ext h)
  obtain ⟨hp, hm⟩ := insert_signed_words es (by omega : u.val < 16) (by omega : v.val < 16)
    distinct hnew su sv
  have hword := vertexWord_insert es f u' v' (fun h => distinct (congrArg (Fin.val (n := 12)) h)) (su.xor sv)
  dsimp only
  rw [closeAcross, hu, hsu, hv, hsv, hP, hM, hV, hp, hm, hword]
  exact closeNew2_of_realized hr hX K q u v tail _

end LinePackings.Census.PackedDiskBridge
