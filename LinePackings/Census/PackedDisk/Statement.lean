module

public import LinePackings.Census.PackedDisk.VertexCount
public import LinePackings.Census.PackedDisk.Leaf
public import LinePackings.Census.PackedDisk.TableBounds

/-!
# Matching terminal disks with the signed catalogue

For every allowed starting cycle, `Census` covers every state reached from
`root` whose waiting region is empty. A match identifies the active vertex
count, records opposite images of the paired boundary names, and assigns
a signed label to each vertex. A single orientation preserves the successor
at every face corner, and those corners use every dart of the entry once.

`Census.bounded` gives an index in the actual table, including when the final
packed block is only partly occupied. The geometric disk encoding and its
relation to this search are developed in `PackedDiskBridge`.

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- The leaf `l` is, with an isomorphism, a map of the table: the entry `idx`, the orientation `o` and the images
`LT` of the vertices of the disk have the six properties of `leafOk2_sound`. -/
def LeafIsoAt (tab : List Nat) (K : Nat) (l : PS) (idx : Nat) : Prop :=
  ∃ o LT : Nat, o ≤ 1 ∧
    Nat.shiftRight (entry tab idx) 1728 = Nat.sub l.nx K ∧
    Nat.land (Nat.shiftRight LT (Nat.mul 5 K)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1) =
      Nat.xor (Nat.land LT (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1))
        (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1) 31) ∧
    imgSum K LT (Nat.sub l.nx K) = Nat.sub (Nat.shiftLeft 1 (Nat.sub l.nx K)) 1 ∧
    (∀ c ∈ allSeq l.faces,
      Nat.land (Nat.shiftRight (Nat.land (entry tab idx) (Nat.sub (Nat.shiftLeft 1 1440) 1))
        (Nat.mul 5 (cornerE o LT c))) 31 = cornerB o LT c) ∧
    ((allSeq l.faces).map (cornerE o LT)).Nodup ∧
    (∀ j, (Nat.land (Nat.shiftRight (entry tab idx) 1440) (Nat.sub (Nat.shiftLeft 1 288) 1)).testBit j = true ↔
      j ∈ (allSeq l.faces).map (cornerE o LT))

/-- A single table entry and orientation match every corner of the leaf. -/
def LeafIso (tab : List Nat) (K : Nat) (l : PS) : Prop :=
  ∃ idx, LeafIsoAt tab K l idx

theorem leafIso_of_at {tab : List Nat} {K : Nat} {l : PS} {idx : Nat} (h : LeafIsoAt tab K l idx) :
    LeafIso tab K l := ⟨idx, h⟩

/-- A leaf that passes its test is a map of the table. -/
theorem leafIso_of_leafGood (par : Par) (tab : List Nat) (l : PS) (h : LeafGood par tab l) : LeafIso tab par.K l := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, _, _, Nat.and_le_right, leafOk2_sound par.K l.nx l.faces _ _ _ hx⟩

/-- **The statement of the census for `N` lines.** -/
def Census (N K0 : Nat) (tab : List Nat) : Prop :=
  ∀ K, K0 ≤ K → K ≤ N → ∀ l, Reach (mkPar N K) (root (mkPar N K)) l → l.L = 0 → LeafIso tab (mkPar N K).K l

/-- The census follows from the searches for the single cycle lengths. -/
theorem census_of_good (N K0 : Nat) (tab : List Nat)
    (h : ∀ K, K0 ≤ K → K ≤ N → Good (mkPar N K) tab (root (mkPar N K))) : Census N K0 tab :=
  fun K h1 h2 l r hl => leafIso_of_leafGood _ _ l (h K h1 h2 l r hl)

/-- On a nonempty core the matching entry is in the indexed catalogue, including the partial last block. -/
theorem LeafIso.bounded {tab : List Nat} {size K : Nat} {l : PS} (matchLeaf : LeafIso tab K l)
    (ends : TableEnds tab size) (used : K < l.nx) : ∃ i : Fin size, LeafIsoAt tab K l i.val := by
  obtain ⟨i, hm⟩ := matchLeaf
  refine ⟨⟨i, ?_⟩, hm⟩
  apply Nat.lt_of_not_ge
  intro hi
  obtain ⟨_, _, _, hn, _⟩ := hm
  rw [ends.entry_eq_zero hi] at hn
  have h : l.nx - K = 0 := hn.symm
  omega

/-- Every reachable terminal leaf from a positive cycle selects an index within the actual table. -/
theorem Census.bounded {N K0 size : Nat} {tab : List Nat} (hc : Census N K0 tab)
    (ends : TableEnds tab size) {K : Nat} (hpos : 0 < K) (h0 : K0 ≤ K) (hn : K ≤ N)
    {l : PS} (hr : Reach (mkPar N K) (root (mkPar N K)) l) (hl : l.L = 0) :
    ∃ i : Fin size, LeafIsoAt tab K l i.val := by
  have used := (hr.core_order_bounds hn).1
  exact (hc K h0 hn l hr hl).bounded ends (by change K < l.nx; omega)

end LinePackings.Census.PackedDisk
