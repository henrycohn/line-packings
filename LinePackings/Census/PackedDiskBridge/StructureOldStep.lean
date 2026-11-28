module

public import LinePackings.Census.PackedDiskBridge.StructureOld
public import LinePackings.Census.PackedDiskBridge.PathInventory
import LinePackings.Census.PackedDiskBridge.OldPositionMasks

/-! # Replaying an accepted old-vertex visit

An old edge of the current disk can only lead to the next position along
its boundary. Otherwise the raw insertion tests supply the spare degrees,
absence of a duplicate edge and absence of a short opposite walk required
by the packed position mask. In either case the child is an actual member
of `kidsX` and represents the raw successor in every field.
-/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

theorem RepresentsPath.oldStep {N K cap base fuel anchor i v : ℕ} {faces : List (List ℕ)}
    {D : Disk} {p : Path} {q : PS} (r : RepresentsPath K D p anchor q)
    {X : Configuration 3 N} (hX : IsLinePacking X) (hN : 8 ≤ N) (hmax : N ≤ 12)
    (hk : 3 ≤ K) (hcap : cap ≤ 8) (hbase : 2*K ≤ base)
    (sh : PathShape N K cap base D p (fuel+1) anchor)
    (hpairs : D.pairs = boundaryEdges D.boundary) (simple : D.boundary.Nodup)
    (hb : ∀ u ∈ D.boundary, u < base) (hi : p.lastOld < i) (hi' : i < D.boundary.length)
    (hv : D.boundary[i]? = some v) (unseen : p.seen.contains (quotient K v) = false)
    {next : RawState} (edge : addEdge ⟨N,5,cap⟩ K D.pairs p.state p.last v = some next)
    (inv : Inventory K D.pairs faces p.fresh p.state)
    (hd : ∀ j : ℕ, degree p.state j ≤ 5) (hc : ∀ j : Fin 12, corners K p.state j < 16)
    (hr : RealizesContactEdges X next.edges) :
    ∃ z ∈ kidsX (mkPar N K) q, RepresentsPath K D (p.visitOld K i v next) p.word.length z := by
  have fromBase := sh.fresh_ge
  have freshCap := sh.fresh_le
  have hK : K ≤ 12 := by omega
  have labels u (hu : u ∈ D.boundary) : u < 24 := by have := hb u hu; omega
  have words u (hu : u ∈ p.word) : u < 32 := by have := sh.assigned u hu; omega
  have named {u : ℕ} (hu : u < p.fresh) : quotient K u < N :=
    Nat.lt_of_lt_of_le (quotient_lt_fresh (by omega) hu) (by omega)
  have hu := named (sh.assigned _ (List.mem_of_getLast? sh.last))
  have hw := named (Nat.lt_of_lt_of_le (hb _ (List.mem_of_getElem? hv)) sh.fresh_ge)
  have hu' : q.u < 12 := r.vertex ▸ Nat.lt_of_lt_of_le hu hmax
  have hw' := Nat.lt_of_lt_of_le hw hmax
  have width : D.boundary.length ≤ 24 := calc
    _ ≤ (List.range 24).length := simple.length_le_of_subset (fun u hu => List.mem_range.mpr (labels u hu))
    _ = 24 := List.length_range
  have value : D.boundary[i] = v := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hv)
  have unused : quotient K v ∉ p.word.map (quotient K) := by
    rw [← sh.seen_eq]
    exact fun mem => Bool.noConfusion (unseen.symm.trans (List.contains_iff_mem.mpr mem))
  have noFive : Nat.beq N 5 = false := beq_eq_false_iff_ne.mpr (by omega : N ≠ 5)
  have degreeCap : (mkPar N K).D = 5 := by simp only [mkPar,noFive]
  have len : q.plen < (mkPar N K).F := by
    rw [r.pathLength]
    have hlen : p.word.length < 8 := by have := sh.fuel_eq; omega
    simpa only [mkPar,noFive] using hlen
  rcases addEdge_cases inv.stored edge with ⟨boundary,rfl⟩ | ⟨_,newEdge⟩
  · rw [hpairs] at boundary
    have ha : anchor+1 = p.word.length := by
      by_contra! bad
      have hmore : anchor+1 < p.word.length := by have := sh.anchor_lt; omega
      exact (Nat.not_lt_of_ge (sh.at_fresh hmore)) (hb _ (endpoints_mem_of_boundaryEdge boundary).1)
    have vlast : D.boundary[p.lastOld]'sh.index_lt = p.last :=
      Option.some.inj ((List.getElem?_eq_getElem sh.index_lt).symm.trans (sh.at_old ha))
    have consecutive : i = p.lastOld+1 := (old_boundaryEdge_iff simple sh.index_pos hi hi').mp
      (by simpa only [vlast,value] using boundary)
    have nextLabel_eq : nextLabel q = v := by
      rw [nextLabel, r.position, ← consecutive, r.boundary,
        packWord_digit _ (fun u h => Nat.lt_trans (labels u h) (by decide)) i,
        List.getD_eq_getElem?_getD, hv]
      rfl
    have noFresh : q.frn = 0 := by rw [r.freshLength,List.length_drop,ha,Nat.sub_self]
    refine ⟨boundaryChild _ q, boundaryChild_mem_kidsX _ _ len noFresh ?_ ?_,
      r.visitBoundary sh hk hK labels words hv consecutive ha⟩
    · rwa [r.position, r.boundaryLength, ← consecutive]
    · rw [nextLabel_eq]
      exact Bool.eq_false_iff.mpr (fun hit => unused ((r.toPathEncoding.seenNames_testBit v).mp hit))
  · have read (u : ℕ) (h : u < 12) : field 4 q.V u = degree p.state u := by
      rw [r.counts]
      exact (vertexWord_faceData_fields K p.state ⟨u,h⟩
        (fun j => Nat.lt_of_le_of_lt (hd j) (by decide)) hc).1
    have clear := blockedTargets_clear (mkPar N K) q p.state.edges (v := quotient K v)
      (by rw [degreeCap]; decide) hu' hw' r.positive r.negative
      (by rw [read _ hw',degreeCap]; exact newEdge.second_degree)
      (fun e he => by rw [r.vertex]; exact newEdge.pair_new e he)
    have assigned e (he : e ∈ p.state.edges) : e.first < 12 ∧ e.second < 12 := by
      obtain ⟨h₁,h₂⟩ := inv.vertex_lt e he
      omega
    have short : (blockedByWalk (mkPar N K) q).testBit (sheetBit (quotient K v, Census.sheet K v)) = false := by
      rw [blockedByWalk_testBit _ _ _ assigned hu' r.positive r.negative
        (Census.sheet K p.last) _ r.sheet hw', r.vertex,
        show (mkPar N K).r1+1 = K-2 by change K-3+1 = K-2; omega]
      exact newEdge.no_short_path
    have qualifies : (oldCandidateMask (mkPar N K) q).testBit i = true := by
      apply oldCandidateMask_of_path r.toPathEncoding hK r.markers r.boundaryLength width labels
        (fun u h => Nat.lt_of_lt_of_le (named (sh.assigned u h)) hmax) hi'
      · rwa [value]
      · rwa [r.position]
      · rwa [value]
      · rwa [value]
      · rwa [value]
    have atPos := r.chord_mem_oldAt hk hK hmax labels hv hu hw newEdge hX hr
    have room : ((q.V >>> (16*q.u)) &&& 15) < (mkPar N K).D := by
      rw [show ((q.V >>> (16*q.u)) &&& 15) = field 4 q.V q.u from
        Nat.and_two_pow_sub_one_eq_mod _ 4, read _ hu', r.vertex,degreeCap]
      exact newEdge.first_degree
    have sameFaces : next.faces = p.state.faces := by rw [newEdge.result]
    refine ⟨chordChild N K q next i v,
      mem_kidsX_of_old_bit _ _ _ _ (by rw [r.boundaryLength]; omega)
        (r.boundaryLength ▸ width) room len atPos qualifies, ?_⟩
    exact r.visitChord sh hi hi' hv (fun u h => Nat.lt_trans (labels u h) (by decide)) words sameFaces

end LinePackings.Census.PackedDiskBridge
