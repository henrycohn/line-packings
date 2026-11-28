module

public import LinePackings.Census.PackedDiskBridge.StructureFresh
public import LinePackings.Census.PackedDiskBridge.StructureOldStep
public import LinePackings.Census.PackedDiskBridge.StructureClose
import LinePackings.Census.EdgePrefixes

/-! # Simulating one complete face by steps of the packed search

The raw step fixes a finite sequence of old visits, new disk labels and a
closure. At each visit the packed state represents the same growing path.
At closure it restarts on the raw successor and its pending regions.
-/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk (PS mkPar Reach FitsFace)

private theorem later_position {n lo i : ℕ} (h : i ∈ (List.range n).drop (lo+1)) :
    lo < i ∧ i < n := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
  simp only [List.getElem_drop, List.getElem_range] at he
  simp only [List.length_drop, List.length_range] at hj
  omega

private theorem Inventory.corners_lt {K fresh : ℕ} {pairs : List (ℕ × ℕ)} {base s : RawState}
    (h : Inventory K pairs base.faces fresh s) (hc : ∀ i, corners K base i ≤ 5) (i : Fin 12) :
    corners K s i < 16 := by
  change (s.faces.flatMap (fun face => face.map (quotient K))).count i.val < 16
  rw [h.completed]
  exact Nat.lt_of_le_of_lt (hc _) (by decide)

theorem FacePath.reachesPacked {N K cap : ℕ} {base t : RawState} {D : Disk}
    {X : Configuration 3 N} (hX : IsLinePacking X) (hN : 8 ≤ N) (hmax : N ≤ 12)
    (hk : 3 ≤ K) (hcap : cap ≤ 8) (hbase : 2*K ≤ base.nextVertex)
    (hpairs : D.pairs = boundaryEdges D.boundary) (simple : D.boundary.Nodup)
    (first : D.boundary.head? = some D.first) (hb : ∀ v ∈ D.boundary, v < base.nextVertex)
    (hc : ∀ i, corners K base i ≤ 5) (bounds : PrefixBounds N K t)
    (realized : RealizesContactEdges X t.edges)
    (fit : ∀ seen : ℕ, (∀ i < 12, seen.testBit i → i < t.nextVertex-K) →
      FitsFace 5 (t.nextVertex-K) (mkPar N K).wt seen (vertexWord t.edges (faceData K t)))
    {fuel : ℕ} {p : Path} {anchor : ℕ} {q : PS} (path : FacePath ⟨N,5,cap⟩ K D t fuel p)
    (sh : PathShape N K cap base.nextVertex D p fuel anchor) (r : RepresentsPath K D p anchor q)
    (inv : Inventory K D.pairs base.faces p.fresh p.state) :
    Reach (mkPar N K) q (encodeState N K t) := by
  induction path generalizing anchor q with
  | @close d p s h3 edge face =>
    have hs : RealizesContactEdges X s.edges := (finishFace_edges face) ▸ realized
    have allocated : ∀ i < 12, (seenMask K p.word).testBit i → i < t.nextVertex-K := by
      intro i _ hi
      rw [seenMask_testBit] at hi
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hi)
      rw [finishFace_result face]
      exact quotient_lt_fresh (Nat.le_trans hbase sh.fresh_ge) (sh.assigned v hv)
    exact .step (r.mem_close_of_addEdge hX hN hmax hk hbase sh h3 hpairs simple first hb inv
      edge face bounds (fit _ allocated) hs) (.refl _)
  | @old d p s v i index label unseen edge rest ih =>
    obtain ⟨hl, hh⟩ := later_position index
    have hr := realized.of_subset rest.edges_prefix.subset
    have hd (j : ℕ) : degree p.state j ≤ 5 :=
      Nat.le_trans (degree_le_of_edges_prefix ((addEdge_edges_prefix edge).trans rest.edges_prefix) j)
        (bounds.degree_le j)
    obtain ⟨q', hq, rep⟩ := r.oldStep hX hN hmax hk hcap hbase sh hpairs simple hb
      hl hh label unseen edge inv hd (inv.corners_lt hc) hr
    have last := sh.assigned _ (List.mem_of_getLast? sh.last)
    have here := Nat.lt_of_lt_of_le (hb _ (List.mem_of_getElem? label)) sh.fresh_ge
    exact .step hq (ih (sh.visitOld hl hh label hb unseen s) rep
      (inv.addEdge (Nat.le_trans hbase sh.fresh_ge) (Nat.le_refl _) last here edge))
  | @fresh d p s available edge rest ih =>
    have hd (j : Fin 12) : degree p.state j < 16 :=
      Nat.lt_of_le_of_lt (degree_le_of_edges_prefix
        ((addEdge_edges_prefix edge).trans rest.edges_prefix) j)
        (Nat.lt_of_le_of_lt (bounds.degree_le j) (by decide))
    have hl := sh.assigned _ (List.mem_of_getLast? sh.last)
    have hhi := sh.fresh_le
    have hlo := sh.fresh_ge
    have hKmax : K ≤ 12 := by omega
    have mem := r.mem_fresh_of_addEdge sh hmax (by omega : N ≠ 5) hcap hbase hpairs hb hd
      (inv.corners_lt hc) available edge
    have rep := r.visitFresh sh hmax hKmax hbase hpairs hb available edge
    exact .step mem (ih (sh.visitFresh hbase available s) rep
      (inv.addEdge (Nat.le_trans hbase sh.fresh_ge) (Nat.le_succ _)
        (Nat.lt_trans hl (Nat.lt_succ_self _)) (Nat.lt_succ_self _) edge))

end LinePackings.Census.PackedDiskBridge
