module

public import LinePackings.Census.PackedDiskBridge.Structure
public import LinePackings.Census.PackedDiskBridge.StartEncoding
public import LinePackings.Census.PackedDiskBridge.BoundaryEdges

/-! # Initial and fresh steps for the complete disk cursor

Opening a nonempty disk initializes all twenty packed fields. For a fresh
vertex, a successful raw insertion has to be a new edge: its endpoint
cannot be on the existing boundary. The accepted raw degree and duplicate
tests therefore apply directly to the packed child.
-/

public section

namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

theorem shifted_bit_value (w i : ℕ) : ((w >>> i) &&& 1) = (w.testBit i).toNat := by
  change ((w >>> i) &&& (2^1-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.toNat_testBit]

theorem RepresentsPath.at_start {N K a b : ℕ} {s : RawState} {tail : List ℕ} {pending : List (List ℕ)}
    (hk : 3 ≤ K) (hK : K ≤ 12) (hreg : s.regions = (a::b::tail)::pending)
    (hn : (a::b::tail).length ≤ 24) (hv : ∀ v ∈ a::b::tail, v < 24) :
    RepresentsPath K ⟨a::b::tail,pending,a,boundaryEdges (a::b::tail)⟩
      (startPath K s a b) 1 (encodeState N K s) := by
  let f := a::b::tail
  have labels v (h : v ∈ f) : v < 32 := Nat.lt_trans (hv v h) (by decide)
  obtain ⟨len,word,marks⟩ := region_fields f hn labels
  have lastLabel : (region f >>> 10) &&& 31 = b := region_label f hn labels 1 (by decide)
  have sheetBit := (mkPar_label N hk hK (hv _ (List.mem_cons_of_mem a List.mem_cons_self))).2
  unfold encodeState
  rw [hreg,List.map_cons,start_region_eq hk hK hn hv]
  refine ⟨PathEncoding.startR hn labels _ _ _ _ _ _,rfl,rfl,rfl,word,marks,len,rfl,rfl,?_,
    rfl,rfl,rfl,rfl⟩
  change ((mkPar N K).sh >>> ((region f >>> 10) &&& 31)) &&& 1 = _
  rw [lastLabel, shifted_bit_value, sheetBit]
  rfl

private theorem pair_not_on_boundary {word : List ℕ} {a fresh : ℕ}
    (hb : ∀ v ∈ word, v < fresh) : orderedPair a fresh ∉ boundaryEdges word :=
  fun hm => Nat.lt_irrefl fresh (hb _ (endpoints_mem_of_boundaryEdge hm).2)

/-- A successful off-boundary edge must pass all new-edge tests. -/
theorem inserted_of_not_boundary {b : Bounds} {K a v : ℕ} {s t : RawState} {pairs : List (ℕ × ℕ)}
    (off : orderedPair a v ∉ pairs) (edge : addEdge b K pairs s a v = some t) :
    NewDiskEdge b K s a v t :=
  (addEdge_reuse_or_insert edge).resolve_left (fun old => off old.1)

theorem RepresentsPath.visitFresh {N K cap base fuel anchor : ℕ} {D : Disk} {p : Path} {q : PS}
    (h : RepresentsPath K D p anchor q) (shape : PathShape N K cap base D p (fuel+1) anchor)
    (hN : N ≤ 12) (hK : K ≤ 12) (hbase : 2*K ≤ base)
    (hpairs : D.pairs = boundaryEdges D.boundary) (hb : ∀ v ∈ D.boundary, v < base)
    (available : p.fresh < N+K) {t : RawState}
    (edge : addEdge ⟨N,5,cap⟩ K D.pairs p.state p.last p.fresh = some t) :
    RepresentsPath K D (p.visitFresh K t) anchor (freshChild (mkPar N K) q) := by
  have hlow : 2*K ≤ p.fresh := Nat.le_trans hbase shape.fresh_ge
  have last := shape.assigned _ (List.mem_of_getLast? shape.last)
  have hlast := quotient_lt_fresh hlow last
  have hf : quotient K p.fresh = p.fresh-K := by rw [quotient,ite_eq_right (by omega)]
  have sf : Census.sheet K p.fresh = false := by simp [Census.sheet]; omega
  have hkPar : (mkPar N K).K = K := rfl
  have off : orderedPair p.last p.fresh ∉ D.pairs := hpairs ▸
    pair_not_on_boundary (fun v hv => Nat.lt_of_lt_of_le (hb v hv) shape.fresh_ge)
  have newEdge := inserted_of_not_boundary off edge
  have ht := newEdge.result
  have host : t.faces = p.state.faces := by rw [ht]
  have hdata : faceData K t = faceData K p.state := by
    funext i
    simp only [faceData,corners,cornerWeight,host]
  have hE : t.edges = p.state.edges ++ [signedEdge q.u (q.nx-K) (Census.sheet K p.last)] := by
    rw [h.vertex,h.fresh]
    simpa only [hf,sf,Bool.xor_false] using congrArg RawState.edges ht
  obtain ⟨P,M,V⟩ := freshChild_words (mkPar N K) q p.state.edges (faceData K p.state) (Census.sheet K p.last)
    h.positive h.negative h.counts h.sheet (by simpa only [hkPar,h.vertex,h.fresh] using hlast)
    (by change q.nx-K < 12; rw [h.fresh]; omega)
    (fun e he => by simpa only [hkPar,h.vertex,h.fresh,hf] using newEdge.pair_new e he)
  simp only [hkPar] at P M V
  have paths := PathEncoding.freshChild (p := mkPar N K) h.toPathEncoding
    (fun v hv => by have := shape.assigned v hv; omega)
    (by change 2*K ≤ q.nx; rwa [h.fresh]) (by rw [h.fresh]; omega)
  refine ⟨?_,?_,?_,?_,h.boundary,h.markers,h.boundaryLength,h.pending,?_,?_,h.position,?_,?_,?_⟩
  · have drop : (p.word ++ [p.fresh]).drop (anchor+1) = p.word.drop (anchor+1) ++ [p.fresh] :=
      List.drop_append_of_le_length (by have := shape.anchor_lt; omega)
    simpa only [Path.visitFresh,hkPar,h.fresh,drop] using paths
  · change (freshChild _ q).P = edgeMask false t.edges
    rwa [hE]
  · change (freshChild _ q).M = edgeMask true t.edges
    rwa [hE]
  · change (freshChild _ q).V = vertexWord t.edges (faceData K t)
    rwa [hE,hdata]
  · change q.nx-K = quotient K p.fresh
    rw [h.fresh,hf]
  · change 0 = (Census.sheet K p.fresh).toNat
    rw [sf]
    rfl
  · change q.kr = gapQueue D.boundary (p.word++[p.fresh]) p.positions
    rw [gapQueue_append_path _ _ _ _ shape.visits,h.gaps]
  · change q.nx+1 = p.fresh+1
    rw [h.fresh]
  · change q.faces = t.faces.reverse.map packFace
    rw [host,h.faces]

/-- The raw fresh branch also occurs in the packed successor list. The
old endpoint's remaining degree comes from successful raw insertion, and
its two four-bit counts come from the encoded face prefix. -/
theorem RepresentsPath.mem_fresh_of_addEdge {N K cap base fuel anchor : ℕ} {D : Disk} {p : Path} {q : PS}
    (h : RepresentsPath K D p anchor q) (shape : PathShape N K cap base D p (fuel+1) anchor)
    (hN : N ≤ 12) (hn5 : N ≠ 5) (hcap : cap ≤ 8) (hbase : 2*K ≤ base)
    (hpairs : D.pairs = boundaryEdges D.boundary) (hb : ∀ v ∈ D.boundary, v < base)
    (hd : ∀ i : Fin 12, degree p.state i < 16) (hc : ∀ i : Fin 12, corners K p.state i < 16)
    (available : p.fresh < N+K) {t : RawState}
    (edge : addEdge ⟨N,5,cap⟩ K D.pairs p.state p.last p.fresh = some t) :
    freshChild (mkPar N K) q ∈ kidsX (mkPar N K) q := by
  have off : orderedPair p.last p.fresh ∉ D.pairs := hpairs ▸
    pair_not_on_boundary (fun v hv => Nat.lt_of_lt_of_le (hb v hv) shape.fresh_ge)
  have deg := (inserted_of_not_boundary off edge).first_degree
  have last := shape.assigned _ (List.mem_of_getLast? shape.last)
  have proj := quotient_lt_fresh (Nat.le_trans hbase shape.fresh_ge) last
  have hu : q.u < 12 := by rw [h.vertex]; omega
  have read : ((q.V >>> (16*q.u)) &&& 15) = degree p.state q.u := by
    rw [h.counts, show (15:ℕ) = 2^4-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact (vertexWord_faceData_fields K p.state ⟨q.u,hu⟩ hd hc).1
  have hb5 : Nat.beq N 5 = false := beq_eq_false_iff_ne.mpr hn5
  apply freshChild_mem_kidsX
  · rw [h.boundaryLength]
    have := shape.index_lt
    omega
  · rw [read,h.vertex]
    simpa only [mkPar,hb5] using deg
  · rw [h.pathLength]
    have len : p.word.length < 8 := by have := shape.fuel_eq; omega
    simpa only [mkPar,hb5] using len
  · change q.nx < N+K
    rwa [h.fresh]

end LinePackings.Census.PackedDiskBridge
