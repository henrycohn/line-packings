module

public import LinePackings.Census.PackedDiskBridge.BoundaryEdges
public import LinePackings.Census.PackedDiskBridge.CloseContact
public import LinePackings.Census.PackedDiskBridge.FinishFace
public import LinePackings.Census.PackedDiskBridge.PathInventory

/-! # The final edge of a raw face takes one packed step

A stored boundary edge can close only at the final boundary position with
no intervening fresh vertex. Every other successful closing edge is a new
contact. In both cases the packed search restarts at the exact raw successor.
-/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

private theorem closing_boundary_iff {N K cap base fuel anchor : Nat} {D : Disk} {p : Path}
    (sh : PathShape N K cap base D p fuel anchor) (h3 : 3 ≤ p.word.length)
    (hpairs : D.pairs = boundaryEdges D.boundary) (simple : D.boundary.Nodup)
    (first : D.boundary.head? = some D.first) (hb : ∀ v ∈ D.boundary, v < base) :
    orderedPair p.last D.first ∈ D.pairs ↔ anchor + 1 = p.word.length ∧ p.lastOld + 1 = D.boundary.length := by
  rw [hpairs]
  have ha := sh.anchor_lt
  have hi := sh.index_lt
  by_cases old : anchor + 1 = p.word.length
  · have pos : 1 < p.lastOld := by
      have := sh.first_visit
      have := sh.index_pos
      omega
    have last : p.last = D.boundary[p.lastOld] :=
      Option.some.inj ((sh.at_old old).symm.trans (List.getElem?_eq_getElem hi))
    have first' : D.boundary[0]'(by omega) = D.first := by
      obtain ⟨xs, h⟩ := List.head?_eq_some_iff.mp first
      simp only [h, List.getElem_cons_zero]
    rw [last, ← first', closing_boundaryEdge_iff simple pos hi]
    simp only [old, true_and]
  · have hn := sh.at_fresh (by omega)
    have off := not_boundaryEdge_of_fresh (b := D.first)
      (fun h : p.last ∈ D.boundary => (Nat.not_lt_of_ge hn) (hb _ h))
    simp only [old, false_and, iff_false]
    exact off

private theorem new_queue {N K cap base fuel anchor : Nat} {D : Disk} {p : Path} {q : PS}
    {s t : RawState} (sh : PathShape N K cap base D p fuel anchor)
    (r : RepresentsPath K D p anchor q) (hword : q.path &&& 31 = D.first)
    (hB : ∀ v ∈ D.boundary, v < 32) (first : D.boundary.head? = some D.first)
    (hfinish : finishFace ⟨N,5,cap⟩ K s D.boundary D.remaining D.first p.word p.positions p.fresh = some t) :
    revApp (consGap (gap q.B q.H q.lo q.L (q.path &&& 31) q.fr q.frH q.frn) q.kr) q.rest =
      t.regions.map region := by
  rw [r.boundary, r.markers, r.position, r.boundaryLength, hword, r.freshWord, r.freshMarkers,
    r.freshLength, r.gaps, r.pending, finishFace_result hfinish]
  simpa only [List.length_reverse] using revApp_close_gapQueue D.boundary p.word D.remaining
    sh.latest sh.visits (Nat.le_of_lt sh.index_lt) hB first

theorem RepresentsPath.mem_close_of_addEdge {N K cap base fuel anchor : Nat} {D : Disk}
    {p : Path} {q : PS} {s t : RawState} {faces : List (List Nat)} {X : Configuration 3 N}
    (hX : IsLinePacking X) (hN : 8 ≤ N) (hmax : N ≤ 12) (hK : 3 ≤ K) (hcut : 2*K ≤ base)
    (sh : PathShape N K cap base D p fuel anchor) (r : RepresentsPath K D p anchor q)
    (h3 : 3 ≤ p.word.length) (hpairs : D.pairs = boundaryEdges D.boundary) (simple : D.boundary.Nodup)
    (first : D.boundary.head? = some D.first) (hb : ∀ v ∈ D.boundary, v < base)
    (inv : Inventory K D.pairs faces p.fresh p.state)
    (hclose : addEdge ⟨N,5,cap⟩ K D.pairs p.state p.last D.first = some s)
    (hfinish : finishFace ⟨N,5,cap⟩ K s D.boundary D.remaining D.first p.word p.positions p.fresh = some t)
    (bounds : PrefixBounds N K t)
    (hfit : FitsFace 5 (t.nextVertex-K) (mkPar N K).wt (seenMask K p.word)
      (vertexWord t.edges (faceData K t))) (hr : RealizesContactEdges X s.edges) :
    encodeState N K t ∈ kidsX (mkPar N K) q := by
  have base_le := sh.fresh_ge
  have fresh_le := sh.fresh_le
  have kmax : K ≤ 12 := by omega
  have rend := r.boundaryLength
  have pos := sh.index_lt
  have ac := sh.anchor_lt
  have length : 3 ≤ q.plen := r.pathLength ▸ h3
  have isBoundary := closing_boundary_iff sh h3 hpairs simple first hb
  have fn : q.frn = p.word.length - (anchor+1) := r.freshLength.trans (List.length_drop ..)
  have hf : D.first < 24 := by have := hb D.first (List.mem_of_head? first); omega
  have hb32 (v : Nat) (h : v ∈ D.boundary) : v < 32 := by have := hb v h; omega
  obtain ⟨suffix, word⟩ := List.head?_eq_some_iff.mp sh.head
  have pw := r.toPathEncoding
  rw [word] at pw
  have headWord : q.path &&& 31 = D.first := by
    rw [pw.pathWord]
    change (D.first + 32 * packWord suffix) &&& (2^5-1) = D.first
    rw [Nat.and_two_pow_sub_one_eq_mod]
    change (D.first + 32 * packWord suffix) % 32 = D.first
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨endLabel, endSheet⟩ := pw.closingLabel (N := N) hK kmax hf
  have finishResult := finishFace_result hfinish
  rcases addEdge_cases inv.stored hclose with ⟨on, rfl⟩ | ⟨off, add⟩
  · obtain ⟨noFresh, last⟩ := isBoundary.mp on
    apply mem_kidsX_of_close_existing _ _ _ length (by omega) (by rw [r.position, rend, last])
    have queue : revApp q.kr q.rest = t.regions.map region := by
      rw [r.gaps, r.pending, ← gapQueue_consecutive D.boundary p.word sh.latest sh.visits
        (v := D.first) noFresh last.symm, revApp_gapQueue, finishResult]
    unfold closeExisting
    rw [r.positive, r.negative, r.counts,
      finish_eq_cons hN hmax hcut sh r h3 rfl hfinish bounds hfit q.kr queue []]
    exact List.mem_cons_self
  · let u : Fin N := ⟨quotient K p.last, by
      have hh := quotient_lt_fresh (hcut.trans base_le) (sh.assigned p.last (List.mem_of_getLast? sh.last))
      omega⟩
    let v : Fin N := ⟨quotient K D.first, by
      have hh := quotient_lt_fresh (hcut.trans base_le) (sh.assigned D.first (List.mem_of_head? sh.head))
      omega⟩
    have hu : q.u = u.val := r.vertex
    have hu12 : q.u < 12 := hu ▸ u.isLt.trans_le hmax
    have hv12 : v.val < 12 := v.isLt.trans_le hmax
    have hse : s.edges = p.state.edges ++ [signedEdge u.val v.val ((Census.sheet K p.last).xor (Census.sheet K D.first))] := by
      rw [add.result]
    have hsf : s.faces = p.state.faces := by rw [add.result]
    have te : p.state.edges <+: t.edges := by
      rw [finishResult, hse]
      exact List.prefix_append ..
    have hd (i : Fin 12) : degree p.state i < 16 :=
      (Nat.le_trans (degree_le_of_edges_prefix te i) (bounds.degree_le i)).trans_lt (by decide)
    have hc (i : Fin 12) : corners K p.state i < 16 := by
      have more : corners K p.state i ≤ corners K t i := by
        simp only [finishResult, corners, hsf, List.flatMap_append, List.count_append, Nat.le_add_right]
      exact (Nat.le_trans more (bounds.corners_le i)).trans_lt (by decide)
    have dg (i : Nat) (hi : i < 12) : field 4 q.V i = degree p.state i := by
      rw [r.counts]
      exact (vertexWord_faceData_fields K p.state ⟨i,hi⟩ hd hc).1
    have hD := packedDegree_five N K hN
    apply mem_kidsX_of_close_across _ _ _ (by omega) length
    · change (q.V >>> (16*q.u)) &&& (2^4-1) < _
      rw [Nat.and_two_pow_sub_one_eq_mod]
      change field 4 q.V q.u < _
      rw [dg _ hu12, hu, hD]
      exact add.first_degree
    · by_cases noFresh : q.frn = 0
      · right
        have same : anchor+1 = p.word.length := by omega
        have earlier : p.lastOld + 1 ≠ D.boundary.length := fun he => off (isBoundary.mpr ⟨same, he⟩)
        rw [r.position, rend]
        omega
      · exact Or.inl (Nat.pos_of_ne_zero noFresh)
    · rw [endLabel]
      apply blockedTargets_clear _ _ p.state.edges (hD ▸ (by decide : 5 ≤ 16)) hu12 hv12 r.positive r.negative
      · rw [dg _ hv12, hD]
        exact add.second_degree
      · rw [hu]
        exact add.pair_new
    · rw [endLabel, endSheet]
      change (blockedByWalk (mkPar N K) q).testBit (sheetBit (v.val, Census.sheet K D.first)) = false
      have ends (e : SignedEdge) (he : e ∈ p.state.edges) : e.first < 12 ∧ e.second < 12 := by
        obtain ⟨hl, hr⟩ := inv.vertex_lt e he
        constructor <;> omega
      rw [blockedByWalk_testBit _ _ p.state.edges ends hu12 r.positive r.negative
        (Census.sheet K p.last) (Census.sheet K D.first) r.sheet hv12, hu]
      have eqLen : (mkPar N K).r1 + 1 = K-2 := by change K-3+1 = K-2; omega
      rw [eqLen]
      exact add.no_short_path
    · let queue := consGap (gap q.B q.H q.lo q.L (q.path &&& 31) q.fr q.frH q.frn) q.kr
      have hqueue := new_queue sh r headWord hb32 first hfinish
      have listed : RealizesContactEdges X
          (p.state.edges ++ [signedEdge u.val v.val ((Census.sheet K p.last).xor (Census.sheet K D.first))]) := hse ▸ hr
      rw [closeAcross_of_realized hX hmax q p.state.edges (faceData K p.state) u v _ _ hu r.sheet
        endLabel endSheet r.positive r.negative r.counts (fun hh => add.distinct (congrArg Fin.val hh))
        add.pair_new listed []]
      have faceData_eq : faceData K s = faceData K p.state := by rw [add.result]; rfl
      rw [← hse, ← faceData_eq, finish_eq_cons hN hmax hcut sh r h3 hsf hfinish bounds hfit queue hqueue []]
      exact List.mem_cons_self

end LinePackings.Census.PackedDiskBridge
