module

public import LinePackings.Census.PackedDiskBridge.Structure
public import LinePackings.Census.PackedDiskBridge.BoundaryBranch
public import LinePackings.Census.PackedDiskBridge.OldPositions
public import LinePackings.Census.PackedDiskBridge.ContactInsertions
import LinePackings.Census.PackedDiskBridge.RowsInitial
public import LinePackings.Census.PackedDiskBridge.BoundaryEdges

/-! # An old boundary visit preserves the representation of a face in progress

Following the next boundary edge introduces no gap. A chord from a later
position of the boundary cuts off the raw gap terminated at that position.
In both cases the new anchor is the appended vertex and the fresh run is empty.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk

noncomputable def oldTail (N K : ℕ) (q : PS) (next : RawState)
    (gaps : List ℕ) (i v : ℕ) : PS :=
  tailKid (mkPar N K) (edgeMask false next.edges) (edgeMask true next.edges)
    (vertexWord next.edges (faceData K next)) q.B q.H q.L q.rest q.path q.plen gaps
    q.nx q.seen q.seenN q.faces v i (quotient K v) (Census.sheet K v).toNat

noncomputable def chordChild (N K : ℕ) (q : PS) (next : RawState) (i v : ℕ) : PS :=
  oldTail N K q next (consGap (gap q.B q.H q.lo i v q.fr q.frH q.frn) q.kr) i v

theorem RepresentsPath.tailKid {N K anchor i v : ℕ} {D : Disk} {p : Path} {q : PS}
    (r : RepresentsPath K D p anchor q) (hword : ∀ u ∈ p.word, u < 32)
    {next : RawState} (hf : next.faces = p.state.faces) {gaps : List ℕ}
    (hg : gaps = gapQueue D.boundary (p.word ++ [v]) (p.positions ++ [(p.word.length,i)])) :
    RepresentsPath K D (p.visitOld K i v next) p.word.length (oldTail N K q next gaps i v) := by
  have hd : (p.word ++ [v]).drop (p.word.length+1) = [] := by simp
  refine ⟨?_, rfl, rfl, rfl, r.boundary, r.markers, r.boundaryLength, r.pending,
    rfl, rfl, rfl, hg, r.fresh, ?_⟩
  · simpa only [Path.visitOld, hd, oldTail] using r.toPathEncoding.tailKid (N := N) hword
      (edgeMask false next.edges) (edgeMask true next.edges) (vertexWord next.edges (faceData K next))
      gaps v i (Census.sheet K v).toNat
  · change q.faces = next.faces.reverse.map packFace
    rw [hf, r.faces]

private theorem label_of_visit {D : Disk} {K anchor i v : ℕ} {p : Path} {q : PS}
    (r : RepresentsPath K D p anchor q) (hB : ∀ u ∈ D.boundary, u < 32)
    (hv : D.boundary[i]? = some v) : ((q.B >>> (5*i)) &&& 31) = v := by
  rw [r.boundary, packWord_digit _ hB, List.getD_eq_getElem?_getD, hv]
  rfl

private theorem table_label {N K v : ℕ} (hk : 3 ≤ K) (hK : K ≤ 12) (hv : v < 24) :
    (((mkPar N K).qt >>> (5*v)) &&& 31) = quotient K v ∧
      (((mkPar N K).sh >>> v) &&& 1) = (Census.sheet K v).toNat := by
  obtain ⟨hq, hs⟩ := mkPar_label N hk hK hv
  refine ⟨hq, ?_⟩
  rw [← hs]
  change (((mkPar N K).sh >>> v) &&& (2^1-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

theorem RepresentsPath.visitBoundary {N K cap baseFresh fuel anchor i v : ℕ}
    {D : Disk} {p : Path} {q : PS} (r : RepresentsPath K D p anchor q)
    (sh : PathShape N K cap baseFresh D p fuel anchor) (hk : 3 ≤ K) (hK : K ≤ 12)
    (hB : ∀ u ∈ D.boundary, u < 24) (hword : ∀ u ∈ p.word, u < 32)
    (hv : D.boundary[i]? = some v) (hi : i = p.lastOld+1) (ha : anchor+1 = p.word.length) :
    RepresentsPath K D (p.visitOld K i v p.state) p.word.length (boundaryChild (mkPar N K) q) := by
  have hnext : nextLabel q = v := by
    rw [nextLabel, r.position, ← hi]
    exact label_of_visit r (fun u hu => (hB u hu).trans (by decide)) hv
  obtain ⟨hq, hs⟩ := table_label (N := N) hk hK (hB _ (List.mem_of_getElem? hv))
  have hg := gapQueue_consecutive D.boundary p.word (v := v) sh.latest sh.visits ha hi
  have h := r.tailKid (N := N) hword (next := p.state) rfl (r.gaps.trans hg.symm)
  simpa only [boundaryChild, hnext, hq, hs, r.position, ← hi, oldTail, r.positive,
    r.negative, r.counts] using h

theorem RepresentsPath.visitChord {N K cap baseFresh fuel anchor i v : ℕ}
    {D : Disk} {p : Path} {q : PS} (r : RepresentsPath K D p anchor q)
    (sh : PathShape N K cap baseFresh D p fuel anchor)
    (hi : p.lastOld < i) (hi' : i < D.boundary.length) (hv : D.boundary[i]? = some v)
    (hB : ∀ u ∈ D.boundary, u < 32) (hword : ∀ u ∈ p.word, u < 32)
    {next : RawState} (hf : next.faces = p.state.faces) :
    RepresentsPath K D (p.visitOld K i v next) p.word.length (chordChild N K q next i v) := by
  apply r.tailKid hword hf
  rw [r.boundary, r.markers, r.position, r.freshWord, r.freshMarkers, r.freshLength, r.gaps]
  have he : (D.boundary ++ D.boundary.take 1)[i]? = some v := (List.getElem?_append_left hi').trans hv
  simpa only [List.length_reverse] using consGap_eq_gapQueue D.boundary p.word sh.latest sh.visits
    i v (by omega) hi.le hi'.le hB he

theorem RepresentsPath.chord_mem_oldAt {N K cap anchor i v : ℕ}
    {D : Disk} {p : Path} {q : PS} (r : RepresentsPath K D p anchor q)
    (hk : 3 ≤ K) (hK : K ≤ 12) (hN : N ≤ 12)
    (hB : ∀ u ∈ D.boundary, u < 24) (hv : D.boundary[i]? = some v)
    (hu : quotient K p.last < N) (hw : quotient K v < N)
    {next : RawState} (hnew : NewDiskEdge ⟨N,5,cap⟩ K p.state p.last v next)
    {X : Configuration 3 N} (hX : IsLinePacking X) (hr : RealizesContactEdges X next.edges) :
    chordChild N K q next i v ∈ oldAt (mkPar N K) q i [] := by
  obtain ⟨hq, hs⟩ := table_label (N := N) hk hK (hB _ (List.mem_of_getElem? hv))
  have hlabel := label_of_visit r (fun u hu => (hB u hu).trans (by decide)) hv
  have he : next.edges = p.state.edges ++ [signedEdge (quotient K p.last) (quotient K v)
      ((Census.sheet K p.last).xor (Census.sheet K v))] := congrArg RawState.edges hnew.result
  have hf : faceData K next = faceData K p.state := by rw [hnew.result]; rfl
  let u : Fin N := ⟨_,hu⟩
  let w : Fin N := ⟨_,hw⟩
  have hreal : RealizesContactEdges X
      (p.state.edges ++ [signedEdge u w ((Census.sheet K p.last).xor (Census.sheet K v))]) := by
    simpa only [he,u,w] using hr
  have move := candKid2_of_realized hX hN K q p.state.edges (faceData K p.state)
    u w (Census.sheet K p.last) (Census.sheet K v) (fun e => hnew.distinct (congrArg Fin.val e))
    hnew.pair_new hreal [] i v
  unfold oldAt
  rw [hlabel]
  unfold candKid
  change chordChild N K q next i v ∈ candKid2 (mkPar N K) q.P q.M q.V q.B q.H q.L
    q.rest q.path q.plen q.u q.sa q.lo q.fr q.frH q.frn q.kr q.nx q.seen q.seenN q.faces [] i v
    (((mkPar N K).qt >>> (5*v)) &&& 31) (((mkPar N K).sh >>> v) &&& 1)
  rw [hq, hs, r.positive, r.negative, r.counts, r.vertex, r.sheet]
  dsimp only at move
  rw [move]
  simp only [chordChild, oldTail, hf, he, u, w, List.mem_cons_self]

end LinePackings.Census.PackedDiskBridge
