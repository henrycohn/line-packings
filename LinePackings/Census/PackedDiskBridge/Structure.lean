module

public import LinePackings.Census.PackedDiskBridge.PathShape
public import LinePackings.Census.PackedDiskBridge.GapQueue
public import LinePackings.Census.PackedDiskBridge.RowsUpdate
public import LinePackings.Census.PackedDiskBridge.Replay

/-! # The same intermediate disk in the two census representations

At a face boundary the packed state can be reconstructed from the pending
region words, processed faces and signed edges. During a face, its most
recent old visit also determines the queue of completed gaps and the
reversed segment of fresh labels.
-/

@[expose] public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk (PS)

noncomputable def encodeState (N K : ℕ) (s : RawState) : PS :=
  PackedDisk.start (PackedDisk.mkPar N K) (edgeMask false s.edges) (edgeMask true s.edges)
    (vertexWord s.edges (faceData K s)) (s.regions.map region) s.nextVertex (s.faces.reverse.map packFace)

structure RepresentsPath (K : ℕ) (D : Disk) (p : Path) (anchor : ℕ) (q : PS) : Prop
    extends PathEncoding K q p.word (p.word.drop (anchor+1)) where
  positive : q.P = edgeMask false p.state.edges
  negative : q.M = edgeMask true p.state.edges
  counts : q.V = vertexWord p.state.edges (faceData K p.state)
  boundary : q.B = packWord D.boundary
  markers : q.H = PackedDiskBridge.markers D.boundary
  boundaryLength : q.L = D.boundary.length
  pending : q.rest = D.remaining.map region
  vertex : q.u = quotient K p.last
  sheet : q.sa = (Census.sheet K p.last).toNat
  position : q.lo = p.lastOld
  gaps : q.kr = gapQueue D.boundary p.word p.positions
  fresh : q.nx = p.fresh
  faces : q.faces = p.state.faces.reverse.map packFace

theorem encodeState_terminal {N K : ℕ} {s : RawState} (ht : terminal s = true)
    (hw : ∀ w ∈ s.faces, w.length < 32 ∧ ∀ v ∈ w, v < 32) : SameLeaf s (encodeState N K s) := by
  have hregions : s.regions = [] := List.isEmpty_iff.mp ht
  simp only [encodeState, hregions, List.map_nil, PackedDisk.start]
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left (g := id) (fun f hf =>
    readFace_packFace f (hw f hf).1 (hw f hf).2)).trans (List.map_id _)

end LinePackings.Census.PackedDiskBridge
