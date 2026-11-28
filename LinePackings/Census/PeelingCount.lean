module

public import LinePackings.Census.PackedRowUpdates
public import LinePackings.Census.EightCatalogue
public import LinePackings.Census.LiftedNeighborhoods

/-! # Streaming counts for the cut-disk search

The counter caches the local tests needed during peeling. It visits each
legal extension in the same order as the literal search and passes closed
faces directly to a continuation. It retains no processed face history.
-/

@[expose] public section

namespace LinePackings.Census
namespace PeelingCount

open LiftedNeighborhoods (singleton)

structure Config where
  bounds : Bounds
  cycle : ℕ
  names : Array (ℕ × Bool)

structure State where
  regions : List (List ℕ)
  nextVertex : ℕ
  diskEdges : PackedRows.Rows
  graph : LiftedNeighborhoods
  degrees : PackedRows.Rows
  corners : PackedRows.Rows
  weights : PackedRows.Rows
  processedFaces : List (List ℕ)
  contactEdges : List SignedEdge

def config (bounds : Bounds) (cycle : ℕ) : Config :=
  ⟨bounds, cycle, ((List.range (bounds.order + cycle)).map
    (fun v => (quotient cycle v, sheet cycle v))).toArray⟩

def Config.name (c : Config) (v : ℕ) : ℕ × Bool :=
  c.names.getD v (0, false)

def row (rows : PackedRows.Rows) (i : ℕ) : ℕ :=
  rows.get i

def addToRow (rows : PackedRows.Rows) (i mask : ℕ) : PackedRows.Rows :=
  rows.orAt i mask

def insertDiskEdge (rows : PackedRows.Rows) (a b : ℕ) : PackedRows.Rows :=
  addToRow (addToRow rows a (singleton b)) b (singleton a)

def increment (rows : PackedRows.Rows) (i amount : ℕ) : PackedRows.Rows :=
  rows.addAt i amount

def recordContact (state : State) (u v : ℕ) (negative : Bool) : State :=
  { state with
    graph := state.graph.insert u v negative
    contactEdges := state.contactEdges ++ [signedEdge u v negative]
    degrees := increment (if u == v then state.degrees else increment state.degrees u 1) v 1 }

def insertContact (state : State) (a b u v : ℕ) (negative : Bool) : State :=
  recordContact { state with diskEdges := insertDiskEdge state.diskEdges a b } u v negative

def recordCorners (c : Config) (state : State) (face : List ℕ) : State :=
  let vertices := face.map (fun a => (c.name a).1)
  let weight := faceCornerWeight face.length
  { state with
    processedFaces := state.processedFaces ++ [face]
    corners := vertices.foldl (fun counts v => increment counts v 1) state.corners
    weights := vertices.eraseDups.foldl (fun weights v => increment weights v weight) state.weights }

def validRoot (bounds : Bounds) (cycle : ℕ) (raw : RawState) : Bool :=
  let validWord := fun word : List ℕ => word.all (· < raw.nextVertex)
  3 ≤ cycle && cycle ≤ bounds.order && bounds.order ≤ 12 &&
    2 * cycle ≤ raw.nextVertex && raw.nextVertex ≤ bounds.order + cycle &&
    raw.regions.all validWord && raw.faces.all validWord &&
    raw.diskEdges.all (fun e => e.1 ≤ e.2 && e.2 < raw.nextVertex) &&
    raw.edges.all (fun e => e.first ≤ e.second && e.second < raw.nextVertex - cycle)

def load (c : Config) (raw : RawState) : State :=
  let zeros := PackedRows.Rows.zeros c.bounds.order
  let state : State :=
    { regions := raw.regions
      nextVertex := raw.nextVertex
      diskEdges := raw.diskEdges.foldl (fun rows e => insertDiskEdge rows e.1 e.2)
        (PackedRows.Rows.zeros (c.bounds.order + c.cycle))
      graph := LiftedNeighborhoods.empty (2 * c.bounds.order)
      degrees := zeros
      corners := zeros
      weights := zeros
      processedFaces := []
      contactEdges := [] }
  let state := raw.edges.foldl (fun s e => recordContact s e.first e.second e.negative) state
  raw.faces.foldl (recordCorners c) state

/-- Load a bounded raw state with canonical endpoint pairs. Reachability of
an input prefix is a separate obligation. -/
def prepare (bounds : Bounds) (cycle : ℕ) (raw : RawState) : Option (Config × State) :=
  if validRoot bounds cycle raw then
    let c := config bounds cycle
    some (c, load c raw)
  else none

def addEdge (c : Config) (boundary : List (ℕ × ℕ)) (state : State) (a b : ℕ) : Option State :=
  if (row state.diskEdges a).testBit b then
    if boundary.contains (orderedPair a b) then some state else none
  else
    let (u, uSheet) := c.name a
    let (v, vSheet) := c.name b
    let negative := uSheet.xor vSheet
    let neighbors := state.graph.one.row (2 * u)
    if u == v || neighbors.testBit (2 * v) || neighbors.testBit (2 * v + 1) ||
        c.bounds.degree ≤ row state.degrees u || c.bounds.degree ≤ row state.degrees v ||
        state.graph.within (c.cycle - 2) (2 * u) (2 * v + (!negative).toNat) then none
    else some (insertContact state a b u v negative)

def frontierMask (c : Config) (regions : List (List ℕ)) : ℕ :=
  regions.foldl (fun mask region =>
    region.foldl (fun mask a => mask ||| singleton (c.name a).1) mask) 0

def finishFace (c : Config) (state : State) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (path : List ℕ)
    (positions : List (ℕ × ℕ)) (fresh : ℕ) : Option State :=
  let regions := gapDisks boundary (path ++ [first])
    (positions ++ [(path.length, boundary.length)]) ++ remaining
  let next := recordCorners c { state with regions := regions, nextVertex := fresh } path
  let frontier := frontierMask c regions
  if path.all (fun a => row next.corners (c.name a).1 ≤ c.bounds.degree) &&
      (List.range (fresh - c.cycle)).all (fun v => frontier.testBit v ||
        (3 ≤ row next.degrees v && row next.corners v == row next.degrees v))
  then some next else none

def extendPath {α : Type} (c : Config) (boundary : List ℕ) (remaining : List (List ℕ))
    (first : ℕ) (boundaryPairs : List (ℕ × ℕ))
    (visit : α → List ℕ → State → Option α) :
    ℕ → State → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → α → Option α
  | fuel, state, path, positions, last, lastOld, fresh, seen, acc =>
    let closed :=
      if 3 ≤ path.length then
        ((addEdge c boundaryPairs state last first).bind (fun next =>
            finishFace c next boundary remaining first path positions fresh)).elim (some acc)
          (visit acc path)
      else some acc
    match fuel with
    | 0 => closed
    | rest + 1 => do
      let closed ← closed
      let nextAcc ← ((List.range boundary.length).drop (lastOld + 1)).foldlM
        (fun acc index =>
          match boundary[index]? with
          | none => some acc
          | some v =>
            let u := (c.name v).1
            if seen.testBit u then some acc else
              (addEdge c boundaryPairs state last v).elim (some acc) (fun next =>
                extendPath c boundary remaining first boundaryPairs visit rest next
                  (path ++ [v]) (positions ++ [(path.length, index)]) v index fresh
                  (seen ||| singleton u) acc)) closed
      if fresh < c.bounds.order + c.cycle then
        (addEdge c boundaryPairs state last fresh).elim (some nextAcc) (fun next =>
          extendPath c boundary remaining first boundaryPairs visit rest next
            (path ++ [fresh]) positions fresh lastOld (fresh + 1)
            (seen ||| singleton (c.name fresh).1) nextAcc)
      else some nextAcc

/-- Fold every successor occurrence. A rejected branch leaves the accumulator
unchanged. Failure from the continuation or a malformed boundary propagates. -/
def foldChildren {α : Type} (c : Config) (visit : α → List ℕ → State → Option α)
    (acc : α) (state : State) : Option α :=
  match state.regions with
  | [] => some acc
  | boundary :: remaining =>
    match boundary with
    | first :: second :: _ =>
      if c.bounds.face < 3 then none else
        extendPath c boundary remaining first (boundaryEdges boundary) visit
          (c.bounds.face - 2) state [first, second] [(1, 1)] second 1 state.nextVertex
          (singleton (c.name first).1 ||| singleton (c.name second).1) acc
    | _ => none

def eligible (c : Config) (state : State) : Bool :=
  (List.range (state.nextVertex - c.cycle)).all (fun v => 10 < row state.weights v)

def count (c : Config) : ℕ → State → ℕ → Option ℕ
  | 0, state, acc => if state.regions.isEmpty then some (acc + (eligible c state).toNat) else none
  | depth + 1, state, acc =>
    if state.regions.isEmpty then some (acc + (eligible c state).toNat)
    else foldChildren c (fun acc _ next => count c depth next acc) acc state

/-- Count eligible terminal paths from a raw prefix, failing on an invalid
encoding or when the depth is exhausted at a nonterminal. -/
def countFrom (bounds : Bounds) (cycle depth : ℕ) (root : RawState) : Option ℕ := do
  let (c, state) ← prepare bounds cycle root
  count c depth state 0

end PeelingCount
end LinePackings.Census
