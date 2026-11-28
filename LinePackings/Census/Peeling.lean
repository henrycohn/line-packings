module

public import LinePackings.Geometry.FiniteSearch
public import Mathlib.Data.List.Basic

/-!
# The unweighted cut-disk recursion

These are raw finite encodings and the literal face-peeling operations.
`none` reports a malformed expansion; ordinary necessary pruning removes an
individual proposed face. No assertion about geometric coverage is built
into the state type. The five-line bounds do not use corner weights or the
additional eleven-line common-neighbor filter.
-/

@[expose] public section

namespace LinePackings.Census

structure Bounds where
  order : ℕ
  degree : ℕ
  face : ℕ
  deriving DecidableEq, Repr

structure SignedEdge where
  first : ℕ
  second : ℕ
  negative : Bool
  deriving DecidableEq, Repr

structure RawState where
  regions : List (List ℕ)
  nextVertex : ℕ
  faces : List (List ℕ)
  diskEdges : List (ℕ × ℕ)
  edges : List SignedEdge
  deriving DecidableEq, Repr

def quotient (cycle vertex : ℕ) : ℕ :=
  if vertex < cycle then vertex else vertex - cycle

def sheet (cycle vertex : ℕ) : Bool :=
  decide (cycle ≤ vertex ∧ vertex < 2 * cycle)

def orderedPair (a b : ℕ) : ℕ × ℕ := (min a b, max a b)

def signedEdge (a b : ℕ) (negative : Bool) : SignedEdge :=
  ⟨min a b, max a b, negative⟩

def boundaryEdges (boundary : List ℕ) : List (ℕ × ℕ) :=
  (boundary.zip (boundary.drop 1 ++ boundary.take 1)).map
    (fun edge => orderedPair edge.1 edge.2)

def initial (cycle : ℕ) : RawState :=
  { regions := [List.range (2 * cycle)]
    nextVertex := 2 * cycle
    faces := []
    diskEdges := boundaryEdges (List.range (2 * cycle))
    edges := (List.range cycle).map (fun i =>
      signedEdge i ((i + 1) % cycle) (decide ((i + 1) % cycle = 0))) }

def degree (state : RawState) (v : ℕ) : ℕ :=
  state.edges.countP (fun e => e.first == v || e.second == v)

def corners (cycle : ℕ) (state : RawState) (v : ℕ) : ℕ :=
  (state.faces.flatMap (fun face => face.map (quotient cycle))).count v

def liftNeighbors (edges : List SignedEdge) (v : ℕ × Bool) : List (ℕ × Bool) :=
  edges.flatMap (fun e =>
    (if e.first == v.1 then [(e.second, v.2.xor e.negative)] else []) ++
    (if e.second == v.1 then [(e.first, v.2.xor e.negative)] else []))

/-- Bounded walks include length zero, as in the short-opposite-path test. -/
def pathWithin (edges : List SignedEdge) : ℕ → (ℕ × Bool) → (ℕ × Bool) → Bool
  | 0, u, v => u == v
  | length + 1, u, v =>
      u == v || (liftNeighbors edges u).any (fun w => pathWithin edges length w v)

def addEdge (bounds : Bounds) (cycle : ℕ) (boundary : List (ℕ × ℕ))
    (state : RawState) (a b : ℕ) : Option RawState :=
  let edge := orderedPair a b
  if state.diskEdges.contains edge then
    if boundary.contains edge then some state else none
  else
    let u := quotient cycle a
    let v := quotient cycle b
    let negative := (sheet cycle a).xor (sheet cycle b)
    if u == v || state.edges.any (fun e =>
        orderedPair e.first e.second == orderedPair u v) ||
        bounds.degree ≤ degree state u || bounds.degree ≤ degree state v ||
        pathWithin state.edges (cycle - 2) (u, false) (v, !negative) then none
    else some { state with
      diskEdges := state.diskEdges ++ [edge]
      edges := state.edges ++ [signedEdge u v negative] }

def gapDisks (boundary closedPath : List ℕ) (positions : List (ℕ × ℕ)) :
    List (List ℕ) :=
  let extended := boundary ++ boundary.take 1
  ((positions.zip (positions.drop 1)).map (fun ends =>
    let left := ends.1
    let right := ends.2
    let arc := (extended.drop left.2).take (right.2 - left.2 + 1)
    let fresh := (closedPath.drop (left.1 + 1)).take (right.1 - left.1 - 1)
    arc ++ fresh.reverse)).filter (fun gap => 2 < gap.length)

def finishFace (bounds : Bounds) (cycle : ℕ) (state : RawState)
    (boundary : List ℕ) (remaining : List (List ℕ)) (first : ℕ)
    (path : List ℕ) (positions : List (ℕ × ℕ)) (fresh : ℕ) : Option RawState :=
  let regions := gapDisks boundary (path ++ [first])
    (positions ++ [(path.length, boundary.length)]) ++ remaining
  let next := { state with
    regions := regions
    nextVertex := fresh
    faces := state.faces ++ [path] }
  let frontier := regions.flatMap (fun face => face.map (quotient cycle))
  if (path.map (quotient cycle)).all (fun v => corners cycle next v ≤ bounds.degree) &&
      (List.range (fresh - cycle)).all (fun v =>
        frontier.contains v || (3 ≤ degree next v && corners cycle next v == degree next v))
    then some next else none

def extendPath (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (boundaryPairs : List (ℕ × ℕ)) :
    ℕ → RawState → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → List ℕ → List RawState
  | fuel, state, path, positions, last, lastOld, fresh, seen =>
    let closed := if 3 ≤ path.length then
      ((addEdge bounds cycle boundaryPairs state last first).bind (fun next =>
        finishFace bounds cycle next boundary remaining first path positions fresh)).toList
      else []
    match fuel with
    | 0 => closed
    | rest + 1 =>
      let oldBranches := ((List.range boundary.length).drop (lastOld + 1)).flatMap
        (fun index => match boundary[index]? with
          | none => []
          | some v =>
            if seen.contains (quotient cycle v) then []
            else ((addEdge bounds cycle boundaryPairs state last v).toList).flatMap (fun next =>
              extendPath bounds cycle boundary remaining first boundaryPairs rest next
                (path ++ [v]) (positions ++ [(path.length, index)]) v index fresh
                (seen ++ [quotient cycle v])))
      let freshBranch := if fresh < bounds.order + cycle then
        ((addEdge bounds cycle boundaryPairs state last fresh).toList).flatMap (fun next =>
          extendPath bounds cycle boundary remaining first boundaryPairs rest next
            (path ++ [fresh]) positions fresh lastOld (fresh + 1)
            (seen ++ [quotient cycle fresh]))
        else []
      closed ++ oldBranches ++ freshBranch

/-- Expand the first unfilled disk, failing on a boundary with fewer than two vertices. -/
def children (bounds : Bounds) (cycle : ℕ) (state : RawState) : Option (List RawState) :=
  match state.regions with
  | [] => some []
  | boundary :: remaining =>
    match boundary with
    | first :: second :: _ =>
      if bounds.face < 3 then none else
      some (extendPath bounds cycle boundary remaining first (boundaryEdges boundary)
        (bounds.face - 2) state [first, second] [(1, 1)] second 1 state.nextVertex
        [quotient cycle first, quotient cycle second])
    | _ => none

def terminal (state : RawState) : Bool := state.regions.isEmpty

def fiveBounds : Bounds := ⟨5, 4, 5⟩

end LinePackings.Census
