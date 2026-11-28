module

public import Mathlib.Data.List.Basic

/-! # Closed neighborhoods in the lifted contact graph -/

@[expose] public section

namespace LinePackings.Census

/-- An array of equal-width bit rows packed consecutively into a natural number. -/
structure MaskRows where
  width : ℕ
  bits : ℕ

namespace MaskRows

def row (rows : MaskRows) (i : ℕ) : ℕ :=
  (rows.bits >>> (rows.width * i)) % (1 <<< rows.width)

def addToRow (rows : MaskRows) (i mask : ℕ) : MaskRows :=
  { rows with bits := rows.bits ||| ((mask % (1 <<< rows.width)) <<< (rows.width * i)) }

end MaskRows

/-- Row `i` stores the vertices at distance at most one or two from lift `i`.
The two lifts of projective vertex `v` have indices `2 * v` and `2 * v + 1`. -/
structure LiftedNeighborhoods where
  one : MaskRows
  two : MaskRows

namespace LiftedNeighborhoods

def singleton (i : ℕ) : ℕ := 1 <<< i

def empty (size : ℕ) : LiftedNeighborhoods :=
  let rows := (List.range size).foldl (fun rows i => rows.addToRow i (singleton i))
    (⟨size, 0⟩ : MaskRows)
  ⟨rows, rows⟩

/-- Add the pairs between an endpoint and all vertices of an old closed
neighborhood, in both orders. The mask always comes from the old graph. -/
def addToNeighbors (rows : MaskRows) (i mask : ℕ) : MaskRows :=
  let bit := singleton i
  (List.range rows.width).foldl
    (fun next j => if mask.testBit j then next.addToRow j bit else next)
    (rows.addToRow i mask)

/-- In a walk of length at most two using the new edge, the other step
belongs to one of the old closed neighborhoods, or returns to the start. -/
def insertLifted (graph : LiftedNeighborhoods) (a b : ℕ) : LiftedNeighborhoods :=
  let fromA := graph.one.row a
  let fromB := graph.one.row b
  { one := (graph.one.addToRow a (singleton b)).addToRow b (singleton a)
    two := addToNeighbors (addToNeighbors graph.two b fromA) a fromB }

/-- Insert the chosen lifted contact and its antipodal mate. -/
def insert (graph : LiftedNeighborhoods) (a b : ℕ) (negative : Bool) : LiftedNeighborhoods :=
  let sign := negative.toNat
  (graph.insertLifted (2 * a) (2 * b + sign)).insertLifted (2 * a + 1) (2 * b + (1 - sign))

def expand (rows : MaskRows) (mask : ℕ) : ℕ :=
  (List.range rows.width).foldl
    (fun next j => if mask.testBit j then next ||| rows.row j else next) 0

def within (graph : LiftedNeighborhoods) (depth a b : ℕ) : Bool :=
  match depth with
  | 0 => a == b
  | 1 => (graph.one.row a).testBit b
  | 2 => (graph.one.row a &&& graph.one.row b) != 0
  | 3 => (graph.two.row a &&& graph.one.row b) != 0
  | 4 => (graph.two.row a &&& graph.two.row b) != 0
  | depth + 5 =>
    (Nat.repeat (expand graph.one) (depth + 3) (graph.two.row a)).testBit b

end LiftedNeighborhoods
end LinePackings.Census
