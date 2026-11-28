module

public import LinePackings.Certificates.Map.GramPairKernel

/-!
# Trees whose leaves may end in the neighbourhood of a candidate: the test

A leaf may establish proximity to a candidate. Its interval claims must
hold, and their final state must pass `nearB`. An assignment gives a map
vertex and sign for each line of the candidate. The checks `frameB` and
`vertB` enclose the frame parameters `κ`, `η`, `θ` and the assigned
coordinates `σ`, `τ`. In that frame every signed coordinate must differ
from its candidate coordinate by at most `1 / E`.

The data of the candidate (`NearData`): the number `n` of its lines, natural numbers `lo`, `hi` with
`lo ≤ S1 (X + 2) ≤ hi` for every coordinate `X` of its lines in the frame of the first three, the scale `S1`
and the denominator `E` of the tolerance.

The body of a plain node begins with one bit: `0` for a derivation that ends with a contradiction, `1` for one
that ends near the candidate. After the entries of the second kind: the assignment, five bits for every line
(the vertex and a bit that is `1` for the vector of the vertex and `0` for its negative), the three claims of
the frame and two claims for every line, 104 bits each.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The data of a candidate for the test of a neighbourhood. -/
structure NearData where
  /-- The number of the lines. -/
  n : Nat
  /-- Lower ends: `lo i k ≤ S1 (X i k + 2)`. -/
  lo : List (List Nat)
  /-- Upper ends: `S1 (X i k + 2) ≤ hi i k`. -/
  hi : List (List Nat)
  /-- The scale of the ends. -/
  S1 : Nat
  /-- The tolerance is `1 / E`. -/
  E : Nat

/-- The lower end for the coordinate `k` of the line `i`. -/
def ndLo (nd : NearData) (i k : Nat) : Nat := (nd.lo.getD i []).getD k 0

/-- The upper end for the coordinate `k` of the line `i`. -/
def ndHi (nd : NearData) (i k : Nat) : Nat := (nd.hi.getD i []).getD k 0

/-- The vertex of the line `i` of the candidate in the assignment of `X`. -/
noncomputable def nV (X i : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul 5 i)) 15

/-- The sign of the line `i`: `true` for the vector of its vertex, `false` for the negative. -/
noncomputable def nS (X i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight X (Nat.add (Nat.mul 5 i) 4)) 1) 1

/-- The claim `k` after the assignment of `n` lines. -/
noncomputable def nR (n X k : Nat) : Nat :=
  Nat.land (Nat.shiftRight X (Nat.add (Nat.mul 5 n) (Nat.mul 104 k))) M104

/-- The product of two signs. -/
noncomputable def sxn (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) (bnot b) b a

/-- For a number `v ≤ 1` in the range `R` and a number `X` with `lo ≤ S1 (X + 2) ≤ hi`: the number `v`, or
`-v` if `pos` is false, differs from `X` by at most `1 / E`. -/
noncomputable def cmpB (pos : Bool) (R lo hi S1 E : Nat) : Bool :=
  band (Nat.ble (Nat.mul (shi pos R) (Nat.mul S1 E)) (Nat.mul DN (Nat.add (Nat.mul lo E) S1)))
    (Nat.ble (Nat.mul DN (Nat.mul hi E)) (Nat.add (Nat.mul (slo pos R) (Nat.mul S1 E)) (Nat.mul DN S1)))

/-- The line `i` of the candidate: its vertex is one of the `m` vectors of the state, the claims for its
coordinates in the frame of the first three vertices are accepted, and its three coordinates lie within the
tolerance of those of the candidate. -/
noncomputable def nearOne (nd : NearData) (m St X i : Nat) : Bool :=
  band (Nat.ble (Nat.add (nV X i) 1) m)
    (band
      (vertB (slot St (nV X 0) (nV X 1)) (slot St (nV X 0) (nV X 2)) (nR nd.n X 0) (nR nd.n X 1) (nR nd.n X 2)
        (slot St (nV X i) (nV X 0)) (slot St (nV X i) (nV X 1)) (slot St (nV X i) (nV X 2))
        (nR nd.n X (Nat.add 3 (Nat.mul 2 i))) (nR nd.n X (Nat.add 4 (Nat.mul 2 i))))
      (band (cmpB (sxn (nS X i) (nS X 0)) (slot St (nV X i) (nV X 0)) (ndLo nd i 0) (ndHi nd i 0) nd.S1 nd.E)
        (band
          (cmpB (sxn (nS X i) (nS X 1)) (nR nd.n X (Nat.add 3 (Nat.mul 2 i))) (ndLo nd i 1) (ndHi nd i 1)
            nd.S1 nd.E)
          (cmpB (sxn (nS X i) (nS X 2)) (nR nd.n X (Nat.add 4 (Nat.mul 2 i))) (ndLo nd i 2) (ndHi nd i 2)
            nd.S1 nd.E))))

/-- The state `St` with `m` vectors lies near the candidate: at least three lines, different vertices for
different lines, the claims of the frame, and every line. -/
noncomputable def nearBN (nd : NearData) (m St X : Nat) : Bool :=
  band (Nat.ble 3 nd.n) (band (Nat.ble 1 nd.S1) (band (Nat.ble 1 nd.E)
    (band (allLt nd.n (fun i => allLt i (fun j => bnot (Nat.beq (nV X i) (nV X j)))))
      (band
        (frameB (slot St (nV X 0) (nV X 1)) (slot St (nV X 0) (nV X 2)) (slot St (nV X 1) (nV X 2))
          (nR nd.n X 0) (nR nd.n X 1) (nR nd.n X 2))
        (allLt nd.n (fun i => nearOne nd m St X i))))))

/-- The state `St` of the map `t` lies near the candidate. -/
noncomputable def nearB (nd : NearData) (t St X : Nat) : Bool := nearBN nd (nv t) St X

/-- The test of a plain node: the first bit of its body selects a derivation that ends with a contradiction or
one that ends near the candidate. -/
noncomputable def plainN (nd : NearData) (t L mo : Nat) (csl : List (List Nat)) (clo chi St m X : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (vfold true L mo t csl clo chi m (Nat.shiftRight X 1) St)
    (vfin (nearB nd t) L mo t csl clo chi m (Nat.shiftRight X 1) St)
    (Nat.beq (Nat.land X 1) 1)

/-- The test of the tree of a map whose leaves may end near the candidate `nd`. -/
noncomputable def gramNB (nd : NearData) (P : GPar) (t h : Nat) : Bool := gramOG (plainN nd t) P t h

/-- The test of `gramNB` for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramNChunk (nd : NearData) (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramNB nd P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
