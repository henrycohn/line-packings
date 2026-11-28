module

public import LinePackings.Certificates.Map.GramVecStatement
public import LinePackings.Certificates.Map.OrientReal
public import LinePackings.Certificates.Map.CandidateCoordinates

/-!
# Coordinate enclosures near a reference packing

An *assignment* gives a vertex and a sign for each line of the candidate.
For representatives `x` and an assignment `a`, `aGram x a` is the Gram
matrix of the assigned signed vectors. The function `crd (aGram x a) i k`
gives their coordinates in the frame of the first three assigned vectors.

* `NearCand t n Xc ε x a`: the assignment `a` takes the `n` lines of the candidate to different vertices of the
  map, and the coordinates of the assigned vectors differ from the coordinates `Xc` of the candidate by at most
  `ε`. `NearCandN m n Xc ε x a` is the same for the first `m` vectors of `x` in place of the vertices of a map.
* `GramNear P t n Xc ε`: every configuration of unit vectors of `ℝ³` whose determinants have the signs that the
  map `t` prescribes and whose inner products satisfy its system with the range `P` of the coherence lies near
  the candidate, with some assignment.

The local isolation arguments use these enclosures to identify competitive
packings in the candidate's neighbourhood.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Certificates.CandidateCoordinates

/-- The vertex of the line `i` of a candidate in an assignment. -/
def aV (a : List (Nat × Bool)) (i : Nat) : Nat := (a.getD i (0, true)).1

/-- The sign of the line `i` in an assignment. -/
def aS (a : List (Nat × Bool)) (i : Nat) : ℝ := if (a.getD i (0, true)).2 = true then 1 else -1

/-- The Gram matrix of the vectors `± x_(a i)` of an assignment. -/
def aGram (x : Nat → Fin 3 → ℝ) (a : List (Nat × Bool)) (i j : Nat) : ℝ :=
  aS a i * aS a j * dot3 (x (aV a i)) (x (aV a j))

/-- The first `m` vectors of the configuration `x` lie near the candidate with the coordinates `Xc` of its `n`
lines, with the assignment `a`. -/
def NearCandN (m n : Nat) (Xc : Nat → Nat → ℝ) (ε : ℝ) (x : Nat → Fin 3 → ℝ) (a : List (Nat × Bool)) : Prop :=
  (∀ i, i < n → aV a i < m) ∧ (∀ i j, j < i → i < n → aV a i ≠ aV a j) ∧
    ∀ i, i < n → ∀ k, k < 3 → |crd (aGram x a) i k - Xc i k| ≤ ε

/-- The configuration `x` of the map `t` lies near the candidate with the coordinates `Xc` of its `n` lines,
with the assignment `a`. -/
def NearCand (t n : Nat) (Xc : Nat → Nat → ℝ) (ε : ℝ) (x : Nat → Fin 3 → ℝ) (a : List (Nat × Bool)) : Prop :=
  NearCandN (nv t) n Xc ε x a

/-- Every configuration with the map `t` and a coherence in the range `P` lies near the candidate. -/
def GramNear (P : GPar) (t n : Nat) (Xc : Nat → Nat → ℝ) (ε : ℝ) : Prop :=
  ∀ (c : ℝ) (x : Nat → Fin 3 → ℝ), (∀ i, i < nv t → dot3 (x i) (x i) = 1) → Realizes true t x →
    GramSat P t c (fun i j => dot3 (x i) (x j)) → ∃ a, NearCand t n Xc ε x a

end LinePackings.Certificates.Map
