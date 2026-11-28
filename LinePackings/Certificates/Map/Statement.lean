module

public import LinePackings.Certificates.Map.Kernel

/-!
# The statements of the finite tests of maps

A map is an entry `t` of the table of the census (`LinePackings.Certificates.Map.Kernel`): darts `i = 24 v + 2 w + s`, darts of
the cover `D = 288 b + i`, the rotation `nxt` and the reversal `rev`. The statements of this file are properties
of a map; the theorems of `LinePackings.Certificates.Map.Sound` derive them from the tests of the kernel.

* `Perimeter N t`: a face of the cover has at least eight sides, and for `N > 10` a closed walk of four edges has
  an odd number of negative edges.
* `IsoFace N t`: the map has fewer than `N` vertices, and every dart of the cover lies on a closed walk of at most
  five face steps.
* `PosStress t`: the darts form a list without repetition whose length plus `6` is at most four times the number
  of the vertices (the length is twice the number of the edges), and every dart is joined to one dart by steps
  that pass to a dart at the same vertex, which has exactly three darts, or to the same edge from its other end.

The atomic relations (`Dart`, `LDart`, `FStep`) are the tests of the kernel; `dart_iff`, `ldart_iff` and
`fstep_iff` of `LinePackings.Certificates.Map.Sound` state them in arithmetic.

-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- `i` is a dart of the map `t`: `i = 24 v + 2 w + s < 288`, and the vertex `v` has the neighbour `w` with the
sign `s`. -/
def Dart (t i : Nat) : Prop := dartB t i = true

/-- `D` is a dart of the cover of the map `t`: `D = 288 b + i` with a sheet `b < 2` and a dart `i`. -/
def LDart (t D : Nat) : Prop := ldartB t D = true

/-- The face step from the dart `D` of the cover leads to the dart `E`. -/
def FStep (t D E : Nat) : Prop := stepB t D E = true

/-- The darts of the list follow the dart `D` by face steps, one after the other. -/
def WalkFrom (t : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | D, E :: l => FStep t D E ∧ WalkFrom t E l

/-- A face with at least eight sides: a dart of the cover and the seven darts that follow it by face steps, none
of which is the first dart. -/
def LongFace (t : Nat) : Prop :=
  ∃ D l, LDart t D ∧ l.length = 7 ∧ WalkFrom t D l ∧ ∀ E ∈ l, E ≠ D

/-- A closed walk of four edges with an odd number of negative edges: every dart ends at the vertex at which the
next dart begins, and the sum of the four signs is odd. -/
def NegCycle4 (t : Nat) : Prop :=
  ∃ a b c d, Dart t a ∧ Dart t b ∧ Dart t c ∧ Dart t d ∧
    hd a = b / 24 ∧ hd b = c / 24 ∧ hd c = d / 24 ∧ hd d = a / 24 ∧ (a + b + (c + d)) % 2 = 1

/-- The statement of the perimeter for `N` lines. -/
def Perimeter (N t : Nat) : Prop := LongFace t ∧ (10 < N → NegCycle4 t)

/-- The statement of the isolated faces for `N` lines: fewer than `N` vertices, and every dart of the cover lies
on a closed walk `f` of at most five face steps (the first dart of `f` follows its last dart). -/
def IsoFace (N t : Nat) : Prop :=
  nv t < N ∧ ∀ D, LDart t D → ∃ f : List Nat, D ∈ f ∧ f.length ≤ 5 ∧ WalkFrom t (lastN f) f

/-- The vertex `v` has exactly three darts. -/
def Triv (t v : Nat) : Prop :=
  ∃ x y z, x < y ∧ y < z ∧ z < 24 ∧ ∀ w, w < 24 → (Dart t (24 * v + w) ↔ (w = x ∨ w = y ∨ w = z))

/-- One step between darts: `j` is a dart at the vertex of `i`, which has exactly three darts, or `j` is the edge
of `i` from its other end. -/
def Adj (t i j : Nat) : Prop :=
  Dart t j ∧ ((i / 24 = j / 24 ∧ Triv t (j / 24)) ∨ j = rev i)

/-- The dart is reached from the dart `r` by steps. Two edges are joined in this way if and only if a chain of
edges leads from one to the other in which consecutive edges meet in a vertex of degree three. -/
inductive Joined (t r : Nat) : Nat → Prop where
  | root : Joined t r r
  | step {i j : Nat} (h : Joined t r i) (a : Adj t i j) : Joined t r j

/-- The statement of the positive stress: the darts are the entries of a list `l` without repetition with
`l.length + 6 ≤ 4 n`, that is, `2 E + 6 ≤ 4 n` for the number `E` of the edges, and all darts are reached from
one dart. -/
def PosStress (t : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ (∀ i, Dart t i ↔ i ∈ l) ∧ l.length + 6 ≤ 4 * nv t ∧
    ∃ r, Dart t r ∧ ∀ i, Dart t i → Joined t r i

end LinePackings.Certificates.Map
