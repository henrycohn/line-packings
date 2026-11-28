module

public import LinePackings.Certificates.Map.OrientStatement
public import LinePackings.Certificates.Map.SupportKernel

/-!
# The rule of the stress supports: the statement

`Support t` expresses a condition on the possible support of a stress on
the map `t`. A set of darts is *closed* if it contains the reverse of each
of its darts and contains all darts at any trivalent vertex it meets.
The property records `2E + 6 ≤ 4n` using a list of darts without repetition,
and gives one of `Single`, `Pair` or `Bound` for every nonempty closed set.

A triple of vertices *has a sign* (`Nz`) if a sign follows for it from the constraints of the map with the
neighbour circles (`Der true`). For vectors that realize the constraints its determinant is then not zero
(`der_sign` of `LinePackings.Certificates.Map.OrientReal`).

-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The triple has a sign: a sign follows for it from the constraints of the map with the neighbour circles. -/
def Nz (t a b c : Nat) : Prop := ∃ s, Der true t a b c s

/-- The vertex `u` is a neighbour of the vertex `v`. -/
def Nbr (t v u : Nat) : Prop := Dart t (24 * v + 2 * u) ∨ Dart t (24 * v + (2 * u + 1))

/-- A set of darts is closed: it consists of darts, it contains the edge of each of its darts from the other
end, and it contains all darts at a vertex with exactly three darts if it contains one of them. -/
def SClosed (t : Nat) (S : Nat → Prop) : Prop :=
  (∀ i, S i → Dart t i) ∧ (∀ i, S i → S (rev i)) ∧
  (∀ i j, S i → Triv t (i / 24) → Dart t j → j / 24 = i / 24 → S j)

/-- A vertex has exactly one dart of the set. -/
def Single (S : Nat → Prop) : Prop := ∃ i, S i ∧ ∀ j, S j → j / 24 = i / 24 → j = i

/-- A vertex has exactly two darts of the set, and the triple of the vertex and of their ends has a sign. -/
def Pair (t : Nat) (S : Nat → Prop) : Prop :=
  ∃ i j, S i ∧ S j ∧ i ≠ j ∧ i / 24 = j / 24 ∧ (∀ k, S k → k / 24 = i / 24 → k = i ∨ k = j) ∧
    Nz t (i / 24) (hd i) (hd j)

/-- The forced vertices: a vertex at which a dart of the set begins, and a vertex with two forced neighbours for
which the triple of the three vertices has a sign. -/
inductive Forced (t : Nat) (S : Nat → Prop) : Nat → Prop where
  | supp {i : Nat} (h : S i) : Forced t S (i / 24)
  | step {v u w : Nat} (hu : Forced t S u) (hw : Forced t S w) (nu : Nbr t v u) (nw : Nbr t v w)
      (hz : Nz t v u w) : Forced t S v

/-- A forest of vertices, in the order in which they are added, with the number of its roots. Every vertex `v`
has a forced neighbour `a`. It is a root, or it has a parent `p` that was added before, a neighbour of `v` for
which the triple `(v, a, p)` has a sign. -/
inductive Forest (t : Nat) (S : Nat → Prop) : List Nat → Nat → Prop where
  | nil : Forest t S [] 0
  | root {U : List Nat} {r v a : Nat} (h : Forest t S U r) (ha : Forced t S a) (na : Nbr t v a) (hv : v ∉ U) :
      Forest t S (v :: U) (r + 1)
  | child {U : List Nat} {r v a p : Nat} (h : Forest t S U r) (ha : Forced t S a) (na : Nbr t v a) (hv : v ∉ U)
      (hp : p ∈ U) (np : Nbr t p v) (hz : Nz t v a p) : Forest t S (v :: U) r

/-- The bound for a set of darts: a forest with `r` roots that contains every vertex that is not forced, and
`nd + 6 + 2 r ≤ 4 n` for the number `nd` of the darts of the map. -/
def Bound (t : Nat) (S : Nat → Prop) (nd : Nat) : Prop :=
  ∃ (U : List Nat) (r : Nat), Forest t S U r ∧ (∀ v, v < nv t → Forced t S v ∨ v ∈ U) ∧
    nd + 6 + 2 * r ≤ 4 * nv t

/-- The statement of the stress supports: the darts are the entries of a list `l` without repetition with
`l.length + 6 ≤ 4 n`, and every nonempty closed set of darts satisfies `Single`, `Pair` or `Bound`. -/
def Support (t : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ (∀ i, Dart t i ↔ i ∈ l) ∧ l.length + 6 ≤ 4 * nv t ∧
    ∀ S : Nat → Prop, SClosed t S → (∃ i, S i) → Single S ∨ Pair t S ∨ Bound t S l.length

end LinePackings.Certificates.Map
