module

public import LinePackings.Certificates.CatalogueAudit.CanonKernel
public import LinePackings.Certificates.Map.Statement

/-!
# No two maps of a list are isomorphic: the statement

A map is an entry `t` of the table of the census: a signed rotation system on the vertices `v < nv t`. It
describes a map on the projective plane. Its cover on the sphere has the vertices `(v, b)` with a sheet `b < 2`;
the rotation at `(v, 0)` is that of `v`, the rotation at `(v, 1)` is its reverse, and the edge from `v` to `w` with
the sign `s` joins `(v, b)` and `(w, b + s)`.

**Isomorphisms.** An isomorphism of the map `t` onto the map `t'` is an isomorphism of the covers that respects
the two sheets of a vertex. It is given by a bijection `π` of the vertices, a *switch* `σ v` for every vertex and
an orientation `o`: the vertex `(v, b)` goes to `(π v, b + σ v + o)`. Hence the dart from `v` to `w` with the sign
`s` goes to the dart from `π v` to `π w` with the sign `s + σ v + σ w` (`imD`), and the rotation at `π v` is the
image of the rotation at `v` if `o + σ v` is even, and of its reverse otherwise (`Iso`). Both choices of `o`
describe isomorphisms of the maps on the projective plane, since the cover has the map that exchanges the sheets;
so `Isomorphic` contains the reflections.

**Codes.** `Rot t tm` says that the entry is a rotation system and that `tm` holds the rotation against the
order. `CodeIs t c` says that `c` is the code of the root `(2, 0)` of `t` (`LinePackings.Certificates.CatalogueAudit.CanonKernel`) and at
most the code of every root. Isomorphic maps have the same such number (`codeIs_unique` in
`LinePackings.Certificates.CatalogueAudit.CanonSound`).

* `NoTwoIso n tab`: no two of the first `n` maps of the table are isomorphic.

-/

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Certificates.CatalogueAudit

/-- The image of the dart `i` under the map `π` of the vertices with the switches `σ`. -/
noncomputable def imD (π σ : Nat → Nat) (i : Nat) : Nat :=
  24 * π (i / 24) + 2 * π (hd i) + (i % 2 + σ (i / 24) + σ (hd i)) % 2

/-- `π`, `σ` and `o` are an isomorphism of the map `t` onto the map `t'`: `π` is a bijection of the vertices,
the darts of `t'` are the images of the darts of `t`, and the rotation at the image of a vertex `v` is the image
of the rotation at `v` if `o + σ v` is even, and of its reverse otherwise. -/
structure Iso (t t' : Nat) (π σ : Nat → Nat) (o : Nat) : Prop where
  nveq : nv t' = nv t
  lt : ∀ v, v < nv t → π v < nv t
  inj : ∀ v w, v < nv t → w < nv t → π v = π w → v = w
  surj : ∀ w, w < nv t → ∃ v, v < nv t ∧ π v = w
  dart : ∀ i, i / 24 < nv t → hd i < nv t → (Dart t i ↔ Dart t' (imD π σ i))
  rot : ∀ i, Dart t i →
    ((o + σ (i / 24)) % 2 = 0 → nxt t' (imD π σ i) = imD π σ (nxt t i)) ∧
    ((o + σ (i / 24)) % 2 = 1 → nxt t' (imD π σ (nxt t i)) = imD π σ i)

/-- The maps `t` and `t'` are isomorphic. -/
def Isomorphic (t t' : Nat) : Prop := ∃ π σ o, Iso t t' π σ o

/-- The entry `t` is a rotation system on at most twelve vertices, and `tm` holds its rotation against the
order: the two ends of a dart are vertices, the same edge from its other end is a dart, the darts after and
before a dart are darts at its vertex, and the two rotations are inverse to each other. -/
structure Rot (t tm : Nat) : Prop where
  nle : nv t ≤ 12
  lt : ∀ i, Dart t i → i / 24 < nv t ∧ hd i < nv t
  revd : ∀ i, Dart t i → Dart t (rev i)
  nxtd : ∀ i, Dart t i → Dart t (nxt t i) ∧ nxt t i / 24 = i / 24
  prv : ∀ i, Dart t i → Dart t (nxt tm i) ∧ nxt tm i / 24 = i / 24 ∧ nxt t (nxt tm i) = i ∧
    nxt tm (nxt t i) = i

/-- `c` is the code of the root `(2, 0)` of the map `t`, the dart from the vertex `0` to the vertex `1`, and it
is at most the code of every root of `t`. -/
def CodeIs (t c : Nat) : Prop :=
  ∃ tm, Rot t tm ∧ Dart t 2 ∧ codeM t tm 2 0 = c ∧ ∀ i d, Dart t i → d < 2 → c ≤ codeM t tm i d

/-- No two of the first `n` maps of the table are isomorphic. -/
def NoTwoIso (n : Nat) (tab : List Nat) : Prop :=
  ∀ i j, i < n → j < n → Isomorphic (LinePackings.Census.PackedDisk.entry tab i) (LinePackings.Census.PackedDisk.entry tab j) → i = j

end LinePackings.Certificates.Map
