module

public import LinePackings.Certificates.Map.OrientKernel

/-!
# The rule of the stress supports: the test (`Init` only)

Two edges belong to the same class if a chain of edges joins them with each
consecutive pair meeting at a trivalent vertex. The test requires
`E ≤ 2n - 3` and checks three alternatives for each nonempty union `S` of
classes.

* *single*: a vertex has exactly one edge of `S`;
* *pair*: a vertex `v` has exactly two edges of `S`, to `u` and `w`, and the sign of `det(x_v, x_u, x_w)` follows
  from the constraints of the map with the neighbour circles;
* *bound*: the vertices with an edge of `S` are *forced*, and so is a vertex `v` with two forced neighbours `u`,
  `w` for which the sign of the determinant `(v, u, w)` follows. A forest contains the vertices that are not
  forced. Each of its vertices `v` has a forced neighbour `a`, and it is a root or has a parent `p`, a neighbour
  that occurs before with a determinant `(v, a, p)` whose sign follows. For the number `r` of the roots,
  `2E + 6 + 2r ≤ 4n`.

**The hint.** A class is given by a tree of its darts, as in the test of the positive stress; `joinC` returns the
bits of its darts and, from the bit `288` on, the bits of the vertices at which these darts begin. The classes
are disjoint and contain all darts (`coverGo`). The signs are those of a derivation (`LinePackings.Certificates.Map.OrientKernel`).
The unions of the classes are run through by a binary recursion over the list of the classes, which forms a
union by one operation (`unionsGo`). The record of a union is a field of 28 bits at the place of its number: its
kind, and a vertex with one or two codes of darts and the place of an entry of the derivation, or the place of
the data of a bound, a field of 416 bits.

-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-! ## Classes -/

/-- The entries `288 p + j` of the list extend a tree of darts whose bits are `acc`; the result holds the bits of
the darts and, from the bit `288` on, of their vertices. The result is `0` if an entry is not accepted. -/
noncomputable def joinGo (t trip : Nat) (cs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun c _ ih acc => Bool.rec (motive := fun _ => Nat) 0
      (ih (Nat.lor acc (Nat.lor (Nat.shiftLeft 1 (Nat.mod c 288))
        (Nat.shiftLeft 1 (Nat.add 288 (Nat.div (Nat.mod c 288) 24))))))
      (band (Nat.ble (Nat.add (Nat.div c 288) 1) 288) (band (tb acc (Nat.div c 288))
        (band (bnot (tb acc (Nat.mod c 288))) (adjB t trip (Nat.div c 288) (Nat.mod c 288)))))) cs

/-- The bits of the darts of a tree and of their vertices; `0` if the tree is not accepted. The first entry of
the list is the root, a dart. -/
noncomputable def joinC (t trip : Nat) (cs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun r cs _ => Bool.rec (motive := fun _ => Nat) 0
      (joinGo t trip cs (Nat.lor (Nat.shiftLeft 1 r) (Nat.shiftLeft 1 (Nat.add 288 (Nat.div r 24)))))
      (dartB t r)) cs

/-- The classes of a hint: `fuel` trees from the class `k` on, whose entries begin at the bit `off` of `body`;
the lengths of the trees are the fields of ten bits of `cnt`. -/
noncomputable def compsGo (t trip cnt body : Nat) : Nat → Nat → Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat) (fun _ _ => List.nil)
    (fun _ ih k off => List.cons
      (joinC t trip (digits 17 (fld cnt (Nat.mul 10 k) 10) (Nat.shiftRight body off)))
      (ih (Nat.add k 1) (Nat.add off (Nat.mul 17 (fld cnt (Nat.mul 10 k) 10)))))

/-- The sum of `fuel` fields of ten bits of `cnt` from the field `k` on: the number of the darts of the trees. -/
noncomputable def cntGo (cnt : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih k => Nat.add (fld cnt (Nat.mul 10 k) 10) (ih (Nat.add k 1)))

/-- No class is `0`, the classes have no dart in common, and their darts are the darts of the map; `G` holds the
bits of the darts of the classes before. -/
noncomputable def coverGo (t : Nat) (comps : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun G => Nat.beq G (dmask t))
    (fun C _ ih G => band (bnot (Nat.beq C 0))
      (band (Nat.beq (Nat.land G (Nat.mod C (Nat.pow 2 288))) 0)
        (ih (Nat.lor G (Nat.mod C (Nat.pow 2 288)))))) comps

/-! ## The records of a union -/

/-- The vertex `u` is a neighbour of the vertex `v < 12`. -/
noncomputable def nbrB (t v u : Nat) : Bool :=
  band (Nat.ble (Nat.add v 1) 12)
    (bor (tb (vmask t v) (Nat.mul 2 u)) (tb (vmask t v) (Nat.add (Nat.mul 2 u) 1)))

/-- The entry `e` of the derivation `L` with `m` entries gives a sign to the triple `(a, b, c)`. -/
noncomputable def nzB (L m e a b c : Nat) : Bool :=
  band (Nat.ble (Nat.add e 1) m) (Nat.ble 1 (prem (ent L e) a b c))

/-- One step that forces a vertex: the entry `E` names the vertex `v`, two forced neighbours `u`, `w` and an
entry of the derivation for the triple `(v, u, w)`; `F` holds the bits of the forced vertices. -/
noncomputable def forceB (t L m F E : Nat) : Bool :=
  band (tb F (fld E 4 4)) (band (tb F (fld E 8 4)) (band (nbrB t (fld E 0 4) (fld E 4 4))
    (band (nbrB t (fld E 0 4) (fld E 8 4)) (nzB L m (fld E 12 9) (fld E 0 4) (fld E 4 4) (fld E 8 4)))))

/-- The steps `k`, `k + 1`, … of the data `P` of a bound that force vertices, `fuel` of them; then `cont` with
the bits of the forced vertices. -/
noncomputable def forceGo (t L m P : Nat) (cont : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ F => cont F)
    (fun _ ih k F => band (forceB t L m F (fld P (Nat.add 3 (Nat.mul 21 k)) 21))
      (ih (Nat.add k 1) (Nat.lor F (Nat.shiftLeft 1 (fld (fld P (Nat.add 3 (Nat.mul 21 k)) 21) 0 4)))))

/-- One vertex of the forest: the entry `E` names the vertex `v`, a forced neighbour `a`, and a parent `p` with
an entry of the derivation for the triple `(v, a, p)`, or `p = 15` for a root; `Uk` holds the bits of the
vertices of the forest before. The result is `0` if the entry is not accepted, `1` for a vertex with a parent and
`2` for a root. -/
noncomputable def treeB (t L m F Uk E : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1
        (band (tb Uk (fld E 8 4)) (band (nbrB t (fld E 8 4) (fld E 0 4))
          (nzB L m (fld E 12 9) (fld E 0 4) (fld E 4 4) (fld E 8 4)))))
      2 (Nat.beq (fld E 8 4) 15))
    (band (tb F (fld E 4 4)) (band (nbrB t (fld E 0 4) (fld E 4 4)) (bnot (tb Uk (fld E 0 4)))))

/-- The entries `k`, `k + 1`, … of the forest of the data `P`, `fuel` of them, with the bits `Uk` of the vertices
before and the number `r` of the roots before; then every vertex below `n` is forced or in the forest, and
`nd + 6 + 2 r ≤ 4 n`. -/
noncomputable def treeGo (t L m P F n nd : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun _ Uk r => band (allLt n (fun v => bor (tb F v) (tb Uk v)))
      (Nat.ble (Nat.add (Nat.add nd 6) (Nat.mul 2 r)) (Nat.mul 4 n)))
    (fun _ ih k Uk r =>
      Nat.rec (motive := fun _ => Bool) false
        (fun x _ => ih (Nat.add k 1)
          (Nat.lor Uk (Nat.shiftLeft 1 (fld (fld P (Nat.add 154 (Nat.mul 21 k)) 21) 0 4))) (Nat.add r x))
        (treeB t L m F Uk (fld P (Nat.add 154 (Nat.mul 21 k)) 21)))

/-- The test of the data `P` of a bound for the union `U`. -/
noncomputable def boundB (t L m nd U P : Nat) : Bool :=
  forceGo t L m P (fun F => treeGo t L m P F (nv t) nd (fld P 150 4) 0 0 0) (fld P 0 3) 0 (Nat.shiftRight U 288)

/-- The test of a record of the kind *single*: the darts of the union at the vertex `v` are the dart with the
code `w` alone. -/
noncomputable def singleB (U v w : Nat) : Bool :=
  band (Nat.ble (Nat.add v 1) 12)
    (Nat.beq (Nat.mod (Nat.shiftRight U (Nat.mul 24 v)) 16777216) (Nat.shiftLeft 1 w))

/-- The test of a record of the kind *pair*: the darts of the union at the vertex `v` are the two darts with the
codes `w1 < w2`, and the entry `e` of the derivation gives a sign to the triple of `v` and their ends. -/
noncomputable def pairB (L m U v w1 w2 e : Nat) : Bool :=
  band (Nat.ble (Nat.add v 1) 12) (band (Nat.ble (Nat.add w1 1) w2) (band (Nat.ble (Nat.add w2 1) 24)
    (band (Nat.beq (Nat.mod (Nat.shiftRight U (Nat.mul 24 v)) 16777216)
        (Nat.lor (Nat.shiftLeft 1 w1) (Nat.shiftLeft 1 w2)))
      (nzB L m e v (Nat.div w1 2) (Nat.div w2 2)))))

/-- The test of the record `rec` of the union `U`; `PT` holds the data of the bounds. -/
noncomputable def leafB (t L m PT nd U rec : Nat) : Bool :=
  bor (band (Nat.beq (fld rec 0 2) 1) (singleB U (fld rec 2 4) (fld rec 6 5)))
    (bor (band (Nat.beq (fld rec 0 2) 2) (pairB L m U (fld rec 2 4) (fld rec 6 5) (fld rec 11 5) (fld rec 16 9)))
      (band (Nat.beq (fld rec 0 2) 3) (boundB t L m nd U (fld PT (Nat.mul 416 (fld rec 2 10)) 416))))

/-- All unions of the classes of the list, each with the classes that were chosen before, whose union is `U`: a
union without a dart needs nothing, and every other union passes the test `leaf` with its number `I`. The number
`b` is the power of two of the next class. -/
noncomputable def unionsGo (leaf : Nat → Nat → Bool) (comps : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun U I _ => bor (Nat.beq (Nat.mod U (Nat.pow 2 288)) 0) (leaf U I))
    (fun C _ ih U I b => band (ih U I (Nat.mul 2 b)) (ih (Nat.lor U C) (Nat.add I b) (Nat.mul 2 b))) comps

/-! ## The test of a hint -/

/-- The test with the parts of a hint: the faces `fs` and the derivation `L` with `m` entries, the records `H`,
the data `PT` of the bounds, the classes `comps` and the number `nd` of their darts. -/
noncomputable def supportGo (t : Nat) (fs : List (List Nat)) (L m H PT : Nat) (comps : List Nat) (nd : Nat) : Bool :=
  band (coverGo t comps 0) (band (Nat.ble (Nat.add nd 6) (Nat.mul 4 (nv t)))
    (band (allL fs (fun f => walkB t f (lastN f))) (band (allLt m (fun k => entryOk true t fs L k))
      (unionsGo (fun U I => leafB t L m PT nd U (fld H (Nat.mul 28 I) 28)) comps 0 0 1))))

/-- The places of the parts of a hint after its head of 306 bits: `g` classes, `m` entries, `nf` faces and `np`
bounds. -/
noncomputable def supportAt (t h g m nf np : Nat) : Bool :=
  supportGo t (facesOf8 nf (Nat.shiftRight h 306))
    (fld (Nat.shiftRight h 306) (Nat.mul 84 nf) (Nat.mul 72 m)) m
    (fld (Nat.shiftRight h 306) (Nat.add (Nat.mul 84 nf) (Nat.mul 72 m)) (Nat.shiftLeft 28 g))
    (fld (Nat.shiftRight h 306) (Nat.add (Nat.add (Nat.mul 84 nf) (Nat.mul 72 m)) (Nat.shiftLeft 28 g))
      (Nat.mul 416 np))
    (compsGo t (fld h 26 180) (fld h 206 100) (Nat.shiftRight h 306) g 0
      (Nat.add (Nat.add (Nat.add (Nat.mul 84 nf) (Nat.mul 72 m)) (Nat.shiftLeft 28 g)) (Nat.mul 416 np)))
    (cntGo (fld h 206 100) g 0)

/-- The test of the stress supports. -/
noncomputable def supportB (t h : Nat) : Bool :=
  supportAt t h (fld h 0 4) (fld h 4 9) (fld h 13 6) (fld h 19 7)

/-- The test of the stress supports for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def supportChunk (tab is hs : List Nat) : Bool :=
  all2 (fun i h => supportB (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
