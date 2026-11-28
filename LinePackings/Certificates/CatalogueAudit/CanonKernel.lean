module

public import LinePackings.Certificates.Map.Kernel

/-!
# The code of a rooted map and the test of a canonical map (`Init` only)

The catalogue lists every map in a canonical form : it
forms a string for every root of the map and takes the least. Two maps of a list are isomorphic only if their
strings agree. This file computes the string of a root as a number and tests that a map is canonical.

**The walk of a root.** A *root* is a dart `i0` and a direction `d < 2`. The walk labels the vertices in the order
in which it meets them, the vertex of `i0` first. It passes the darts of the vertex with the label `0`, from `i0`
on, then the darts of the vertex with the label `1`, from the dart back to the vertex from which it was met, and
so on. With every vertex it keeps a bit, its *sheet*: `0` for the first vertex, and the sheet of the vertex from
which it was met plus the sign of the edge. At a vertex with the sheet `b` it passes the darts in the order of the
rotation if `b + d` is even, and against it otherwise. The *symbol* of a dart to the vertex with the label `j` is
`13 + j` if the sheet of that vertex is the sheet of the present vertex plus the sign of the dart, and `1 + j`
otherwise; between two vertices and after the last one the symbol is `0`. The *code* of the root is the number
whose digits to the base `32` are the first `72` symbols, the first one in the highest digit.

The state of the walk consists of seven numbers, each below `2 ^ 64`:

* `Lab`: five bits for a vertex `y`, the number `2 (j + 1) + b` for the label `j` and the sheet `b`, or `0`;
* `Vtx`: four bits for a label, its vertex; `Low`: five bits for a label, the dart at which the walk begins at
  its vertex, without the vertex (`firstOf`);
* `cnt`: the number of the labels; `j`: the label of the present vertex; `i`: the present dart, or `511` after
  the end of the walk; `st`: `1` if a dart of the present vertex has been passed.

The kernel keeps the values of terms in a table and hashes a numeral by its lowest 64 bits. A state with a
number of more bits, or with the symbols so far, meets the states of the other maps of a module in one place of
this table, since canonical maps begin in the same way and their codes end with the symbol `0`; the time of a
module then grows with the square of the number of its maps. For the same reason the map, its rotation against
the order and a code are passed on as terms, whose values the kernel finds in its table.

**The test.** `canonB1 t ds c` takes the list `ds` of the darts of the map and its code `c`. It forms the
rotation against the order (`mirL`), tests that `ds` are the darts, that the two rotations are inverse to each
other and stay at their vertices (`rotB`), that the code of the root `(2, 0)`, the dart from the vertex `0` to the
vertex `1`, is `c`, and it compares this code with the codes of all roots. A comparison runs the walk of the other
root and stops at the first symbol that differs (`geGo`). The maps of a table are named by numbers `p` that
hold an index and a code; `incrP` tests that the codes increase along a list of these numbers, and `coverP` that
their indices are the indices of the table.

-/

@[expose] public section

namespace LinePackings.Certificates.CatalogueAudit

open LinePackings.Certificates.Map

/-- `F v`, with the value of `v` as a numeral: a loop that passes terms on is slow. A step of the walk forms its
numbers first and makes them numerals at its end, where the function that takes them is short. -/
noncomputable def frc {α : Type} (v : Nat) (F : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (F 0) (fun m _ => F m) (Nat.add v 1)

/-! ## The two rotations -/

/-- The rotation against the order, from a list of darts: the field of five bits at the place `5 (nxt t i)`
holds the dart `i` without its vertex, for every dart `i` of the list. -/
noncomputable def mirL (t : Nat) (ds : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun i _ ih => Nat.lor ih (Nat.shiftLeft (Nat.mod i 24) (Nat.mul 5 (nxt t i)))) ds

/-- The conditions of the rotations at the dart `i`: its two vertices are vertices of the map, the same edge from
its other end is a dart, the darts after it and before it are darts at its vertex, and the two rotations are
inverse to each other at `i`. -/
noncomputable def rotB1 (t tm i : Nat) : Bool :=
  band (Nat.ble (Nat.add (Nat.div i 24) 1) (nv t)) (band (Nat.ble (Nat.add (hd i) 1) (nv t))
    (band (dartB t (rev i))
      (band (dartB t (nxt t i)) (band (Nat.beq (Nat.div (nxt t i) 24) (Nat.div i 24))
        (band (dartB t (nxt tm i)) (band (Nat.beq (Nat.div (nxt tm i) 24) (Nat.div i 24))
          (band (Nat.beq (nxt t (nxt tm i)) i) (Nat.beq (nxt tm (nxt t i)) i))))))))

/-- The map has at most twelve vertices, the list `ds` consists of its darts, and every dart has the conditions
of `rotB1`. -/
noncomputable def rotB (t tm : Nat) (ds : List Nat) : Bool :=
  band (Nat.ble (nv t) 12) (band (Nat.beq (orBits ds) (dmask t)) (allL ds (fun i => rotB1 t tm i)))

/-! ## The walk of a root -/

/-- The field of the vertex `y` in the table of the labels. -/
noncomputable def labOf (Lab y : Nat) : Nat := Nat.land (Nat.shiftRight Lab (Nat.mul 5 y)) 31

/-- The dart at which the walk begins at the vertex with the label `k`. -/
noncomputable def firstOf (Vtx Low k : Nat) : Nat :=
  Nat.add (Nat.mul 24 (Nat.land (Nat.shiftRight Vtx (Nat.mul 4 k)) 15))
    (Nat.land (Nat.shiftRight Low (Nat.mul 5 k)) 31)

/-- The sheet of the vertex of the dart `i`. -/
noncomputable def bxOf (Lab i : Nat) : Nat := Nat.land (labOf Lab (Nat.div i 24)) 1

/-- The sheet of the vertex of the dart `i` plus the sign of `i`. -/
noncomputable def bsOf (Lab i : Nat) : Nat := Nat.xor (bxOf Lab i) (Nat.land i 1)

/-- The dart that the walk passes after the dart `i`: the next dart of the rotation if the sheet of the vertex
plus `d` is even, and the dart before `i` otherwise. -/
noncomputable def nxtD (t tm d Lab i : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (nxt tm i) (nxt t i) (Nat.beq (Nat.xor (bxOf Lab i) d) 0)

/-- The symbol of the dart `i` to a vertex with a label. -/
noncomputable def symOld (Lab i : Nat) : Nat :=
  Nat.sub (Nat.add (Bool.rec (motive := fun _ => Nat) 1 13 (Nat.beq (Nat.land (labOf Lab (hd i)) 1) (bsOf Lab i)))
    (Nat.shiftRight (labOf Lab (hd i)) 1)) 1

/-- A dart to a vertex with a label. -/
noncomputable def stepOld {α : Type} (t tm d Lab Vtx Low cnt j i : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  frc (nxtD t tm d Lab i) (fun nx => frc (symOld Lab i) (fun sym => F Lab Vtx Low cnt j nx 1 sym))

/-- A dart to a new vertex, which gets the label `cnt`. -/
noncomputable def stepNew {α : Type} (t tm d Lab Vtx Low cnt j i : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  frc (Nat.lor Lab (Nat.shiftLeft (Nat.add (Nat.mul 2 (Nat.add cnt 1)) (bsOf Lab i)) (Nat.mul 5 (hd i))))
    (fun Lab1 => frc (Nat.lor Vtx (Nat.shiftLeft (hd i) (Nat.mul 4 cnt)))
      (fun Vtx1 => frc (Nat.lor Low (Nat.shiftLeft (Nat.mod (rev i) 24) (Nat.mul 5 cnt)))
        (fun Low1 => frc (Nat.add cnt 1)
          (fun cnt1 => frc (nxtD t tm d Lab i)
            (fun nx => frc (Nat.add 13 cnt) (fun sym => F Lab1 Vtx1 Low1 cnt1 j nx 1 sym))))))

/-- The darts of the present vertex have been passed, and the vertex with the next label follows. -/
noncomputable def stepEnd {α : Type} (Lab Vtx Low cnt j : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  frc (Nat.add j 1) (fun j1 => frc (firstOf Vtx Low j1) (fun i1 => F Lab Vtx Low cnt j1 i1 0 0))

/-- One symbol of the walk: the next state and the symbol are given to `F`. -/
noncomputable def cstep {α : Type} (t tm d Lab Vtx Low cnt j i st : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  Bool.rec (motive := fun _ => α)
    (Bool.rec (motive := fun _ => α)
      -- a dart of the present vertex
      (Bool.rec (motive := fun _ => α)
        (stepOld t tm d Lab Vtx Low cnt j i F)
        (Bool.rec (motive := fun _ => α)
          (stepNew t tm d Lab Vtx Low cnt j i F)
          (F Lab Vtx Low cnt j 511 0 0)
          (Nat.ble 12 cnt))
        (Nat.beq (labOf Lab (hd i)) 0))
      -- the darts of the present vertex have been passed
      (Bool.rec (motive := fun _ => α)
        (F Lab Vtx Low cnt j 511 0 0)
        (stepEnd Lab Vtx Low cnt j F)
        (Nat.ble (Nat.add j 2) cnt))
      (band (Nat.beq st 1) (Nat.beq i (firstOf Vtx Low j))))
    -- the walk has ended
    (F Lab Vtx Low cnt j i st 0)
    (Nat.beq i 511)

/-- The symbols of the walk for the number of steps of the first argument, after the symbols `P`: the number with
all these symbols as digits. After the end of the walk all symbols are `0`. -/
noncomputable def crun (t tm d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (fun _ _ _ _ _ _ _ P => P)
    (fun m ih Lab Vtx Low cnt j i st P =>
      Bool.rec (motive := fun _ => Nat)
        (cstep t tm d Lab Vtx Low cnt j i st (fun a b c e f g h sym =>
          frc (Nat.add (Nat.mul 32 P) sym) (fun P1 => ih a b c e f g h P1)))
        (Nat.shiftLeft P (Nat.mul 5 (Nat.succ m)))
        (Nat.beq i 511))

/-- The code of the root `(i0, d)` of the map `t` with the rotation `tm` against the order. -/
noncomputable def codeM (t tm i0 d : Nat) : Nat :=
  crun t tm d 72 (Nat.shiftLeft 2 (Nat.mul 5 (Nat.div i0 24))) (Nat.div i0 24) (Nat.mod i0 24) 1 0 i0 0 0

/-- The walk is compared with the digits of the number `c`, symbol by symbol, for the number of symbols of the
first argument: `true` at the first symbol that is larger than its digit or after the last symbol, `false` at the
first symbol that is smaller. After the end of the walk the other digits of `c` must be `0`. -/
noncomputable def geGo (t tm d c : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun _ _ _ _ _ _ _ => true)
    (fun m ih Lab Vtx Low cnt j i st =>
      Bool.rec (motive := fun _ => Bool)
        (cstep t tm d Lab Vtx Low cnt j i st (fun a b e f g h k sym =>
          frc (Nat.land (Nat.shiftRight c (Nat.mul 5 m)) 31) (fun dg =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) (ih a b e f g h k) false (Nat.ble (Nat.add sym 1) dg))
              true (Nat.ble (Nat.add dg 1) sym))))
        (Nat.beq (Nat.mod c (Nat.pow 32 (Nat.succ m))) 0)
        (Nat.beq i 511))

/-- The code of the root `(i0, d)` is at least `c`. -/
noncomputable def geB (t tm c i0 d : Nat) : Bool :=
  geGo t tm d c 72 (Nat.shiftLeft 2 (Nat.mul 5 (Nat.div i0 24))) (Nat.div i0 24) (Nat.mod i0 24) 1 0 i0 0

/-! ## Canonical maps -/

/-- The test of a canonical map with the rotation `tm` against the order and the code `c0` of the root `(2, 0)`:
the rotations have the conditions of `rotB`, `2` is a dart, `c0` is the number `c`, and `c0` is at most the code
of every root.

The map, its rotation against the order and the code are passed on as terms, not as numerals (see the head of
this file); the number `c` occurs in one comparison. -/
noncomputable def canonB2 (t tm : Nat) (ds : List Nat) (c c0 : Nat) : Bool :=
  band (rotB t tm ds) (band (dartB t 2) (band (Nat.beq c0 c)
    (allL ds (fun i => band (geB t tm c0 i 0) (geB t tm c0 i 1)))))

/-- The test of a canonical map with the list `ds` of its darts and its code `c`: the rotation against the order
and the code of the root `(2, 0)` are formed as terms and given to `canonB2`. -/
noncomputable def canonB1 (t : Nat) (ds : List Nat) (c : Nat) : Bool :=
  (fun tm => (fun c0 => canonB2 t tm ds c c0) (codeM t tm 2 0)) (mirL t ds)

/-- The codes of the numbers of the list increase strictly, the first one from the code of `prev` on. -/
noncomputable def incrP (ps : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun p _ ih prev => Bool.rec (motive := fun _ => Bool) false (ih p)
      (Nat.ble (Nat.add (Nat.shiftRight prev 16) 1) (Nat.shiftRight p 16))) ps

/-- The number whose bits are the indices of the numbers of the list. -/
noncomputable def idxMask (ps : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Nat.lor (Nat.shiftLeft 1 (Nat.land p 65535)) ih) ps

/-- The indices of the numbers of the list are exactly the numbers below `n`. -/
noncomputable def coverP (n : Nat) (ps : List Nat) : Bool :=
  Nat.beq (idxMask ps) (Nat.sub (Nat.shiftLeft 1 n) 1)

end LinePackings.Certificates.CatalogueAudit
