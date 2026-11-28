module

public import LinePackings.Census.PackedDisk.Table

/-!
# Finite tests for packed contact maps

Each face step starts and ends at valid darts. A face orientation visits
each lifted dart at most once.

The proof assigns a certificate to every map in the catalogue. The three
rules below depend only on the map and are evaluated by the kernel.

* *perimeter*: a face has at least eight sides, and for eleven lines a closed walk of four edges has an odd number
  of negative edges (`perimB`);
* *isolated face*: the map has fewer vertices than the number of the lines, and every face has at most five sides
  (`isoB`);
* *positive stress*: `E ≤ 2n - 3`, and all edges are joined by chains in which consecutive edges meet in a vertex
  of degree three (`stress1B`).

A test does not run through the 288 possible darts. That a list of darts contains all darts of the map is one
comparison: the union of the bits of the list is the mask of the map (`orBits`, `dmask`).

**Maps.** A map is an entry `t` of the table of the census (`LinePackings.Census.PackedDisk.entry`): the vertex `v < 12` has the
neighbour `w` with the sign `s` (`s = 1` for a negative edge) if the bit `1440 + 24 v + 2 w + s` is set, and the
five bits at the place `5 (24 v + 2 w + s)` hold the code `2 w' + s'` of the neighbour that follows in the rotation
at `v`. The bits from `1728` on are the number of the vertices.

* A *dart* is a number `i = 24 v + 2 w + s < 288`: the edge from `v` to `w`. `nxt t i` is the dart that follows it
  in the rotation at `v`, and `rev i = 24 w + 2 v + s` is the same edge from its other end.
* The map lies on the projective plane, and its *cover* on the sphere has the vertices `(v, b)` with a sheet
  `b < 2`; the edge from `v` to `w` with the sign `s` joins `(v, b)` and `(w, b + s mod 2)`. The rotation at
  `(v, 0)` is that of `v`, and the rotation at `(v, 1)` is its reverse. A dart of the cover is `D = 288 b + i`.
* A *face step* passes from the dart `D` of the cover, which leads from `(v, b)` to `(w, c)`, to the dart `E` at
  `(w, c)` that precedes the edge back to `(v, b)` in the rotation at `(w, c)`: on the sheet `c = 0` the dart `j`
  of `E` satisfies `nxt t j = rev i`, and on the sheet `c = 1` it is `nxt t (rev i)` (`stepB`).

**Hints.** A test verifies a witness. The witness is a number, a *hint*, and `digits` reads its fields. A test
that accepts every hint for which it returns `true` is sound whatever the fields hold; the soundness theorems are
in `LinePackings.Certificates.Map.Sound`, and the statements that they prove are in `LinePackings.Certificates.Map.Statement`.

The kernel checks hints using recursors and natural-number arithmetic.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-! ## Booleans, loops and lists -/

/-- Conjunction. -/
noncomputable def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a

/-- Disjunction. -/
noncomputable def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a

/-- Negation. -/
noncomputable def bnot (a : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false a

/-- `p i` for all `i < n`. -/
noncomputable def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => band (p i) ih) n

/-- The number of the `i < n` with `p i`. -/
noncomputable def countLt (n : Nat) (p : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i ih => Bool.rec (motive := fun _ => Nat) ih (Nat.add ih 1) (p i)) n

/-- `p x` for all entries of the list. -/
noncomputable def allL {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => band (p x) ih) l

/-- `p x` for an entry of the list. -/
noncomputable def anyL {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => bor (p x) ih) l

/-- The number `x` is an entry of the list. -/
noncomputable def memN (x : Nat) (l : List Nat) : Bool := anyL l (fun y => Nat.beq x y)

/-- The length of a list. -/
noncomputable def len {α : Type} (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l

/-- The last entry of a list of numbers, and `0` for the empty list. -/
noncomputable def lastN (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun x xs ih => List.rec (motive := fun _ => Nat) x (fun _ _ _ => ih) xs) l

/-- The `k` lowest fields of `w` bits of the number `n`, the lowest first. -/
noncomputable def digits (w k n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil)
    (fun _ ih n => List.cons (Nat.land n (Nat.sub (Nat.shiftLeft 1 w) 1)) (ih (Nat.shiftRight n w))) k n

/-- The field of `w` bits of the number `E` at the bit `off`. -/
noncomputable def fld (E off w : Nat) : Nat := Nat.land (Nat.shiftRight E off) (Nat.sub (Nat.shiftLeft 1 w) 1)

/-- Bit `i` of the number `a`. -/
noncomputable def tb (a i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight a i) 1) 1

/-- The union of the bits `D` for the entries `D` of the list. -/
noncomputable def orBits (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun D _ ih => Nat.lor (Nat.shiftLeft 1 D) ih) l

/-- The union of the bits of the entries of all lists. -/
noncomputable def orAll (fs : List (List Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun f _ ih => Nat.lor (orBits f) ih) fs

/-- `p i h` for the entries `i` of the first list and the entries `h` of the second list at the same places. The
second list has to be at least as long as the first. -/
noncomputable def all2 (p : Nat → Nat → Bool) (is : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true)
    (fun i _ ih hs => List.rec (motive := fun _ => Bool) false
      (fun h hs' _ => band (p i h) (ih hs')) hs) is

/-! ## Darts and face steps -/

/-- The number of the vertices of the map. -/
noncomputable def nv (t : Nat) : Nat := Nat.shiftRight t 1728

/-- `i` is a dart of the map. -/
noncomputable def dartB (t i : Nat) : Bool :=
  band (Nat.ble (Nat.add i 1) 288) (Nat.beq (Nat.land (Nat.shiftRight t (Nat.add 1440 i)) 1) 1)

/-- The mask of the darts: bit `i` is set if and only if `i` is a dart. -/
noncomputable def dmask (t : Nat) : Nat := Nat.mod (Nat.shiftRight t 1440) (Nat.pow 2 288)

/-- The dart that follows the dart `i` in the rotation at its vertex. -/
noncomputable def nxt (t i : Nat) : Nat :=
  Nat.add (Nat.mul 24 (Nat.div i 24)) (Nat.land (Nat.shiftRight t (Nat.mul 5 i)) 31)

/-- The edge of the dart `i` from its other end. -/
noncomputable def rev (i : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul 24 (Nat.div (Nat.mod i 24) 2)) (Nat.mul 2 (Nat.div i 24))) (Nat.mod i 2)

/-- The vertex at which the dart `i` ends. -/
noncomputable def hd (i : Nat) : Nat := Nat.div (Nat.mod i 24) 2

/-- `D` is a dart of the cover. -/
noncomputable def ldartB (t D : Nat) : Bool :=
  band (Nat.ble (Nat.add D 1) 576) (dartB t (Nat.mod D 288))

/-- A face step joins two darts of the cover. The sign of the first edge determines
the new sheet. At its endpoint we take the predecessor of the reverse dart on
sheet zero and its successor on sheet one. -/
noncomputable def stepB (t D E : Nat) : Bool :=
  ldartB t D && ldartB t E && (E / 288 == (D / 288 + D) % 2) &&
    if E / 288 = 0 then nxt t (E % 288) == rev (D % 288)
    else E % 288 == nxt t (rev (D % 288))

/-- The darts of the list follow the dart `D` by face steps, one after the other. -/
noncomputable def walkB (t : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun E _ ih D => band (stepB t D E) (ih E)) l

/-! ## The perimeter -/

/-- The list consists of a dart of the cover and of the seven darts that follow it by face steps, none of which
is the first dart. -/
noncomputable def longB (t : Nat) (ds : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun D l _ => band (ldartB t D) (band (Nat.beq (len l) 7)
      (band (walkB t l D) (allL l (fun E => bnot (Nat.beq E D)))))) ds

/-- The darts `a`, `b`, `c`, `d` form a closed walk with an odd number of negative edges. -/
noncomputable def neg4B (t a b c d : Nat) : Bool :=
  band (dartB t a) (band (dartB t b) (band (dartB t c) (band (dartB t d)
    (band (Nat.beq (hd a) (Nat.div b 24)) (band (Nat.beq (hd b) (Nat.div c 24))
      (band (Nat.beq (hd c) (Nat.div d 24)) (band (Nat.beq (hd d) (Nat.div a 24))
        (Nat.beq (Nat.mod (Nat.add (Nat.add a b) (Nat.add c d)) 2) 1))))))))

/-- The test of the perimeter for `N` lines. The hint holds eight darts of the cover in fields of ten bits and,
from the bit `80` on, four darts of the map in fields of nine bits, which are read for `N > 10` only. -/
noncomputable def perimB (N t h : Nat) : Bool :=
  band (longB t (digits 10 8 h))
    (bor (Nat.ble N 10)
      (neg4B t (Nat.land (Nat.shiftRight h 80) 511) (Nat.land (Nat.shiftRight h 89) 511)
        (Nat.land (Nat.shiftRight h 98) 511) (Nat.land (Nat.shiftRight h 107) 511)))

/-! ## Isolated faces -/

/-- The face of a hint: the three lowest bits are the number of its darts, which follow in fields of ten bits. -/
noncomputable def faceOf (F : Nat) : List Nat := digits 10 (Nat.land F 7) (Nat.shiftRight F 3)

/-- The faces of a hint: the six lowest bits are their number, and they follow in fields of `53` bits. -/
noncomputable def facesOf (h : Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) List.nil (fun F _ ih => List.cons (faceOf F) ih)
    (digits 53 (Nat.land h 63) (Nat.shiftRight h 6))

/-- Every list is a closed walk of at most five face steps, and the bits of the darts of the lists are the mask
of the map on both sheets: every dart of the cover is in one of the lists. -/
noncomputable def shortB (t : Nat) (fs : List (List Nat)) : Bool :=
  band (allL fs (fun f => band (Nat.ble (len f) 5) (walkB t f (lastN f))))
    (Nat.beq (orAll fs) (Nat.lor (dmask t) (Nat.shiftLeft (dmask t) 288)))

/-- The test of the isolated faces for `N` lines. -/
noncomputable def isoB (N t h : Nat) : Bool :=
  band (Nat.ble (Nat.add (nv t) 1) N) (shortB t (facesOf h))

/-! ## Positive stress -/

/-- The degree of the vertex `v`. -/
noncomputable def deg (t v : Nat) : Nat := countLt 24 (fun x => dartB t (Nat.add (Nat.mul 24 v) x))

/-- The 24 bits of the darts at the vertex `v`. -/
noncomputable def vmask (t v : Nat) : Nat := Nat.mod (Nat.shiftRight t (Nat.add 1440 (Nat.mul 24 v))) 16777216

/-- The vertex `v` has exactly the three darts `24 v + x`, `24 v + y`, `24 v + z` with `x < y < z < 24`. -/
noncomputable def trivB (t v x y z : Nat) : Bool :=
  band (Nat.ble (Nat.add x 1) y) (band (Nat.ble (Nat.add y 1) z) (band (Nat.ble (Nat.add z 1) 24)
    (Nat.beq (vmask t v) (Nat.lor (Nat.shiftLeft 1 x) (Nat.lor (Nat.shiftLeft 1 y) (Nat.shiftLeft 1 z))))))

/-- The dart `j` is a dart at the vertex of the dart `i`, which has exactly three darts, or it is the edge of `i`
from its other end. The number `trip` holds, for every vertex in a field of 15 bits, three numbers `x`, `y`, `z`
of five bits. -/
noncomputable def adjB (t trip i j : Nat) : Bool :=
  band (dartB t j)
    (bor (band (Nat.beq (Nat.div i 24) (Nat.div j 24))
        (trivB t (Nat.div j 24) (fld trip (Nat.mul 15 (Nat.div j 24)) 5)
          (fld trip (Nat.add (Nat.mul 15 (Nat.div j 24)) 5) 5) (fld trip (Nat.add (Nat.mul 15 (Nat.div j 24)) 10) 5)))
      (Nat.beq j (rev i)))

/-- Every entry `288 p + j` of the list names a dart `p` that occurred before and a dart `j` with `adjB t trip p j`
that did not occur before; `acc` holds the bits of the darts that occurred. In the end these are all darts of the
map. -/
noncomputable def joinB (t trip : Nat) (cs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool)
    (fun acc => Nat.beq acc (dmask t))
    (fun c _ ih acc => band (tb acc (Nat.div c 288)) (band (bnot (tb acc (Nat.mod c 288)))
      (band (adjB t trip (Nat.div c 288) (Nat.mod c 288))
        (ih (Nat.lor acc (Nat.shiftLeft 1 (Nat.mod c 288))))))) cs

/-- The test of the positive stress. The ten lowest bits of the hint are the number of its entries, the next 180
bits the numbers `trip`; the entries follow in fields of `17` bits. The first entry is a dart, and every further
entry is `288 p + j`. The number of the entries is the number of the darts. -/
noncomputable def stress1B (t h : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun r cs _ => band (dartB t r) (band (Nat.ble (Nat.add (Nat.add (len cs) 1) 6) (Nat.mul 4 (nv t)))
      (joinB t (fld h 10 180) cs (Nat.shiftLeft 1 r))))
    (digits 17 (Nat.land h 1023) (Nat.shiftRight h 190))

/-! ## Lists of maps -/

/-- The test of the perimeter for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def perimChunk (N : Nat) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => perimB N (LinePackings.Census.PackedDisk.entry tab i) h) is hs

/-- The test of the isolated faces for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def isoChunk (N : Nat) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => isoB N (LinePackings.Census.PackedDisk.entry tab i) h) is hs

/-- The test of the positive stress for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def stress1Chunk (tab is hs : List Nat) : Bool :=
  all2 (fun i h => stress1B (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
