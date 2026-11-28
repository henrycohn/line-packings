module

public import LinePackings.Census.PackedDisk.Table

/-!
# The census of signed contact maps: the search (`Init` only)

The proof enumerates the signed contact maps of a selected configuration of lines by a recursion
on a disk. This file contains the
recursion in the form that the kernel evaluates: the function `kids`, which lists the children of a state of the
search. The search has no other step.

**Disks.** For the cycle length `K` a *disk* has the boundary vertices `0, …, 2K-1` and the interior vertices
`2K, 2K+1, …`. The vertex `v` of the disk stands for the vertex `q v` of the map on the sheet `s v`:
`q v = v`, `s v = 0` for `v < K`; `q v = v - K`, `s v = 1` for `K ≤ v < 2K`; `q v = v - K`, `s v = 0` for `2K ≤ v`.
An edge of the disk between `a` and `b` is an edge of the map between `q a` and `q b` whose sign is positive if
and only if the two sheets agree.

**States.** A *region* is a waiting disk, given by its boundary walk. A *path state* (`PS`) describes the search
inside the first region `B = (b_0, …, b_{L-1})`: a path `b_0, b_1, …` of the face at the edge `b_0 b_1` that has not
returned to `b_0`. A path state with `L = 0` is a *leaf*: no region is left.

**Numbers.** All data are natural numbers.

* `P`, `M`: the positive and the negative edges of the map. Row `u` (16 bits) holds the neighbours of `u`.
* `V`: row `u` (16 bits) holds the degree of `u` (4 bits), the number of its corners in the faces that are closed
  (4 bits), and its weight (8 bits): a corner of a triangle counts `2`, of a quadrilateral `4`, of a larger face `5`.
* A walk has two forms: `b_0 + 32 b_1 + 32² b_2 + …`, and one field of 32 bits for every position, in which the
  bit `b_j` is set. A region is `L + 32 * walk + 2 ^ 125 * walk'` with the length `L` and the two forms; a face is
  `L + 32 * walk`.

**Search rules.** An edge of the disk that exists is used again exactly
if it joins two consecutive positions of the region; a new edge needs two vertices of the map that are distinct
and not adjacent (`base`, and `reach`, which contains `u` itself with a positive sign). Rule 2: no degree above `D` (`full`). Rule 3: a new edge closes no negative cycle
shorter than `K` (`reach`). Rule 4: a face has at most `F` vertices and no vertex of the map twice (`seen`).
Rules 5 and 6: the test of `finish2`. Rule 7 (eleven lines, `K = 4`): `e11z`.

**The kernel.** The functions use recursors and the arithmetic of natural numbers only. A value that occurs in
several places is an argument of a function: the kernel computes an argument once. The tests of all positions of
a region are one computation with the second form of the walk (`hit`).

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-! ## Constants -/

/-- One bit in each of the twelve rows. -/
def ONES : Nat := 0x100010001000100010001000100010001000100010001
/-- The twelve low bits of every row. -/
def FFF : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff
/-- The four low bits of every row. -/
def F4 : Nat := 0xf000f000f000f000f000f000f000f000f000f000f000f
/-- The eight low bits of every row. -/
def FF : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
/-- The highest bit of every row. -/
def HI : Nat := 0x800080008000800080008000800080008000800080008000
/-- The sum of `2 ^ (15 u)` for `u < 12`: the multiplier that spreads a mask over the rows and collects one bit
of every row. -/
def C15 : Nat := 0x200040008001000200040008001000200040008001
/-- One bit for each of the `24` positions of a walk. -/
def ONEP : Nat := 0x10000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001
/-- The `24` low bits of the field of every position. -/
def FFP : Nat := 0xffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff
/-- The sum of `2 ^ (31 j)` for `j < 24`: the multiplier that collects one bit of every position. -/
def C31 : Nat := 0x20000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001
/-- A de Bruijn number: the five bits from bit `27` on of `2 ^ i * DB` modulo `2 ^ 32` determine `i < 32`. -/
def DB : Nat := 0x077CB531
/-- The table of the index `i` for `DB`, five bits for an entry. -/
def DBT : Nat := 0x4a8ab3499a3c275bb77f412397d2de1e1dd17020
/-- The low `120` bits: the first form of a walk. -/
def M120 : Nat := 0xffffffffffffffffffffffffffffff

/-! ## Parameters and states -/

/-- The parameters of a search. -/
structure Par where
  /-- the length of the shortest negative cycle -/
  K : Nat
  /-- the largest degree -/
  D : Nat
  /-- the largest length of a face -/
  F : Nat
  /-- `K - 3`: the walks of rule 3 have at most `r1 + 1` edges -/
  r1 : Nat
  /-- `N + K` for `N` lines: the vertices of the disk are smaller than `lim` -/
  lim : Nat
  /-- `2 ^ K - 1` -/
  lowK : Nat
  /-- the table of `q`, five bits for a vertex of the disk -/
  qt : Nat
  /-- the vertices of the disk on the sheet `1` -/
  sh : Nat
  /-- rule 5 with weights -/
  wt : Bool
  /-- rule 7 -/
  e11 : Bool

/-- The parameters of the search for `N` lines and the cycle length `K`: degree at most `4`, faces of at most `5` vertices and no weights for five lines, and `5`, `8` and
weights otherwise; rule 7 for eleven lines and `K = 4`. -/
noncomputable def mkPar (N K : Nat) : Par :=
  ⟨K, Bool.rec (motive := fun _ => Nat) 5 4 (Nat.beq N 5), Bool.rec (motive := fun _ => Nat) 8 5 (Nat.beq N 5),
    Nat.sub K 3, Nat.add N K, Nat.sub (Nat.shiftLeft 1 K) 1,
    Nat.rec (motive := fun _ => Nat) 0
      (fun v ih => Nat.add ih
        (Nat.shiftLeft (Bool.rec (motive := fun _ => Nat) v (Nat.sub v K) (Nat.ble K v)) (Nat.mul 5 v))) 24,
    Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 K) 1) K,
    Bool.rec (motive := fun _ => Bool) true false (Nat.beq N 5),
    Bool.rec (motive := fun _ => Bool) false (Nat.beq K 4) (Nat.beq N 11)⟩

/-- A state of the search. -/
structure PS where
  /-- the positive edges -/
  P : Nat
  /-- the negative edges -/
  M : Nat
  /-- degrees, corners and weights -/
  V : Nat
  /-- the walk of the first region, five bits for a vertex -/
  B : Nat
  /-- the same walk, one field for a position -/
  H : Nat
  /-- its length; `0` for a leaf -/
  L : Nat
  /-- the other regions -/
  rest : List Nat
  /-- the walk of the path -/
  path : Nat
  /-- its length -/
  plen : Nat
  /-- the vertex of the map of the last vertex of the path -/
  u : Nat
  /-- its sheet -/
  sa : Nat
  /-- the position in `B` of the last vertex of the path that lies on `B` -/
  lo : Nat
  /-- the new vertices after that position, the last one first, five bits for a vertex -/
  fr : Nat
  /-- the same walk, one field for a position -/
  frH : Nat
  /-- their number -/
  frn : Nat
  /-- the regions that the path has cut off, the last one first -/
  kr : List Nat
  /-- the next new vertex of the disk -/
  nx : Nat
  /-- the vertices of the map on the path -/
  seen : Nat
  /-- the vertices of the disk that stand for them -/
  seenN : Nat
  /-- the closed faces, the last one first -/
  faces : List Nat

/-! ## Rows -/

/-- Bit `v` of the mask `S` becomes bit `16 v`. -/
noncomputable def spread (S : Nat) : Nat := Nat.land (Nat.mul S C15) ONES

/-- Row `u` of the signed adjacency matrix. -/
def row (A u : Nat) : Nat := Nat.land (Nat.shiftRight A (Nat.mul 16 u)) 0xFFF

/-- The vertices `v` such that row `v` of `A` meets `S` or row `v` of `B` meets `T`. -/
def neighbors (A S B T : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight
    (Nat.add (Nat.lor (Nat.land A (Nat.mul S ONES)) (Nat.land B (Nat.mul T ONES))) FFF) 12) ONES) C15) 165) 0xFFF

/-- One further step of signed walks. The number `S` holds two masks: the vertices that are reached with a
positive sign (the low `16` bits) and with a negative sign (from bit `16` on). -/
noncomputable def reachStep (P M S : Nat) : Nat :=
  Nat.lor S (Nat.add (neighbors P (Nat.land S 0xFFF) M (Nat.shiftRight S 16))
    (Nat.shiftLeft (neighbors M (Nat.land S 0xFFF) P (Nat.shiftRight S 16)) 16))

/-- `rounds` further steps of signed walks. -/
noncomputable def reach (P M S rounds : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) S (fun _ ih => reachStep P M ih) rounds

/-- The vertices of degree `D`, for a number `V` in which no degree exceeds `D`. -/
def full (V D : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight
    (Nat.add (Nat.land V F4) (Nat.mul (Nat.sub 16 D) ONES)) 4) ONES) C15) 165) 0xFFF

/-- One half of rule 7: the number is `0` if and only if no neighbour `z ≠ y` of `x` has common neighbours of
both signs with `y` and at least three common neighbours with `y`. The arguments `pos` and `neg` hold in row `z`
the common neighbours of `y` and `z` with equal and with opposite signs. -/
noncomputable def e11z2 (P M x y pos neg : Nat) : Nat :=
  Nat.land
    (Nat.land (Nat.land (Nat.land (Nat.shiftRight (Nat.add pos FFF) 12) (Nat.shiftRight (Nat.add neg FFF) 12))
      (Nat.shiftRight (Nat.add
        (Nat.land (Nat.land (Nat.lor pos neg) (Nat.sub (Nat.lor (Nat.lor pos neg) HI) ONES))
          (Nat.sub (Nat.lor (Nat.land (Nat.lor pos neg) (Nat.sub (Nat.lor (Nat.lor pos neg) HI) ONES)) HI) ONES))
        FFF) 12)) ONES)
    (spread (Nat.land (Nat.lor (row P x) (row M x)) (Nat.xor 0xFFF (Nat.shiftLeft 1 y))))

/-- One half of rule 7 for the vertices `x`, `y`. -/
noncomputable def e11z (P M x y : Nat) : Nat :=
  e11z2 P M x y
    (Nat.lor (Nat.land (Nat.mul (row P y) ONES) P) (Nat.land (Nat.mul (row M y) ONES) M))
    (Nat.lor (Nat.land (Nat.mul (row P y) ONES) M) (Nat.land (Nat.mul (row M y) ONES) P))

/-! ## Regions -/

/-- `g :: kr` if the region `g` exists. -/
noncomputable def consGap (g : Nat) (kr : List Nat) : List Nat :=
  Bool.rec (motive := fun _ => List Nat) (g :: kr) kr (Nat.beq g 0)

/-- The region between the visits of the positions `lo` and `j` of the walk `B`, `H`: the vertices `b_lo, …, b_j`,
where `last` is `b_j`, and the new vertices in the reversed order. It is `0` if it has fewer than three vertices. -/
noncomputable def gap (B H lo j last fr frH frn : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (Nat.add (Nat.add (Nat.add (Nat.sub j lo) 1) frn)
      (Nat.add
        (Nat.mul 32 (Nat.lor (Nat.lor
          (Nat.land (Nat.shiftRight B (Nat.mul 5 lo)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 (Nat.sub j lo))) 1))
          (Nat.shiftLeft last (Nat.mul 5 (Nat.sub j lo))))
          (Nat.shiftLeft fr (Nat.mul 5 (Nat.succ (Nat.sub j lo))))))
        (Nat.shiftLeft (Nat.lor (Nat.lor
          (Nat.land (Nat.shiftRight H (Nat.mul 32 lo)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (Nat.sub j lo))) 1))
          (Nat.shiftLeft (Nat.shiftLeft 1 last) (Nat.mul 32 (Nat.sub j lo))))
          (Nat.shiftLeft frH (Nat.mul 32 (Nat.succ (Nat.sub j lo))))) 125)))
    (Nat.ble 3 (Nat.add (Nat.add (Nat.sub j lo) 1) frn))

/-- `kr` in the reversed order, followed by `rest`. -/
noncomputable def revApp (kr rest : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc) (fun x _ ih acc => ih (x :: acc)) kr rest

/-- The path state at the first edge of the region `r`. The arguments `w0` and `w1` are the vertices of the map
of its first two vertices. -/
noncomputable def startR (par : Par) (P M V r : Nat) (rs : List Nat) (nx : Nat) (faces : List Nat) (w0 w1 : Nat) : PS :=
  ⟨P, M, V, Nat.land (Nat.shiftRight r 5) M120, Nat.shiftRight r 125, Nat.land r 31, rs,
    Nat.land (Nat.shiftRight r 5) 1023, 2, w1, Nat.land (Nat.shiftRight par.sh (Nat.land (Nat.shiftRight r 10) 31)) 1,
    1, 0, 0, 0, [], nx, Nat.lor (Nat.shiftLeft 1 w0) (Nat.shiftLeft 1 w1),
    Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.add w0 par.K)) (Nat.land (Nat.shiftLeft 1 w0) par.lowK))
      (Nat.lor (Nat.shiftLeft 1 (Nat.add w1 par.K)) (Nat.land (Nat.shiftLeft 1 w1) par.lowK)), faces⟩

/-- The path state at the first edge of the first region, or the leaf if no region is left. -/
noncomputable def start (par : Par) (P M V : Nat) (regions : List Nat) (nx : Nat) (faces : List Nat) : PS :=
  List.rec (motive := fun _ => PS) ⟨P, M, V, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, [], nx, 0, 0, faces⟩
    (fun r rs _ => startR par P M V r rs nx faces
      (Nat.land (Nat.shiftRight par.qt (Nat.mul 5 (Nat.land (Nat.shiftRight r 5) 31))) 31)
      (Nat.land (Nat.shiftRight par.qt (Nat.mul 5 (Nat.land (Nat.shiftRight r 10) 31))) 31)) regions

/-! ## Closing a face -/

/-- Add the same offset to each masked row, then expose bit `width` of each sum. -/
def laneCarry (word mask offset width : Nat) : Nat :=
  Nat.shiftRight (Nat.add (Nat.land word mask) (Nat.mul offset ONES)) width

/-- A set bit at the beginning of a row means that the current weight plus five
for each remaining corner can exceed ten. -/
def availableWeight (word cap : Nat) : Nat :=
  Nat.shiftRight (Nat.sub
    (Nat.add (Nat.land (Nat.shiftRight word 8) FF) (Nat.mul (Nat.add (Nat.mul 5 cap) 245) ONES))
    (Nat.mul 5 (Nat.land (Nat.shiftRight word 4) F4))) 8

/-- Allocated vertices whose count of finished corners equals their degree. -/
def completeVertices (word used : Nat) : Nat :=
  let usedMask := Nat.land ONES (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 used)) 1)
  let different := laneCarry (Nat.xor word (Nat.shiftRight word 4)) F4 15 4
  Nat.land usedMask (Nat.xor ONES (Nat.land different ONES))

/-- Vertices on the new face which exceed the corner limit or cannot meet the
weight requirement after all remaining corners have been filled. -/
noncomputable def faceFailures (cap : Nat) (weighted : Bool) (face word : Nat) : Nat :=
  Nat.lor (Nat.land (laneCarry (Nat.shiftRight word 4) F4 (Nat.sub 15 cap) 4) face)
    (Bool.rec (motive := fun _ => Nat) 0
      (Nat.xor (Nat.land (availableWeight word cap) face) face) weighted)

/-- Allocated, completed vertices which fail the minimum degree or weight test. -/
noncomputable def completedFailures (weighted : Bool) (word used : Nat) : Nat :=
  let complete := completeVertices word used
  let degree := laneCarry word F4 13 4
  let good := Bool.rec (motive := fun _ => Nat) degree
    (Nat.land degree (laneCarry (Nat.shiftRight word 8) FF 245 8)) weighted
  Nat.xor (Nat.land complete good) complete

/-- One bit for each rejected vertex. Zero accepts the face. -/
noncomputable def finishFailures (cap used : Nat) (weighted : Bool) (face word : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Nat.lor (faceFailures cap false face word) (completedFailures false word used))
    (Nat.lor (faceFailures cap true face word) (completedFailures true word used)) weighted

/-- Close a face when its vertices pass rules 5 and 6. `sp` selects its vertices
and `V2` already includes its corner counts and weights. -/
noncomputable def finish2 (par : Par) (P M plen path : Nat) (kr rest : List Nat) (nx : Nat) (faces : List Nat)
    (tail : List PS) (sp V2 : Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS) tail
    (start par P M V2 (revApp kr rest) nx (Nat.add plen (Nat.mul 32 path) :: faces) :: tail)
    (Nat.beq (finishFailures par.D (Nat.sub nx par.K) par.wt sp V2) 0)

/-- The state after the face `path` has been closed, before `tail`; it is omitted if rule 5 or rule 6 rejects the
face. -/
noncomputable def finish (par : Par) (P M V plen path seen : Nat) (kr rest : List Nat) (nx : Nat) (faces : List Nat)
    (tail : List PS) : List PS :=
  finish2 par P M plen path kr rest nx faces tail (spread seen)
    (Nat.add V (Nat.mul (spread seen) (Nat.add 16 (Nat.mul 256
      (Nat.sub (Nat.mul 2 (Nat.sub plen 2)) (Nat.sub (Nat.mul 2 (Nat.sub plen 2)) 5))))))

/-! ## The children of a path state -/

/-- The child whose path ends at the vertex `v` at the position `j` of the region; `w` and `sv` are the vertex of
the map and the sheet of `v`. -/
noncomputable def tailKid (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen : Nat) (kr : List Nat)
    (nx seen seenN : Nat) (faces : List Nat) (v j w sv : Nat) : PS :=
  ⟨P, M, V, B, H, L, rest, Nat.lor path (Nat.shiftLeft v (Nat.mul 5 plen)), Nat.succ plen, w, sv, j, 0, 0, 0, kr, nx,
    Nat.lor seen (Nat.shiftLeft 1 w),
    Nat.lor seenN (Nat.lor (Nat.shiftLeft 1 (Nat.add w par.K)) (Nat.land (Nat.shiftLeft 1 w) par.lowK)), faces⟩

/-- The child that follows the edge of the region from the position `lo` to the next position, before `tail`. It
exists if the path may grow, if its last vertex lies on the region, and if the next vertex `v1` is new for the
path. -/
noncomputable def reuseNext (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen lo frn : Nat) (kr : List Nat)
    (nx seen seenN : Nat) (faces : List Nat) (tail : List PS) (v1 : Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS) tail
    (tailKid par P M V B H L rest path plen kr nx seen seenN faces v1 (Nat.succ lo)
      (Nat.land (Nat.shiftRight par.qt (Nat.mul 5 v1)) 31) (Nat.land (Nat.shiftRight par.sh v1) 1) :: tail)
    (Nat.beq (Nat.add (Nat.add (Nat.sub 1 (Nat.sub par.F plen)) frn)
      (Nat.add (Nat.sub 1 (Nat.sub L (Nat.succ lo))) (Nat.land (Nat.shiftRight seenN v1) 1))) 0)

/-- The children of a path state whose last vertex has the largest degree: only an edge of the region can
follow. -/
noncomputable def kidsU (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen lo frn : Nat) (kr : List Nat)
    (nx seen seenN : Nat) (faces : List Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS)
    (reuseNext par P M V B H L rest path plen lo frn kr nx seen seenN faces []
      (Nat.land (Nat.shiftRight B (Nat.mul 5 (Nat.succ lo))) 31))
    (finish par P M V plen path seen kr rest nx faces
      (reuseNext par P M V B H L rest path plen lo frn kr nx seen seenN faces []
        (Nat.land (Nat.shiftRight B (Nat.mul 5 (Nat.succ lo))) 31)))
    (Nat.beq (Nat.add (Nat.sub 3 plen) (Nat.add frn (Nat.sub (Nat.sub L 1) lo))) 0)

/-- The last part of the closing with a new edge: the numbers with the edge are `P2`, `M2`, `V2`. -/
noncomputable def closeNew2 (par : Par) (B H L : Nat) (rest : List Nat) (path plen u lo fr frH frn : Nat) (kr : List Nat)
    (nx seen : Nat) (faces : List Nat) (w0 : Nat) (tail : List PS) (P2 M2 V2 : Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS) tail
    (finish par P2 M2 V2 plen path seen
      (consGap (gap B H lo L (Nat.land path 31) fr frH frn) kr) rest nx faces tail)
    (Bool.rec (motive := fun _ => Bool) true
      (Nat.beq (Nat.lor (e11z P2 M2 u w0) (e11z P2 M2 w0 u)) 0) par.e11)

/-- The children that close the path at `b_0`, before `tail`, for a last vertex below the largest degree. A new
edge cannot reach the vertices of `base`, which are adjacent to `u` or have the largest degree, and the vertices
of `BR`, which short signed walks join to `u`: on the sheet `0` in its low `16` bits and on the sheet `1` from bit
`16` on. The walks are computed only if `base` does not decide. `w0` and `s0` are the vertex of the map and the
sheet of `b_0`. -/
noncomputable def closeN (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen : Nat) (faces : List Nat) (base BR : Nat) (tail : List PS) (w0 s0 : Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS)
    (Bool.rec (motive := fun _ => List PS) tail
      (Bool.rec (motive := fun _ => List PS) tail
        (closeNew2 par B H L rest path plen u lo fr frH frn kr nx seen faces w0 tail
          (Nat.add P (Nat.mul (Nat.sub 1 (Nat.xor sa s0))
            (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 u) w0)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 w0) u)))))
          (Nat.add M (Nat.mul (Nat.xor sa s0)
            (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 u) w0)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 w0) u)))))
          (Nat.add V (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 u)) (Nat.shiftLeft 1 (Nat.mul 16 w0)))))
        (Nat.beq (Nat.land (Nat.shiftRight BR (Nat.add (Nat.mul 16 s0) w0)) 1) 0))
      (Nat.beq (Nat.land (Nat.shiftRight base w0) 1) 0))
    (finish par P M V plen path seen kr rest nx faces tail)
    (Nat.beq (Nat.add frn (Nat.sub (Nat.sub L 1) lo)) 0)

/-- The last part of `candKid`: the numbers with the new edge are `P2`, `M2`, `V2`. -/
noncomputable def candKid3 (par : Par) (B H L : Nat) (rest : List Nat) (path plen u lo fr frH frn : Nat) (kr : List Nat)
    (nx seen seenN : Nat) (faces : List Nat) (tail : List PS) (j v w sv P2 M2 V2 : Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS) tail
    (tailKid par P2 M2 V2 B H L rest path plen (consGap (gap B H lo j v fr frH frn) kr) nx seen seenN faces v j w sv
      :: tail)
    (Bool.rec (motive := fun _ => Bool) true
      (Nat.beq (Nat.lor (e11z P2 M2 u w) (e11z P2 M2 w u)) 0) par.e11)

/-- The second part of `candKid`: `v` is the vertex at the position `j`, and `w`, `sv` its vertex of the map and
its sheet. -/
noncomputable def candKid2 (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) (tail : List PS) (j v w sv : Nat) : List PS :=
  candKid3 par B H L rest path plen u lo fr frH frn kr nx seen seenN faces tail j v w sv
    (Nat.add P (Nat.mul (Nat.sub 1 (Nat.xor sa sv))
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 u) w)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 w) u)))))
    (Nat.add M (Nat.mul (Nat.xor sa sv)
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 u) w)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 w) u)))))
    (Nat.add V (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 u)) (Nat.shiftLeft 1 (Nat.mul 16 w))))

/-- The child that visits the position `j` of the region by a new edge, before `tail`. -/
noncomputable def candKid (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) (tail : List PS) (j v : Nat) : List PS :=
  candKid2 par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces tail j v
    (Nat.land (Nat.shiftRight par.qt (Nat.mul 5 v)) 31) (Nat.land (Nat.shiftRight par.sh v) 1)

/-- The index of the lowest bit of `x`, for `0 < x < 2 ^ 32`. -/
noncomputable def lowbit (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight DBT (Nat.mul 5 (Nat.shiftRight
    (Nat.land (Nat.mul (Nat.land x (Nat.xor x (Nat.sub x 1))) DB) 0xFFFFFFFF) 27))) 31

/-- The children that visit the positions of the set `cand` by a new edge, in the order of the positions, before
`tail`. The first argument bounds the number of the positions. -/
noncomputable def candLoop (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) (tail : List PS) : Nat → Nat → List PS :=
  Nat.rec (motive := fun _ => Nat → List PS) (fun _ => tail)
    (fun _ ih cand => Bool.rec (motive := fun _ => List PS)
      (candKid par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces
        (ih (Nat.sub cand (Nat.shiftLeft 1 (lowbit cand)))) (lowbit cand)
        (Nat.land (Nat.shiftRight B (Nat.mul 5 (lowbit cand))) 31))
      tail (Nat.beq cand 0))

/-- The child that passes to the new vertex `nx` of the disk; `w = nx - K` is its vertex of the map. -/
noncomputable def freshKid (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) (w : Nat) : PS :=
  ⟨Nat.add P (Nat.mul (Nat.sub 1 sa)
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 u) w)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 w) u)))),
    Nat.add M (Nat.mul sa
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 u) w)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 w) u)))),
    Nat.add V (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 u)) (Nat.shiftLeft 1 (Nat.mul 16 w))),
    B, H, L, rest, Nat.lor path (Nat.shiftLeft nx (Nat.mul 5 plen)), Nat.succ plen, w, 0, lo,
    Nat.lor nx (Nat.shiftLeft fr 5), Nat.lor (Nat.shiftLeft 1 nx) (Nat.shiftLeft frH 32), Nat.succ frn, kr,
    Nat.succ nx, Nat.lor seen (Nat.shiftLeft 1 w), Nat.lor seenN (Nat.shiftLeft 1 nx), faces⟩

/-- The positions of the walk `H` whose vertex lies in the set `S` of vertices of the disk. -/
noncomputable def hit (H S : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight (Nat.add (Nat.land H (Nat.mul S ONEP)) FFP) 24) ONEP)
    C31) 713) 0xFFFFFF

/-- The children that visit a later position of the region by a new edge, before `tail`. `cand0` holds the
positions after `lo` whose vertex is new for the path and not in `base`; the walks of `BR` are computed only if
there is such a position. -/
noncomputable def candPart (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) (BR : Nat) (tail : List PS) (cand0 : Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS)
    (candLoop par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces tail 24
      (Nat.land cand0 (Nat.xor 0xFFFFFF (hit H
        (Nat.lor (Nat.lor (Nat.land BR par.lowK)
          (Nat.shiftLeft (Nat.shiftRight (Nat.land BR 0xFFF) par.K) (Nat.mul 2 par.K)))
          (Nat.shiftLeft (Nat.land (Nat.shiftRight BR 16) par.lowK) par.K))))))
    tail (Nat.beq cand0 0)

/-- The children of a path state whose last vertex is below the largest degree, with the numbers `base` and `BR`
of `closeN`: the path closes at `b_0`; it follows the edge of the region; it visits a later vertex of the region
by a new edge; it passes to a new vertex. -/
noncomputable def kidsN2 (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) (base BR : Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS → List PS)
    (fun tail => tail)
    (fun tail => closeN par P M V B H L rest path plen u sa lo fr frH frn kr nx seen faces base BR tail
      (Nat.land (Nat.shiftRight par.qt (Nat.mul 5 (Nat.land path 31))) 31)
      (Nat.land (Nat.shiftRight par.sh (Nat.land path 31)) 1))
    (Nat.ble 3 plen)
    (Bool.rec (motive := fun _ => List PS)
      (reuseNext par P M V B H L rest path plen lo frn kr nx seen seenN faces
        (candPart par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces BR
          (Bool.rec (motive := fun _ => List PS) []
            [freshKid P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces (Nat.sub nx par.K)]
            (Nat.ble (Nat.succ nx) par.lim))
          (Nat.land (Nat.sub (Nat.shiftLeft 1 L) (Nat.shiftLeft 1 (Nat.succ lo)))
            (Nat.xor 0xFFFFFF (hit H (Nat.lor seenN
              (Nat.lor (Nat.lor (Nat.land base par.lowK)
                (Nat.shiftLeft (Nat.shiftRight base par.K) (Nat.mul 2 par.K)))
                (Nat.shiftLeft (Nat.land base par.lowK) par.K)))))))
        (Nat.land (Nat.shiftRight B (Nat.mul 5 (Nat.succ lo))) 31))
      [] (Nat.beq plen par.F))

/-- The children of a path state whose last vertex is below the largest degree. `base` holds the vertices that
are adjacent to `u` or have the largest degree, and `R` the vertices that short signed walks join to `u`. -/
noncomputable def kidsN (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) (base R : Nat) : List PS :=
  kidsN2 par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces base
    (Nat.lor (Nat.land (Nat.shiftRight R (Nat.mul 16 (Nat.sub 1 sa))) 0xFFF)
      (Nat.shiftLeft (Nat.land (Nat.shiftRight R (Nat.mul 16 sa)) 0xFFF) 16))

/-- The children of a path state, in the order of the search. -/
noncomputable def kidsF (par : Par) (P M V B H L : Nat) (rest : List Nat) (path plen u sa lo fr frH frn : Nat)
    (kr : List Nat) (nx seen seenN : Nat) (faces : List Nat) : List PS :=
  Bool.rec (motive := fun _ => List PS)
    (kidsN par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces
      (Nat.lor (Nat.lor (row P u) (row M u)) (full V par.D))
      (reach P M (Nat.lor (Nat.lor (Nat.shiftLeft 1 u) (row P u)) (Nat.shiftLeft (row M u) 16)) par.r1))
    (kidsU par P M V B H L rest path plen lo frn kr nx seen seenN faces)
    (Nat.beq (Nat.land (Nat.shiftRight V (Nat.mul 16 u)) 15) par.D)

/-- The children of a path state. -/
noncomputable def kids (par : Par) (ps : PS) : List PS :=
  PS.rec (motive := fun _ => List PS) (kidsF par) ps

/-! ## The first state -/

/-- The positive edges of the cycle `0, 1, …, K-1`: the edges `a, a+1` for `a + 1 < K`. -/
noncomputable def rootP (K : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun a ih => Nat.add ih (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 a) (Nat.add a 1)))
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 (Nat.add a 1)) a)))) (Nat.sub K 1)

/-- The region `0, 1, …, n-1` without its length, divided by `32`. -/
noncomputable def rootWalk (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun v ih => Nat.add ih (Nat.add (Nat.shiftLeft v (Nat.mul 5 v)) (Nat.shiftLeft 1 (Nat.add 120 (Nat.mul 33 v))))) n

/-- The first path state: the cycle `0, …, K-1` with one negative edge, between `K-1` and `0`, and the region
`0, …, 2K-1`. -/
noncomputable def root (par : Par) : PS :=
  start par (rootP par.K)
    (Nat.add (Nat.shiftLeft 1 (Nat.mul 16 (Nat.sub par.K 1))) (Nat.shiftLeft 1 (Nat.sub par.K 1)))
    (Nat.mul 2 (Nat.land ONES (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 par.K)) 1)))
    [Nat.add (Nat.mul 2 par.K) (Nat.mul 32 (rootWalk (Nat.mul 2 par.K)))] (Nat.mul 2 par.K) []

/-! ## The maps of a list, and the test of a leaf

The list of the maps is a table (`tab`): a list of blocks, each of which holds `256` entries of `1760` bits. An
entry consists of three numbers.

* `T` (1440 bits): for the vertex `V < 12` and the *code* `X < 24` of a neighbour, five bits at the position
  `5 (24 V + X)`: the code of the neighbour that follows `X` in the rotation at `V`. The code of a neighbour is
  `2 w + s` for the vertex `w` and the sign `s` of the edge (`0`: positive).
* `MASK` (288 bits): bit `24 V + X` is set if `X` is the code of a neighbour of `V`.
* `nv`: the number of vertices.

A *hint* for a leaf is a number `idx + 2 ^ 16 * o + 2 ^ 17 * LT`: the index of a map of the list, an orientation
`o`, and five bits for every vertex `v` of the disk: `LT v = 2 V + e`, where the vertex `v` goes to the vertex `V`
of that map and `e` is the sheet of its image. The test `leafOk` establishes that this is an isomorphism of the map
that the faces of the leaf form onto the map of the list (soundness: `LinePackings.Census.PackedDisk.Leaf`). -/

/-- One corner of a face. `ext` is the walk of the face with its last vertex in front and its first vertex at the
end; the corner number `i` consists of the entries `i`, `i + 1`, `i + 2` of `ext`. The arguments `lp`, `lv`, `lq`
are the values of `LT` at these three vertices. The result is `acc` with the bit of the entry of the table that
the corner uses; a number of at least `2 ^ 300` is added if this bit was set before, or if the entry of the
table differs from the corner. -/
noncomputable def corner2 (T o acc lp lv lq : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add acc
    (Nat.shiftLeft 1 (Nat.add (Nat.mul 24 (Nat.shiftRight lv 1))
      (Nat.xor (Nat.xor lq (Nat.land lv 1)) (Nat.mul (Nat.xor (Nat.land lv 1) o) (Nat.xor lp lq))))))
    (Nat.shiftLeft (Nat.land acc
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 24 (Nat.shiftRight lv 1))
        (Nat.xor (Nat.xor lq (Nat.land lv 1)) (Nat.mul (Nat.xor (Nat.land lv 1) o) (Nat.xor lp lq)))))) 300))
    (Nat.shiftLeft (Nat.xor
      (Nat.land (Nat.shiftRight T (Nat.mul 5 (Nat.add (Nat.mul 24 (Nat.shiftRight lv 1))
        (Nat.xor (Nat.xor lq (Nat.land lv 1)) (Nat.mul (Nat.xor (Nat.land lv 1) o) (Nat.xor lp lq)))))) 31)
      (Nat.xor (Nat.xor lp (Nat.land lv 1)) (Nat.mul (Nat.xor (Nat.land lv 1) o) (Nat.xor lp lq)))) 600)

/-- The corner number `i` of the walk `ext`. -/
noncomputable def corner (T o LT ext i acc : Nat) : Nat :=
  corner2 T o acc
    (Nat.land (Nat.shiftRight LT (Nat.mul 5 (Nat.land (Nat.shiftRight ext (Nat.mul 5 i)) 31))) 31)
    (Nat.land (Nat.shiftRight LT (Nat.mul 5 (Nat.land (Nat.shiftRight ext (Nat.mul 5 (Nat.succ i))) 31))) 31)
    (Nat.land (Nat.shiftRight LT (Nat.mul 5 (Nat.land (Nat.shiftRight ext (Nat.mul 5 (Nat.succ (Nat.succ i)))) 31))) 31)

/-- All corners of a face `f = m + 32 * walk`. -/
noncomputable def faceAcc (T o LT f acc : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) acc
    (fun i ih => corner T o LT
      (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight f (Nat.mul 5 (Nat.land f 31))) 31)
        (Nat.shiftLeft (Nat.shiftRight f 5) 5))
        (Nat.shiftLeft (Nat.land (Nat.shiftRight f 5) 31) (Nat.mul 5 (Nat.succ (Nat.land f 31))))) i ih)
    (Nat.land f 31)

/-- All corners of all faces. -/
noncomputable def facesAcc (T o LT : Nat) (faces : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun f _ ih => faceAcc T o LT f ih) faces

/-- The sum of `2 ^ V` over the images `V` of the `used` vertices of the map: the vertex `w` of the map is the
vertex `w` of the disk for `w < K` and the vertex `w + K` otherwise. -/
noncomputable def imgSum (K LT used : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun w ih => Nat.add ih (Nat.shiftLeft 1 (Nat.shiftRight (Nat.land (Nat.shiftRight LT
      (Nat.mul 5 (Bool.rec (motive := fun _ => Nat) w (Nat.add w K) (Nat.ble K w)))) 31) 1))) used

/-- The test of a leaf with the entry `e` of the table, the orientation `o` and the values `LT`. -/
noncomputable def leafOk2 (K nx : Nat) (faces : List Nat) (e o LT : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add
    -- the map of the list has as many vertices as the leaf
    (Nat.xor (Nat.shiftRight e 1728) (Nat.sub nx K))
    -- the two copies of a vertex of the boundary go to the two sheets of one vertex
    (Nat.xor (Nat.land (Nat.shiftRight LT (Nat.mul 5 K)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1))
      (Nat.xor (Nat.land LT (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1))
        (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 5 K)) 1) 31))))
    -- the vertices of the leaf go to distinct vertices
    (Nat.xor (imgSum K LT (Nat.sub nx K)) (Nat.sub (Nat.shiftLeft 1 (Nat.sub nx K)) 1)))
    -- the corners of the faces are the entries of the table
    (Nat.xor (facesAcc (Nat.land e (Nat.sub (Nat.shiftLeft 1 1440) 1)) o LT faces)
      (Nat.land (Nat.shiftRight e 1440) (Nat.sub (Nat.shiftLeft 1 288) 1)))) 0

/-- The test of a leaf with the hint `h`. -/
noncomputable def leafOk (tab : List Nat) (K nx : Nat) (faces : List Nat) (h : Nat) : Bool :=
  leafOk2 K nx faces (entry tab (Nat.land h 65535)) (Nat.land (Nat.shiftRight h 16) 1) (Nat.shiftRight h 17)

/-! ## The search with the tests of the leaves -/

/-- The children of a path state in the tree of the search: a leaf has none. -/
noncomputable def kidsX (par : Par) (ps : PS) : List PS :=
  PS.rec (motive := fun _ => List PS)
    (fun P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces =>
      Bool.rec (motive := fun _ => List PS)
        (kidsF par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces) [] (Nat.beq L 0)) ps

/-- The hints after the first one if the leaf passes its test with the first hint, and no hints otherwise. -/
noncomputable def leafStep (tab : List Nat) (K nx : Nat) (faces hints : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun h hs _ => Bool.rec (motive := fun _ => List Nat) [] hs (leafOk tab K nx faces h)) hints

/-- `g` along a list, from the left: the hints that remain. -/
noncomputable def foldK (g : PS → List Nat → List Nat) (ks : List PS) (hints : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun h => h) (fun k _ r h => r (g k h)) ks hints

/-- The search below a path state. Every leaf takes one hint, in the order of the search, and the result are the
hints that remain. If the test of a leaf fails, if the hints end, or if the depth exceeds the first argument, the
result is the empty list, and it stays empty. -/
noncomputable def fullOk (par : Par) (tab : List Nat) : Nat → PS → List Nat → List Nat :=
  Nat.rec (motive := fun _ => PS → List Nat → List Nat) (fun _ _ => [])
    (fun _ ih ps hints => PS.rec (motive := fun _ => List Nat)
      (fun P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces =>
        Bool.rec (motive := fun _ => List Nat)
          (foldK ih (kidsF par P M V B H L rest path plen u sa lo fr frH frn kr nx seen seenN faces) hints)
          (leafStep tab par.K nx faces hints) (Nat.beq L 0)) ps)

/-- Entry `i` of a list of path states. -/
noncomputable def nthO (l : List PS) (i : Nat) : Option PS :=
  List.rec (motive := fun _ => Nat → Option PS) (fun _ => none)
    (fun x _ ih i => Nat.rec (motive := fun _ => Option PS) (some x) (fun j _ => ih j) i) l i

/-- The path state at an address: the list of the numbers of the children on the way from the first state, the
last number first. -/
noncomputable def stateAt (par : Par) (addr : List Nat) : Option PS :=
  List.rec (motive := fun _ => Option PS) (some (root par))
    (fun i _ ih => Option.rec (motive := fun _ => Option PS) none (fun ps => nthO (kidsX par ps) i) ih) addr

/-- The search below the children of a path state whose number has its bit in `mask`; `i` counts the children. -/
noncomputable def foldMask (g : PS → List Nat → List Nat) (mask : Nat) (ks : List PS) (i : Nat) (hints : List Nat) :
    List Nat :=
  List.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ h => h)
    (fun k _ r i h => r (Nat.succ i)
      (Bool.rec (motive := fun _ => List Nat) h (g k h) (Nat.beq (Nat.land (Nat.shiftRight mask i) 1) 1))) ks i hints

/-- The number of the entries of a list. -/
noncomputable def lenK (ks : List PS) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ r => Nat.succ r) ks

/-- The last hint: it follows the hints of the leaves. -/
def SENT : Nat := 0x10000000000000000000000000000000000000000000000000

/-- The list consists of the last hint alone. -/
noncomputable def isEnd (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x xs _ => List.rec (motive := fun _ => Bool) (Nat.beq x SENT) (fun _ _ _ => false) xs) l

/-- **The test of a group.** The path state at the address `addr` exists, it has exactly `n ≥ 1` children, and the
search below every child whose number has its bit in `mask` passes the tests of all leaves with the hints. -/
noncomputable def groupOk (par : Par) (tab : List Nat) (fuel : Nat) (addr : List Nat) (n mask : Nat) (hints : List Nat) :
    Bool :=
  Option.rec (motive := fun _ => Bool) false
    (fun ps => Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (isEnd (foldMask (fullOk par tab fuel) mask (kidsX par ps) 0 hints))
        (Nat.beq (lenK (kidsX par ps)) n))
      (Nat.ble 1 n)) (stateAt par addr)

end LinePackings.Census.PackedDisk
