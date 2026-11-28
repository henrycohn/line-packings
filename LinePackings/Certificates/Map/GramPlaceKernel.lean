module

public import LinePackings.Certificates.Map.GramNearKernel
public import LinePackings.Certificates.Map.GramRoomKernel

/-!
# Trees whose leaves may end with a cover of the places of the missing lines: the test

A map with `n < N` vertices describes the lines with contacts. The remaining
`k = N - n` lines are isolated. A leaf may cover all positions of these lines
by cells that either are infeasible or lie in the neighbourhood of a candidate.
The interval claims at the leaf must hold, and their final state must pass
`placeG`.

**Coordinates.** Three vertices `u0`, `u1`, `u2` form a frame, with claims for its numbers (`frameB`), and
every vertex `j` has claims for its second and third coordinate (`vertB`); its first coordinate is its inner
product with `u0`. A unit vector `y` has coordinates `p` in this frame. One of them has the largest absolute
value, at the *axis*; the vector `z = p / p_axis` has the coordinate `1` at the axis and two coordinates
`u, v` in `[-1, 1]`, and `y` and `z` span the same line.

**Cells.** A cell (`Cell`) is an axis and a rectangle of `(u, v)`; its ends are natural numbers `U` for
`u = U / 2^48 - 1`. A tuple (`Tup`) holds one cell for every missing line, at most three. The test works
through a stack of tuples, which holds at the start the `3^k` tuples of the whole charts (`roots`), with a list
of nodes of one byte, read in blocks of 512 (`tupLoop`, which passes its state on as numerals, `force`): the
kind (2 bits) and

* kind `0`: a line `a` and a direction; the cell of `a` is bisected, and both tuples go on the stack;
* kind `1`: a line `a` and a vertex `j` with `⟨z, x_j⟩² ≥ c² |z|²` on the cell (`coreRej`);
* kind `2`: two lines `a < b` with `⟨z_a, z_b⟩² > c² |z_a|² |z_b|²` on their cells (`pairRej`), or whose cells
  are in the wrong order (`ordRej`): the lines are interchangeable, and the tuples whose axes and first
  coordinates increase with the line suffice;
* kind `3`: a box that contains the tuple.

A *box* is a tuple of cells with claims for the inner products of the normalized vectors of its cells with all
vertices and among each other. The state with these claims for the vectors `n, …, n + k - 1` passes the test
near the candidate, `nearBN` with `n + k` vectors (`boxB`); a box is tested once.

**Centred forms.** A number is a triple `(p, n, r)` of natural numbers (`Cen`) for the middle `p - n` and the
radius `r`, at a scale: a coordinate of a cell or a range of the state has the scale `2^49`. A product has the
middle of the products and the radius `|m₁| r₂ + |m₂| r₁ + r₁ r₂`. All operations are additions and
multiplications of natural numbers.

The data of such a node, after its entries: the frame (three numbers of 4 bits), its three claims, twelve
claims for the second and twelve for the third coordinates of the vertices (104 bits each), the number of the
boxes (6 bits), the boxes, the number of the nodes (24 bits), and the bytes of the nodes. A box: three cells
(202 bits each: the axis and four ends of 50 bits), three claims for `1 / |z|`, the claims for the inner
products with the vertices (at `104 (12 a + j)`), three claims for the pairs of lines, and the data of
`nearBN`. -/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- `2^99`: the scale of a claim against a centred form at the scale `2^147`. -/
def P99 : Nat := 633825300114114700748351602688

/-- `2^148`: the scale of a claim against a centred form at the scale `2^196`. -/
def P148 : Nat := 356811923176489970264571492362373784095686656

/-- `2^194`. -/
def P194 : Nat := 25108406941546723055343157692830665664409421777856138051584

/-- `2^4096`: a block of 512 nodes. -/
noncomputable def W4096 : Nat := Nat.shiftLeft 1 4096

/-! ## Centred forms -/

/-- A centred form: the middle `p - n` and the radius `r`. -/
structure Cen where
  /-- The positive part of the middle. -/
  p : Nat
  /-- The negative part of the middle. -/
  n : Nat
  /-- The radius. -/
  r : Nat

/-- Three centred forms: the coordinates of a vector. -/
structure V3 where
  /-- The first coordinate. -/
  x : Cen
  /-- The second coordinate. -/
  y : Cen
  /-- The third coordinate. -/
  z : Cen

/-- The absolute value of `p - n`. -/
noncomputable def absD (p n : Nat) : Nat := Nat.add (Nat.sub p n) (Nat.sub n p)

/-- The positive part of the middle of a product. -/
noncomputable def mulP (a b : Cen) : Nat := Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n)

/-- The negative part of the middle of a product. -/
noncomputable def mulN (a b : Cen) : Nat := Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)

/-- The radius of a product. -/
noncomputable def mulR (a b : Cen) : Nat :=
  Nat.add (Nat.add (Nat.mul (absD a.p a.n) b.r) (Nat.mul (absD b.p b.n) a.r)) (Nat.mul a.r b.r)

/-- The positive part of the middle of an inner product. -/
noncomputable def dotP (a b : V3) : Nat := Nat.add (Nat.add (mulP a.x b.x) (mulP a.y b.y)) (mulP a.z b.z)

/-- The negative part of the middle of an inner product. -/
noncomputable def dotN (a b : V3) : Nat := Nat.add (Nat.add (mulN a.x b.x) (mulN a.y b.y)) (mulN a.z b.z)

/-- The radius of an inner product. -/
noncomputable def dotR (a b : V3) : Nat := Nat.add (Nat.add (mulR a.x b.x) (mulR a.y b.y)) (mulR a.z b.z)

/-- A lower bound for the absolute value of a number with the centred form `(P, N, R)`. -/
noncomputable def lowC (P N R : Nat) : Nat := Nat.sub (absD P N) R

/-- The square of a number. -/
noncomputable def sqN (a : Nat) : Nat := Nat.mul a a

/-! ## Cells -/

/-- A cell of a chart: the axis, and the ends of the two other coordinates, natural numbers `U` for
`U / 2^48 - 1`. -/
structure Cell where
  /-- The axis: `0`, `1`, or another number for the third coordinate. -/
  ax : Nat
  /-- The lower end of the first of the other coordinates. -/
  ul : Nat
  /-- Its upper end. -/
  uh : Nat
  /-- The lower end of the second of the other coordinates. -/
  vl : Nat
  /-- Its upper end. -/
  vh : Nat

/-- A tuple of cells, for at most three lines. -/
structure Tup where
  /-- The cell of the line `0`. -/
  a : Cell
  /-- The cell of the line `1`. -/
  b : Cell
  /-- The cell of the line `2`. -/
  c : Cell

/-- The centred form of a coordinate `U / 2^48 - 1` with `lo ≤ U ≤ hi`, at the scale `2^49`. -/
noncomputable def cenU (lo hi : Nat) : Cen := ⟨Nat.add lo hi, B1, Nat.sub hi lo⟩

/-- The centred form of the number one, at the scale `2^49`. -/
def cenOne : Cen := ⟨B1, 0, 0⟩

/-- The coordinates of the points of a cell. -/
noncomputable def zV (C : Cell) : V3 :=
  Nat.rec (motive := fun _ => V3) ⟨cenOne, cenU C.ul C.uh, cenU C.vl C.vh⟩
    (fun n _ => Nat.rec (motive := fun _ => V3) ⟨cenU C.ul C.uh, cenOne, cenU C.vl C.vh⟩
      (fun _ _ => ⟨cenU C.ul C.uh, cenU C.vl C.vh, cenOne⟩) n) C.ax

/-- The centred form of a number in the range `R`, at the scale `2^49`. -/
noncomputable def cenR (R : Nat) : Cen := ⟨mP R, B2, rad R⟩

/-- The coordinates of the vertex `j`: its inner product with the first vertex `u0` of the frame in the state,
and its claims in `CS` and `CT`. -/
noncomputable def xV (St CS CT u0 j : Nat) : V3 :=
  ⟨cenR (slot St j u0), cenR (fld CS (Nat.mul 104 j) 104), cenR (fld CT (Nat.mul 104 j) 104)⟩

/-- The largest absolute value of a coordinate `U / 2^48 - 1` with `lo ≤ U ≤ hi`, at the scale `2^49`. -/
noncomputable def uMax (lo hi : Nat) : Nat := Nat.add (absD (Nat.add lo hi) B1) (Nat.sub hi lo)

/-- A lower bound for the absolute value of such a coordinate. -/
noncomputable def uMin (lo hi : Nat) : Nat := Nat.sub (absD (Nat.add lo hi) B1) (Nat.sub hi lo)

/-- The largest `|z|²` of a cell, at the scale `2^98`. -/
noncomputable def nMax (C : Cell) : Nat :=
  Nat.add (Nat.add BT2 (sqN (uMax C.ul C.uh))) (sqN (uMax C.vl C.vh))

/-- A lower bound for `|z|²` on a cell, at the scale `2^98`. -/
noncomputable def nMin (C : Cell) : Nat :=
  Nat.add (Nat.add BT2 (sqN (uMin C.ul C.uh))) (sqN (uMin C.vl C.vh))

/-- `⟨z, x_j⟩² ≥ c² |z|²` on the cell, for every `c` up to `chi / 2^48`. -/
noncomputable def coreRej (St CS CT u0 chi : Nat) (C : Cell) (j : Nat) : Bool :=
  Nat.ble (Nat.mul (Nat.mul 4 (Nat.mul chi chi)) (nMax C))
    (sqN (lowC (dotP (zV C) (xV St CS CT u0 j)) (dotN (zV C) (xV St CS CT u0 j))
      (dotR (zV C) (xV St CS CT u0 j))))

/-- `⟨z_a, z_b⟩² > c² |z_a|² |z_b|²` on two cells, for every `c` up to `chi / 2^48`. -/
noncomputable def pairRej (chi : Nat) (A B : Cell) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.mul (Nat.mul chi chi) (nMax A)) (nMax B)) 1)
    (Nat.mul (sqN (lowC (dotP (zV A) (zV B)) (dotN (zV A) (zV B)) (dotR (zV A) (zV B)))) DD)

/-- The cells `A`, `B` of two lines `a < b` are in the wrong order: the axis of `A` is larger, or the axes
agree and the first coordinates of `A` are larger than those of `B`. The missing lines are interchangeable, so
that it suffices to treat the tuples of positions whose axes and first coordinates increase with the line. -/
noncomputable def ordRej (A B : Cell) : Bool :=
  bor (Nat.ble (Nat.add B.ax 1) A.ax) (band (Nat.beq A.ax B.ax) (Nat.ble (Nat.add B.uh 1) A.ul))

/-! ## Tuples -/

/-- The cell of the line `a`; the third one for `a ≥ 2`. -/
noncomputable def getC (T : Tup) (a : Nat) : Cell :=
  Nat.rec (motive := fun _ => Cell) T.a (fun n _ => Nat.rec (motive := fun _ => Cell) T.b (fun _ _ => T.c) n) a

/-- The tuple with the cell `C` for the line `a`. -/
noncomputable def setC (T : Tup) (a : Nat) (C : Cell) : Tup :=
  Nat.rec (motive := fun _ => Tup) ⟨C, T.b, T.c⟩
    (fun n _ => Nat.rec (motive := fun _ => Tup) ⟨T.a, C, T.c⟩ (fun _ _ => ⟨T.a, T.b, C⟩) n) a

/-- The cell without points that fills the unused places of a tuple. -/
def zeroC : Cell := ⟨0, 0, 0, 0, 0⟩

/-- The whole chart of an axis. -/
def rootC (ax : Nat) : Cell := ⟨ax, 0, B1, 0, B1⟩

/-- Every tuple of the list, with each of the three whole charts for the line `a`. -/
noncomputable def expand (a : Nat) (L : List Tup) : List Tup :=
  List.rec (motive := fun _ => List Tup) []
    (fun T _ ih => setC T a (rootC 0) :: setC T a (rootC 1) :: setC T a (rootC 2) :: ih) L

/-- The tuples of the whole charts for `k` lines. -/
noncomputable def roots (k : Nat) : List Tup :=
  Nat.rec (motive := fun _ => List Tup) [⟨zeroC, zeroC, zeroC⟩] (fun a ih => expand a ih) k

/-- The lower half of a cell, in the direction of its second coordinate if `v` and of its first otherwise. -/
noncomputable def halfL (C : Cell) (v : Bool) : Cell :=
  Bool.rec (motive := fun _ => Cell) ⟨C.ax, C.ul, Nat.div (Nat.add C.ul C.uh) 2, C.vl, C.vh⟩
    ⟨C.ax, C.ul, C.uh, C.vl, Nat.div (Nat.add C.vl C.vh) 2⟩ v

/-- The upper half of a cell. -/
noncomputable def halfH (C : Cell) (v : Bool) : Cell :=
  Bool.rec (motive := fun _ => Cell) ⟨C.ax, Nat.div (Nat.add C.ul C.uh) 2, C.uh, C.vl, C.vh⟩
    ⟨C.ax, C.ul, C.uh, Nat.div (Nat.add C.vl C.vh) 2, C.vh⟩ v

/-- The cell `C` lies in the cell `B`. -/
noncomputable def inCell (C B : Cell) : Bool :=
  band (Nat.beq C.ax B.ax) (band (Nat.ble B.ul C.ul) (band (Nat.ble C.uh B.uh)
    (band (Nat.ble B.vl C.vl) (Nat.ble C.vh B.vh))))

/-! ## Boxes -/

/-- The cell in 202 bits. -/
noncomputable def cellOf (X : Nat) : Cell := ⟨Nat.land X 3, fld X 2 50, fld X 52 50, fld X 102 50, fld X 152 50⟩

/-- The bits of a box for a candidate with `n` lines. -/
noncomputable def boxW (n : Nat) : Nat :=
  Nat.add 4974 (Nat.add (Nat.mul 5 n) (Nat.mul 104 (Nat.add 3 (Nat.mul 2 n))))

/-- The cell of the line `a` of the box `B`. -/
noncomputable def bxCell (B a : Nat) : Cell := cellOf (fld B (Nat.mul 202 a) 202)

/-- The cell of the line `a` of the box `q` of the boxes `BX`, each of `WB` bits. -/
noncomputable def boxCell (BX WB q a : Nat) : Cell := bxCell (fld BX (Nat.mul WB q) WB) a

/-- The claim of the box for `1 / |z|` on the cell of the line `a`. -/
noncomputable def bxRho (B a : Nat) : Nat := fld B (Nat.add 606 (Nat.mul 104 a)) 104

/-- The claim of the box for the inner product of the line `a` with the vertex `j`. -/
noncomputable def bxCl (B a j : Nat) : Nat := fld B (Nat.add 918 (Nat.mul 104 (Nat.add (Nat.mul 12 a) j))) 104

/-- The claim of the box for the inner product of the lines `a < b`. -/
noncomputable def bxPp (B a b : Nat) : Nat := fld B (Nat.add 4662 (Nat.mul 104 (Nat.sub (Nat.add a b) 1))) 104

/-- The lower end of a claim for `1 / |z|`, at the scale `2^48`. -/
noncomputable def rhoL (rho : Nat) : Nat := Nat.sub (rLo rho) B1

/-- The upper end of a claim for `1 / |z|`, at the scale `2^48`. -/
noncomputable def rhoH (rho : Nat) : Nat := Nat.sub (rHi rho) B1

/-- The claim `rho` encloses `1 / |z|` on the cell. -/
noncomputable def rhoB (rho : Nat) (C : Cell) : Bool :=
  band (Nat.ble (Nat.mul (sqN (rhoL rho)) (nMax C)) P194) (Nat.ble P194 (Nat.mul (sqN (rhoH rho)) (nMin C)))

/-- The middle of a claim for `1 / |z|`, at the scale `2^49`. -/
noncomputable def rhoP (rho : Nat) : Nat := Nat.add (rhoL rho) (rhoH rho)

/-- The radius of a claim for `1 / |z|`, at the scale `2^49`. -/
noncomputable def rhoR (rho : Nat) : Nat := Nat.sub (rhoH rho) (rhoL rho)

/-- The claim `C` encloses a number with the centred form `(MP, MN, MR)` at the scale `2^48 sc`. -/
noncomputable def encB (C MP MN MR sc : Nat) : Bool :=
  band (Nat.ble (Nat.add (Nat.add (Nat.mul (rLo C) sc) MN) MR) (Nat.add MP (Nat.mul B1 sc)))
    (Nat.ble (Nat.add (Nat.add MP MR) (Nat.mul B1 sc)) (Nat.add (Nat.mul (rHi C) sc) MN))

/-- The claim `C` encloses the product of a number with the centred form `(P, N, R)` and a positive number
with the middle `rP` and the radius `rR`; the product of the scales is `2^48 sc`. -/
noncomputable def encM (C P N R rP rR sc : Nat) : Bool :=
  encB C (Nat.mul rP P) (Nat.mul rP N)
    (Nat.add (Nat.add (Nat.mul (absD P N) rR) (Nat.mul rP R)) (Nat.mul rR R)) sc

/-- The claim of the box for the inner product of the normalized vector of the line `a` with the vertex `j`. -/
noncomputable def clB (St CS CT u0 B a j : Nat) : Bool :=
  encM (bxCl B a j) (dotP (zV (bxCell B a)) (xV St CS CT u0 j)) (dotN (zV (bxCell B a)) (xV St CS CT u0 j))
    (dotR (zV (bxCell B a)) (xV St CS CT u0 j)) (rhoP (bxRho B a)) (rhoR (bxRho B a)) P99

/-- The claim of the box for the inner product of the normalized vectors of the lines `a < b`. -/
noncomputable def ppB (B a b : Nat) : Bool :=
  encM (bxPp B a b) (dotP (zV (bxCell B a)) (zV (bxCell B b))) (dotN (zV (bxCell B a)) (zV (bxCell B b)))
    (dotR (zV (bxCell B a)) (zV (bxCell B b)))
    (Nat.mul (rhoP (bxRho B a)) (rhoP (bxRho B b)))
    (Nat.add (Nat.add (Nat.mul (rhoP (bxRho B a)) (rhoR (bxRho B b))) (Nat.mul (rhoP (bxRho B b)) (rhoR (bxRho B a))))
      (Nat.mul (rhoR (bxRho B a)) (rhoR (bxRho B b)))) P148

/-- The claim of the box for the vector `p` and the line `a`: a vertex for `p < n`, the line `p - n`
otherwise. -/
noncomputable def bxG (B nvt p a : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (bxCl B a p) (bxPp B (Nat.sub p nvt) a) (Nat.ble nvt p)

/-- The test of the claim `bxG`. -/
noncomputable def bxGB (St CS CT u0 nvt B p a : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (clB St CS CT u0 B a p) (ppB B (Nat.sub p nvt) a) (Nat.ble nvt p)

/-- The state with the claims of the box for the line `a` and the first `m` vectors, and with the range
`[1, 1]` for the line itself. -/
noncomputable def extL (B nvt a : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun S => upd2 S (Nat.mul 17 (Nat.add nvt a)) ONE2)
    (fun p ih S => upd2 (ih S) (Nat.add (Nat.mul 16 p) (Nat.add nvt a)) (bxG B nvt p a))

/-- The state with the claims of the box for the first `k` lines. -/
noncomputable def extS (B nvt : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun S => S) (fun a ih S => extL B nvt a (Nat.add nvt a) (ih S))

/-- The box `B`: its claims hold for the normalized vectors of its cells, and the state with these claims
passes the test near the candidate. -/
noncomputable def boxB (nd : NearData) (St CS CT u0 nvt k B : Nat) : Bool :=
  band
    (allLt k (fun a => band (rhoB (bxRho B a) (bxCell B a))
      (allLt (Nat.add nvt a) (fun p => bxGB St CS CT u0 nvt B p a))))
    (nearBN nd (Nat.add nvt k) (extS B nvt k St) (Nat.shiftRight B 4974))

/-! ## The stack -/

/-- The test of a node that settles a tuple: a vertex that rejects the cell of a line, a pair of lines whose
cells reject each other, or a box that contains the tuple. -/
noncomputable def tupLeaf (St CS CT u0 nvt k chi BX WB nb : Nat) (T : Tup) (b : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (band (Nat.ble (Nat.add (Nat.shiftRight b 2) 1) nb)
        (allLt k (fun l => inCell (getC T l) (boxCell BX WB (Nat.shiftRight b 2) l))))
      (band (Nat.ble (Nat.add (Nat.land (Nat.shiftRight b 2) 3) 1) (Nat.shiftRight b 4))
        (band (Nat.ble (Nat.add (Nat.shiftRight b 4) 1) k)
          (bor (ordRej (getC T (Nat.land (Nat.shiftRight b 2) 3)) (getC T (Nat.shiftRight b 4)))
            (pairRej chi (getC T (Nat.land (Nat.shiftRight b 2) 3)) (getC T (Nat.shiftRight b 4))))))
      (Nat.beq (Nat.land b 3) 2))
    (band (Nat.ble (Nat.add (Nat.land (Nat.shiftRight b 2) 3) 1) k)
      (band (Nat.ble (Nat.add (Nat.shiftRight b 4) 1) nvt)
        (coreRej St CS CT u0 chi (getC T (Nat.land (Nat.shiftRight b 2) 3)) (Nat.shiftRight b 4))))
    (Nat.beq (Nat.land b 3) 1)

/-- The node `b` for the tuple `T` at the top of the stack: a bisection puts two tuples on the stack, and any
other node must settle the tuple; `go` continues with the stack. -/
noncomputable def tupStep (St CS CT u0 nvt k chi BX WB nb : Nat) (go : List Tup → Bool) (T : Tup)
    (rest : List Tup) (b : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (band (tupLeaf St CS CT u0 nvt k chi BX WB nb T b) (go rest))
    (go (setC T (Nat.land (Nat.shiftRight b 2) 3)
          (halfL (getC T (Nat.land (Nat.shiftRight b 2) 3)) (Nat.beq (Nat.land (Nat.shiftRight b 4) 1) 1)) ::
        setC T (Nat.land (Nat.shiftRight b 2) 3)
          (halfH (getC T (Nat.land (Nat.shiftRight b 2) 3)) (Nat.beq (Nat.land (Nat.shiftRight b 4) 1) 1)) ::
        rest))
    (Nat.beq (Nat.land b 3) 0)

/-- `F` at the value of `v`. The recursor evaluates `v + 1`, and its step gets the predecessor as a numeral:
the function `F` gets a numeral, not the term `v`. A loop that passes terms on builds chains of terms of the
same shape; the kernel stores the values of terms by their hashes, the hashes of such a chain depend on its
shape only and run into a cycle after some ten thousand steps, and from then on every lookup compares two
long chains. -/
noncomputable def force (v : Nat) (F : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (F 0) (fun m _ => F m) (Nat.add v 1)

/-- The blocks after the next byte: `X` without its first block if no byte is left in the current block. -/
noncomputable def strmX (X cnt : Nat) (F : Nat → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (F X) (force (Nat.shiftRight X 4096) F) (Nat.beq cnt 0)

/-- One node for the tuple `T` at the top of the stack: its byte comes from the block `buf`, of which `cnt`
bytes are left, or from the first block of `X`; `ih` continues with the stack, the blocks, the block and the
number of its bytes, which it gets as numerals (`force`). -/
noncomputable def tupBody (St CS CT u0 nvt k chi BX WB nb : Nat) (ih : List Tup → Nat → Nat → Nat → Bool)
    (T : Tup) (rest : List Tup) (X buf cnt : Nat) : Bool :=
  strmX X cnt (fun X1 =>
    force (Bool.rec (motive := fun _ => Nat) buf (Nat.mod X W4096) (Nat.beq cnt 0)) (fun buf1 =>
      force (Nat.land buf1 255) (fun b =>
        force (Nat.shiftRight buf1 8) (fun buf2 =>
          force (Nat.sub (Bool.rec (motive := fun _ => Nat) cnt 512 (Nat.beq cnt 0)) 1) (fun cnt2 =>
            tupStep St CS CT u0 nvt k chi BX WB nb (fun st => ih st X1 buf2 cnt2) T rest b)))))

/-- The nodes work the stack off. The result is true if the stack is empty after at most as many nodes as the
first argument. -/
noncomputable def tupLoop (St CS CT u0 nvt k chi BX WB nb : Nat) : Nat → List Tup → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Tup → Nat → Nat → Nat → Bool)
    (fun stack _ _ _ => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) stack)
    (fun _ ih stack X buf cnt =>
      List.rec (motive := fun _ => Bool) true
        (fun T rest _ => tupBody St CS CT u0 nvt k chi BX WB nb ih T rest X buf cnt) stack)

/-! ## The test of a state -/

/-- The test with the parts of the data `X` as arguments: the frame `u0, u1, u2` with its claims `q, h, H`,
the claims `CS`, `CT` of the coordinates, the boxes `BX`, their number `nb` and the number `nn` of the nodes,
whose bytes are `Y`. `bx` is the test of a box, and `WB` the number of its bits. -/
noncomputable def placeH (bx : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (WB nvt k chi St u0 u1 u2 q h H
    CS CT nb BX nn Y : Nat) : Bool :=
  band (Nat.ble k 3) (band (Nat.ble (Nat.add nvt k) 12)
    (band (Nat.ble (Nat.add u0 1) nvt) (band (Nat.ble (Nat.add u1 1) nvt) (band (Nat.ble (Nat.add u2 1) nvt)
      (band (frameB (slot St u0 u1) (slot St u0 u2) (slot St u1 u2) q h H)
        (band
          (allLt nvt (fun j => vertB (slot St u0 u1) (slot St u0 u2) q h H (slot St j u0) (slot St j u1)
            (slot St j u2) (fld CS (Nat.mul 104 j) 104) (fld CT (Nat.mul 104 j) 104)))
          (band (allLt nb (fun i => bx St CS CT u0 nvt k (fld BX (Nat.mul WB i) WB)))
            (tupLoop St CS CT u0 nvt k chi BX WB nb nn (roots k) Y 0 0))))))))

/-- Every tuple of positions of the `N - n` missing lines beside the `n` vectors of the state `St` of the map
`t` is impossible or lies in a box that `bx` accepts, for every `c` up to `chi / 2^48`, with the data `X`. -/
noncomputable def placeG (bx : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (WB N t chi St X : Nat) : Bool :=
  placeH bx WB (nv t) (Nat.sub N (nv t)) chi St (Nat.land X 15) (fld X 4 4) (fld X 8 4) (fld X 12 104)
    (fld X 116 104) (fld X 220 104) (fld X 324 1248) (fld X 1572 1248) (fld X 2820 6)
    (fld X 2826 (Nat.mul WB (fld X 2820 6))) (fld X (Nat.add 2826 (Nat.mul WB (fld X 2820 6))) 24)
    (Nat.shiftRight X (Nat.add 2850 (Nat.mul WB (fld X 2820 6))))

/-- The test of a box that accepts none. -/
def noBox (_ _ _ _ _ _ _ : Nat) : Bool := false

/-! ## Nodes -/

/-- The test of a plain node: the first bit of its body selects a derivation that ends with a contradiction or
one after which the places of the missing lines are covered. -/
noncomputable def plainQ (bx : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (WB N t L mo : Nat)
    (csl : List (List Nat)) (clo chi St m X : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (vfold true L mo t csl clo chi m (Nat.shiftRight X 1) St)
    (vfin (placeG bx WB N t chi) L mo t csl clo chi m (Nat.shiftRight X 1) St)
    (Nat.beq (Nat.land X 1) 1)

/-- The test of the tree of a map of the list for `N` lines whose leaves may end with a cover of the places of
the missing lines, with boxes near the candidate `nd`. -/
noncomputable def gramQB (nd : NearData) (N : Nat) (P : GPar) (t h : Nat) : Bool :=
  band (Nat.ble 3 nd.n) (gramOG (plainQ (boxB nd) (boxW nd.n) N t) P t h)

/-- The same test without boxes: every tuple of positions is impossible. -/
noncomputable def gramQXB (N : Nat) (P : GPar) (t h : Nat) : Bool := gramOG (plainQ noBox 0 N t) P t h

/-- The test of `gramQB` for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramQChunk (nd : NearData) (N : Nat) (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramQB nd N P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

/-- The test of `gramQXB` for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramQXChunk (N : Nat) (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramQXB N P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
