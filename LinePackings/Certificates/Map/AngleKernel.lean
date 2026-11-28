module

public import LinePackings.Certificates.Map.OrientKernel

/-!
# The rule of the angle systems: the test of a combination of rows (`Init` only)

The rule  excludes a map if a
system of linear inequalities for the angles of its faces has no solution. A certificate consists of weights for
some of the inequalities: in the weighted sum the unknowns cancel, and the right side is negative, or it is zero
and one of the inequalities is strict.

**Unknowns.** The angle `alpha` of a triangle, and for every dart `c` of the map the angle `x_c` of the *corner*
between `c` and the dart that follows it in the rotation, all in units of `π`. A *face* is a closed walk of face
steps on the cover without repetition with at least three darts (`faceB`). The step from `D` to `E` passes the
corner `crnB D E`: the dart of `E` on the sheet `0`, and the reverse of the dart of `D` on the sheet `1`.

**Rows.** A row is an inequality `Σ coefficients · unknowns ≤ right side`, with natural numbers after its terms
are sorted to the two sides. It is one number with fields of 96 bits (`sh`): the field `j < 289` holds the
positive and the field `289 + j` the negative coefficient of the unknown `j` (`0` for `alpha`, `1 + c` for the
corner of the dart `c`), the fields `578` and `579` the positive and the negative part of the right side, the
field `580` is `1` for a strict row, and the field `581` is the sum of all other fields. The kinds, with the
parameters `P` (`Par`):

* `1`, `2`: the angles at a vertex sum to `2`, as two inequalities (`rowV`);
* `3`: a corner of a face with at least five sides is less than `1`;
* `4`: a corner of a face with at least four sides is greater than `alpha`;
* `5`, `6`: a corner of a triangle is `alpha`, as two inequalities;
* `7`: a corner of a quadrilateral is at most the opposite corner;
* `8`: the secant of a face, `L Σ x ≤ k (S alpha + Ip - In)`, for an entry of the list `P.secs` with `k` sides;
* `9`: a corner of a quadrilateral is less than `2 alpha`;
* `10`: two consecutive corners of a quadrilateral exceed `3 alpha`;
* `11`, `12`, `0`: the bounds `P.hiD alpha ≤ P.hiN`, `P.loN ≤ P.loD alpha`, `P.hi2D alpha ≤ P.hi2N`;
* `13`: the area of the caps of a face, `C (k - 2) ≤ D Σ x`, for a face with at most five sides or a map with `N`
  vertices;
* `14`: the area of a face with at least five sides, `k - 2 < Σ x`;
* `15`: the area of the caps of all faces with at least six sides together, with the lines that are no vertices
  of the map: `C Σ (k - 2) + 2 (C - D) (N - n) ≤ D Σ Σ x`. This row needs all faces of the map in the hint.

**The test.** The hint holds faces and entries. An entry names a kind, a weight of 64 bits and the data of the
row: a vertex with the codes of its darts, or a face of the hint with a place and the index of a secant. The
test adds the rows with their weights (`sumGo`) and compares fields of the sum (`finalB`): the field `581` is
less than `2^96`, so that no field has overflowed; the fields of the positive and of the negative coefficients
agree; and the right side is negative, or zero with a strict row.

-/

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Census.PackedDisk (nthN)

/-- A secant for the faces with `k` sides: `L Σ x ≤ k (S alpha + Ip - In)`; `strict` for a strict inequality. -/
structure Sec where
  k : Nat
  L : Nat
  S : Nat
  Ip : Nat
  In : Nat
  strict : Bool

/-- The parameters of the angle systems for one number `N` of lines: the bounds `loN / loD ≤ alpha ≤ hiN / hiD`
and `alpha ≤ hi2N / hi2D`, which are strict if `strictA`; the factor `C / D` of the area of a cap, whose rows are
strict if `strictC`; and the secants. -/
structure Par where
  N : Nat
  loN : Nat
  loD : Nat
  hiN : Nat
  hiD : Nat
  hi2N : Nat
  hi2D : Nat
  strictA : Bool
  C : Nat
  D : Nat
  strictC : Bool
  secs : List Sec

/-- The number `c` in the field `j` of a row. -/
noncomputable def sh (c j : Nat) : Nat := Nat.shiftLeft c (Nat.mul 96 j)

/-- `x` if `b`, and `y` otherwise. -/
noncomputable def sel (b : Bool) (x y : Nat) : Nat := Bool.rec (motive := fun _ => Nat) y x b

/-- `1` for `true` and `0` for `false`. -/
noncomputable def b2n (b : Bool) : Nat := Bool.rec (motive := fun _ => Nat) 0 1 b

/-! ## Faces and corners -/

/-- The corner that the face step from `D` to `E` passes. -/
noncomputable def crnB (D E : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.mod E 288) (fun _ _ => rev (Nat.mod D 288)) (Nat.div E 288)

/-- The corners of the steps of the walk `l` from the dart `D`. -/
noncomputable def cornersB (l : List Nat) : Nat → List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil)
    (fun E _ ih D => List.cons (crnB D E) (ih E)) l

/-- No number occurs twice in the list. -/
noncomputable def nodupB (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun D l ih => band (allL l (fun E => bnot (Nat.beq E D))) ih) l

/-- The list is a face: a closed walk of at least three face steps without repetition. -/
noncomputable def faceB (t : Nat) (f : List Nat) : Bool :=
  band (Nat.ble 3 (len f)) (band (walkB t f (lastN f)) (nodupB f))

/-- The lists of the corners of the faces. -/
noncomputable def cornersAll (fs : List (List Nat)) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) List.nil
    (fun f _ ih => List.cons (cornersB f (lastN f)) ih) fs

/-- The number `L` in the fields of the positive coefficients of the corners of the list. -/
noncomputable def sumP (L : Nat) (cs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c _ ih => Nat.add (sh L (Nat.add 1 c)) ih) cs

/-- The number `L` in the fields of the negative coefficients of the corners of the list. -/
noncomputable def sumM (L : Nat) (cs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c _ ih => Nat.add (sh L (Nat.add 290 c)) ih) cs

/-! ## The rows of a vertex -/

/-- The entries of the list increase strictly and are at least `lo`. -/
noncomputable def incB (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih lo => band (Nat.ble lo x) (ih (Nat.add x 1))) l

/-- The darts `24 v + x` for the codes `x` of the list. -/
noncomputable def vDarts (v : Nat) (codes : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) List.nil (fun x _ ih => List.cons (Nat.add (Nat.mul 24 v) x) ih) codes

/-- The codes are those of all darts at the vertex `v`, in increasing order, and there is one. -/
noncomputable def vOk (t v : Nat) (codes : List Nat) : Bool :=
  band (Nat.ble (Nat.add v 1) 12) (band (Nat.ble 1 (len codes))
    (band (incB codes 0) (Nat.beq (orBits codes) (vmask t v))))

/-- Kinds 1 and 2, with the vertex and the codes of its darts: `- Σ x ≤ - 2` for `ge`, and `Σ x ≤ 2`. -/
noncomputable def rowV2 (ge : Bool) (t v : Nat) (codes : List Nat) : Nat :=
  sel (vOk t v codes)
    (Bool.rec (motive := fun _ => Nat)
      (Nat.add (Nat.add (sumP 1 (vDarts v codes)) (sh 2 578)) (sh (Nat.add (len codes) 2) 581))
      (Nat.add (Nat.add (sumM 1 (vDarts v codes)) (sh 2 579)) (sh (Nat.add (len codes) 2) 581)) ge) 0

/-- Kinds 1 and 2. -/
noncomputable def rowV (ge : Bool) (t E : Nat) : Nat :=
  rowV2 ge t (fld E 68 4) (digits 5 (fld E 72 3) (Nat.shiftRight E 75))

/-! ## The rows of a corner -/

/-- Kind 3, with the number `k` of the sides of the face, the place and the corner: `x < 1`. -/
noncomputable def rowPi2 (k pos c : Nat) : Nat :=
  sel (band (Nat.ble 5 k) (Nat.ble (Nat.add pos 1) k))
    (Nat.add (Nat.add (Nat.add (sh 1 (Nat.add 1 c)) (sh 1 578)) (sh 1 580)) (sh 3 581)) 0

/-- Kind 4: `alpha - x < 0`. -/
noncomputable def rowGe2 (k pos c : Nat) : Nat :=
  sel (band (Nat.ble 4 k) (Nat.ble (Nat.add pos 1) k))
    (Nat.add (Nat.add (Nat.add 1 (sh 1 (Nat.add 290 c))) (sh 1 580)) (sh 3 581)) 0

/-- Kind 5: `x - alpha ≤ 0` for a corner of a triangle. -/
noncomputable def rowTle2 (k pos c : Nat) : Nat :=
  sel (band (Nat.beq k 3) (Nat.ble (Nat.add pos 1) k))
    (Nat.add (Nat.add (sh 1 (Nat.add 1 c)) (sh 1 289)) (sh 2 581)) 0

/-- Kind 6: `alpha - x ≤ 0` for a corner of a triangle. -/
noncomputable def rowTge2 (k pos c : Nat) : Nat :=
  sel (band (Nat.beq k 3) (Nat.ble (Nat.add pos 1) k))
    (Nat.add (Nat.add 1 (sh 1 (Nat.add 290 c))) (sh 2 581)) 0

/-- Kind 7, with the opposite corner `c'`: `x - x' ≤ 0`. -/
noncomputable def rowOpp2 (k pos c c' : Nat) : Nat :=
  sel (band (Nat.beq k 4) (Nat.ble (Nat.add pos 1) k))
    (Nat.add (Nat.add (sh 1 (Nat.add 1 c)) (sh 1 (Nat.add 290 c'))) (sh 2 581)) 0

/-- Kind 9: `x - 2 alpha < 0` for a corner of a quadrilateral. -/
noncomputable def row2a2 (k pos c : Nat) : Nat :=
  sel (band (Nat.beq k 4) (Nat.ble (Nat.add pos 1) k))
    (Nat.add (Nat.add (Nat.add (sh 1 (Nat.add 1 c)) (sh 2 289)) (sh 1 580)) (sh 4 581)) 0

/-- Kind 10, with the next corner `c'`: `3 alpha - x - x' < 0`. -/
noncomputable def rowPair2 (k pos c c' : Nat) : Nat :=
  sel (band (Nat.beq k 4) (Nat.ble (Nat.add pos 1) k))
    (Nat.add (Nat.add (Nat.add (Nat.add 3 (sh 1 (Nat.add 290 c))) (sh 1 (Nat.add 290 c'))) (sh 1 580)) (sh 6 581)) 0

/-! ## The rows of a face -/

/-- Entry `i` of a list of secants, and a secant for no face beyond its end. -/
noncomputable def nthS (l : List Sec) (i : Nat) : Sec :=
  List.rec (motive := fun _ => Nat → Sec) (fun _ => Sec.mk 0 0 0 0 0 false)
    (fun x _ ih i => Nat.rec (motive := fun _ => Sec) x (fun j _ => ih j) i) l i

/-- Kind 8, with the number `k` of the sides, the corners and the secant: `L Σ x - k S alpha ≤ k Ip - k In`. -/
noncomputable def rowSec2 (k : Nat) (cs : List Nat) (e : Sec) : Nat :=
  sel (band (Nat.ble 3 k) (Nat.beq e.k k))
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (sumP e.L cs) (sh (Nat.mul k e.S) 289)) (sh (Nat.mul k e.Ip) 578))
      (sh (Nat.mul k e.In) 579)) (sh (b2n e.strict) 580))
      (sh (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul e.L k) (Nat.mul k e.S)) (Nat.mul k e.Ip)) (Nat.mul k e.In))
        (b2n e.strict)) 581)) 0

/-- Kind 14: `- Σ x < - (k - 2)` for a face with at least five sides. -/
noncomputable def rowArea2 (k : Nat) (cs : List Nat) : Nat :=
  sel (Nat.ble 5 k)
    (Nat.add (Nat.add (Nat.add (sumM 1 cs) (sh (Nat.sub k 2) 579)) (sh 1 580))
      (sh (Nat.add (Nat.add k (Nat.sub k 2)) 1) 581)) 0

/-- Kind 13: `- D Σ x ≤ - C (k - 2)` for a face with at most five sides, or if the map has `N` vertices. -/
noncomputable def rowCap2 (P : Par) (t k : Nat) (cs : List Nat) : Nat :=
  sel (band (Nat.ble 3 k) (bor (Nat.ble k 5) (Nat.beq (nv t) P.N)))
    (Nat.add (Nat.add (Nat.add (sumM P.D cs) (sh (Nat.mul P.C (Nat.sub k 2)) 579)) (sh (b2n P.strictC) 580))
      (sh (Nat.add (Nat.add (Nat.mul P.D k) (Nat.mul P.C (Nat.sub k 2))) (b2n P.strictC)) 581)) 0

/-! ## The bounds of `alpha` -/

/-- Kind 12: `- loD alpha ≤ - loN`. -/
noncomputable def rowLo (P : Par) : Nat :=
  Nat.add (Nat.add (Nat.add (sh P.loD 289) (sh P.loN 579)) (sh (b2n P.strictA) 580))
    (sh (Nat.add (Nat.add P.loD P.loN) (b2n P.strictA)) 581)

/-- Kinds 11 and 0, with the bound `n / d`: `d alpha ≤ n`. -/
noncomputable def rowHi (P : Par) (n d : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add d (sh n 578)) (sh (b2n P.strictA) 580))
    (sh (Nat.add (Nat.add d n) (b2n P.strictA)) 581)

/-! ## All faces with at least six sides -/

/-- The entries of the first list, followed by those of the second. -/
noncomputable def app (a b : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) b (fun x _ ih => List.cons x ih) a

/-- The corners of the lists with at least six entries, in one list. -/
noncomputable def bigC (csl : List (List Nat)) : List Nat :=
  List.rec (motive := fun _ => List Nat) List.nil
    (fun cs _ ih => Bool.rec (motive := fun _ => List Nat) ih (app cs ih) (Nat.ble 6 (len cs))) csl

/-- The sum of `k - 2` for the lists with `k ≥ 6` entries. -/
noncomputable def bigK (csl : List (List Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun cs _ ih => Bool.rec (motive := fun _ => Nat) ih (Nat.add (Nat.sub (len cs) 2) ih) (Nat.ble 6 (len cs))) csl

/-- Kind 15, with the corners `all` of the faces with at least six sides and the right side `rhs`: every dart
is a corner of a face of the hint, and no corner occurs twice in `all`. -/
noncomputable def rowCb2 (P : Par) (t : Nat) (csl : List (List Nat)) (all : List Nat) (rhs : Nat) : Nat :=
  sel (band (Nat.beq (orAll csl) (dmask t)) (nodupB all))
    (Nat.add (Nat.add (sumM P.D all) (sh rhs 579)) (sh (Nat.add (Nat.mul P.D (len all)) rhs) 581)) 0

/-- Kind 15: `- D Σ Σ x ≤ - (C Σ (k - 2) + 2 (C - D) (N - n))`. -/
noncomputable def rowCb (P : Par) (t : Nat) (csl : List (List Nat)) : Nat :=
  rowCb2 P t csl (bigC csl)
    (Nat.add (Nat.mul P.C (bigK csl)) (Nat.mul (Nat.mul 2 (Nat.sub P.C P.D)) (Nat.sub P.N (nv t))))

/-! ## The test -/

/-- The row of the entry `E`, and `0` if the entry does not pass the test of its kind. The fields of an entry: the
kind (4 bits), the weight (64 bits), and from the bit 68 on a vertex (4 bits), the number of its darts (3 bits)
and their codes (5 bits each), or a face of the hint (6 bits), a place (4 bits) and the index of a secant
(4 bits). -/
noncomputable def rowB (P : Par) (t : Nat) (fs csl : List (List Nat)) (E : Nat) : Nat :=
  (fun kind k cs pos =>
    sel (Nat.beq kind 1) (rowV true t E)
    (sel (Nat.beq kind 2) (rowV false t E)
    (sel (Nat.beq kind 3) (rowPi2 k pos (nthN cs pos))
    (sel (Nat.beq kind 4) (rowGe2 k pos (nthN cs pos))
    (sel (Nat.beq kind 5) (rowTle2 k pos (nthN cs pos))
    (sel (Nat.beq kind 6) (rowTge2 k pos (nthN cs pos))
    (sel (Nat.beq kind 7) (rowOpp2 k pos (nthN cs pos) (nthN cs (Nat.mod (Nat.add pos 2) 4)))
    (sel (Nat.beq kind 8) (rowSec2 k cs (nthS P.secs (fld E 78 4)))
    (sel (Nat.beq kind 9) (row2a2 k pos (nthN cs pos))
    (sel (Nat.beq kind 10) (rowPair2 k pos (nthN cs pos) (nthN cs (Nat.mod (Nat.add pos 1) 4)))
    (sel (Nat.beq kind 11) (rowHi P P.hiN P.hiD)
    (sel (Nat.beq kind 12) (rowLo P)
    (sel (Nat.beq kind 13) (rowCap2 P t k cs)
    (sel (Nat.beq kind 14) (rowArea2 k cs)
    (sel (Nat.beq kind 15) (rowCb P t csl)
      (rowHi P P.hi2N P.hi2D))))))))))))))))
    (fld E 0 4) (len (nthL fs (fld E 68 6))) (nthL csl (fld E 68 6)) (fld E 74 4)

/-- The test of the sum of the rows: the field `581` shows that no field has overflowed, the fields of the
positive and of the negative coefficients agree, and the right side is negative, or zero with a strict row. -/
noncomputable def finalB (acc : Nat) : Bool :=
  band (Nat.ble (Nat.add (Nat.shiftRight acc (Nat.mul 96 581)) 1) (Nat.pow 2 96))
    (band (Nat.beq (Nat.mod acc (Nat.pow 2 (Nat.mul 96 289)))
        (Nat.mod (Nat.shiftRight acc (Nat.mul 96 289)) (Nat.pow 2 (Nat.mul 96 289))))
      (bor (Nat.ble (Nat.add (fld acc (Nat.mul 96 578) 96) 1) (fld acc (Nat.mul 96 579) 96))
        (band (Nat.beq (fld acc (Nat.mul 96 578) 96) (fld acc (Nat.mul 96 579) 96))
          (Nat.ble 1 (fld acc (Nat.mul 96 580) 96)))))

/-- The rows of the `m` entries of `X`, each with a positive weight, are added to `acc`, and the sum passes the
test. -/
noncomputable def sumGo (P : Par) (t : Nat) (fs csl : List (List Nat)) (X m : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun acc => finalB acc)
    (fun i ih acc =>
      (fun w r => band (Nat.ble 1 w) (band (Nat.ble 1 r) (ih (Nat.add acc (Nat.mul w r)))))
        (fld (fld X (Nat.mul 112 i) 112) 4 64) (rowB P t fs csl (fld X (Nat.mul 112 i) 112))) m

/-- The faces of the hint are faces, and the entries pass the test. -/
noncomputable def angleGo (P : Par) (t : Nat) (fs : List (List Nat)) (X m : Nat) : Bool :=
  band (allL fs (fun f => faceB t f)) (sumGo P t fs (cornersAll fs) X m 0)

/-- The test of the angle system of a map. The hint: the number of the faces (6 bits), the number of the entries
(10 bits), the faces in fields of 84 bits, then the entries in fields of 112 bits. -/
noncomputable def angleB (P : Par) (t h : Nat) : Bool :=
  angleGo P t (facesOf8 (fld h 0 6) (Nat.shiftRight h 16))
    (Nat.shiftRight h (Nat.add 16 (Nat.mul 84 (fld h 0 6)))) (fld h 6 10)

/-- The test of the angle systems for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def angleChunk (P : Par) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => angleB P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
