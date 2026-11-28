module

public import LinePackings.Certificates.Map.AngleKernel

/-!
# Trees for inner products: the test of derivations (`Init` only)

The unknowns are the coherence `c` and the inner products `g_pq` of
the vertex representatives. The tree subdivides the range of `c`.
At each leaf, the checker verifies the contractions of the inner-product
intervals that lead to an empty range.

**Ranges and the state.** An end point is a natural number `x` that stands for `(x - 2^49) / 2^48`. A range is
the number `lo + 2^52 hi`. The *state* of a derivation is one number with a slot of 104 bits for every pair
`(p, q)` of vertices, at the place `16 p + q`: the current range of `g_pq`. At the start every pair has the range
`[-c, c]`, and a vertex with itself the range `[1, 1]` (`ginit`).

**Entries.** A derivation is a number with entries of 180 bits. An entry holds a kind (4 bits), a claimed range
(104 bits) and the data of its kind. The test of an entry (`gstep`) reads ranges of the state and decides
whether the relation of the kind implies the claim. Every such relation has the form `± g = P Q / R - Z` with
positive `P` and `R`; the test compares two products of integers at the end points that the signs select
(`prodB`). There is no division and no rounding. An end of the claim may also be the end of the range of its pair
in the state. An accepted claim replaces the range of its pair in both orders (`upd2`). The kinds:

* `0`, …, `3`: a reflection in a positive quadrilateral `u, w | v, t` against a vertex `k`, solved for `g_vk`,
  `g_tk`, `g_uk` or `g_wk`: for example `g_vk = 2c (± g_uk ± g_wk) / (1 ± g_uw) ∓ g_tk`;
* `4`: the diagonals of a positive quadrilateral: `± g_uw = 4c² / (1 ± g_vt) - 1`;
* `5`: an edge, `± g = c`;
* `6`: a sector, `lower ≤ ± g ≤ f_j(c)` for the ends of a dart and of the `m`-th next dart;
* `7`: a fan of `j ≤ 4` triangles at a vertex, `± g = f_j(c)`;
* `8`, …, `11`: a reflection, in the four forms, whose relation fails for `g_kk = 1` on the ranges;
* `12`: the Gram minor of three vertices is negative on the ranges.

The result of the test is `0` for a failure, `1` for a contradiction (the kinds `8` to `12`, or an accepted claim
that is empty), and `2 + 16 p + q` for an accepted claim for the pair `(p, q)`. A derivation is accepted if its
entries are accepted one after the other and one of them is a contradiction (`gfold`).

**Hints.** The hint of a map holds a list of leaves. The reader also accepts the optional face header of older hints. A leaf is a range
`[clo, chi]` of `c` inside `[3/5, 3/4]` and a derivation. The leaves cover the range of `c` of the parameters
(`gramB`). The test also verifies once that the ends of all darts are vertices (`wfB`).

All operations of the test of an entry are operations of natural numbers that the kernel evaluates with its
arithmetic of large numbers: a signed number carries an offset, and a comparison of signed products is a
comparison of sums of products. A sector names the complete star at its vertex. A fan checks the signed
spokes and the edges joining successive neighbors directly in the packed map.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Census.PackedDisk (nthN)

/-- The range of the coherence: `loN / loD ≤ c ≤ hiN / hiD`. -/
structure GPar where
  loN : Nat
  loD : Nat
  hiN : Nat
  hiD : Nat

/-- The scale `2^48`: an end point `x` stands for `(x - 2^49) / 2^48`. -/
def DN : Nat := 281474976710656

/-- The offset `2^49` of an end point. -/
def B1 : Nat := 562949953421312

/-- The offset `2^50` of a sum of two end points. -/
def B2 : Nat := 1125899906842624

/-- A range is `lo + 2^52 hi`. -/
def W52 : Nat := 4503599627370496

/-- The mask `2^104 - 1` of a range. -/
def M104 : Nat := 20282409603651670423947251286015

/-- The mask `2^180 - 1` of an entry. -/
def M180 : Nat := 1532495540865888858358347027150309183618739122183602175

/-- The range `[1, 1]`. -/
def ONE2 : Nat := 3802951800684689048915039748096

/-- The smaller of two natural numbers. -/
noncomputable def minN (u v : Nat) : Nat := Bool.rec (motive := fun _ => Nat) v u (Nat.ble u v)

/-- The larger of two natural numbers. -/
noncomputable def maxN (u v : Nat) : Nat := Bool.rec (motive := fun _ => Nat) u v (Nat.ble u v)

/-! ## Ranges and the state -/

/-- The lower end of a range. -/
noncomputable def rLo (R : Nat) : Nat := Nat.mod R W52

/-- The upper end of a range. -/
noncomputable def rHi (R : Nat) : Nat := Nat.div R W52

/-- The lower end of the range `R` if `pos`, and of its negative otherwise. -/
noncomputable def slo (pos : Bool) (R : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.sub B2 (Nat.div R W52)) (Nat.mod R W52) pos

/-- The upper end of the range `R` if `pos`, and of its negative otherwise. -/
noncomputable def shi (pos : Bool) (R : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.sub B2 (Nat.mod R W52)) (Nat.div R W52) pos

/-- The number is even: the sign of a dart, or of a sum of darts, is positive. -/
noncomputable def evenB (s : Nat) : Bool := Nat.beq (Nat.mod s 2) 0

/-- The range of the pair `(p, q)` in the state `S`. -/
noncomputable def slot (S p q : Nat) : Nat :=
  Nat.land (Nat.shiftRight S (Nat.mul 104 (Nat.add (Nat.mul 16 p) q))) M104

/-- The state `S` with the range `C` in the slot `s`. -/
noncomputable def upd (S s C : Nat) : Nat :=
  Nat.xor S (Nat.shiftLeft (Nat.xor (Nat.land (Nat.shiftRight S (Nat.mul 104 s)) M104) C) (Nat.mul 104 s))

/-- The state `S` with the range `C` for the pair `r = 16 p + q` in both orders. -/
noncomputable def upd2 (S r C : Nat) : Nat :=
  upd (upd S r C) (Nat.add (Nat.mul 16 (Nat.mod r 16)) (Nat.div r 16)) C

/-- The number with the bit `104 · 17 k` for every `k < 16`: the lowest bits of the slots `(k, k)`. -/
noncomputable def REPD : Nat := Nat.div (Nat.sub (Nat.pow 2 28288) 1) (Nat.sub (Nat.pow 2 1768) 1)

/-- The lowest bits of the slots `(p, q)` with `p ≠ q`. -/
noncomputable def KOFF : Nat := Nat.sub (Nat.div (Nat.sub (Nat.pow 2 26624) 1) M104) REPD

/-- The range `[1, 1]` in the slots `(k, k)`. -/
noncomputable def KDIAG1 : Nat := Nat.mul ONE2 REPD

/-- The state at the start: the range `[-chi, chi]` for every pair, and `[1, 1]` for a vertex with itself. -/
noncomputable def ginit (chi : Nat) : Nat :=
  Nat.add (Nat.mul (Nat.add (Nat.sub B1 chi) (Nat.mul (Nat.add B1 chi) W52)) KOFF) KDIAG1

/-! ## Comparisons of products -/

/-- `(e - 2^50) C + strict ≤ (b - 2^50) A` for all `A` in `[alo, ahi]` and `C` in `[clo, chi]`, which are
positive: the test at the end points that the signs of `b - 2^50` and `e - 2^50` select. -/
noncomputable def prodB (strict alo ahi b clo chi e : Nat) : Bool :=
  Nat.ble
    (Nat.add (Nat.add (Nat.mul e (Bool.rec (motive := fun _ => Nat) clo chi (Nat.ble B2 e)))
      (Nat.mul B2 (Bool.rec (motive := fun _ => Nat) ahi alo (Nat.ble B2 b)))) strict)
    (Nat.add (Nat.mul b (Bool.rec (motive := fun _ => Nat) ahi alo (Nat.ble B2 b)))
      (Nat.mul B2 (Bool.rec (motive := fun _ => Nat) clo chi (Nat.ble B2 e))))

/-- The claim `C` for `T`, given `± T = P (± X ± Y) / R - (± Z)` and the earlier range `old` of `T`. The numbers
`P` in `[plo, phi]` and `R` in `[rlo, rhi]` are positive; `x`, `y`, `z` are the ranges of `X`, `Y`, `Z`; the
flags `st`, `sx`, `sy`, `sz` are the signs. An end of the claim follows from the relation or from the earlier
range. -/
noncomputable def claimB (plo phi rlo rhi : Nat) (sx sy sz st : Bool) (x y z C old : Nat) : Bool :=
  band (Nat.ble 1 plo) (band (Nat.ble 1 rlo)
    (band
      (bor (Nat.ble (slo st C) (slo st old))
        (prodB 0 plo phi (Nat.add (slo sx x) (slo sy y)) rlo rhi (Nat.add (slo st C) (shi sz z))))
      (bor (Nat.ble (shi st old) (shi st C))
        (prodB 0 rlo rhi (Nat.add (shi st C) (slo sz z)) plo phi (Nat.add (shi sx x) (shi sy y))))))

/-- The relation `± 1 = P (± X ± Y) / R - (± Z)` fails on the ranges: the right side is larger, or it is
smaller. -/
noncomputable def conB (plo phi rlo rhi : Nat) (sx sy sz st : Bool) (x y z : Nat) : Bool :=
  band (Nat.ble 1 plo) (band (Nat.ble 1 rlo)
    (bor (prodB 1 plo phi (Nat.add (slo sx x) (slo sy y)) rlo rhi (Nat.add (slo st ONE2) (shi sz z)))
      (prodB 1 rlo rhi (Nat.add (slo st ONE2) (slo sz z)) plo phi (Nat.add (shi sx x) (shi sy y)))))

/-- The result of the test of a claim `C` for the pair `(p, q)`: `0` if the test `ok` fails or `p = q`, `1` if
the claim is empty, and `2 + 16 p + q` otherwise. -/
noncomputable def verdict (ok : Bool) (p q C : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat) 0
      (Bool.rec (motive := fun _ => Nat) 1 (Nat.add 2 (Nat.add (Nat.mul 16 p) q))
        (Nat.ble (Nat.mod C W52) (Nat.div C W52)))
      ok)
    0 (Nat.beq p q)

/-! ## The fields of an entry -/

/-- The claimed range of an entry. -/
noncomputable def xC (E : Nat) : Nat := Nat.land (Nat.shiftRight E 4) M104

/-- The first dart of an entry. -/
noncomputable def xA (E : Nat) : Nat := Nat.land (Nat.shiftRight E 108) 511

/-- The second dart of an entry. -/
noncomputable def xB (E : Nat) : Nat := Nat.land (Nat.shiftRight E 117) 511

/-- The fourth vertex of the quadrilateral of an entry. -/
noncomputable def xT (E : Nat) : Nat := Nat.land (Nat.shiftRight E 126) 15

/-- The flip of the quadrilateral of an entry. -/
noncomputable def xF (E : Nat) : Nat := Nat.land (Nat.shiftRight E 130) 1

/-- The vertex against which an entry reflects. -/
noncomputable def xK (E : Nat) : Nat := Nat.land (Nat.shiftRight E 131) 15

/-- The number of steps of a fan or of a sector. -/
noncomputable def xJ (E : Nat) : Nat := Nat.land (Nat.shiftRight E 117) 7

/-- The codes of the darts at the vertex of a fan or of a sector: their number (3 bits at the bit 144) and the
codes (5 bits each from the bit 147). -/
noncomputable def gCodes (E : Nat) : List Nat := digits 5 (Nat.land (Nat.shiftRight E 144) 7) (Nat.shiftRight E 147)

/-! ## Quadrilaterals and reflections -/

/-- The bits of the four darts of a quadrilateral: the darts `a` and `b`, and the darts from `tt` to their ends
with their signs, changed by `fl`. -/
noncomputable def qmask (a b tt fl : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b))
    (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.add (Nat.mul 24 tt) (Nat.mul 2 (hd a))) (Nat.mod (Nat.add a fl) 2)))
      (Nat.shiftLeft 1 (Nat.add (Nat.add (Nat.mul 24 tt) (Nat.mul 2 (hd b))) (Nat.mod (Nat.add b fl) 2))))

/-- A positive quadrilateral: the darts `a` from `v` to `u` and `b` from `v` to `w`, and a vertex `tt` that is
joined to `u` and to `w` with the signs of `a` and `b`, both changed by the flip `fl`. -/
noncomputable def quadB (t a b tt fl : Nat) : Bool :=
  band (Nat.beq (Nat.land (dmask t) (qmask a b tt fl)) (qmask a b tt fl))
    (band (Nat.beq (Nat.div b 24) (Nat.div a 24))
      (band (bnot (Nat.beq (hd a) (hd b))) (bnot (Nat.beq (Nat.div a 24) tt))))

/-- The lower end of `1 ± g_uw` for the ends `u`, `w` of the darts `a`, `b`, at the scale `2^48`. -/
noncomputable def dLo (S a b : Nat) : Nat :=
  Nat.sub (slo (evenB (Nat.add a b)) (slot S (hd a) (hd b))) DN

/-- The upper end of `1 ± g_uw`. -/
noncomputable def dHi (S a b : Nat) : Nat :=
  Nat.sub (shi (evenB (Nat.add a b)) (slot S (hd a) (hd b))) DN

/-- The reflection of the positive quadrilateral `u, w | v, tt` against the vertex `kk`,
`(1 ± g_uw)(g_vk ± g_tk) = 2c (± g_uk ± g_wk)`, solved for the inner product of `kk` with `v`, `tt`, `u` or `w`
(the forms `0`, …, `3`). The function `k` receives the arguments of `claimB` up to `z` and the vertex. -/
noncomputable def reflF (form clo chi S a b tt fl kk : Nat)
    (k : Nat → Nat → Nat → Nat → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Nat → Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (k (dLo S a b) (dHi S a b) (Nat.mul 2 clo) (Nat.mul 2 chi) true (evenB fl) (evenB a) (evenB b)
          (slot S (Nat.div a 24) kk) (slot S tt kk) (slot S (hd a) kk) (hd b))
        (k (dLo S a b) (dHi S a b) (Nat.mul 2 clo) (Nat.mul 2 chi) true (evenB fl) (evenB b) (evenB a)
          (slot S (Nat.div a 24) kk) (slot S tt kk) (slot S (hd b) kk) (hd a))
        (Nat.beq form 2))
      (k (Nat.mul 2 clo) (Nat.mul 2 chi) (dLo S a b) (dHi S a b) (evenB a) (evenB b) true (evenB fl)
        (slot S (hd a) kk) (slot S (hd b) kk) (slot S (Nat.div a 24) kk) tt)
      (Nat.beq form 1))
    (k (Nat.mul 2 clo) (Nat.mul 2 chi) (dLo S a b) (dHi S a b) (evenB a) (evenB b) (evenB fl) true
      (slot S (hd a) kk) (slot S (hd b) kk) (slot S tt kk) (Nat.div a 24))
    (Nat.beq form 0)

/-- Kinds 0 to 3: a reflection, with a claim for the inner product that the form names. -/
noncomputable def reflStep (t clo chi E S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (reflF (Nat.land E 15) clo chi S (xA E) (xB E) (xT E) (xF E) (xK E)
      (fun plo phi rlo rhi sx sy sz st x y z p =>
        verdict (claimB plo phi rlo rhi sx sy sz st x y z (xC E) (slot S p (xK E))) p (xK E) (xC E)))
    (band (quadB t (xA E) (xB E) (xT E) (xF E)) (Nat.ble (Nat.add (xK E) 1) (nv t)))

/-- Kinds 8 to 11: a reflection that fails for the inner product of the vertex `kk` with itself. -/
noncomputable def gdiagStep (t clo chi E S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (reflF (Nat.sub (Nat.land E 15) 8) clo chi S (xA E) (xB E) (xT E) (xF E) (xK E)
      (fun plo phi rlo rhi sx sy sz st x y z p =>
        Bool.rec (motive := fun _ => Nat) 0 1
          (band (Nat.beq p (xK E)) (conB plo phi rlo rhi sx sy sz st x y z))))
    (band (quadB t (xA E) (xB E) (xT E) (xF E)) (Nat.ble (Nat.add (xK E) 1) (nv t)))

/-- The range `[clo, chi]` of the coherence as a range. -/
noncomputable def cRange (clo chi : Nat) : Nat := Nat.add (Nat.add clo B1) (Nat.mul (Nat.add chi B1) W52)

/-- Kind 4: the diagonal `u, w` of a positive quadrilateral from the diagonal `v, tt`. -/
noncomputable def diagStep (t clo chi E S : Nat) : Nat :=
  verdict
    (band (quadB t (xA E) (xB E) (xT E) (xF E))
      (claimB (Nat.mul 2 clo) (Nat.mul 2 chi)
        (Nat.sub (slo (evenB (xF E)) (slot S (Nat.div (xA E) 24) (xT E))) DN)
        (Nat.sub (shi (evenB (xF E)) (slot S (Nat.div (xA E) 24) (xT E))) DN)
        true true true (evenB (Nat.add (xA E) (xB E))) (cRange clo chi) (cRange clo chi) ONE2 (xC E)
        (slot S (hd (xA E)) (hd (xB E)))))
    (hd (xA E)) (hd (xB E)) (xC E)

/-! ## Edges, fans and sectors -/

/-- The ends `C` of a claim for `± g`, with the earlier range `old`: each end is that of `old` or passes its
test. -/
noncomputable def endsB (st : Bool) (C old : Nat) (lo hi : Nat → Bool) : Bool :=
  band (bor (Nat.ble (slo st C) (slo st old)) (lo (slo st C)))
    (bor (Nat.ble (shi st old) (shi st C)) (hi (shi st C)))

/-- Kind 5: an edge. -/
noncomputable def edgeStep (t clo chi E S : Nat) : Nat :=
  verdict
    (band (dartB t (xA E))
      (endsB (evenB (xA E)) (xC E) (slot S (Nat.div (xA E) 24) (hd (xA E)))
        (fun L => Nat.ble L (Nat.add clo B1)) (fun H => Nat.ble (Nat.add chi B1) H)))
    (Nat.div (xA E) 24) (hd (xA E)) (xC E)

/-- `f_j(x / 2^48) 2^48 = (fanP j x - fanM j x) / fanD j x` for a natural number `x`: the positive part of the
numerator. -/
noncomputable def fanP (j x : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (Nat.add (Nat.add (Nat.mul 16 (Nat.pow x 4)) (Nat.mul (Nat.mul 3 x) (Nat.pow DN 3))) (Nat.pow DN 4))
        (Nat.mul 9 (Nat.pow x 3))
        (Nat.beq j 3))
      (Nat.mul 4 (Nat.mul x x))
      (Nat.beq j 2))
    x (Nat.beq j 1)

/-- The negative part of the numerator of `f_j`. -/
noncomputable def fanM (j x : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (Nat.add (Nat.mul (Nat.mul 7 (Nat.pow x 3)) DN) (Nat.mul (Nat.mul 5 (Nat.mul x x)) (Nat.mul DN DN)))
        (Nat.add (Nat.mul (Nat.mul 2 (Nat.mul x x)) DN) (Nat.mul (Nat.mul 3 x) (Nat.mul DN DN)))
        (Nat.beq j 3))
      (Nat.add (Nat.mul x DN) (Nat.mul DN DN))
      (Nat.beq j 2))
    0 (Nat.beq j 1)

/-- The denominator of `f_j`. -/
noncomputable def fanD (j x : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) (Nat.pow (Nat.add x DN) 3) (Nat.pow (Nat.add x DN) 2) (Nat.beq j 3))
      (Nat.add x DN) (Nat.beq j 2))
    1 (Nat.beq j 1)

/-- The lower bound of a sector opposite to `o` sectors, `f_o` for `o ≥ 3` and `2c² - 1` otherwise: the positive
part of the numerator. -/
noncomputable def lowP (o x : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.mul 2 (Nat.mul x x)) (fanP o x) (Nat.ble 3 o)

/-- The negative part of the numerator of the lower bound of a sector. -/
noncomputable def lowM (o x : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Nat.mul DN DN) (fanM o x) (Nat.ble 3 o)

/-- The denominator of the lower bound of a sector. -/
noncomputable def lowD (o x : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) DN (fanD o x) (Nat.ble 3 o)

/-- `L ≤ (p - m) / d` for an end point `L`. -/
noncomputable def geB (p m d L : Nat) : Bool := Nat.ble (Nat.add (Nat.mul L d) m) (Nat.add p (Nat.mul B1 d))

/-- `(p - m) / d ≤ H` for an end point `H`. -/
noncomputable def leB (p m d H : Nat) : Bool := Nat.ble (Nat.add p (Nat.mul B1 d)) (Nat.add (Nat.mul H d) m)

/-- The sector data: `a` is a dart, the codes are those of the darts at its vertex,
`1 ≤ j` is less than their number, and the end of the `j`-th next dart is a vertex. -/
noncomputable def vtxB (t a j : Nat) (codes : List Nat) : Bool :=
  band (dartB t a) (band (vOk t (Nat.div a 24) codes) (band (Nat.ble 1 j)
    (band (Nat.ble (Nat.add j 1) (len codes)) (Nat.ble (Nat.add (hd (nxtK t j a)) 1) (nv t)))))

/-- Kind 7 checks the signed fan on the graph itself. -/
noncomputable def fanStep (t clo chi E S : Nat) : Nat :=
  let a := xA E
  let j := xJ E
  let b := nxtK t j a
  verdict (band (Nat.ble 1 j) (band (Nat.ble j 4) (band (fanEdgesB t a j)
    (endsB (evenB (a+b)) (xC E) (slot S (hd a) (hd b))
      (geB (fanP j clo) (fanM j clo) (fanD j clo))
      (leB (fanP j chi) (fanM j chi) (fanD j chi)))))) (hd a) (hd b) (xC E)

/-- Kind 6, for a vertex of degree `dg`: the sector between the dart `a` and the `m`-th next dart, with
`jh = min(m, dg - m)` and the `o = dg - jh` opposite sectors. -/
noncomputable def secB (clo chi E S a b jh o : Nat) : Bool :=
  band (Nat.ble o 4)
    (endsB (evenB (Nat.add a b)) (xC E) (slot S (hd a) (hd b))
      (geB (lowP o clo) (lowM o clo) (lowD o clo)) (leB (fanP jh chi) (fanM jh chi) (fanD jh chi)))

/-- Kind 6: a sector. -/
noncomputable def secStep (t clo chi E S : Nat) : Nat :=
  verdict
    (band (vtxB t (xA E) (xJ E) (gCodes E))
      (secB clo chi E S (xA E) (nxtK t (xJ E) (xA E)) (minN (xJ E) (Nat.sub (len (gCodes E)) (xJ E)))
        (Nat.sub (len (gCodes E)) (minN (xJ E) (Nat.sub (len (gCodes E)) (xJ E))))))
    (hd (xA E)) (hd (nxtK t (xJ E) (xA E))) (xC E)

/-! ## Minors -/

/-- The product of two end points, plus `15 · 2^98`. -/
noncomputable def pcN (x y : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul x y) 5070602400912917605986812821504) (Nat.mul B1 (Nat.add x y))

/-- The product of a product of two end points and an end point, plus `241 · 2^147`. -/
noncomputable def tcN (p z : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul p z) 45671926166590716193865151022383844364247891968)
    (Nat.add (Nat.mul B1 p) (Nat.mul 4753689750855860255612637020160 z))

/-- A lower bound of the square on a range, at the scale `2^96`. -/
noncomputable def msqN (R : Nat) : Nat :=
  Nat.mul (Nat.add (Nat.sub (rLo R) B1) (Nat.sub B1 (rHi R))) (Nat.add (Nat.sub (rLo R) B1) (Nat.sub B1 (rHi R)))

/-- The least product of two numbers of the ranges `x` and `y`, plus `15 · 2^98`. -/
noncomputable def pminN (x y : Nat) : Nat :=
  minN (minN (pcN (rLo x) (rLo y)) (pcN (rLo x) (rHi y))) (minN (pcN (rHi x) (rLo y)) (pcN (rHi x) (rHi y)))

/-- The largest product of two numbers of the ranges `x` and `y`, plus `15 · 2^98`. -/
noncomputable def pmaxN (x y : Nat) : Nat :=
  maxN (maxN (pcN (rLo x) (rLo y)) (pcN (rLo x) (rHi y))) (maxN (pcN (rHi x) (rLo y)) (pcN (rHi x) (rHi y)))

/-- The largest product of three numbers of the ranges, plus `241 · 2^147`. -/
noncomputable def tmaxN (x y z : Nat) : Nat :=
  maxN (maxN (tcN (pminN x y) (rLo z)) (tcN (pminN x y) (rHi z)))
    (maxN (tcN (pmaxN x y) (rLo z)) (tcN (pmaxN x y) (rHi z)))

/-- The minor `1 + 2 X Y Z - X² - Y² - Z²` is negative on the ranges `x`, `y`, `z`. -/
noncomputable def minorB (x y z : Nat) : Bool :=
  Nat.ble
    (Nat.add (Nat.add 22300745198530623141535718272648361505980416 (Nat.mul 2 (tmaxN x y z))) 1)
    (Nat.add (Nat.mul DN (Nat.add (Nat.add (msqN x) (msqN y)) (msqN z)))
      (Nat.mul 2 42995836742767041416880864829666040983530242048))

/-- Kind 12: the minor of the vertices `i < j < l`, in fields of four bits. -/
noncomputable def minorStep (t E S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0 1
    (band (Nat.ble (Nat.add (Nat.land (Nat.shiftRight E 108) 15) 1) (Nat.land (Nat.shiftRight E 112) 15))
      (band (Nat.ble (Nat.add (Nat.land (Nat.shiftRight E 112) 15) 1) (Nat.land (Nat.shiftRight E 116) 15))
        (band (Nat.ble (Nat.add (Nat.land (Nat.shiftRight E 116) 15) 1) (nv t))
          (minorB (slot S (Nat.land (Nat.shiftRight E 108) 15) (Nat.land (Nat.shiftRight E 112) 15))
            (slot S (Nat.land (Nat.shiftRight E 108) 15) (Nat.land (Nat.shiftRight E 116) 15))
            (slot S (Nat.land (Nat.shiftRight E 112) 15) (Nat.land (Nat.shiftRight E 116) 15))))))

/-! ## Derivations, leaves and hints -/

/-- The test of the entry `E` in the state `S`, for the range `[clo, chi]` of `c`: `0` if it fails, `1` if it is
accepted and is a contradiction, and `2 + 16 p + q` if it is accepted with a claim for the pair `(p, q)`. -/
noncomputable def gstep (t : Nat) (_csl : List (List Nat)) (clo chi E S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat)
          (Bool.rec (motive := fun _ => Nat)
            (Bool.rec (motive := fun _ => Nat)
              (Bool.rec (motive := fun _ => Nat) 0 (minorStep t E S) (Nat.beq (Nat.land E 15) 12))
              (gdiagStep t clo chi E S)
              (band (Nat.ble 8 (Nat.land E 15)) (Nat.ble (Nat.land E 15) 11)))
            (fanStep t clo chi E S)
            (Nat.beq (Nat.land E 15) 7))
          (secStep t clo chi E S)
          (Nat.beq (Nat.land E 15) 6))
        (edgeStep t clo chi E S)
        (Nat.beq (Nat.land E 15) 5))
      (diagStep t clo chi E S)
      (Nat.beq (Nat.land E 15) 4))
    (reflStep t clo chi E S)
    (Nat.ble (Nat.land E 15) 3)

/-- The entries of `X`, at most `m`, are accepted one after the other from the state `S`, and one of them is a
contradiction. -/
noncomputable def gfold (t : Nat) (csl : List (List Nat)) (clo chi : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih X S =>
      Bool.rec (motive := fun _ => Bool)
        (Nat.beq (gstep t csl clo chi (Nat.land X M180) S) 1)
        (ih (Nat.shiftRight X 180)
          (upd2 S (Nat.sub (gstep t csl clo chi (Nat.land X M180) S) 2) (xC (Nat.land X M180))))
        (Nat.ble 2 (gstep t csl clo chi (Nat.land X M180) S)))

/-- The test of a leaf: its range of `c` lies in `[3/5, 3/4]`, and its derivation is accepted. -/
noncomputable def gleafB (t : Nat) (csl : List (List Nat)) (clo chi X m : Nat) : Bool :=
  band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 clo)) (band (Nat.ble clo chi)
    (band (Nat.ble (Nat.mul 4 chi) (Nat.mul 3 DN)) (gfold t csl clo chi m X (ginit chi))))

/-- The leaves, one after the other: the range of a leaf begins at most where the ranges of the leaves before
end (`reach`), and every leaf is accepted. The result is the end of the last range plus one, and `0` if a test
fails. A leaf: the two ends of its range (56 bits each), the number of its entries (10 bits), and the entries. -/
noncomputable def gleavesGo (t : Nat) (csl : List (List Nat)) (nl : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ reach => Nat.add reach 1)
    (fun _ ih X reach =>
      Bool.rec (motive := fun _ => Nat) 0
        (ih (Nat.shiftRight X (Nat.add 122 (Nat.mul 180 (fld X 112 10)))) (fld X 56 56))
        (band (Nat.ble (fld X 0 56) reach)
          (gleafB t csl (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 122) (fld X 112 10)))) nl

/-- The bits `24 v + x` with `v < n` and `x < 2 n`: the darts whose two ends are among the first `n` vertices.
The quotient is the number with the bits `24 v` for `v < n`. -/
noncomputable def wmask (n : Nat) : Nat :=
  Nat.mul (Nat.sub (Nat.shiftLeft 1 (Nat.mul 2 n)) 1) (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 24 n)) 1) 16777215)

/-- The tails and the heads of all darts are vertices, and there are at most twelve vertices. -/
noncomputable def wfB (t : Nat) : Bool :=
  band (Nat.ble (nv t) 12) (Nat.beq (Nat.land (dmask t) (wmask (nv t))) (dmask t))

/-- The test of a hint for the parameters `P`: the faces of the hint are faces, the ends of the darts are
vertices, the first leaf begins at most at the lower end of the range of `c`, and the leaves reach its upper
end. The hint: the number of the faces (6 bits), the number of the leaves (8 bits), the faces in fields of 84
bits, then the leaves. -/
noncomputable def gramGo (P : GPar) (t : Nat) (fs : List (List Nat)) (nl X : Nat) : Bool :=
  band (allL fs (fun f => faceB t f)) (band (wfB t) (band (Nat.ble 1 nl) (band (Nat.ble 1 P.loD)
    (band (Nat.ble 1 P.hiD)
      (band (Nat.ble (Nat.mul (fld X 0 56) P.loD) (Nat.mul P.loN DN))
        (Nat.ble (Nat.add (Nat.mul P.hiN DN) P.hiD)
          (Nat.mul (gleavesGo t (cornersAll fs) nl X (fld X 0 56)) P.hiD)))))))

/-- The test of the Gram tree of a map. -/
noncomputable def gramB (P : GPar) (t h : Nat) : Bool :=
  gramGo P t (facesOf8 (fld h 0 6) (Nat.shiftRight h 14)) (fld h 6 8)
    (Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6))))

/-- The test of the Gram trees for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramChunk (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramB P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
