module

public import LinePackings.Certificates.Map.GramPairKernel

/-!
# Trees whose leaves may end without room for a further line: the test

A map with fewer vertices than lines describes the lines that touch another one. A further line is isolated:
its vector `y` satisfies `|⟨y, x_i⟩| < c` for every vertex `i`. A leaf can
exclude such a vector when its interval claims are valid and their final
state passes `roomB`.

**The criterion** (`LinePackings.Certificates.Map.no_room`). The polytope `|⟨z, x_i⟩| ≤ c` is bounded if three of the vectors are
independent, and then it contains a unit vector with strict inequalities only if one of its vertices has a norm
above one. A vertex belongs to three vectors `x_u`, `x_v`, `x_w`, `u < v < w`, and signs `(1, b, d)`. With the
inner products `X`, `Y`, `Z` of the three pairs, the Gram determinant `Δ` and the adjugate of the Gram matrix,
applied to the signs, `(a₀, a₁, a₂)`, the test shows one of the following for every triple and all four signs,
with a code of 6 bits: the kind (2 bits) and a vertex `j` (4 bits).

* kind `0`: `Δ ≤ 0`, the three vectors are dependent;
* kind `1`: `c² (a₀ + b a₁ + d a₂) ≤ Δ`, the norm of the vertex is at most one;
* kinds `2`, `3`: `Δ < a₀ g_uj + a₁ g_vj + a₂ g_wj`, or `Δ` is less than the negative of this number: the
  vertex violates the condition of the vector `j`.

It also shows `Δ > 0` for one triple.

**Centred forms.** A range `[lo, hi]` of the state has the middle `(lo + hi - 2^50) / 2^49` and the radius
`(hi - lo) / 2^49`. The test evaluates the polynomials at the middles, exactly, and bounds their variation by
the radii: all ranges lie in `[-3/4, 3/4]` (`in34`), and a product of `k` such numbers moves by at most
`(3/4)^(k-1)` times the sum of the radii of its factors. A signed number is a pair `(p, n)` of natural numbers
for `p - n`: a product is `(p q + n m, p m + n q)`, a sign exchanges the two parts, and a comparison of signed
numbers is a comparison of sums. All operations are additions and multiplications of natural numbers, which
the kernel evaluates with its arithmetic of large numbers; an interval product with integers of the core, the
smallest and the largest of four products, takes about ten times as long there.

The data of such a node, after its entries: an independent triple (three numbers of 4 bits) and, for the
triple `u < v < w`, at the place `12 + 24 triN u v w`, the four codes for the signs `(+, +)`, `(+, -)`,
`(-, +)`, `(-, -)`. -/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The square `2^98` of the scale `2^49` of a middle. -/
def BT2 : Nat := 316912650057057350374175801344

/-- The cube `2^147` of the scale of a middle. -/
def BT3 : Nat := 178405961588244985132285746181186892047843328

/-- The sum of the two ends of a range: its middle is `(mP R - 2^50) / 2^49`. -/
noncomputable def mP (R : Nat) : Nat := Nat.add (rLo R) (rHi R)

/-- The width of a range: its radius is `rad R / 2^49`. -/
noncomputable def rad (R : Nat) : Nat := Nat.sub (rHi R) (rLo R)

/-- The range lies in `[-3/4, 3/4]`. -/
noncomputable def in34 (R : Nat) : Bool :=
  band (Nat.ble (Nat.mul 5 DN) (Nat.mul 4 (rLo R))) (Nat.ble (Nat.mul 4 (rHi R)) (Nat.mul 11 DN))

/-- The positive part of the product of the differences `p - n` and `q - m`. -/
noncomputable def dpP (p n q m : Nat) : Nat := Nat.add (Nat.mul p q) (Nat.mul n m)

/-- The negative part of the product of the differences `p - n` and `q - m`. -/
noncomputable def dpN (p n q m : Nat) : Nat := Nat.add (Nat.mul p m) (Nat.mul n q)

/-- `p` for a positive sign and `n` otherwise: the positive part of `± (p - n)`. -/
noncomputable def selS (s : Bool) (p n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) n p s

/-! ## The numbers of a triple at the middles

`a`, `b`, `c` are the sums of the ends of the ranges of `X`, `Y`, `Z`; with `N = 2^50` and `T = 2^49` the
middles are `(a - N) / T`, `(b - N) / T`, `(c - N) / T`. -/

/-- The positive part of `T² - (v - N)²`. -/
noncomputable def oneP (v : Nat) : Nat := Nat.add BT2 (dpN v B2 v B2)

/-- The negative part of `T² - (v - N)²`. -/
noncomputable def oneN (v : Nat) : Nat := dpP v B2 v B2

/-- The positive part of `(p - N)(q - N) - T (v - N)`. -/
noncomputable def pmP (p q : Nat) : Nat := Nat.add (dpP p B2 q B2) (Nat.mul B1 B2)

/-- The negative part of `(p - N)(q - N) - T (v - N)`. -/
noncomputable def pmN (v p q : Nat) : Nat := Nat.add (dpN p B2 q B2) (Nat.mul B1 v)

/-- The positive part of the Gram determinant, times `T³`. -/
noncomputable def tDP (a b c : Nat) : Nat :=
  Nat.add (Nat.add BT3 (Nat.mul 2 (dpP (dpP a B2 b B2) (dpN a B2 b B2) c B2)))
    (Nat.mul B1 (Nat.add (Nat.add (dpN a B2 a B2) (dpN b B2 b B2)) (dpN c B2 c B2)))

/-- The negative part of the Gram determinant, times `T³`. -/
noncomputable def tDN (a b c : Nat) : Nat :=
  Nat.add (Nat.mul 2 (dpN (dpP a B2 b B2) (dpN a B2 b B2) c B2))
    (Nat.mul B1 (Nat.add (Nat.add (dpP a B2 a B2) (dpP b B2 b B2)) (dpP c B2 c B2)))

/-- The positive part of `A + s_b P + s_d Q` for the pairs of `A`, `P`, `Q`. -/
noncomputable def adP (sb sd : Bool) (AP PP PN QP QN : Nat) : Nat :=
  Nat.add (Nat.add AP (selS sb PP PN)) (selS sd QP QN)

/-- The negative part of `A + s_b P + s_d Q`. -/
noncomputable def adN (sb sd : Bool) (AN PP PN QP QN : Nat) : Nat :=
  Nat.add (Nat.add AN (selS sb PN PP)) (selS sd QN QP)

/-- The first entry `a₀ = (1 - Z²) + b (YZ - X) + d (XZ - Y)` of the adjugate, times `T²`: the positive part. -/
noncomputable def h0P (sb sd : Bool) (a b c : Nat) : Nat :=
  adP sb sd (oneP c) (pmP b c) (pmN a b c) (pmP a c) (pmN b a c)

/-- The negative part of `a₀`. -/
noncomputable def h0N (sb sd : Bool) (a b c : Nat) : Nat :=
  adN sb sd (oneN c) (pmP b c) (pmN a b c) (pmP a c) (pmN b a c)

/-- The second entry `a₁ = (YZ - X) + b (1 - Y²) + d (XY - Z)`: the positive part. -/
noncomputable def h1P (sb sd : Bool) (a b c : Nat) : Nat :=
  adP sb sd (pmP b c) (oneP b) (oneN b) (pmP a b) (pmN c a b)

/-- The negative part of `a₁`. -/
noncomputable def h1N (sb sd : Bool) (a b c : Nat) : Nat :=
  adN sb sd (pmN a b c) (oneP b) (oneN b) (pmP a b) (pmN c a b)

/-- The third entry `a₂ = (XZ - Y) + b (XY - Z) + d (1 - X²)`: the positive part. -/
noncomputable def h2P (sb sd : Bool) (a b c : Nat) : Nat :=
  adP sb sd (pmP a c) (pmP a b) (pmN c a b) (oneP a) (oneN a)

/-- The negative part of `a₂`. -/
noncomputable def h2N (sb sd : Bool) (a b c : Nat) : Nat :=
  adN sb sd (pmN b a c) (pmP a b) (pmN c a b) (oneP a) (oneN a)

/-- The positive part of `a₀ + b a₁ + d a₂`. -/
noncomputable def sgP (sb sd : Bool) (a b c : Nat) : Nat :=
  adP sb sd (h0P sb sd a b c) (h1P sb sd a b c) (h1N sb sd a b c) (h2P sb sd a b c) (h2N sb sd a b c)

/-- The negative part of `a₀ + b a₁ + d a₂`. -/
noncomputable def sgN (sb sd : Bool) (a b c : Nat) : Nat :=
  adN sb sd (h0N sb sd a b c) (h1P sb sd a b c) (h1N sb sd a b c) (h2P sb sd a b c) (h2N sb sd a b c)

/-- The positive part of `a₀ g₁ + a₁ g₂ + a₂ g₃`, times `T³`, for the sums `e₁`, `e₂`, `e₃` of the ends of the
ranges of the three `g`. -/
noncomputable def nuP (sb sd : Bool) (a b c e1 e2 e3 : Nat) : Nat :=
  Nat.add (Nat.add (dpP (h0P sb sd a b c) (h0N sb sd a b c) e1 B2) (dpP (h1P sb sd a b c) (h1N sb sd a b c) e2 B2))
    (dpP (h2P sb sd a b c) (h2N sb sd a b c) e3 B2)

/-- The negative part of `a₀ g₁ + a₁ g₂ + a₂ g₃`. -/
noncomputable def nuN (sb sd : Bool) (a b c e1 e2 e3 : Nat) : Nat :=
  Nat.add (Nat.add (dpN (h0P sb sd a b c) (h0N sb sd a b c) e1 B2) (dpN (h1P sb sd a b c) (h1N sb sd a b c) e2 B2))
    (dpN (h2P sb sd a b c) (h2N sb sd a b c) e3 B2)

/-! ## The tests of a vertex -/

/-- The bound `42 rs T²` for the variation of `16 T³ Δ`, with the sum `rs` of the radii of the triple. -/
noncomputable def detE (rs : Nat) : Nat := Nat.mul (Nat.mul 42 rs) BT2

/-- `Δ ≤ 0` on the ranges. -/
noncomputable def detNegB (dP dN rs : Nat) : Bool := Nat.ble (Nat.add (Nat.mul 16 dP) (detE rs)) (Nat.mul 16 dN)

/-- `Δ > 0` on the ranges. -/
noncomputable def detPosB (dP dN rs : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul 16 dN) (detE rs)) 1) (Nat.mul 16 dP)

/-- `c² (a₀ + b a₁ + d a₂) ≤ Δ` on the ranges, for every `c` up to `chi / 2^48`. -/
noncomputable def vtxNormB (chi dP dN rs sP sN : Nat) : Bool :=
  band (Nat.ble (Nat.add (Nat.mul 16 dN) (detE rs)) (Nat.mul 16 dP))
    (Nat.ble
      (Nat.add (Nat.mul (Nat.mul 4 (Nat.mul chi chi)) (Nat.add (Nat.mul 16 sP) (Nat.mul (Nat.mul 104 rs) B1)))
        (Nat.mul B1 (Nat.add (Nat.mul 16 dN) (detE rs))))
      (Nat.add (Nat.mul B1 (Nat.mul 16 dP)) (Nat.mul (Nat.mul 4 (Nat.mul chi chi)) (Nat.mul 16 sN))))

/-- `Δ < nP - nN` on the ranges, with the sum `rg` of the radii of the three `g`. -/
noncomputable def cutB (dP dN rs rg nP nN : Nat) : Bool :=
  Nat.ble
    (Nat.add (Nat.add (Nat.add (Nat.mul 16 nN) (Nat.mul 16 dP))
      (Nat.mul (Nat.add (Nat.mul 67 rg) (Nat.mul 120 rs)) BT2)) 1)
    (Nat.add (Nat.mul 16 nP) (Nat.mul 16 dN))

/-- The vertex violates the condition of the vector `j`, with the sign `pos` of `a₀ g_uj + a₁ g_vj + a₂ g_wj`. -/
noncomputable def cutJ (pos : Bool) (n St u v w j a b c rs : Nat) (sb sd : Bool) : Bool :=
  band (Nat.ble (Nat.add j 1) n) (band (in34 (slot St u j)) (band (in34 (slot St v j)) (band (in34 (slot St w j))
    (cutB (tDP a b c) (tDN a b c) rs
      (Nat.add (Nat.add (rad (slot St u j)) (rad (slot St v j))) (rad (slot St w j)))
      (selS pos (nuP sb sd a b c (mP (slot St u j)) (mP (slot St v j)) (mP (slot St w j)))
        (nuN sb sd a b c (mP (slot St u j)) (mP (slot St v j)) (mP (slot St w j))))
      (selS pos (nuN sb sd a b c (mP (slot St u j)) (mP (slot St v j)) (mP (slot St w j)))
        (nuP sb sd a b c (mP (slot St u j)) (mP (slot St v j)) (mP (slot St w j))))))))

/-- The code `H` of the vertex of the triple `(u, v, w)` with the signs `(1, sb, sd)` is right. -/
noncomputable def sgnB (n St u v w chi a b c rs : Nat) (sb sd : Bool) (H : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (cutJ (Nat.beq (Nat.land H 3) 2) n St u v w (Nat.land (Nat.shiftRight H 2) 15) a b c rs sb sd)
      (vtxNormB chi (tDP a b c) (tDN a b c) rs (sgP sb sd a b c) (sgN sb sd a b c))
      (Nat.beq (Nat.land H 3) 1))
    (detNegB (tDP a b c) (tDN a b c) rs)
    (Nat.beq (Nat.land H 3) 0)

/-- The four codes of a triple. -/
noncomputable def tripGo (n St u v w chi a b c rs H : Nat) : Bool :=
  band (sgnB n St u v w chi a b c rs true true (fld H 0 6))
    (band (sgnB n St u v w chi a b c rs true false (fld H 6 6))
      (band (sgnB n St u v w chi a b c rs false true (fld H 12 6))
        (sgnB n St u v w chi a b c rs false false (fld H 18 6))))

/-- The triple `(u, v, w)`: its ranges lie in `[-3/4, 3/4]`, and its four codes are right. -/
noncomputable def tripB (n St chi u v w H : Nat) : Bool :=
  band (in34 (slot St u v)) (band (in34 (slot St u w)) (band (in34 (slot St v w))
    (tripGo n St u v w chi (mP (slot St u v)) (mP (slot St u w)) (mP (slot St v w))
      (Nat.add (Nat.add (rad (slot St u v)) (rad (slot St u w))) (rad (slot St v w))) H)))

/-- The place of the triple `u < v < w` in the data. -/
noncomputable def triN (u v w : Nat) : Nat :=
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul w (Nat.sub w 1)) (Nat.sub w 2)) 6)
    (Nat.div (Nat.mul v (Nat.sub v 1)) 2)) u

/-- The vectors `u`, `v`, `w` are independent on the ranges of the state. -/
noncomputable def indepB (n St u v w : Nat) : Bool :=
  band (Nat.ble (Nat.add u 1) n) (band (Nat.ble (Nat.add v 1) n) (band (Nat.ble (Nat.add w 1) n)
    (band (in34 (slot St u v)) (band (in34 (slot St u w)) (band (in34 (slot St v w))
      (detPosB (tDP (mP (slot St u v)) (mP (slot St u w)) (mP (slot St v w)))
        (tDN (mP (slot St u v)) (mP (slot St u w)) (mP (slot St v w)))
        (Nat.add (Nat.add (rad (slot St u v)) (rad (slot St u w))) (rad (slot St v w)))))))))

/-- The vectors of the state `St` leave no room for a further line, for every `c` up to `chi / 2^48`: an
independent triple, and the codes of all triples, in the data `X`. -/
noncomputable def roomB (t chi St X : Nat) : Bool :=
  band (indepB (nv t) St (Nat.land X 15) (Nat.land (Nat.shiftRight X 4) 15) (Nat.land (Nat.shiftRight X 8) 15))
    (allLt (nv t) (fun w => allLt w (fun v => allLt v (fun u =>
      tripB (nv t) St chi u v w (fld X (Nat.add 12 (Nat.mul 24 (triN u v w))) 24)))))

/-! ## Nodes -/

/-- The test of a plain node: the first bit of its body selects a derivation that ends with a contradiction or
one after which there is no room for a further line. -/
noncomputable def plainR (t L mo : Nat) (csl : List (List Nat)) (clo chi St m X : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (vfold true L mo t csl clo chi m (Nat.shiftRight X 1) St)
    (vfin (roomB t chi) L mo t csl clo chi m (Nat.shiftRight X 1) St)
    (Nat.beq (Nat.land X 1) 1)

/-- The test of the tree of a map whose leaves may end without room for a further line. -/
noncomputable def gramRB (P : GPar) (t h : Nat) : Bool := gramOG (plainR t) P t h

/-- The test of `gramRB` for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramRChunk (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramRB P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
