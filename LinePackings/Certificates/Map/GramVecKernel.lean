module

public import LinePackings.Certificates.Map.GramKernel

/-!
# Trees for inner products of vectors of `ℝ³`: the test (`Init` only)

These contraction rules use the fact that `g_pq` are inner products of unit
vectors in `ℝ³`, together with prescribed determinant signs where needed.
A long entry stores the 180-bit instruction and eleven 104-bit claimed
ranges. The test verifies every claim with
the ranges of the state; the products are those of the test of the minors (`pcN`, `pminN`, `pmaxN`): natural
numbers with an offset. There is no division, no square root and no rounding.

**The frame of three vertices.** Let `u`, `v`, `w` be vertices with the
inner products `x = g_uv`, `y = g_uw`, `z = g_vw`, and let

  `κ = √(1 - x²)`,  `η = (z - x y) / κ`,  `θ = √(1 - y² - η²)`.

If `κ` and `θ` are positive, then the vectors of `u`, `v`, `w` are `(1, 0, 0)`, `(x, κ, 0)`, `(y, η, θ)` in an
orthonormal basis, and a vertex `i` has the coordinates

  `f = g_iu`,  `σ = (g_iv - x f) / κ`,  `τ = (g_iw - y f - η σ) / θ`,

with `f² + σ² + τ² = 1`. The inner product of two vertices is the sum of the products of their coordinates. The
claims: `κ`, `η`, `θ`, then `σ`, `τ` of the vertex `i`, then `σ`, `τ` of the vertex `j`. The ends of the range
of a root are verified by squares, and an end of the range of a quotient `ρ / κ` by products with both ends of
the range of `κ` (`lowB`, `highB`); an end beyond `-1` or `1` needs no test, since the quotients are coordinates
of unit vectors. The kinds:

* `13`: a claim for the inner product of the vertices `i` and `j` from their coordinates. The coordinates of
  `j` are claimed like those of `i` (mode `0`), or `j` is `v` (mode `1`) or `w` (mode `2`), whose coordinates
  are those of the frame;
* `14`: the squares of the coordinates of the vertex `i` do not add up to one on their ranges: a contradiction.

**Three neighbours of a vertex** (kind `15`, subkind `0`). Let `u`, `j`,
`k` be neighbours of `v`. With the signs of the three edges, the three vectors have the inner product `c` with
the vector of `v`: they lie on a small circle. For the inner products `x` of `u` and `j`, `y` of `u` and `k`,
and `z` of `j` and `k`, with these signs,

  `(1 - c²)(z - c²) = (x - c²)(y - c²) + d₁ d₂`,  `d₁² = (1 - x)(1 + x - 2c²)`,  `d₂² = (1 - y)(1 + y - 2c²)`,

where `d₁`, `d₂` are the determinants of `(v, u, j)` and `(v, u, k)`. The sign of `d₁ d₂` comes from two
entries of a derivation of orientations (`LinePackings.Certificates.Map.OrientKernel`), which the hint holds and which is
tested once for the map. The claims: `c²`, `1 - c²`, the two factors of `d₁²` and of `d₂²`, `x - c²`, `y - c²`,
`|d₁|`, `|d₂|`, and `w = z - c²`. This kind is accepted only with the flag `ori`.

**Negative quadrilaterals** (kind `15`, subkind `1`). A vertex `v` with the
neighbours `u`, `w`, and a vertex `tt` that is joined to `u` and `w` so that the product of the signs of the
four edges is negative. The diagonals `x = g_uw` and `y = g_v,tt` satisfy `(1 - x²)(1 - y²) = 4c²(1 - c²)`: the
Gram determinant of four vectors of `ℝ³` vanishes. The entry is a contradiction: the two sides differ on the
ranges.

**The third coordinate from the norm** (kind `15`, subkind `3`). In the frame of `u`, `v`, `w` the first two
coordinates of a vertex `i` follow from `g_iu` and `g_iv`, and the third satisfies `τ² = 1 - f² - σ²`. Its sign
is that of the product of the determinants of `(u, v, w)` and `(u, v, i)`, since this product is `κ² θ τ`. The
entry claims `κ`, `η`, `θ`, then `σ`, then `|τ|` as a range in `[0, 1]`, verified by the squares of its ends
(`rootB`), and it takes the two signs from the derivation of orientations. The claim is for `g_iw`, the inner
product of the vectors with the coordinates `(f, σ, τ)` and `(y, η, θ)`. This entry places a vertex by two of
its inner products, where the kind `13` needs three; with it a contraction determines the vectors one after the
other from two neighbours. It is accepted only with the flag
`ori`. The subkind `4` is the same relation for a vertex whose third coordinate has a known sign by its range:
the claim for `τ` by its formula does not contain numbers of both signs, and the root gives the narrower range.

**Hints.** A hint for `gramVB` is that of `gramB`, with one change: the header of a leaf also holds the number
of the bits of its entries, since they have two lengths. A hint for `gramOB` begins with a derivation of
orientations: the number of its faces (6 bits) and of its entries (9 bits), the faces, the entries; then the
hint of the leaves. -/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- `2^96`: one, at the scale of a product of two end points. -/
def DD : Nat := 79228162514264337593543950336

/-- `15 · 2^98`: the offset of a product of two end points (`pcN`). -/
def BIG : Nat := 4753689750855860255612637020160

/-- `15 · 2^98 - 2^97`: for an end point `x`, the number `x · 2^48 + KD` is the product of `x` and one, with the
offset of a product. -/
def KD : Nat := 4595233425827331580425549119488

/-- The range `[0, 0]`. -/
def ZERO2 : Nat := 2535301200456459365943359832064

/-- The largest square of a number of the range `R`, plus `15 · 2^98`. -/
noncomputable def sqmaxN (R : Nat) : Nat := maxN (pcN (rLo R) (rLo R)) (pcN (rHi R) (rHi R))

/-- The lower end `l` of a claim for a number `τ ≥ -1` with `τ κ = ρ`, where `κ` is positive and lies between
`klo` and `khi`: `l ≤ -1`, or `l κ ≤ ρ` at both ends of the range of `κ`. The lower bound of `ρ` is
`rhs - lhs`, two sums of products with their offsets. -/
noncomputable def lowB (l klo khi lhs rhs : Nat) : Bool :=
  bor (Nat.ble (Nat.add l DN) B1)
    (band (Nat.ble (Nat.add (pcN l klo) lhs) rhs) (Nat.ble (Nat.add (pcN l khi) lhs) rhs))

/-- The upper end `h` of a claim for a number `τ ≤ 1` with `τ κ = ρ`: `1 ≤ h`, or `ρ ≤ h κ` at both ends of
the range of `κ`. The upper bound of `ρ` is `lhs - rhs`. -/
noncomputable def highB (h klo khi lhs rhs : Nat) : Bool :=
  bor (Nat.ble (Nat.add B1 DN) h)
    (band (Nat.ble lhs (Nat.add (pcN h klo) rhs)) (Nat.ble lhs (Nat.add (pcN h khi) rhs)))

/-- The claims `q`, `h`, `H` for the numbers `κ`, `η`, `θ` of the frame of three vertices with the ranges `x`,
`y`, `z` of their inner products; both roots are positive. -/
noncomputable def frameB (x y z q h H : Nat) : Bool :=
  band (Nat.ble (Nat.add B1 1) (rLo q)) (band (Nat.ble B1 (rHi q))
    (band (Nat.ble (Nat.add (pcN (rLo q) (rLo q)) (sqmaxN x)) (Nat.add DD (Nat.mul 2 BIG)))
      (band (Nat.ble (Nat.add DD BIG) (Nat.add (pcN (rHi q) (rHi q)) (msqN x)))
        (band (lowB (rLo h) (rLo q) (rHi q) (pmaxN x y) (Nat.add (Nat.add (Nat.mul (rLo z) DN) KD) BIG))
          (band (highB (rHi h) (rLo q) (rHi q) (Nat.add (Nat.add (Nat.mul (rHi z) DN) KD) BIG) (pminN x y))
            (band (Nat.ble (Nat.add B1 1) (rLo H)) (band (Nat.ble B1 (rHi H))
              (band (Nat.ble (Nat.add (Nat.add (pcN (rLo H) (rLo H)) (sqmaxN y)) (sqmaxN h))
                  (Nat.add DD (Nat.mul 3 BIG)))
                (Nat.ble (Nat.add DD BIG) (Nat.add (Nat.add (pcN (rHi H) (rHi H)) (msqN y)) (msqN h)))))))))))

/-- The claims `s` and `t` for the second and the third coordinate of a vertex with the ranges `f`, `a`, `b` of
its inner products with the three vertices of the frame. -/
noncomputable def vertB (x y q h H f a b s t : Nat) : Bool :=
  band (lowB (rLo s) (rLo q) (rHi q) (pmaxN x f) (Nat.add (Nat.add (Nat.mul (rLo a) DN) KD) BIG))
    (band (highB (rHi s) (rLo q) (rHi q) (Nat.add (Nat.add (Nat.mul (rHi a) DN) KD) BIG) (pminN x f))
      (band (lowB (rLo t) (rLo H) (rHi H) (Nat.add (pmaxN y f) (pmaxN h s))
          (Nat.add (Nat.add (Nat.mul (rLo b) DN) KD) (Nat.mul 2 BIG)))
        (highB (rHi t) (rLo H) (rHi H) (Nat.add (Nat.add (Nat.mul (rHi b) DN) KD) (Nat.mul 2 BIG))
          (Nat.add (pminN y f) (pminN h s)))))

/-- The squares of three coordinates do not add up to one on their ranges: the sum is larger, or it is
smaller. -/
noncomputable def normB (f s t : Nat) : Bool :=
  bor (Nat.ble (Nat.add DD 1) (Nat.add (Nat.add (msqN f) (msqN s)) (msqN t)))
    (Nat.ble (Nat.add (Nat.add (Nat.add (sqmaxN f) (sqmaxN s)) (sqmaxN t)) 1) (Nat.add DD (Nat.mul 3 BIG)))

/-- The claim `C` for the inner product of two vertices with the coordinates in the ranges `f1, s1, t1` and
`f2, s2, t2`: an end follows from these ranges or from the earlier range `old`. -/
noncomputable def dotB (C old f1 s1 t1 f2 s2 t2 : Nat) : Bool :=
  band
    (bor (Nat.ble (rLo C) (rLo old))
      (Nat.ble (Nat.add (Nat.add (Nat.mul (rLo C) DN) KD) (Nat.mul 2 BIG))
        (Nat.add (Nat.add (pminN f1 f2) (pminN s1 s2)) (pminN t1 t2))))
    (bor (Nat.ble (rHi old) (rHi C))
      (Nat.ble (Nat.add (Nat.add (pmaxN f1 f2) (pmaxN s1 s2)) (pmaxN t1 t2))
        (Nat.add (Nat.add (Nat.mul (rHi C) DN) KD) (Nat.mul 2 BIG))))

/-! ## Three neighbours of a vertex, and negative quadrilaterals -/

/-- The claim `R` for `1 - x`, where `x` lies between the end points `xl` and `xh`. -/
noncomputable def oneMinusB (R xl xh : Nat) : Bool :=
  band (Nat.ble (Nat.add (rLo R) xh) (Nat.add DN B2)) (Nat.ble (Nat.add DN B2) (Nat.add (rHi R) xl))

/-- The claim `R` for `1 + x - 2 c²`, where `c²` lies in the range `c2`. -/
noncomputable def circB (R xl xh c2 : Nat) : Bool :=
  band (Nat.ble (Nat.add (rLo R) (Nat.mul 2 (rHi c2))) (Nat.add (Nat.add DN xl) B2))
    (Nat.ble (Nat.add (Nat.add DN xh) B2) (Nat.add (rHi R) (Nat.mul 2 (rLo c2))))

/-- The claim `R` for `x - c²`. -/
noncomputable def minusB (R xl xh c2 : Nat) : Bool :=
  band (Nat.ble (Nat.add (rLo R) (rHi c2)) (Nat.add xl B1))
    (Nat.ble (Nat.add xh B1) (Nat.add (rHi R) (rLo c2)))

/-- The claim `p` for the nonnegative root of a product of a number of the range `f` and a number of the range
`g`. -/
noncomputable def root2B (p f g : Nat) : Bool :=
  band (Nat.ble B1 (rLo p)) (band (Nat.ble B1 (rHi p))
    (band (bor (Nat.beq (rLo p) B1) (Nat.ble (pcN (rLo p) (rLo p)) (pminN f g)))
      (Nat.ble (pmaxN f g) (pcN (rHi p) (rHi p)))))

/-- `l κ ≤ α β ± π χ` for all numbers `α`, `β` of the ranges `a`, `b` and nonnegative numbers `π`, `χ` of the
ranges `p`, `q`, at the end `k` of the range of `κ`; the sign is `+` if `pos`. -/
noncomputable def wlowB (pos : Bool) (l k a b p q : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Nat.ble (Nat.add (pcN l k) (pcN (rHi p) (rHi q))) (Nat.add (pminN a b) BIG))
    (Nat.ble (Nat.add (pcN l k) BIG) (Nat.add (pminN a b) (pcN (rLo p) (rLo q))))
    pos

/-- `α β ± π χ ≤ h κ`, as in `wlowB`. -/
noncomputable def whighB (pos : Bool) (h k a b p q : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Nat.ble (Nat.add (pmaxN a b) BIG) (Nat.add (pcN h k) (pcN (rLo p) (rLo q))))
    (Nat.ble (Nat.add (pmaxN a b) (pcN (rHi p) (rHi q))) (Nat.add (pcN h k) BIG))
    pos

/-- The claims of an entry for three neighbours of a vertex. The inner products `x`, `y` lie between the end
points `xl`, `xh` and `yl`, `yh`; the sign of the product of the two determinants is `+` if `pos`. The claims
`c2`, `r`, `fx`, `gx`, `fy`, `gy`, `a`, `b`, `p`, `q`, `w` are for `c²`, `1 - c²`, `1 - x`, `1 + x - 2c²`,
`1 - y`, `1 + y - 2c²`, `x - c²`, `y - c²`, the two roots, and `w` with `w (1 - c²) = (x - c²)(y - c²) ± π χ`;
an end of the range of `w` beyond `-2` or `1` needs no test. The claim `C` is for `± (c² + w)`, with the sign
`st` and the earlier range `old`. -/
noncomputable def nbB (clo chi : Nat) (pos st : Bool) (xl xh yl yh C old c2 r fx gx fy gy a b p q w : Nat) :
    Bool :=
  band (Nat.ble (Nat.mul (rLo c2) DN) (Nat.add (Nat.mul clo clo) (Nat.mul B1 DN)))
    (band (Nat.ble (Nat.add (Nat.mul chi chi) (Nat.mul B1 DN)) (Nat.mul (rHi c2) DN))
      (band (Nat.ble (Nat.add (rLo r) (rHi c2)) (Nat.add DN B2))
        (band (Nat.ble (Nat.add DN B2) (Nat.add (rHi r) (rLo c2)))
          (band (Nat.ble (Nat.add B1 1) (rLo r))
            (band (oneMinusB fx xl xh) (band (circB gx xl xh c2)
              (band (oneMinusB fy yl yh) (band (circB gy yl yh c2)
                (band (minusB a xl xh c2) (band (minusB b yl yh c2)
                  (band (root2B p fx gx) (band (root2B q fy gy)
                    (band
                      (bor (Nat.beq (rLo w) 0)
                        (band (wlowB pos (rLo w) (rLo r) a b p q) (wlowB pos (rLo w) (rHi r) a b p q)))
                      (band
                        (bor (Nat.ble (Nat.add B1 DN) (rHi w))
                          (band (whighB pos (rHi w) (rLo r) a b p q) (whighB pos (rHi w) (rHi r) a b p q)))
                        (band
                          (bor (Nat.ble (slo st C) (slo st old))
                            (Nat.ble (Nat.add (slo st C) B1) (Nat.add (rLo c2) (rLo w))))
                          (bor (Nat.ble (shi st old) (shi st C))
                            (Nat.ble (Nat.add (rHi c2) (rHi w)) (Nat.add (shi st C) B1))))))))))))))))))

/-- For the diagonals of a negative quadrilateral in the ranges `x`, `y`: the two sides of
`(1 - X²)(1 - Y²) = 4c²(1 - c²)` differ, at the scale `2^192`. -/
noncomputable def nqCore (clo chi x y : Nat) : Bool :=
  bor
    (Nat.ble (Nat.add (Nat.mul (Nat.sub DD (msqN x)) (Nat.sub DD (msqN y))) 1)
      (Nat.mul (Nat.mul 4 (Nat.mul clo clo)) (Nat.sub DD (Nat.mul chi chi))))
    (Nat.ble (Nat.add (Nat.mul (Nat.mul 4 (Nat.mul chi chi)) (Nat.sub DD (Nat.mul clo clo))) 1)
      (Nat.mul (Nat.sub (Nat.add DD BIG) (sqmaxN x)) (Nat.sub (Nat.add DD BIG) (sqmaxN y))))

/-! ## Long entries -/

/-- The first vertex of the frame of an entry. -/
noncomputable def cU (X : Nat) : Nat := Nat.land (Nat.shiftRight X 108) 15

/-- The second vertex of the frame. -/
noncomputable def cV (X : Nat) : Nat := Nat.land (Nat.shiftRight X 112) 15

/-- The third vertex of the frame. -/
noncomputable def cW (X : Nat) : Nat := Nat.land (Nat.shiftRight X 116) 15

/-- The vertex of an entry outside of the frame. -/
noncomputable def cI (X : Nat) : Nat := Nat.land (Nat.shiftRight X 120) 15

/-- The second vertex of the claim of an entry. -/
noncomputable def cJ (X : Nat) : Nat := Nat.land (Nat.shiftRight X 124) 15

/-- The mode of an entry: the second vertex is outside of the frame (`0`), or its second (`1`) or its third
(`2`) vertex. -/
noncomputable def cM (X : Nat) : Nat := Nat.land (Nat.shiftRight X 128) 3

/-- The subkind of an entry of the kind 15. -/
noncomputable def cK (X : Nat) : Nat := Nat.land (Nat.shiftRight X 172) 15

/-- The third dart of an entry for three neighbours. -/
noncomputable def cD (X : Nat) : Nat := Nat.land (Nat.shiftRight X 126) 511

/-- The place of the first entry of orientations of an entry for three neighbours. -/
noncomputable def cE1 (X : Nat) : Nat := Nat.land (Nat.shiftRight X 135) 511

/-- The place of the second entry of orientations. -/
noncomputable def cE2 (X : Nat) : Nat := Nat.land (Nat.shiftRight X 144) 511

/-- The `k`-th claimed range of a long entry. -/
noncomputable def cR (X k : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.add 180 (Nat.mul 104 k))) M104

/-- The frame of an entry and the coordinates of its vertex `i`: the three vertices of the frame and `i` are
vertices of the map, and the claims are accepted. -/
noncomputable def coordPre (t X S : Nat) : Bool :=
  band (Nat.ble (Nat.add (cU X) 1) (nv t)) (band (Nat.ble (Nat.add (cV X) 1) (nv t))
    (band (Nat.ble (Nat.add (cW X) 1) (nv t)) (band (Nat.ble (Nat.add (cI X) 1) (nv t))
      (band (frameB (slot S (cU X) (cV X)) (slot S (cU X) (cW X)) (slot S (cV X) (cW X))
          (cR X 0) (cR X 1) (cR X 2))
        (vertB (slot S (cU X) (cV X)) (slot S (cU X) (cW X)) (cR X 0) (cR X 1) (cR X 2)
          (slot S (cI X) (cU X)) (slot S (cI X) (cV X)) (slot S (cI X) (cW X)) (cR X 3) (cR X 4))))))

/-- Kind 13, after the test of the frame: the claim for the inner product of the vertices `i` and `j`. -/
noncomputable def dotStep (t X S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0
        (verdict
          (dotB (xC (Nat.land X M180)) (slot S (cI X) (cJ X)) (slot S (cI X) (cU X)) (cR X 3) (cR X 4)
            (slot S (cU X) (cW X)) (cR X 1) (cR X 2))
          (cI X) (cJ X) (xC (Nat.land X M180)))
        (band (Nat.beq (cM X) 2) (Nat.beq (cJ X) (cW X))))
      (verdict
        (dotB (xC (Nat.land X M180)) (slot S (cI X) (cJ X)) (slot S (cI X) (cU X)) (cR X 3) (cR X 4)
          (slot S (cU X) (cV X)) (cR X 0) ZERO2)
        (cI X) (cJ X) (xC (Nat.land X M180)))
      (band (Nat.beq (cM X) 1) (Nat.beq (cJ X) (cV X))))
    (verdict
      (band (Nat.ble (Nat.add (cJ X) 1) (nv t))
        (band
          (vertB (slot S (cU X) (cV X)) (slot S (cU X) (cW X)) (cR X 0) (cR X 1) (cR X 2)
            (slot S (cJ X) (cU X)) (slot S (cJ X) (cV X)) (slot S (cJ X) (cW X)) (cR X 5) (cR X 6))
          (dotB (xC (Nat.land X M180)) (slot S (cI X) (cJ X)) (slot S (cI X) (cU X)) (cR X 3) (cR X 4)
            (slot S (cJ X) (cU X)) (cR X 5) (cR X 6))))
      (cI X) (cJ X) (xC (Nat.land X M180)))
    (Nat.beq (cM X) 0)

/-- The test of an entry with coordinates in the state `S`: `0` if it fails, `1` for a contradiction, and
`2 + 16 i + j` for an accepted claim for the pair `(i, j)`. The kind 14 is the contradiction of the norm. -/
noncomputable def frameStep (t X S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (Bool.rec (motive := fun _ => Nat) (dotStep t X S)
      (Bool.rec (motive := fun _ => Nat) 0 1 (normB (slot S (cI X) (cU X)) (cR X 3) (cR X 4)))
      (Nat.beq (Nat.land X 15) 14))
    (coordPre t X S)

/-- Kind 15, subkind 0: three neighbours of a vertex. The darts `xA X`, `xB X`, `cD X` begin at one vertex `v`
and end at `u`, `j`, `k`; the entries `cE1 X` and `cE2 X` of the derivation `L` of orientations, which has `mo`
entries, give the signs of the determinants of `(v, u, j)` and `(v, u, k)`. The claim is for the inner product
of `j` and `k`. -/
noncomputable def nbStep (L mo t clo chi X S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (verdict
      (nbB clo chi
        (evenB (Nat.add (Nat.add (prem (ent L (cE1 X)) (Nat.div (xA X) 24) (hd (xA X)) (hd (xB X)))
          (prem (ent L (cE2 X)) (Nat.div (xA X) 24) (hd (xA X)) (hd (cD X)))) (Nat.add (xB X) (cD X))))
        (evenB (Nat.add (xB X) (cD X)))
        (slo (evenB (Nat.add (xA X) (xB X))) (slot S (hd (xA X)) (hd (xB X))))
        (shi (evenB (Nat.add (xA X) (xB X))) (slot S (hd (xA X)) (hd (xB X))))
        (slo (evenB (Nat.add (xA X) (cD X))) (slot S (hd (xA X)) (hd (cD X))))
        (shi (evenB (Nat.add (xA X) (cD X))) (slot S (hd (xA X)) (hd (cD X))))
        (xC (Nat.land X M180)) (slot S (hd (xB X)) (hd (cD X)))
        (cR X 0) (cR X 1) (cR X 2) (cR X 3) (cR X 4) (cR X 5) (cR X 6) (cR X 7) (cR X 8) (cR X 9) (cR X 10))
      (hd (xB X)) (hd (cD X)) (xC (Nat.land X M180)))
    (band (dartB t (xA X)) (band (dartB t (xB X)) (band (dartB t (cD X))
      (band (Nat.beq (Nat.div (xB X) 24) (Nat.div (xA X) 24))
        (band (Nat.beq (Nat.div (cD X) 24) (Nat.div (xA X) 24))
          (band (Nat.ble (Nat.add (cE1 X) 1) mo) (band (Nat.ble (Nat.add (cE2 X) 1) mo)
            (band (Nat.ble 1 (prem (ent L (cE1 X)) (Nat.div (xA X) 24) (hd (xA X)) (hd (xB X))))
              (Nat.ble 1 (prem (ent L (cE2 X)) (Nat.div (xA X) 24) (hd (xA X)) (hd (cD X))))))))))))

/-- Kind 15, subkind 1: a negative quadrilateral. The darts `a = xA X` from `v` to `u` and `b = xB X` from `v`
to `w`, and the vertex `tt = xT X`, which is joined to `u` with the sign of `a` changed by `fl = xF X` and to
`w` with the sign of `b` changed by `fl + 1`. A contradiction. -/
noncomputable def nqStep (t clo chi X S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0 1
    (band (dartB t (xA X)) (band (dartB t (xB X)) (band (Nat.beq (Nat.div (xB X) 24) (Nat.div (xA X) 24))
      (band
        (dartB t (Nat.add (Nat.add (Nat.mul 24 (xT X)) (Nat.mul 2 (hd (xA X)))) (Nat.mod (Nat.add (xA X) (xF X)) 2)))
        (band
          (dartB t (Nat.add (Nat.add (Nat.mul 24 (xT X)) (Nat.mul 2 (hd (xB X))))
            (Nat.mod (Nat.add (Nat.add (xB X) (xF X)) 1) 2)))
          (nqCore clo chi (slot S (hd (xA X)) (hd (xB X))) (slot S (Nat.div (xA X) 24) (xT X))))))))

/-- The claim `s` for the second coordinate `σ = (a - x f) / κ` of a vertex with the ranges `f`, `a` of its inner
products with the first two vertices of a frame. -/
noncomputable def sigB (x q f a s : Nat) : Bool :=
  band (lowB (rLo s) (rLo q) (rHi q) (pmaxN x f) (Nat.add (Nat.add (Nat.mul (rLo a) DN) KD) BIG))
    (highB (rHi s) (rLo q) (rHi q) (Nat.add (Nat.add (Nat.mul (rHi a) DN) KD) BIG) (pminN x f))

/-- The claim `r`, a range in `[0, 1]`, for the absolute value of the third coordinate of a unit vector whose
first two coordinates lie in the ranges `f` and `s`: the root of `1 - F² - σ²`, by the squares of the two ends.
The lower end `0` needs no test. -/
noncomputable def rootB (r f s : Nat) : Bool :=
  band (Nat.ble B1 (rLo r)) (band (Nat.ble B1 (rHi r)) (band (Nat.ble (rHi r) (Nat.add B1 DN))
    (band
      (bor (Nat.beq (rLo r) B1)
        (Nat.ble (Nat.add (Nat.add (pcN (rLo r) (rLo r)) (sqmaxN f)) (sqmaxN s)) (Nat.add DD (Nat.mul 3 BIG))))
      (Nat.ble (Nat.add DD BIG) (Nat.add (Nat.add (pcN (rHi r) (rHi r)) (msqN f)) (msqN s))))))

/-- The range of the negatives of the numbers of a range. -/
noncomputable def negR (r : Nat) : Nat := Nat.add (Nat.sub B2 (rHi r)) (Nat.mul (Nat.sub B2 (rLo r)) W52)

/-- Kind 15, subkind 3: the third coordinate of a vertex from the norm. For the frame `u, v, w` and a vertex
`i`, the claims `cR X 0`, `cR X 1`, `cR X 2` are for the numbers of the frame, `cR X 3` for the second
coordinate of `i`, which follows from its inner products with `u` and `v`, and `cR X 4` for the absolute value
of its third coordinate, the root of one minus the squares of the first two. The sign of the third coordinate
is that of the product of the determinants of `(u, v, w)` and `(u, v, i)`, which the entries `cE1 X` and
`cE2 X` of the derivation `L` of orientations give. The claim is for the inner product of `i` and `w`. -/
noncomputable def tauStep (L mo t X S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (verdict
      (band (sigB (slot S (cU X) (cV X)) (cR X 0) (slot S (cI X) (cU X)) (slot S (cI X) (cV X)) (cR X 3))
        (band (rootB (cR X 4) (slot S (cI X) (cU X)) (cR X 3))
          (dotB (xC (Nat.land X M180)) (slot S (cI X) (cW X)) (slot S (cI X) (cU X)) (cR X 3)
            (Bool.rec (motive := fun _ => Nat) (negR (cR X 4)) (cR X 4)
              (evenB (Nat.add (prem (ent L (cE1 X)) (cU X) (cV X) (cW X))
                (prem (ent L (cE2 X)) (cU X) (cV X) (cI X)))))
            (slot S (cU X) (cW X)) (cR X 1) (cR X 2))))
      (cI X) (cW X) (xC (Nat.land X M180)))
    (band (Nat.ble (Nat.add (cU X) 1) (nv t)) (band (Nat.ble (Nat.add (cV X) 1) (nv t))
      (band (Nat.ble (Nat.add (cW X) 1) (nv t)) (band (Nat.ble (Nat.add (cI X) 1) (nv t))
        (band
          (frameB (slot S (cU X) (cV X)) (slot S (cU X) (cW X)) (slot S (cV X) (cW X)) (cR X 0) (cR X 1)
            (cR X 2))
          (band (Nat.ble (Nat.add (cE1 X) 1) mo) (band (Nat.ble (Nat.add (cE2 X) 1) mo)
            (band (Nat.ble 1 (prem (ent L (cE1 X)) (cU X) (cV X) (cW X)))
              (Nat.ble 1 (prem (ent L (cE2 X)) (cU X) (cV X) (cI X)))))))))))

/-- Kind 15, subkind 4: the third coordinate of a vertex from the norm, with the sign of its range. The claims
are those of an entry with coordinates for the frame and the vertex `i` (`coordPre`), where `cR X 4` is the
claim for the third coordinate by its formula; this range does not contain numbers of both signs. The claim
`cR X 5` is for the absolute value of the third coordinate, the root of one minus the squares of the first two,
and the claim of the entry is for the inner product of `i` and `w`. No sign of a determinant is needed. -/
noncomputable def tau2Step (t X S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0
    (verdict
      (band (bor (Nat.ble B1 (rLo (cR X 4))) (Nat.ble (rHi (cR X 4)) B1))
        (band (rootB (cR X 5) (slot S (cI X) (cU X)) (cR X 3))
          (dotB (xC (Nat.land X M180)) (slot S (cI X) (cW X)) (slot S (cI X) (cU X)) (cR X 3)
            (Bool.rec (motive := fun _ => Nat) (negR (cR X 5)) (cR X 5) (Nat.ble B1 (rLo (cR X 4))))
            (slot S (cU X) (cW X)) (cR X 1) (cR X 2))))
      (cI X) (cW X) (xC (Nat.land X M180)))
    (coordPre t X S)

/-- Decode a long instruction. Within kind 15, the neighbour and
normal-coordinate instructions use the orientation proof. -/
noncomputable def coordStep (ori : Bool) (L mo t clo chi X S : Nat) : Nat :=
  if (X &&& 15) != 15 then frameStep t X S
  else if cK X = 0 then if ori then nbStep L mo t clo chi X S else 0
  else if cK X = 1 then nqStep t clo chi X S
  else if cK X = 3 then if ori then tauStep L mo t X S else 0
  else if cK X = 4 then tau2Step t X S
  else 0

/-! ## Derivations, leaves and hints -/

/-- The test of the first entry of `X` in the state `S`: an entry of a kind from 13 on is a long entry, and
every other entry is that of `gstep`, in the lowest 180 bits. With the flag `ori` the long entries may use the
`mo` entries of the orientation derivation `L`. -/
noncomputable def vstep (ori : Bool) (L mo t : Nat) (csl : List (List Nat)) (clo chi X S : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (gstep t csl clo chi (Nat.land X M180) S)
    (coordStep ori L mo t clo chi X S) (Nat.ble 13 (Nat.land X 15))

/-- The entries of `X`, at most `m`, are accepted one after the other from the state `S`, and one of them has
the result `1`: a contradiction. A long entry has 1324 bits. -/
noncomputable def vfold (ori : Bool) (L mo t : Nat) (csl : List (List Nat)) (clo chi : Nat) :
    Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih X S =>
      Bool.rec (motive := fun _ => Bool)
        (Nat.beq (vstep ori L mo t csl clo chi X S) 1)
        (ih (Nat.shiftRight X (Bool.rec (motive := fun _ => Nat) 180 1324 (Nat.ble 13 (Nat.land X 15))))
          (upd2 S (Nat.sub (vstep ori L mo t csl clo chi X S) 2) (xC (Nat.land X M180))))
        (Nat.ble 2 (vstep ori L mo t csl clo chi X S)))

/-- The `m` entries of `X` are accepted claims from the state `S`, and the state after them passes the test
`fin`, which gets the data after the entries. -/
noncomputable def vfin (fin : Nat → Nat → Bool) (L mo t : Nat) (csl : List (List Nat)) (clo chi : Nat) :
    Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun X S => fin S X)
    (fun _ ih X S =>
      Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.shiftRight X (Bool.rec (motive := fun _ => Nat) 180 1324 (Nat.ble 13 (Nat.land X 15))))
          (upd2 S (Nat.sub (vstep true L mo t csl clo chi X S) 2) (xC (Nat.land X M180))))
        (Nat.ble 2 (vstep true L mo t csl clo chi X S)))

/-- The test of a leaf: its range of `c` lies in `[3/5, 3/4]`, and its derivation is accepted. -/
noncomputable def vleafB (ori : Bool) (L mo t : Nat) (csl : List (List Nat)) (clo chi X m : Nat) : Bool :=
  band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 clo)) (band (Nat.ble clo chi)
    (band (Nat.ble (Nat.mul 4 chi) (Nat.mul 3 DN)) (vfold ori L mo t csl clo chi m X (ginit chi))))

/-- The leaves, one after the other, as in `gleavesGo`. A leaf: the two ends of its range (56 bits each), the
number of its entries (10 bits), the number of the bits of its entries (24 bits), and the entries. -/
noncomputable def vleavesGo (ori : Bool) (L mo t : Nat) (csl : List (List Nat)) (nl : Nat) :
    Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ reach => Nat.add reach 1)
    (fun _ ih X reach =>
      Bool.rec (motive := fun _ => Nat) 0
        (ih (Nat.shiftRight X (Nat.add 146 (fld X 122 24))) (fld X 56 56))
        (band (Nat.ble (fld X 0 56) reach)
          (vleafB ori L mo t csl (fld X 0 56) (fld X 56 56) (Nat.shiftRight X 146) (fld X 112 10)))) nl

/-- The test of the leaves of a hint for the parameters `P`, as in `gramGo`. -/
noncomputable def gramXGo (ori : Bool) (L mo : Nat) (P : GPar) (t : Nat) (fs : List (List Nat))
    (nl X : Nat) : Bool :=
  band (allL fs (fun f => faceB t f)) (band (wfB t) (band (Nat.ble 1 nl) (band (Nat.ble 1 P.loD)
    (band (Nat.ble 1 P.hiD)
      (band (Nat.ble (Nat.mul (fld X 0 56) P.loD) (Nat.mul P.loN DN))
        (Nat.ble (Nat.add (Nat.mul P.hiN DN) P.hiD)
          (Nat.mul (vleavesGo ori L mo t (cornersAll fs) nl X (fld X 0 56)) P.hiD)))))))

/-- The test of the hint `h` of the leaves: the number of the faces (6 bits), the number of the leaves (8
bits), the faces, the leaves. -/
noncomputable def gramXB (ori : Bool) (L mo : Nat) (P : GPar) (t h : Nat) : Bool :=
  gramXGo ori L mo P t (facesOf8 (fld h 0 6) (fld h 14 (Nat.mul 84 (fld h 0 6)))) (fld h 6 8)
    (Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6))))

/-- The test of the Gram tree of a map, with coordinates and negative quadrilaterals. -/
noncomputable def gramVB (P : GPar) (t h : Nat) : Bool := gramXB false 0 0 P t h

/-- The test of a hint with orientations: the faces `ofs` are closed walks of the cover, the `mo` entries of
the derivation `L` pass their tests with the neighbour circles, and the hint `hv` of the leaves is accepted
with them. -/
noncomputable def gramOGo (P : GPar) (t : Nat) (ofs : List (List Nat)) (mo L hv : Nat) : Bool :=
  band (allL ofs (fun f => walkB t f (lastN f)))
    (band (allLt mo (fun k => entryOk true t ofs L k)) (gramXB true L mo P t hv))

/-- The test of a hint with orientations. The hint: the
number of the faces of the cover (6 bits), the number of the entries of the derivation of orientations (9
bits), these faces in fields of 84 bits, the entries in fields of 72 bits, and the hint of the leaves. The
faces and the derivation are cut out of the hint once: a test of an entry that reads a field of a number
shifts the whole number, and the hint of a tree has millions of bits. -/
noncomputable def gramOB (P : GPar) (t h : Nat) : Bool :=
  gramOGo P t (facesOf8 (fld h 0 6) (fld h 15 (Nat.mul 84 (fld h 0 6)))) (fld h 6 9)
    (fld h (Nat.add 15 (Nat.mul 84 (fld h 0 6))) (Nat.mul 72 (fld h 6 9)))
    (Nat.shiftRight h (Nat.add (Nat.add 15 (Nat.mul 84 (fld h 0 6))) (Nat.mul 72 (fld h 6 9))))

/-- The test of `gramVB` for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramVChunk (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramVB P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

/-- The test of `gramOB` for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramOChunk (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramOB P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
