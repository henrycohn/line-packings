module

public import LinePackings.Certificates.Map.Kernel

/-!
# The rule of the orientations: the test of a derivation (`Init` only)

A realization of a map by vectors `x_v` of `ℝ³` gives every triple of vertices the sign of the determinant
`[abc] = det(x_a, x_b, x_c)`. The map prescribes the signs of some triples, and the three-term Plücker relation

    [abc][ade] - [abd][ace] + [abe][acd] = 0

yields further signs: if the first two terms have the same sign and `[abe]` is known, then `[acd]` is known. The
rule  excludes a map if a triple gets both signs.

**Derivations.** A derivation is a number `L` with `m` entries of 72 bits. An entry asserts that the triple
`(A, B, C)` has the sign `(-1)^S`, and it names a reason, by its kind:

1. *face*: `A`, `B`, `C` are the vertices of the darts at the places `i < j < k` of a face of the hint, and `S`
   is the sum of their sheets modulo two;
2. *neighbour circle* (only with the option `nc`): `A`, `B`, `C` are the ends of the darts `a`, `nxt^p a`,
   `nxt^(p+q) a` at one vertex, where `p, q, r ≥ 1` and `p + q + r` is the degree; `S` is the sum of the three
   signs of the edges;
3. *degree five*: `A` is a vertex of degree five, and `B`, `C` are the ends of a dart at `A` and of the second
   dart after it; `S` is the sum of the two signs;
4. *fan*: `A` is a vertex, `B`, `C` are the ends of a dart `a` at `A` and of `nxt^j a`, where `1 ≤ j ≤ 4`.
   The test checks the spokes, rim contacts and distinct opposite vertices directly; `S` is the
   sum of the two signs, plus one if `j > 2`;
5. *Plücker*: with `a = A`, `c = B`, `d = C` and two further vertices `b`, `e`, five earlier entries give the
   signs `s₁, …, s₅` of `(a,b,c)`, `(a,d,e)`, `(a,b,d)`, `(a,c,e)`, `(a,b,e)`; `s₁ + s₂ + s₃ + s₄` is odd, and
   `S = s₁ + s₂ + s₅ + 1` modulo two.

An earlier entry gives the sign of a triple in any order of its vertices: an odd permutation changes the sign
(`prem`). The test accepts a hint if the faces of the hint are closed walks of face steps, every entry passes the
test of its kind, and two entries give opposite signs to one triple (`orientB`).

The fields of an entry: kind (3 bits), `A`, `B`, `C` (4 bits each), `S` (1 bit), and from the bit 16 on the data
of the reason. The hint: the two contradicting entries (9 bits each), `m` (9 bits), the number of the faces
(6 bits), then the faces in fields of 84 bits (the length in 4 bits and eight darts of 10 bits), then `L`.

The face-entry test checks
that the boundary makes a single circuit.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Census.PackedDisk (nthN)

/-- The vertex at which a dart of the cover begins. -/
noncomputable def lv (D : Nat) : Nat := Nat.div (Nat.mod D 288) 24

/-- The sheet of a dart of the cover. -/
noncomputable def ls (D : Nat) : Nat := Nat.div D 288

/-- The rotation, applied `k` times to the dart `i`. -/
noncomputable def nxtK (t k i : Nat) : Nat := Nat.rec (motive := fun _ => Nat) i (fun _ ih => nxt t ih) k

/-- Entry `i` of a list of lists, and the empty list beyond its end. -/
noncomputable def nthL (l : List (List Nat)) (i : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => List.nil)
    (fun x _ ih i => Nat.rec (motive := fun _ => List Nat) x (fun j _ => ih j) i) l i

/-- `0` for `j ≤ 2` and `1` otherwise: the change of the sign along a fan of more than two triangles. -/
noncomputable def fanBit (j : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 1 0 (Nat.ble j 2)

/-! ## Entries -/

/-- Entry `k` of the derivation `L`. -/
noncomputable def ent (L k : Nat) : Nat := fld L (Nat.mul 72 k) 72

/-- The first vertex of the triple of an entry. -/
noncomputable def eA (E : Nat) : Nat := fld E 3 4

/-- The second vertex of the triple of an entry. -/
noncomputable def eB (E : Nat) : Nat := fld E 7 4

/-- The third vertex of the triple of an entry. -/
noncomputable def eC (E : Nat) : Nat := fld E 11 4

/-- The sign of an entry: `0` for a positive and `1` for a negative determinant. -/
noncomputable def eS (E : Nat) : Nat := fld E 15 1

/-- Two triples agree. -/
noncomputable def eq3 (a b c x y z : Nat) : Bool := band (Nat.beq a x) (band (Nat.beq b y) (Nat.beq c z))

/-- The sign of the triple `(a, b, c)`, plus one, if the triple `(A, B, C)` has the sign `S`; `0` if `(a, b, c)`
is no permutation of `(A, B, C)`. -/
noncomputable def prem4 (A B C S a b c : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (Bool.rec (motive := fun _ => Nat) 0 (Nat.sub 2 S)
      (bor (eq3 a b c B A C) (bor (eq3 a b c A C B) (eq3 a b c C B A))))
    (Nat.add S 1)
    (bor (eq3 a b c A B C) (bor (eq3 a b c B C A) (eq3 a b c C A B)))

/-- The sign of the triple `(a, b, c)` according to the entry `E`, plus one; `0` if the entry is about another
triple. -/
noncomputable def prem (E a b c : Nat) : Nat := prem4 (eA E) (eB E) (eC E) (eS E) a b c

/-! ## The tests of the kinds -/

/-- This entry uses three places on one circuit of a face. Checking distinct darts here
also covers orientation entries in the Gram and stress certificates. -/
noncomputable def faceE2 (f : List Nat) (i j k E : Nat) : Bool :=
  band (decide f.Nodup) (band (Nat.ble (Nat.add i 1) j) (band (Nat.ble (Nat.add j 1) k) (band (Nat.ble (Nat.add k 1) (len f))
    (band (Nat.beq (eA E) (lv (nthN f i))) (band (Nat.beq (eB E) (lv (nthN f j)))
      (band (Nat.beq (eC E) (lv (nthN f k)))
        (Nat.beq (eS E) (Nat.mod (Nat.add (Nat.add (ls (nthN f i)) (ls (nthN f j))) (ls (nthN f k))) 2))))))))

/-- Kind 1. -/
noncomputable def faceE (fs : List (List Nat)) (E : Nat) : Bool :=
  faceE2 (nthL fs (fld E 16 6)) (fld E 22 4) (fld E 26 4) (fld E 30 4) E

/-- Kind 2, with the dart `da` and the numbers `p`, `q`, `r`. -/
noncomputable def circE2 (t da p q r E : Nat) : Bool :=
  band (dartB t da) (band (Nat.ble 1 p) (band (Nat.ble 1 q) (band (Nat.ble 1 r)
    (band (Nat.beq (Nat.add (Nat.add p q) r) (deg t (Nat.div da 24)))
      (band (Nat.beq (nxtK t (Nat.add (Nat.add p q) r) da) da)
        (band (Nat.beq (eA E) (hd da)) (band (Nat.beq (eB E) (hd (nxtK t p da)))
          (band (Nat.beq (eC E) (hd (nxtK t (Nat.add p q) da)))
            (Nat.beq (eS E)
              (Nat.mod (Nat.add (Nat.add da (nxtK t p da)) (nxtK t (Nat.add p q) da)) 2))))))))))

/-- Kind 2. -/
noncomputable def circE (nc : Bool) (t E : Nat) : Bool :=
  band nc (circE2 t (fld E 16 9) (fld E 25 3) (fld E 28 3) (fld E 31 3) E)

/-- Kind 3, with the dart `da`. -/
noncomputable def fiveE2 (t da E : Nat) : Bool :=
  band (dartB t da) (band (Nat.beq (deg t (Nat.div da 24)) 5)
    (band (Nat.beq (eA E) (Nat.div da 24)) (band (Nat.beq (eB E) (hd da))
      (band (Nat.beq (eC E) (hd (nxtK t 2 da)))
        (Nat.beq (eS E) (Nat.mod (Nat.add da (nxtK t 2 da)) 2))))))

/-- Kind 3. -/
noncomputable def fiveE (t E : Nat) : Bool := fiveE2 t (fld E 16 9) E

/-- The dart joining two spokes after switching the neighbors to have
positive inner product with their common center. -/
noncomputable def rimDart (p q : Nat) : Nat :=
  24 * hd p + 2 * hd q + (p + q) % 2

/-- Check the spokes, rim edges, and the two distinct intersections required
at each interior spoke of a fan. -/
noncomputable def fanEdgesB (t a j : Nat) : Bool :=
  band (allLt (j + 1) fun i =>
    let d := nxtK t i a
    band (dartB t d) (Nat.beq (d / 24) (a / 24)))
    (band (allLt j fun i => dartB t (rimDart (nxtK t i a) (nxtK t (i+1) a)))
      (allLt (j-1) fun i => bnot (Nat.beq (hd (nxtK t i a)) (hd (nxtK t (i+2) a)))))

/-- Kind 4 checks the fan directly on its signed graph edges. -/
noncomputable def fanE2 (t da j E : Nat) : Bool :=
  band (Nat.ble 1 j) (band (Nat.ble j 4) (band (fanEdgesB t da j)
    (band (Nat.beq (eA E) (da / 24))
      (band (Nat.beq (eB E) (hd da))
        (band (Nat.beq (eC E) (hd (nxtK t j da)))
          (Nat.beq (eS E) ((da + nxtK t j da + fanBit j) % 2)))))))

/-- Kind 4. -/
noncomputable def fanE (t E : Nat) : Bool :=
  fanE2 t (fld E 16 9) (fld E 25 3) E

/-- Kind 5, with the five signs, each plus one. -/
noncomputable def pluE3 (s1 s2 s3 s4 s5 S : Nat) : Bool :=
  band (Nat.ble 1 s1) (band (Nat.ble 1 s2) (band (Nat.ble 1 s3) (band (Nat.ble 1 s4) (band (Nat.ble 1 s5)
    (band (Nat.beq (Nat.mod (Nat.add (Nat.add s1 s2) (Nat.add s3 s4)) 2) 1)
      (Nat.beq S (Nat.mod (Nat.add (Nat.add s1 s2) s5) 2)))))))

/-- Kind 5, with the vertices and the places of the five earlier entries. -/
noncomputable def pluE2 (L k a b c d e j1 j2 j3 j4 j5 S : Nat) : Bool :=
  band (Nat.ble (Nat.add j1 1) k) (band (Nat.ble (Nat.add j2 1) k) (band (Nat.ble (Nat.add j3 1) k)
    (band (Nat.ble (Nat.add j4 1) k) (band (Nat.ble (Nat.add j5 1) k)
      (pluE3 (prem (ent L j1) a b c) (prem (ent L j2) a d e) (prem (ent L j3) a b d) (prem (ent L j4) a c e)
        (prem (ent L j5) a b e) S)))))

/-- Kind 5. -/
noncomputable def pluE (L k E : Nat) : Bool :=
  pluE2 L k (eA E) (fld E 16 4) (eB E) (eC E) (fld E 20 4) (fld E 24 9) (fld E 33 9) (fld E 42 9) (fld E 51 9)
    (fld E 60 9) (eS E)

/-- The test of the entry `E`, which is entry `k` of `L`. -/
noncomputable def entryGo (nc : Bool) (t : Nat) (fs : List (List Nat)) (L k E : Nat) : Bool :=
  bor (band (Nat.beq (fld E 0 3) 1) (faceE fs E))
    (bor (band (Nat.beq (fld E 0 3) 2) (circE nc t E))
      (bor (band (Nat.beq (fld E 0 3) 3) (fiveE t E))
        (bor (band (Nat.beq (fld E 0 3) 4) (fanE t E))
          (band (Nat.beq (fld E 0 3) 5) (pluE L k E)))))

/-- The test of entry `k` of `L`. -/
noncomputable def entryOk (nc : Bool) (t : Nat) (fs : List (List Nat)) (L k : Nat) : Bool :=
  entryGo nc t fs L k (ent L k)

/-! ## The test of a hint -/

/-- A face of a hint: the four lowest bits are the number of its darts, which follow in fields of ten bits. -/
noncomputable def faceOf8 (F : Nat) : List Nat := digits 10 (Nat.land F 15) (Nat.shiftRight F 4)

/-- The `nf` faces of a hint, in fields of 84 bits. -/
noncomputable def facesOf8 (nf x : Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) List.nil (fun F _ ih => List.cons (faceOf8 F) ih)
    (digits 84 nf x)

/-- The faces are closed walks, the `m` entries of `L` pass their tests, and the entries `j1` and `j2` give
opposite signs to the triple of the entry `j1`. -/
noncomputable def orientGo (nc : Bool) (t : Nat) (fs : List (List Nat)) (L m j1 j2 : Nat) : Bool :=
  band (allL fs (fun f => walkB t f (lastN f)))
    (band (allLt m (fun k => entryOk nc t fs L k))
      (band (Nat.ble (Nat.add j1 1) m) (band (Nat.ble (Nat.add j2 1) m)
        (Nat.beq (prem (ent L j2) (eA (ent L j1)) (eB (ent L j1)) (eC (ent L j1)))
          (Nat.sub 2 (eS (ent L j1)))))))

/-- The test of the orientations, with or without the neighbour circles. -/
noncomputable def orientB (nc : Bool) (t h : Nat) : Bool :=
  orientGo nc t (facesOf8 (fld h 27 6) (Nat.shiftRight h 33))
    (Nat.shiftRight h (Nat.add 33 (Nat.mul 84 (fld h 27 6)))) (fld h 18 9) (fld h 0 9) (fld h 9 9)

/-- The test of the orientations for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def orientChunk (nc : Bool) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => orientB nc (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
