module

public import LinePackings.Certificates.Map.Statement
public import LinePackings.Certificates.Map.OrientKernel

/-!
# The rule of the orientations: the statement

For a map `t` and the option `nc` for neighbour-circle constraints,
`OC nc t a b c s` says that the map prescribes the determinant sign
`(-1)^s` for the vertices `a`, `b`, `c`. The relation `Der nc t a b c s`
allows deductions by permutations of the triple and the three-term Plücker
relation. The predicate `Conflict nc t` says that both signs follow for one triple.

`LinePackings.Certificates.Map.OrientSound` derives `Conflict` from the test of the kernel, and `LinePackings.Certificates.Map.OrientReal`
proves that no vectors of `ℝ³` realize the constraints of a map with a conflict.

The orientation arguments in `LinePackings.Certificates.Geometry` derive
these constraints from the faces and vertex neighbourhoods of a packing.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

open LinePackings.Census.PackedDisk (nthN)

/-- A fan consists of spokes at one center, contact edges between successive
signed neighbors, and distinct neighbors on either side of each interior spoke. -/
structure ContactFan (t a j : Nat) : Prop where
  spoke : ∀ i ≤ j, Dart t (nxtK t i a) ∧ nxtK t i a / 24 = a / 24
  rim : ∀ i < j, Dart t (rimDart (nxtK t i a) (nxtK t (i+1) a))
  distinct : ∀ i, i+2 ≤ j → hd (nxtK t i a) ≠ hd (nxtK t (i+2) a)

/-- The constraints of a map: the determinant of the vertices `a`, `b`, `c` has the sign `(-1)^s`. -/
inductive OC (nc : Bool) (t : Nat) : Nat → Nat → Nat → Nat → Prop where
  /-- Three vertices in boundary order on a single circuit of a face of the cover. -/
  | face (f : List Nat) (i j k : Nat) (hf : WalkFrom t (lastN f) f) (hsimple : f.Nodup)
      (hij : i < j) (hjk : j < k)
      (hk : k < f.length) :
      OC nc t (lv (nthN f i)) (lv (nthN f j)) (lv (nthN f k))
        ((ls (nthN f i) + ls (nthN f j) + ls (nthN f k)) % 2)
  /-- Three neighbours of a vertex in the order of its rotation, with the option `nc`: the ends of the darts
  `da`, `nxt^p da` and `nxt^(p+q) da`, where `p + q + r` is the degree and the rotation returns to `da` after so
  many steps; the sign is the sum of the signs of the three edges. -/
  | circle (da p q r : Nat) (hn : nc = true) (hda : Dart t da) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
      (hdeg : p + q + r = deg t (da / 24)) (hc : nxtK t (p + q + r) da = da) :
      OC nc t (hd da) (hd (nxtK t p da)) (hd (nxtK t (p + q) da))
        ((da + nxtK t p da + nxtK t (p + q) da) % 2)
  /-- A vertex of degree five with the ends of a dart and of the second dart after it; the sign is the sum of
  the signs of the two edges. -/
  | five (da : Nat) (hda : Dart t da) (hdeg : deg t (da / 24) = 5) :
      OC nc t (da / 24) (hd da) (hd (nxtK t 2 da)) ((da + nxtK t 2 da) % 2)
  /-- Successive positive contact triangles form a fan. After two steps,
  the determinant with the first spoke changes sign. -/
  | fan (da j : Nat) (hj : 1 ≤ j) (hfour : j ≤ 4) (hfan : ContactFan t da j) :
      OC nc t (da / 24) (hd da) (hd (nxtK t j da)) ((da + nxtK t j da + fanBit j) % 2)

/-- The signs that follow from the constraints of a map: by a cyclic rotation of the triple, by an exchange of
two of its vertices, which changes the sign, and by the Plücker relation
`[abc][ade] - [abd][ace] + [abe][acd] = 0`, in which the first two terms have the same sign if
`s₁ + s₂ + s₃ + s₄` is odd. -/
inductive Der (nc : Bool) (t : Nat) : Nat → Nat → Nat → Nat → Prop where
  | init {a b c s : Nat} (h : OC nc t a b c s) : Der nc t a b c s
  | rot {a b c s : Nat} (h : Der nc t a b c s) : Der nc t b c a s
  | swap {a b c s : Nat} (h : Der nc t a b c s) : Der nc t b a c (1 - s)
  | plucker {a b c d e s1 s2 s3 s4 s5 : Nat} (h1 : Der nc t a b c s1) (h2 : Der nc t a d e s2)
      (h3 : Der nc t a b d s3) (h4 : Der nc t a c e s4) (h5 : Der nc t a b e s5)
      (hs : (s1 + s2 + s3 + s4) % 2 = 1) : Der nc t a c d ((s1 + s2 + s5 + 1) % 2)

/-- A triple gets both signs. -/
def Conflict (nc : Bool) (t : Nat) : Prop := ∃ a b c, Der nc t a b c 0 ∧ Der nc t a b c 1

end LinePackings.Certificates.Map
