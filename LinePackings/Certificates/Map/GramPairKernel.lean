module

public import LinePackings.Certificates.Map.GramVecKernel

/-!
# Trees with a subdivision of the ranges of further pairs: the test

The tests of `LinePackings.Certificates.Map.GramVecKernel` subdivide the range of the coherence `c`: a leaf is an interval of
`c` with one derivation. For some maps no derivation exists on an interval of `c`, however short, but one exists
on every part of the range of the inner product of one or several further pairs of vertices. The test of this
file admits such leaves. A *node* has a range of `c` and a state, and it is of one of three kinds.

* A *plain* node: the test `plain` of a plain node accepts it. For the trees with orientations this is a
  derivation from the state of the node that ends with a contradiction (`plainP`, `gramPB`), and
  `LinePackings.Certificates.Map.GramNearKernel` has a second one.
* A *group*: a pair `(p, q)` of vertices and sub-nodes, each with a range for the inner product of this pair,
  with the range of `c` of the group and with its state in which the pair has this range. The ranges of the
  sub-nodes cover the range of the pair in the state of the group: the first begins at most at its lower end,
  every further one begins at most where the one before it ends, and the last ends at least at its upper end.
* A *split*: sub-nodes with the state of the node, each with a range of `c` inside `[3/5, 3/4]`; these ranges
  cover the range of `c` of the node in the same way.

A leaf is a node whose state is the first state of its interval of `c`, in which every pair has the range
`[-chi, chi]`. Groups and splits are nested at most `GDEPTH` times, so that a leaf is a tree that subdivides
the range of `c` and the ranges of pairs in any order.

The header of a leaf or of a sub-node of a split: the two ends of its range of `c` (56 bits each), the number
of its entries or sub-nodes (10 bits), the number of the bits of its body (32 bits), and the kind (9 bits): `0`
for a plain node, `16 p + q + 1` for the pair of a group, `511` for a split. The header of a sub-node of a
group: its range (104 bits), the number of its entries or sub-nodes (10 bits), the number of the bits of its
body (32 bits), and the kind (9 bits). The test of a node gets its body alone, the bits after the header, so
that the numbers that a derivation shifts are those of one node.
-/

@[expose] public section

namespace LinePackings.Certificates.Map

/-- The number of the groups and splits that may be nested in a leaf. -/
def GDEPTH : Nat := 48

/-- The sub-nodes of a group for the pair with the slot `s` at the state `St`: `node` is the test of a sub-node,
and `gr` is the upper end that the ranges before have reached. The value is the last upper end plus one, or `0`
if a sub-node is not accepted. -/
noncomputable def vsubGo (node : Nat → Nat → Nat → Nat → Bool) (s St k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ gr => Nat.add gr 1)
    (fun _ ih X gr =>
      Bool.rec (motive := fun _ => Nat) 0
        (ih (Nat.shiftRight X (Nat.add 155 (fld X 114 32))) (rHi (fld X 0 104)))
        (band (Nat.ble (rLo (fld X 0 104)) gr)
          (node (upd2 St s (fld X 0 104)) (fld X 104 10) (fld X 146 9) (fld X 155 (fld X 114 32))))) k

/-- The sub-nodes of a split of the range of `c` at the state `St`: `node` is the test of a sub-node with its
range of `c`, and `reach` is the upper end that the ranges before have reached. The value is the last upper end
plus one, or `0` if a sub-node is not accepted. The range of a sub-node lies in `[3/5, 3/4]`. -/
noncomputable def vcsubGo (node : Nat → Nat → Nat → Nat → Nat → Nat → Bool) (St k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ reach => Nat.add reach 1)
    (fun _ ih X reach =>
      Bool.rec (motive := fun _ => Nat) 0
        (ih (Nat.shiftRight X (Nat.add 163 (fld X 122 32))) (fld X 56 56))
        (band (Nat.ble (fld X 0 56) reach)
          (band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 (fld X 0 56)))
            (band (Nat.ble (fld X 0 56) (fld X 56 56))
              (band (Nat.ble (Nat.mul 4 (fld X 56 56)) (Nat.mul 3 DN))
                (node (fld X 0 56) (fld X 56 56) St (fld X 112 10) (fld X 154 9)
                  (fld X 163 (fld X 122 32)))))))) k

/-- The test of a node with at most `d` nested groups and splits, with the range `[clo, chi]` of `c`, from the
state `St`, with `m` entries or sub-nodes in `X`: it is plain (`sp = 0`) and the test `plain` accepts it; or it
is a split (`sp = 511`) whose `m ≥ 1` sub-nodes are accepted and cover the range of `c`; or it is a group for
the pair `(p, q)` with `sp = 16 p + q + 1`, `p ≠ q`, both vertices of the map, whose `m ≥ 1` sub-nodes are
accepted and cover the range of the pair in `St`. -/
noncomputable def vnodeG (plain : Nat → Nat → Nat → Nat → Nat → Bool) (t : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun clo chi St m sp X => band (Nat.beq sp 0) (plain clo chi St m X))
    (fun _ ih clo chi St m sp X =>
      Bool.rec (motive := fun _ => Bool)
        (plain clo chi St m X)
        (Bool.rec (motive := fun _ => Bool)
          (band (Nat.ble (Nat.add (Nat.div (Nat.sub sp 1) 16) 1) (nv t))
            (band (Nat.ble (Nat.add (Nat.mod (Nat.sub sp 1) 16) 1) (nv t))
              (band (bnot (Nat.beq (Nat.div (Nat.sub sp 1) 16) (Nat.mod (Nat.sub sp 1) 16)))
                (band (Nat.ble 1 m)
                  (Nat.ble (Nat.add (rHi (slot St (Nat.div (Nat.sub sp 1) 16) (Nat.mod (Nat.sub sp 1) 16))) 1)
                    (vsubGo (ih clo chi) (Nat.sub sp 1) St m X
                      (rLo (slot St (Nat.div (Nat.sub sp 1) 16) (Nat.mod (Nat.sub sp 1) 16)))))))))
          (band (Nat.ble 1 m) (Nat.ble (Nat.add chi 1) (vcsubGo ih St m X clo)))
          (Nat.beq sp 511))
        (Nat.ble 1 sp))

/-- The test of a leaf: its range of `c` lies in `[3/5, 3/4]`, and it is a node that is accepted from the first
state of this range. The test `plain clo chi St m X` of a plain node gets the range of `c` of the node. -/
noncomputable def vleafG (plain : Nat → Nat → Nat → Nat → Nat → Bool) (t clo chi X m sp : Nat) : Bool :=
  band (Nat.ble (Nat.mul 3 DN) (Nat.mul 5 clo)) (band (Nat.ble clo chi)
    (band (Nat.ble (Nat.mul 4 chi) (Nat.mul 3 DN))
      (vnodeG plain t GDEPTH clo chi (ginit chi) m sp X)))

/-- The leaves, one after the other, as in `vleavesGo`. -/
noncomputable def vleavesG (plain : Nat → Nat → Nat → Nat → Nat → Bool) (t nl : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ reach => Nat.add reach 1)
    (fun _ ih X reach =>
      Bool.rec (motive := fun _ => Nat) 0
        (ih (Nat.shiftRight X (Nat.add 163 (fld X 122 32))) (fld X 56 56))
        (band (Nat.ble (fld X 0 56) reach)
          (vleafG plain t (fld X 0 56) (fld X 56 56) (fld X 163 (fld X 122 32)) (fld X 112 10)
            (fld X 154 9)))) nl

/-- The test of the leaves of a hint for the parameters `P`, as in `gramXGo`. The test of a plain node gets
the corners of the faces of the hint. -/
noncomputable def gramXGGo (plain : List (List Nat) → Nat → Nat → Nat → Nat → Nat → Bool) (P : GPar) (t : Nat)
    (fs : List (List Nat)) (nl X : Nat) : Bool :=
  band (allL fs (fun f => faceB t f)) (band (wfB t) (band (Nat.ble 1 nl) (band (Nat.ble 1 P.loD)
    (band (Nat.ble 1 P.hiD)
      (band (Nat.ble (Nat.mul (fld X 0 56) P.loD) (Nat.mul P.loN DN))
        (Nat.ble (Nat.add (Nat.mul P.hiN DN) P.hiD)
          (Nat.mul (vleavesG (plain (cornersAll fs)) t nl X (fld X 0 56)) P.hiD)))))))

/-- The test of the hint `h` of the leaves: the number of the faces (6 bits), the number of the leaves (8
bits), the faces, the leaves. -/
noncomputable def gramXGB (plain : List (List Nat) → Nat → Nat → Nat → Nat → Nat → Bool) (P : GPar) (t h : Nat) :
    Bool :=
  gramXGGo plain P t (facesOf8 (fld h 0 6) (fld h 14 (Nat.mul 84 (fld h 0 6)))) (fld h 6 8)
    (Nat.shiftRight h (Nat.add 14 (Nat.mul 84 (fld h 0 6))))

/-- The test of a hint with orientations, as `gramOGo`. The test of a plain node gets the derivation `L` of
orientations and the number `mo` of its entries. -/
noncomputable def gramOGGo (plain : Nat → Nat → List (List Nat) → Nat → Nat → Nat → Nat → Nat → Bool) (P : GPar)
    (t : Nat) (ofs : List (List Nat)) (mo L hv : Nat) : Bool :=
  band (allL ofs (fun f => walkB t f (lastN f)))
    (band (allLt mo (fun k => entryOk true t ofs L k)) (gramXGB (plain L mo) P t hv))

/-- The test of a hint with orientations whose leaves are nodes; the hint has the form of `gramOB`. The test
`plain L mo csl clo chi St m X` of a plain node is a parameter. -/
noncomputable def gramOG (plain : Nat → Nat → List (List Nat) → Nat → Nat → Nat → Nat → Nat → Bool) (P : GPar)
    (t h : Nat) : Bool :=
  gramOGGo plain P t (facesOf8 (fld h 0 6) (fld h 15 (Nat.mul 84 (fld h 0 6)))) (fld h 6 9)
    (fld h (Nat.add 15 (Nat.mul 84 (fld h 0 6))) (Nat.mul 72 (fld h 6 9)))
    (Nat.shiftRight h (Nat.add (Nat.add 15 (Nat.mul 84 (fld h 0 6))) (Nat.mul 72 (fld h 6 9))))

/-- The test of a plain node of the trees with orientations: a derivation that ends with a contradiction. -/
noncomputable def plainP (t L mo : Nat) (csl : List (List Nat)) (clo chi St m X : Nat) : Bool :=
  vfold true L mo t csl clo chi m X St

/-- The test of the Gram tree of a map with the signs of determinants and with groups of sub-nodes. -/
noncomputable def gramPB (P : GPar) (t h : Nat) : Bool := gramOG (plainP t) P t h

/-- The test of `gramPB` for the maps with the indices `is` of a table, with their hints `hs`. -/
noncomputable def gramPChunk (P : GPar) (tab is hs : List Nat) : Bool :=
  all2 (fun i h => gramPB P (LinePackings.Census.PackedDisk.entry tab i) h) is hs

end LinePackings.Certificates.Map
