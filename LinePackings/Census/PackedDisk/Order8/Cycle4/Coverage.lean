module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order8
public import LinePackings.Census.PackedDisk.Order8.Cycle4.Block0000
public import LinePackings.Census.PackedDisk.Order8.Cycle4.Block0001

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order8.Cycle4

theorem a0 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g0 ⟨trivial, trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g1 ⟨trivial, a0, trivial⟩

theorem a2 : GoodAt (mkPar 8 4) tab8 [0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g2 ⟨trivial, trivial, trivial, trivial⟩

theorem a3 : GoodAt (mkPar 8 4) tab8 [1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g3 ⟨trivial, a2, trivial⟩

theorem a4 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g4 ⟨a3, a1, trivial⟩

theorem a5 : GoodAt (mkPar 8 4) tab8 [0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g5 ⟨a4, trivial⟩

theorem a6 : GoodAt (mkPar 8 4) tab8 [0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g6 ⟨a5, trivial⟩

theorem a7 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g7 ⟨trivial, trivial, trivial⟩

theorem a8 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g8 ⟨a7, trivial⟩

theorem a9 : GoodAt (mkPar 8 4) tab8 [0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g9 ⟨trivial, a8, trivial⟩

theorem a10 : GoodAt (mkPar 8 4) tab8 [0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g10 ⟨trivial, trivial, trivial⟩

theorem a11 : GoodAt (mkPar 8 4) tab8 [3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g11 ⟨trivial, a10, trivial⟩

theorem a12 : GoodAt (mkPar 8 4) tab8 [4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g12 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13 : GoodAt (mkPar 8 4) tab8 [1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0000.g13 ⟨a12, a11, trivial, trivial, trivial, trivial⟩

theorem a14 : GoodAt (mkPar 8 4) tab8 [0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g14 ⟨a13, a9, trivial⟩

theorem a15 : GoodAt (mkPar 8 4) tab8 [0, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g15 ⟨trivial, trivial, trivial, trivial⟩

theorem a16 : GoodAt (mkPar 8 4) tab8 [0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g16 ⟨trivial, trivial, trivial, trivial⟩

theorem a17 : GoodAt (mkPar 8 4) tab8 [0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g17 ⟨trivial, a16, trivial⟩

theorem a18 : GoodAt (mkPar 8 4) tab8 [2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g18 ⟨trivial, a17, trivial⟩

theorem a19 : GoodAt (mkPar 8 4) tab8 [0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g19 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20 : GoodAt (mkPar 8 4) tab8 [0, 2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g20 ⟨trivial, trivial, trivial, trivial⟩

theorem a21 : GoodAt (mkPar 8 4) tab8 [2, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g21 ⟨trivial, a20, trivial⟩

theorem a22 : GoodAt (mkPar 8 4) tab8 [3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0000.g22 ⟨trivial, a21, trivial, a19, trivial⟩

theorem a23 : GoodAt (mkPar 8 4) tab8 [2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0000.g23 ⟨a22, a18, trivial, a15, trivial⟩

theorem a24 : GoodAt (mkPar 8 4) tab8 [1, 0] :=
  good_split _ _ 300 _ 3 2 Block0000.g24 ⟨a23, trivial, a14, trivial⟩

theorem a25 : GoodAt (mkPar 8 4) tab8 [0] :=
  good_split _ _ 300 _ 2 0 Block0000.g25 ⟨a24, a6, trivial⟩

theorem a26 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0000.g26 ⟨trivial, trivial, trivial, trivial⟩

theorem a27 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0000.g27 ⟨a26, trivial⟩

theorem a28 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0000.g28 ⟨a27, trivial⟩

theorem a29 : GoodAt (mkPar 8 4) tab8 [3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0000.g29 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30 : GoodAt (mkPar 8 4) tab8 [1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0000.g30 ⟨a29, trivial, trivial, trivial, trivial⟩

theorem a31 : GoodAt (mkPar 8 4) tab8 [0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0000.g31 ⟨a30, a28, trivial⟩

theorem a32 : GoodAt (mkPar 8 4) tab8 [0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g32 ⟨trivial, trivial, trivial⟩

theorem a33 : GoodAt (mkPar 8 4) tab8 [1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0000.g33 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34 : GoodAt (mkPar 8 4) tab8 [0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0000.g34 ⟨a33, a32, trivial⟩

theorem a35 : GoodAt (mkPar 8 4) tab8 [1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0000.g35 ⟨trivial, a34, trivial⟩

theorem a36 : GoodAt (mkPar 8 4) tab8 [0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0000.g36 ⟨trivial, trivial, trivial, trivial⟩

theorem a37 : GoodAt (mkPar 8 4) tab8 [0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0000.g37 ⟨trivial, trivial, trivial, trivial⟩

theorem a38 : GoodAt (mkPar 8 4) tab8 [4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0000.g38 ⟨trivial, a37, trivial⟩

theorem a39 : GoodAt (mkPar 8 4) tab8 [5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0000.g39 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40 : GoodAt (mkPar 8 4) tab8 [2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0001.g40 ⟨a39, a38, trivial, trivial, trivial, a36, trivial⟩

theorem a41 : GoodAt (mkPar 8 4) tab8 [0, 1] :=
  good_split _ _ 300 _ 3 0 Block0001.g41 ⟨a40, a35, a31, trivial⟩

theorem a42 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g42 ⟨trivial, trivial, trivial⟩

theorem a43 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0001.g43 ⟨a42, trivial⟩

theorem a44 : GoodAt (mkPar 8 4) tab8 [0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g44 ⟨trivial, a43, trivial⟩

theorem a45 : GoodAt (mkPar 8 4) tab8 [0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g45 ⟨trivial, trivial, trivial⟩

theorem a46 : GoodAt (mkPar 8 4) tab8 [3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g46 ⟨trivial, a45, trivial⟩

theorem a47 : GoodAt (mkPar 8 4) tab8 [4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0001.g47 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48 : GoodAt (mkPar 8 4) tab8 [1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0001.g48 ⟨a47, a46, trivial, trivial, trivial, trivial⟩

theorem a49 : GoodAt (mkPar 8 4) tab8 [0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0001.g49 ⟨a48, a44, trivial⟩

theorem a50 : GoodAt (mkPar 8 4) tab8 [3, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g50 ⟨trivial, a49, trivial⟩

theorem a51 : GoodAt (mkPar 8 4) tab8 [0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g51 ⟨trivial, trivial, trivial⟩

theorem a52 : GoodAt (mkPar 8 4) tab8 [1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g52 ⟨trivial, a51, trivial⟩

theorem a53 : GoodAt (mkPar 8 4) tab8 [2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0001.g53 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54 : GoodAt (mkPar 8 4) tab8 [0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0001.g54 ⟨a53, a52, trivial, trivial⟩

theorem a55 : GoodAt (mkPar 8 4) tab8 [0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0001.g55 ⟨trivial, trivial, trivial, trivial⟩

theorem a56 : GoodAt (mkPar 8 4) tab8 [2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g56 ⟨trivial, a55, trivial⟩

theorem a57 : GoodAt (mkPar 8 4) tab8 [3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0001.g57 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58 : GoodAt (mkPar 8 4) tab8 [0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0001.g58 ⟨a57, a56, trivial, a54, trivial⟩

theorem a59 : GoodAt (mkPar 8 4) tab8 [0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0001.g59 ⟨trivial, trivial, trivial, trivial⟩

theorem a60 : GoodAt (mkPar 8 4) tab8 [0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g60 ⟨trivial, a59, trivial⟩

theorem a61 : GoodAt (mkPar 8 4) tab8 [0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g61 ⟨trivial, a60, trivial⟩

theorem a62 : GoodAt (mkPar 8 4) tab8 [3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g62 ⟨trivial, a61, trivial⟩

theorem a63 : GoodAt (mkPar 8 4) tab8 [0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0001.g63 ⟨trivial, trivial, trivial, trivial⟩

theorem a64 : GoodAt (mkPar 8 4) tab8 [4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g64 ⟨trivial, a63, trivial⟩

theorem a65 : GoodAt (mkPar 8 4) tab8 [0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0001.g65 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66 : GoodAt (mkPar 8 4) tab8 [0, 0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0001.g66 ⟨trivial, trivial, trivial, trivial⟩

theorem a67 : GoodAt (mkPar 8 4) tab8 [0, 3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g67 ⟨trivial, a66, trivial⟩

theorem a68 : GoodAt (mkPar 8 4) tab8 [3, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g68 ⟨trivial, a67, trivial⟩

theorem a69 : GoodAt (mkPar 8 4) tab8 [0, 4, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g69 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70 : GoodAt (mkPar 8 4) tab8 [4, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g70 ⟨trivial, a69, trivial⟩

theorem a71 : GoodAt (mkPar 8 4) tab8 [5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0001.g71 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72 : GoodAt (mkPar 8 4) tab8 [5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0001.g72 ⟨a71, a70, a68, trivial, trivial, a65, trivial⟩

theorem a73 : GoodAt (mkPar 8 4) tab8 [4, 1] :=
  good_split _ _ 300 _ 6 6 Block0001.g73 ⟨a72, a64, a62, trivial, trivial, a58, trivial⟩

theorem a74 : GoodAt (mkPar 8 4) tab8 [1] :=
  good_split _ _ 300 _ 5 6 Block0001.g74 ⟨a73, a50, trivial, trivial, a41, trivial⟩

theorem a75 : GoodAt (mkPar 8 4) tab8 [] :=
  good_split _ _ 300 _ 2 0 Block0001.g75 ⟨a74, a25, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 8 4) tab8 (root (mkPar 8 4)) :=
  good_root _ _ a75

end LinePackings.Census.PackedDisk.Order8.Cycle4
