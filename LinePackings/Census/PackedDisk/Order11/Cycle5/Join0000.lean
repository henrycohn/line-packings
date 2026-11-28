module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0000
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0001
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0002
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a0 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g0 ⟨trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g1 ⟨trivial, a0, trivial⟩

theorem a2 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g2 ⟨trivial, a1, trivial⟩

theorem a3 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g3 ⟨trivial, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g4 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0000.g5 ⟨a4, trivial, a3, trivial⟩

theorem a6 : GoodAt (mkPar 11 5) tab11 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g6 ⟨trivial, trivial, trivial⟩

theorem a7 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g7 ⟨trivial, trivial, trivial⟩

theorem a8 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g8 ⟨trivial, a7, trivial⟩

theorem a9 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g9 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0000.g10 ⟨trivial, trivial, trivial, trivial, trivial, a9, trivial⟩

theorem a11 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0000.g11 ⟨a10, a8, a6, trivial, trivial, a5, trivial⟩

theorem a12 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g12 ⟨a11, a2, trivial, trivial⟩

theorem a13 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g13 ⟨trivial, a12, trivial⟩

theorem a14 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g14 ⟨trivial, trivial, trivial, trivial⟩

theorem a15 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g15 ⟨a14, a13, trivial⟩

theorem a16 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g16 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g17 ⟨trivial, a16, trivial⟩

theorem a18 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g18 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g19 ⟨trivial, a18, trivial⟩

theorem a20 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0000.g20 ⟨trivial, trivial, a19, trivial⟩

theorem a21 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g21 ⟨trivial, trivial, trivial, trivial⟩

theorem a22 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g22 ⟨trivial, a21, trivial⟩

theorem a23 : GoodAt (mkPar 11 5) tab11 [7, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0000.g23 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0000.g24 ⟨a23, a22, trivial, trivial, trivial, trivial, trivial, a20, trivial⟩

theorem a25 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0000.g25 ⟨a24, trivial, a17, trivial, trivial⟩

theorem a26 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g26 ⟨trivial, trivial, trivial⟩

theorem a27 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g27 ⟨trivial, a26, trivial⟩

theorem a28 : GoodAt (mkPar 11 5) tab11 [3, 0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g28 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0000.g29 ⟨a28, a27, trivial, trivial, trivial⟩

theorem a30 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g30 ⟨trivial, a29, trivial⟩

theorem a31 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g31 ⟨trivial, a30, trivial⟩

theorem a32 : GoodAt (mkPar 11 5) tab11 [1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g32 ⟨trivial, trivial, trivial, trivial⟩

theorem a33 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g33 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g34 ⟨a33, a32, trivial, trivial⟩

theorem a35 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g35 ⟨trivial, a34, trivial⟩

theorem a36 : GoodAt (mkPar 11 5) tab11 [0, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g36 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37 : GoodAt (mkPar 11 5) tab11 [5, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g37 ⟨trivial, trivial, trivial⟩

theorem a38 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g38 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39 : GoodAt (mkPar 11 5) tab11 [6, 6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g39 ⟨trivial, a38, trivial⟩

theorem a40 : GoodAt (mkPar 11 5) tab11 [6, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 158 Block0001.g40 ⟨trivial, a39, a37, trivial, trivial, trivial, trivial, a36, trivial⟩

theorem a41 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0001.g41 ⟨a40, a35, a31, trivial, trivial, trivial, a25, trivial⟩

theorem a42 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0001.g42 ⟨a41, a15, trivial, trivial⟩

theorem a43 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g43 ⟨trivial, trivial, trivial, trivial⟩

theorem a44 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g44 ⟨trivial, a43, trivial⟩

theorem a45 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g45 ⟨a44, a42, trivial⟩

theorem a46 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g46 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0001.g47 ⟨trivial, trivial, a46, trivial⟩

theorem a48 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g48 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g49 ⟨trivial, trivial, trivial, trivial⟩

theorem a50 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 238 Block0001.g50 ⟨trivial, trivial, trivial, a49, trivial, trivial, trivial, a48, trivial⟩

theorem a51 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0001.g51 ⟨a50, a47, trivial, trivial⟩

theorem a52 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g52 ⟨trivial, trivial, trivial, trivial⟩

theorem a53 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0001.g53 ⟨trivial, trivial, trivial⟩

theorem a54 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g54 ⟨trivial, trivial, trivial, trivial⟩

theorem a55 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0001.g55 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a54, trivial⟩

theorem a56 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0001.g56 ⟨a55, a53, trivial, trivial⟩

theorem a57 : GoodAt (mkPar 11 5) tab11 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g57 ⟨trivial, a56, trivial⟩

theorem a58 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g58 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g59 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g60 ⟨trivial, a59, trivial⟩

theorem a61 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0001.g61 ⟨trivial, a60, trivial, trivial, trivial, trivial, trivial, a58, trivial⟩

theorem a62 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0001.g62 ⟨a61, a57, a52, trivial, trivial⟩

theorem a63 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g63 ⟨trivial, a62, trivial⟩

theorem a64 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g64 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g65 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66 : GoodAt (mkPar 11 5) tab11 [5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g66 ⟨trivial, a65, trivial⟩

theorem a67 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0001.g67 ⟨trivial, a66, trivial, trivial, trivial, trivial, a64, trivial⟩

theorem a68 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0001.g68 ⟨a67, a63, trivial, trivial, trivial, a51, trivial⟩

theorem a69 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0001.g69 ⟨a68, a45, trivial, trivial⟩

theorem a70 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g70 ⟨trivial, trivial, trivial, trivial⟩

theorem a71 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g71 ⟨trivial, a70, trivial⟩

theorem a72 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0001.g72 ⟨trivial, a71, trivial, trivial⟩

theorem a73 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g73 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g74 ⟨trivial, a73, trivial⟩

theorem a75 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g75 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76 : GoodAt (mkPar 11 5) tab11 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0001.g76 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a75, trivial⟩

theorem a77 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0001.g77 ⟨a76, a74, trivial, trivial⟩

theorem a78 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g78 ⟨trivial, a77, trivial⟩

theorem a79 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g79 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a80 : GoodAt (mkPar 11 5) tab11 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g80 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81 : GoodAt (mkPar 11 5) tab11 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g81 ⟨trivial, a80, trivial⟩

theorem a82 : GoodAt (mkPar 11 5) tab11 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0002.g82 ⟨trivial, a81, trivial, trivial, trivial, trivial, trivial, a79, trivial⟩

theorem a83 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0002.g83 ⟨a82, a78, a72, trivial, trivial⟩

theorem a84 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0002.g84 ⟨trivial, trivial, trivial, trivial⟩

theorem a85 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g85 ⟨trivial, a84, trivial⟩

theorem a86 : GoodAt (mkPar 11 5) tab11 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0002.g86 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0002.g87 ⟨a86, trivial, a85, trivial, trivial⟩

theorem a88 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g88 ⟨trivial, a87, trivial⟩

theorem a89 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0002.g89 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g90 ⟨trivial, a89, trivial⟩

theorem a91 : GoodAt (mkPar 11 5) tab11 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0002.g91 ⟨trivial, a90, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0002.g92 ⟨a91, a88, trivial, trivial, trivial⟩

theorem a93 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g93 ⟨trivial, a92, trivial⟩

theorem a94 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g94 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95 : GoodAt (mkPar 11 5) tab11 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g95 ⟨trivial, a94, trivial⟩

theorem a96 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0002.g96 ⟨trivial, a95, trivial, trivial, trivial, trivial⟩

theorem a97 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0002.g97 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98 : GoodAt (mkPar 11 5) tab11 [3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g98 ⟨trivial, a97, trivial⟩

theorem a99 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0002.g99 ⟨trivial, a98, trivial, trivial, trivial, trivial⟩

theorem a100 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g100 ⟨trivial, a99, trivial⟩

theorem a101 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0002.g101 ⟨trivial, a100, trivial, trivial, trivial, trivial, a96, trivial⟩

theorem a102 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0002.g102 ⟨a101, a93, trivial, trivial, a83, trivial⟩

theorem a103 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0002.g103 ⟨a102, a69, trivial⟩

theorem a104 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0002.g104 ⟨a103, trivial⟩

theorem a105 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0002.g105 ⟨a104, trivial⟩

theorem a106 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0002.g106 ⟨a105, trivial⟩

theorem a107 : GoodAt (mkPar 11 5) tab11 [0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0002.g107 ⟨a106, trivial⟩

theorem a108 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0002.g108 ⟨trivial, trivial, trivial, trivial⟩

theorem a109 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0002.g109 ⟨trivial, trivial, trivial, trivial⟩

theorem a110 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g110 ⟨trivial, a109, trivial⟩

theorem a111 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g111 ⟨trivial, a110, trivial⟩

theorem a112 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0002.g112 ⟨trivial, trivial, trivial, trivial⟩

theorem a113 : GoodAt (mkPar 11 5) tab11 [6, 5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g113 ⟨trivial, a112, trivial⟩

theorem a114 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 191 Block0002.g114 ⟨trivial, a113, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a115 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0002.g115 ⟨a114, a111, trivial, trivial, trivial, a108, trivial⟩

theorem a116 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0002.g116 ⟨a115, trivial, trivial⟩

theorem a117 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g117 ⟨trivial, a116, trivial⟩

theorem a118 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g118 ⟨trivial, trivial, trivial⟩

theorem a119 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a120 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g120 ⟨a119, trivial, trivial⟩

theorem a121 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g121 ⟨trivial, a120, trivial⟩

theorem a122 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g122 ⟨trivial, a121, trivial⟩

theorem a123 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0003.g123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a124 : GoodAt (mkPar 11 5) tab11 [0, 3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0003.g124 ⟨a123, a122, trivial, trivial⟩

theorem a125 : GoodAt (mkPar 11 5) tab11 [3, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g125 ⟨trivial, a124, trivial⟩

theorem a126 : GoodAt (mkPar 11 5) tab11 [0, 3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a127 : GoodAt (mkPar 11 5) tab11 [3, 4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0003.g127 ⟨a126, trivial⟩

theorem a128 : GoodAt (mkPar 11 5) tab11 [4, 2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0003.g128 ⟨trivial, a127, trivial, trivial, trivial, trivial⟩

theorem a129 : GoodAt (mkPar 11 5) tab11 [2, 1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0003.g129 ⟨a128, a125, trivial, trivial, a118, trivial⟩

theorem a130 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0003.g130 ⟨a129, a117, trivial, trivial⟩

theorem a131 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g131 ⟨a130, trivial, trivial⟩

theorem a132 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a133 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g133 ⟨a132, trivial, trivial⟩

theorem a134 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g134 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a135 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g135 ⟨trivial, a134, trivial⟩

theorem a136 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0003.g136 ⟨trivial, a135, trivial, trivial, trivial, trivial⟩

theorem a137 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0003.g137 ⟨a136, trivial, trivial, a133, trivial⟩

theorem a138 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0003.g138 ⟨a137, a131, trivial⟩

theorem a139 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a140 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g140 ⟨a139, trivial, trivial⟩

theorem a141 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a142 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g142 ⟨a141, trivial, trivial⟩

theorem a143 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g143 ⟨trivial, a142, trivial⟩

theorem a144 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0003.g144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a145 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0003.g145 ⟨a144, a143, trivial, trivial, trivial, a140, trivial⟩

theorem a146 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g146 ⟨a145, trivial, trivial⟩

theorem a147 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g147 ⟨trivial, trivial, trivial⟩

theorem a148 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a149 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0003.g149 ⟨a148, a147, a146, trivial⟩

theorem a150 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g150 ⟨trivial, trivial, trivial⟩

theorem a151 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0003.g151 ⟨trivial, trivial, a150, trivial⟩

theorem a152 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g152 ⟨trivial, trivial, trivial⟩

theorem a153 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g153 ⟨trivial, a152, trivial⟩

theorem a154 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g154 ⟨trivial, trivial, trivial⟩

theorem a155 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g155 ⟨trivial, a154, trivial⟩

theorem a156 : GoodAt (mkPar 11 5) tab11 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0003.g156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a157 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0003.g157 ⟨a156, a155, a153, trivial, trivial, a151, trivial⟩

theorem a158 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g158 ⟨a157, trivial, trivial⟩

theorem a159 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g159 ⟨trivial, a158, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
