module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0000
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0001
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0002
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a0 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g0 ⟨trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g1 ⟨trivial, a0, trivial⟩

theorem a2 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g2 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g3 ⟨a2, a1, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g4 ⟨trivial, a3, trivial⟩

theorem a5 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g5 ⟨a4, trivial⟩

theorem a6 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g6 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g7 ⟨a6, trivial, trivial⟩

theorem a8 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g8 ⟨trivial, a7, trivial⟩

theorem a9 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g9 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g10 ⟨a9, a8, trivial, trivial⟩

theorem a11 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g11 ⟨trivial, a10, trivial⟩

theorem a12 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g12 ⟨trivial, trivial, trivial, trivial⟩

theorem a13 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g13 ⟨a12, a11, trivial⟩

theorem a14 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g14 ⟨a13, a5, trivial⟩

theorem a15 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g15 ⟨trivial, trivial, trivial⟩

theorem a16 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g16 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g17 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0000.g18 ⟨trivial, trivial, trivial, a17, trivial⟩

theorem a19 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g19 ⟨a18, a16, trivial⟩

theorem a20 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g20 ⟨trivial, trivial, trivial, trivial⟩

theorem a21 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g21 ⟨trivial, a20, trivial⟩

theorem a22 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g22 ⟨trivial, trivial, trivial, trivial⟩

theorem a23 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g23 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0000.g24 ⟨a23, trivial, trivial, a22, trivial⟩

theorem a25 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0000.g25 ⟨a24, a21, trivial, a19, trivial⟩

theorem a26 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g26 ⟨a25, a15, trivial, trivial⟩

theorem a27 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g27 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g28 ⟨a27, trivial, trivial, trivial⟩

theorem a29 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g29 ⟨trivial, a28, trivial⟩

theorem a30 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g30 ⟨trivial, trivial, trivial⟩

theorem a31 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g31 ⟨trivial, a30, trivial⟩

theorem a32 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g32 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0000.g33 ⟨a32, a31, trivial, trivial, trivial, trivial⟩

theorem a34 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g34 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g35 ⟨trivial, a34, trivial⟩

theorem a36 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g36 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0000.g37 ⟨trivial, trivial, trivial, trivial, a36, trivial⟩

theorem a38 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0000.g38 ⟨a37, a35, trivial, trivial, a33, trivial⟩

theorem a39 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g39 ⟨a38, a29, trivial, trivial⟩

theorem a40 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g40 ⟨a39, a26, trivial⟩

theorem a41 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g41 ⟨trivial, trivial, trivial, trivial⟩

theorem a42 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g42 ⟨trivial, a41, trivial⟩

theorem a43 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g43 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0001.g44 ⟨a43, a42, trivial, trivial, trivial, trivial⟩

theorem a45 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0001.g45 ⟨a44, trivial, trivial, trivial⟩

theorem a46 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0001.g46 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0001.g47 ⟨a46, trivial, trivial, trivial⟩

theorem a48 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0001.g48 ⟨trivial, trivial, trivial⟩

theorem a49 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g49 ⟨trivial, a48, trivial⟩

theorem a50 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0001.g50 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0001.g51 ⟨a50, a49, trivial, trivial, trivial⟩

theorem a52 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g52 ⟨trivial, a51, trivial⟩

theorem a53 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g53 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g54 ⟨trivial, a53, trivial⟩

theorem a55 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0001.g55 ⟨trivial, a54, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0001.g56 ⟨a55, a52, trivial, trivial, a47, trivial⟩

theorem a57 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g57 ⟨a56, a45, trivial⟩

theorem a58 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g58 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0001.g59 ⟨a58, trivial, trivial, trivial, trivial⟩

theorem a60 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0001.g60 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0001.g61 ⟨a60, trivial, trivial, trivial, trivial⟩

theorem a62 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g62 ⟨trivial, a61, trivial⟩

theorem a63 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g63 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0001.g64 ⟨a63, a62, a59, trivial⟩

theorem a65 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g65 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0001.g66 ⟨a65, trivial, trivial, trivial, trivial⟩

theorem a67 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g67 ⟨trivial, a66, trivial⟩

theorem a68 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g68 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0001.g69 ⟨a68, a67, trivial, trivial, trivial⟩

theorem a70 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g70 ⟨trivial, a69, trivial⟩

theorem a71 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g71 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g72 ⟨trivial, a71, trivial⟩

theorem a73 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0001.g73 ⟨trivial, a72, trivial, trivial, trivial⟩

theorem a74 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g74 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g75 ⟨trivial, a74, trivial⟩

theorem a76 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0001.g76 ⟨trivial, a75, trivial, trivial, trivial, a73, trivial⟩

theorem a77 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0001.g77 ⟨a76, a70, trivial, trivial, trivial, a64, trivial⟩

theorem a78 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0001.g78 ⟨a77, trivial, a57, trivial⟩

theorem a79 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g79 ⟨a78, a40, trivial⟩

theorem a80 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g80 ⟨trivial, trivial, trivial⟩

theorem a81 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0002.g81 ⟨trivial, trivial, trivial, trivial⟩

theorem a82 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0002.g82 ⟨a81, a80, trivial⟩

theorem a83 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g83 ⟨trivial, a82, trivial⟩

theorem a84 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0002.g84 ⟨a83, a79, trivial⟩

theorem a85 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g85 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g86 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0002.g87 ⟨trivial, trivial, trivial, trivial, a86, trivial⟩

theorem a88 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0002.g88 ⟨a87, trivial, trivial, trivial⟩

theorem a89 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g89 ⟨trivial, a88, trivial⟩

theorem a90 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g90 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g91 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g92 ⟨trivial, a91, trivial⟩

theorem a93 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0002.g93 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0002.g94 ⟨a93, a92, trivial, a90, trivial⟩

theorem a95 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g95 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0002.g96 ⟨a95, trivial, trivial, trivial, trivial⟩

theorem a97 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g97 ⟨trivial, a96, trivial⟩

theorem a98 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0002.g98 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0002.g99 ⟨trivial, trivial, trivial, trivial, trivial, a98, trivial⟩

theorem a100 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0002.g100 ⟨a99, a97, trivial, trivial, trivial, a94, trivial⟩

theorem a101 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0002.g101 ⟨a100, a89, a85, trivial, trivial⟩

theorem a102 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0002.g102 ⟨trivial, trivial, trivial, trivial⟩

theorem a103 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g103 ⟨trivial, a102, trivial⟩

theorem a104 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0002.g104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a105 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0002.g105 ⟨a104, a103, trivial, trivial, trivial⟩

theorem a106 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g106 ⟨trivial, a105, trivial⟩

theorem a107 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g107 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a108 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g108 ⟨trivial, a107, trivial⟩

theorem a109 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0002.g109 ⟨trivial, a108, trivial, trivial, trivial, trivial, trivial⟩

theorem a110 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a111 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g111 ⟨trivial, a110, trivial⟩

theorem a112 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0002.g112 ⟨trivial, a111, trivial, trivial, trivial, trivial, a109, trivial⟩

theorem a113 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0002.g113 ⟨a112, a106, trivial, trivial, trivial⟩

theorem a114 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0002.g114 ⟨a113, a101, trivial⟩

theorem a115 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0002.g115 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a116 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a117 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g117 ⟨trivial, a116, trivial⟩

theorem a118 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0002.g118 ⟨trivial, a117, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a119 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0002.g119 ⟨a118, trivial, a115, trivial, trivial⟩

theorem a120 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a121 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0003.g121 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a122 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g122 ⟨trivial, a121, trivial⟩

theorem a123 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 46 Block0003.g123 ⟨trivial, a122, trivial, trivial, trivial, a120, trivial⟩

theorem a124 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0003.g124 ⟨a123, a119, trivial⟩

theorem a125 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a126 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0003.g126 ⟨a125, trivial, trivial, trivial, trivial⟩

theorem a127 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0003.g127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a128 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0003.g128 ⟨a127, trivial, trivial, trivial⟩

theorem a129 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g129 ⟨trivial, a128, trivial⟩

theorem a130 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a131 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0003.g131 ⟨a130, a129, a126, trivial⟩

theorem a132 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g132 ⟨trivial, a131, trivial⟩

theorem a133 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0003.g133 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a134 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g134 ⟨trivial, trivial, trivial⟩

theorem a135 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0003.g135 ⟨trivial, a134, a133, trivial⟩

theorem a136 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0003.g136 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a137 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g137 ⟨trivial, a136, trivial⟩

theorem a138 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0003.g138 ⟨trivial, a137, trivial, trivial, trivial⟩

theorem a139 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g139 ⟨trivial, a138, trivial⟩

theorem a140 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0003.g140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a141 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0003.g141 ⟨a140, a139, trivial, trivial, trivial, trivial, trivial, a135, trivial⟩

theorem a142 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0003.g142 ⟨a141, a132, trivial, trivial, a124, trivial⟩

theorem a143 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0003.g143 ⟨a142, a114, trivial⟩

theorem a144 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a145 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g145 ⟨a144, trivial, trivial⟩

theorem a146 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g146 ⟨trivial, a145, trivial⟩

theorem a147 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0003.g147 ⟨trivial, a146, trivial, trivial⟩

theorem a148 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g148 ⟨trivial, trivial, trivial⟩

theorem a149 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a150 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0003.g150 ⟨a149, trivial, trivial, trivial⟩

theorem a151 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g151 ⟨trivial, a150, trivial⟩

theorem a152 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g152 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a153 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g153 ⟨trivial, trivial, trivial⟩

theorem a154 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0003.g154 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a155 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0003.g155 ⟨a154, a153, trivial, trivial, a152, trivial⟩

theorem a156 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0003.g156 ⟨a155, a151, trivial, trivial, trivial⟩

theorem a157 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a158 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0003.g158 ⟨a157, trivial, trivial, trivial, trivial, trivial⟩

theorem a159 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g159 ⟨trivial, a158, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
