module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0000
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0001
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0002
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a0 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g0 ⟨trivial, trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g1 ⟨a0, trivial, trivial⟩

theorem a2 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g2 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a3 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g3 ⟨a2, trivial, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g4 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g5 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0000.g6 ⟨a5, trivial, trivial, a4, trivial⟩

theorem a7 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0000.g7 ⟨a6, trivial, trivial, a3, trivial⟩

theorem a8 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g8 ⟨a7, a1, trivial⟩

theorem a9 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g9 ⟨trivial, trivial, trivial⟩

theorem a10 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g10 ⟨trivial, a9, trivial⟩

theorem a11 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g11 ⟨a10, a8, trivial⟩

theorem a12 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g12 ⟨trivial, trivial, trivial⟩

theorem a13 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g13 ⟨trivial, trivial, trivial⟩

theorem a14 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g14 ⟨trivial, trivial, trivial, trivial⟩

theorem a15 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0000.g15 ⟨a14, a13, a12, trivial⟩

theorem a16 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g16 ⟨a15, a11, trivial⟩

theorem a17 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g17 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g18 ⟨a17, trivial, trivial, trivial⟩

theorem a19 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g19 ⟨trivial, trivial, trivial⟩

theorem a20 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g20 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g21 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0000.g22 ⟨a21, trivial, trivial, trivial, a20, trivial⟩

theorem a23 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0000.g23 ⟨a22, a19, trivial, a18, trivial⟩

theorem a24 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g24 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g25 ⟨trivial, a24, trivial⟩

theorem a26 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g26 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0000.g27 ⟨a26, a25, trivial, trivial, trivial, trivial⟩

theorem a28 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g28 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g29 ⟨trivial, a28, trivial⟩

theorem a30 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g30 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0000.g31 ⟨trivial, trivial, trivial, trivial, trivial, a30, trivial⟩

theorem a32 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0000.g32 ⟨a31, a29, trivial, trivial, a27, trivial⟩

theorem a33 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g33 ⟨a32, a23, trivial⟩

theorem a34 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g34 ⟨trivial, trivial, trivial, trivial⟩

theorem a35 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g35 ⟨trivial, a34, trivial⟩

theorem a36 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g36 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0000.g37 ⟨a36, a35, trivial, trivial, trivial, trivial⟩

theorem a38 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g38 ⟨trivial, trivial, trivial, trivial⟩

theorem a39 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g39 ⟨trivial, a38, trivial⟩

theorem a40 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0001.g40 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0001.g41 ⟨a40, a39, trivial, trivial, trivial, trivial⟩

theorem a42 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g42 ⟨trivial, a41, trivial⟩

theorem a43 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g43 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g44 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g45 ⟨trivial, a44, trivial⟩

theorem a46 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0001.g46 ⟨trivial, a45, trivial, trivial, trivial, trivial, a43, trivial⟩

theorem a47 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0001.g47 ⟨a46, a42, a37, trivial⟩

theorem a48 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g48 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g49 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g50 ⟨trivial, a49, trivial⟩

theorem a51 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g51 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a52 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0001.g52 ⟨a51, a50, a48, trivial⟩

theorem a53 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g53 ⟨trivial, a52, trivial⟩

theorem a54 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g54 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g55 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g56 ⟨trivial, a55, trivial⟩

theorem a57 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0001.g57 ⟨trivial, a56, trivial, a54, trivial⟩

theorem a58 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g58 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g59 ⟨trivial, a58, trivial⟩

theorem a60 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g60 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0001.g61 ⟨a60, a59, trivial, trivial, trivial, trivial, a57, trivial⟩

theorem a62 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0001.g62 ⟨a61, a53, trivial, trivial, trivial, a47, trivial⟩

theorem a63 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0001.g63 ⟨a62, trivial, a33, trivial⟩

theorem a64 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g64 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0001.g65 ⟨a64, trivial, trivial, trivial⟩

theorem a66 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0001.g66 ⟨trivial, trivial, trivial⟩

theorem a67 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g67 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g68 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0001.g69 ⟨a68, trivial, trivial, trivial, a67, trivial⟩

theorem a70 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0001.g70 ⟨a69, a66, a65, trivial⟩

theorem a71 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g71 ⟨trivial, a70, trivial⟩

theorem a72 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g72 ⟨trivial, trivial, trivial, trivial⟩

theorem a73 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g73 ⟨a72, a71, trivial⟩

theorem a74 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g74 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g75 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0001.g76 ⟨trivial, trivial, trivial, trivial, a75, trivial⟩

theorem a77 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0001.g77 ⟨a76, trivial, a74, trivial⟩

theorem a78 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g78 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g79 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a80 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g80 ⟨trivial, a79, trivial⟩

theorem a81 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0002.g81 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0002.g82 ⟨a81, a80, trivial, a78, trivial⟩

theorem a83 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g83 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g84 ⟨trivial, a83, trivial⟩

theorem a85 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0002.g85 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0002.g86 ⟨trivial, trivial, trivial, trivial, trivial, a85, trivial⟩

theorem a87 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0002.g87 ⟨a86, a84, trivial, trivial, a82, trivial⟩

theorem a88 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0002.g88 ⟨a87, a77, trivial⟩

theorem a89 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g89 ⟨trivial, trivial, trivial⟩

theorem a90 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g90 ⟨trivial, a89, trivial⟩

theorem a91 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0002.g91 ⟨a90, a88, trivial⟩

theorem a92 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g92 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g93 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0002.g94 ⟨a93, trivial, trivial, trivial, a92, trivial⟩

theorem a95 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g95 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g96 ⟨trivial, a95, trivial⟩

theorem a97 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g97 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0002.g98 ⟨trivial, trivial, trivial, trivial, trivial, a97, trivial⟩

theorem a99 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0002.g99 ⟨a98, a96, a94, trivial⟩

theorem a100 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g102 ⟨trivial, a101, trivial⟩

theorem a103 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a104 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0002.g104 ⟨a103, a102, a100, trivial⟩

theorem a105 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g105 ⟨trivial, a104, trivial⟩

theorem a106 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a107 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g107 ⟨trivial, trivial, trivial⟩

theorem a108 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0002.g108 ⟨trivial, a107, trivial, a106, trivial⟩

theorem a109 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a110 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g110 ⟨trivial, a109, trivial⟩

theorem a111 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0002.g111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a112 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0002.g112 ⟨a111, a110, trivial, trivial, trivial, trivial, a108, trivial⟩

theorem a113 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0002.g113 ⟨a112, a105, trivial, a99, trivial⟩

theorem a114 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a115 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0002.g115 ⟨a114, trivial, trivial, trivial, trivial⟩

theorem a116 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g116 ⟨trivial, a115, trivial⟩

theorem a117 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g117 ⟨trivial, a116, trivial⟩

theorem a118 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g118 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a119 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g119 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a120 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g120 ⟨trivial, a119, trivial⟩

theorem a121 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0003.g121 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a122 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0003.g122 ⟨trivial, trivial, trivial, trivial, trivial, a121, trivial⟩

theorem a123 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0003.g123 ⟨a122, a120, a118, trivial⟩

theorem a124 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g124 ⟨trivial, a123, trivial⟩

theorem a125 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a126 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0003.g126 ⟨trivial, trivial, trivial, a125, trivial⟩

theorem a127 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a128 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g128 ⟨trivial, a127, trivial⟩

theorem a129 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0003.g129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a130 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0003.g130 ⟨a129, a128, trivial, trivial, a126, trivial⟩

theorem a131 : GoodAt (mkPar 12 5) tab12 [3, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g131 ⟨trivial, trivial, trivial⟩

theorem a132 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a133 : GoodAt (mkPar 12 5) tab12 [4, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g133 ⟨trivial, a132, trivial⟩

theorem a134 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0003.g134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a135 : GoodAt (mkPar 12 5) tab12 [5, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0003.g135 ⟨trivial, trivial, trivial, trivial, a134, trivial⟩

theorem a136 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0003.g136 ⟨a135, a133, a131, trivial, trivial, a130, trivial⟩

theorem a137 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0003.g137 ⟨a136, a124, a117, trivial, trivial, a113, trivial⟩

theorem a138 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0003.g138 ⟨a137, a91, a73, trivial, trivial, a63, trivial⟩

theorem a139 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0003.g139 ⟨a138, a16, trivial, trivial⟩

theorem a140 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g140 ⟨trivial, trivial, trivial⟩

theorem a141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g141 ⟨trivial, a140, trivial⟩

theorem a142 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g142 ⟨trivial, a141, trivial⟩

theorem a143 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g143 ⟨trivial, trivial, trivial⟩

theorem a144 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a145 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0003.g145 ⟨a144, trivial, a143, trivial⟩

theorem a146 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g146 ⟨trivial, trivial, trivial⟩

theorem a147 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g147 ⟨trivial, trivial, trivial⟩

theorem a148 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g148 ⟨trivial, a147, trivial⟩

theorem a149 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a150 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0003.g150 ⟨trivial, trivial, trivial, trivial, trivial, a149, trivial⟩

theorem a151 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0003.g151 ⟨a150, a148, a146, trivial, trivial, a145, trivial⟩

theorem a152 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0003.g152 ⟨a151, a142, trivial, trivial⟩

theorem a153 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g153 ⟨trivial, trivial, trivial⟩

theorem a154 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0003.g154 ⟨a153, a152, trivial⟩

theorem a155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0003.g155 ⟨a154, a139, trivial⟩

theorem a156 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g156 ⟨trivial, trivial, trivial⟩

theorem a157 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g157 ⟨trivial, a156, trivial⟩

theorem a158 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g158 ⟨trivial, a157, trivial⟩

theorem a159 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g159 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
