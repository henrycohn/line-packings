module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0000
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0001
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0002
public import LinePackings.Census.PackedDisk.Order12.Cycle6.Block0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6

theorem a0 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 1, 1, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g0 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 12 6) tab12 [0, 1, 1, 1, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g1 ⟨a0, trivial, trivial⟩

theorem a2 : GoodAt (mkPar 12 6) tab12 [1, 1, 1, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g2 ⟨a1, trivial⟩

theorem a3 : GoodAt (mkPar 12 6) tab12 [1, 1, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g3 ⟨a2, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g4 ⟨a3, trivial, trivial⟩

theorem a5 : GoodAt (mkPar 12 6) tab12 [0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g5 ⟨a4, trivial, trivial⟩

theorem a6 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g6 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0000.g7 ⟨a6, trivial, trivial, trivial, trivial⟩

theorem a8 : GoodAt (mkPar 12 6) tab12 [0, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g8 ⟨a7, trivial, trivial⟩

theorem a9 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g9 ⟨trivial, trivial, trivial, trivial⟩

theorem a10 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g10 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g11 ⟨a10, trivial, trivial⟩

theorem a12 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g12 ⟨trivial, a11, trivial⟩

theorem a13 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g13 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0000.g14 ⟨a13, a12, trivial, trivial, a9, trivial⟩

theorem a15 : GoodAt (mkPar 12 6) tab12 [0, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g15 ⟨a14, a8, trivial⟩

theorem a16 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g16 ⟨trivial, trivial, trivial⟩

theorem a17 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g17 ⟨trivial, a16, trivial⟩

theorem a18 : GoodAt (mkPar 12 6) tab12 [2, 0, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g18 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19 : GoodAt (mkPar 12 6) tab12 [0, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g19 ⟨a18, a17, trivial, trivial⟩

theorem a20 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g20 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21 : GoodAt (mkPar 12 6) tab12 [0, 3, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g21 ⟨a20, trivial, trivial⟩

theorem a22 : GoodAt (mkPar 12 6) tab12 [3, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g22 ⟨a21, trivial⟩

theorem a23 : GoodAt (mkPar 12 6) tab12 [0, 4, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g23 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24 : GoodAt (mkPar 12 6) tab12 [4, 3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g24 ⟨a23, trivial⟩

theorem a25 : GoodAt (mkPar 12 6) tab12 [3, 2, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0000.g25 ⟨a24, a22, trivial, trivial, a19, trivial⟩

theorem a26 : GoodAt (mkPar 12 6) tab12 [2, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0000.g26 ⟨a25, trivial, trivial, a15, trivial⟩

theorem a27 : GoodAt (mkPar 12 6) tab12 [1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g27 ⟨a26, trivial, trivial, trivial⟩

theorem a28 : GoodAt (mkPar 12 6) tab12 [0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g28 ⟨a27, a5, trivial⟩

theorem a29 : GoodAt (mkPar 12 6) tab12 [2, 1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g29 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g30 ⟨a29, trivial, trivial, trivial⟩

theorem a31 : GoodAt (mkPar 12 6) tab12 [0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g31 ⟨a30, trivial, trivial⟩

theorem a32 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g32 ⟨trivial, trivial, trivial⟩

theorem a33 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g33 ⟨trivial, trivial, trivial, trivial⟩

theorem a34 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g34 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a35 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0000.g35 ⟨a34, trivial, trivial, trivial, a33, trivial⟩

theorem a36 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g36 ⟨a35, a32, trivial⟩

theorem a37 : GoodAt (mkPar 12 6) tab12 [2, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g37 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g38 ⟨a37, trivial, trivial, trivial⟩

theorem a39 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g39 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40 : GoodAt (mkPar 12 6) tab12 [0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0001.g40 ⟨a39, trivial, trivial⟩

theorem a41 : GoodAt (mkPar 12 6) tab12 [4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g41 ⟨trivial, a40, trivial⟩

theorem a42 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g42 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43 : GoodAt (mkPar 12 6) tab12 [5, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0001.g43 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a42, trivial⟩

theorem a44 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0001.g44 ⟨a43, a41, trivial, trivial, trivial, a38, trivial⟩

theorem a45 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0001.g45 ⟨a44, trivial, trivial, a36, trivial⟩

theorem a46 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g46 ⟨a45, a31, trivial⟩

theorem a47 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g47 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0001.g48 ⟨a47, trivial, trivial⟩

theorem a49 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g49 ⟨trivial, trivial, trivial, trivial⟩

theorem a50 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0001.g50 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0001.g51 ⟨a50, trivial, trivial, trivial, a49, trivial⟩

theorem a52 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0001.g52 ⟨a51, trivial, trivial⟩

theorem a53 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g53 ⟨trivial, a52, trivial⟩

theorem a54 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0001.g54 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0001.g55 ⟨a54, trivial, trivial, trivial⟩

theorem a56 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g56 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0001.g57 ⟨a56, trivial, trivial, trivial⟩

theorem a58 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g58 ⟨trivial, a57, trivial⟩

theorem a59 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g59 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g60 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g61 ⟨trivial, a60, trivial⟩

theorem a62 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0001.g62 ⟨trivial, a61, trivial, trivial, trivial, trivial, trivial, a59, trivial⟩

theorem a63 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0001.g63 ⟨a62, a58, trivial, trivial, trivial, a55, trivial⟩

theorem a64 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0001.g64 ⟨a63, a53, a48, trivial⟩

theorem a65 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g65 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0001.g66 ⟨a65, trivial, trivial, trivial, trivial⟩

theorem a67 : GoodAt (mkPar 12 6) tab12 [0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0001.g67 ⟨a66, trivial, trivial⟩

theorem a68 : GoodAt (mkPar 12 6) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g68 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0001.g69 ⟨a68, trivial, trivial, trivial⟩

theorem a70 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g70 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0001.g71 ⟨a70, trivial, trivial⟩

theorem a72 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g72 ⟨trivial, a71, trivial⟩

theorem a73 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g73 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0001.g74 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a73, trivial⟩

theorem a75 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0001.g75 ⟨a74, a72, trivial, trivial, a69, trivial⟩

theorem a76 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g76 ⟨a75, a67, trivial⟩

theorem a77 : GoodAt (mkPar 12 6) tab12 [1, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0001.g77 ⟨trivial, trivial, trivial⟩

theorem a78 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g78 ⟨a77, a76, trivial⟩

theorem a79 : GoodAt (mkPar 12 6) tab12 [0, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g79 ⟨trivial, trivial, trivial, trivial⟩

theorem a80 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g80 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0002.g81 ⟨a80, trivial, trivial, trivial⟩

theorem a82 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g82 ⟨trivial, a81, trivial⟩

theorem a83 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g83 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84 : GoodAt (mkPar 12 6) tab12 [5, 3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g84 ⟨trivial, a83, trivial⟩

theorem a85 : GoodAt (mkPar 12 6) tab12 [3, 0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0002.g85 ⟨trivial, a84, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0002.g86 ⟨a85, a82, trivial, a79, trivial⟩

theorem a87 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g87 ⟨trivial, trivial, trivial⟩

theorem a88 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g88 ⟨trivial, a87, trivial⟩

theorem a89 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0002.g89 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90 : GoodAt (mkPar 12 6) tab12 [0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0002.g90 ⟨a89, a88, trivial, trivial⟩

theorem a91 : GoodAt (mkPar 12 6) tab12 [5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g91 ⟨trivial, a90, trivial⟩

theorem a92 : GoodAt (mkPar 12 6) tab12 [0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0002.g92 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93 : GoodAt (mkPar 12 6) tab12 [0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g93 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94 : GoodAt (mkPar 12 6) tab12 [7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g94 ⟨trivial, a93, trivial⟩

theorem a95 : GoodAt (mkPar 12 6) tab12 [8, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0002.g95 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96 : GoodAt (mkPar 12 6) tab12 [6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0002.g96 ⟨a95, a94, trivial, trivial, trivial, trivial, trivial, trivial, a92, trivial⟩

theorem a97 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0002.g97 ⟨a96, a91, trivial, trivial, trivial, trivial, a86, trivial⟩

theorem a98 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0002.g98 ⟨a97, a78, trivial, trivial, a64, trivial⟩

theorem a99 : GoodAt (mkPar 12 6) tab12 [0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0002.g99 ⟨a98, a46, trivial⟩

theorem a100 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g100 ⟨trivial, trivial, trivial⟩

theorem a101 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g101 ⟨trivial, trivial, trivial⟩

theorem a102 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0002.g102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0002.g103 ⟨a102, a101, trivial, trivial, a100, trivial⟩

theorem a104 : GoodAt (mkPar 12 6) tab12 [0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0002.g104 ⟨a103, trivial, trivial⟩

theorem a105 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a106 : GoodAt (mkPar 12 6) tab12 [0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0002.g106 ⟨a105, trivial, trivial⟩

theorem a107 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0002.g107 ⟨trivial, trivial, trivial, trivial⟩

theorem a108 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g108 ⟨trivial, trivial, trivial⟩

theorem a109 : GoodAt (mkPar 12 6) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0002.g109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a110 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0002.g110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a109, trivial⟩

theorem a111 : GoodAt (mkPar 12 6) tab12 [1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0002.g111 ⟨a110, a108, trivial, trivial, a107, trivial⟩

theorem a112 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0002.g112 ⟨a111, a106, trivial⟩

theorem a113 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g113 ⟨trivial, a112, trivial⟩

theorem a114 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g114 ⟨trivial, trivial, trivial⟩

theorem a115 : GoodAt (mkPar 12 6) tab12 [1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0002.g115 ⟨trivial, a114, trivial⟩

theorem a116 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0002.g116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a117 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0002.g117 ⟨a116, a115, trivial, trivial⟩

theorem a118 : GoodAt (mkPar 12 6) tab12 [3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0002.g118 ⟨trivial, trivial, trivial, trivial⟩

theorem a119 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0002.g119 ⟨trivial, trivial, trivial⟩

theorem a120 : GoodAt (mkPar 12 6) tab12 [2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a121 : GoodAt (mkPar 12 6) tab12 [0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0003.g121 ⟨a120, a119, trivial, trivial⟩

theorem a122 : GoodAt (mkPar 12 6) tab12 [4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g122 ⟨trivial, a121, trivial⟩

theorem a123 : GoodAt (mkPar 12 6) tab12 [0, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a124 : GoodAt (mkPar 12 6) tab12 [0, 6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a125 : GoodAt (mkPar 12 6) tab12 [6, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g125 ⟨trivial, a124, trivial⟩

theorem a126 : GoodAt (mkPar 12 6) tab12 [7, 5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0003.g126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a127 : GoodAt (mkPar 12 6) tab12 [5, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0003.g127 ⟨a126, a125, trivial, trivial, trivial, trivial, trivial, a123, trivial⟩

theorem a128 : GoodAt (mkPar 12 6) tab12 [2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0003.g128 ⟨a127, a122, a118, trivial, trivial, a117, trivial⟩

theorem a129 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0003.g129 ⟨a128, a113, a104, trivial⟩

theorem a130 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a131 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0003.g131 ⟨a130, trivial, trivial, trivial, trivial⟩

theorem a132 : GoodAt (mkPar 12 6) tab12 [0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g132 ⟨a131, trivial, trivial⟩

theorem a133 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0003.g133 ⟨trivial, trivial, trivial, trivial⟩

theorem a134 : GoodAt (mkPar 12 6) tab12 [1, 0, 3, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0003.g134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a135 : GoodAt (mkPar 12 6) tab12 [0, 3, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g135 ⟨a134, trivial, trivial⟩

theorem a136 : GoodAt (mkPar 12 6) tab12 [3, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g136 ⟨trivial, a135, trivial⟩

theorem a137 : GoodAt (mkPar 12 6) tab12 [4, 1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0003.g137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a138 : GoodAt (mkPar 12 6) tab12 [1, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0003.g138 ⟨a137, a136, trivial, trivial, a133, trivial⟩

theorem a139 : GoodAt (mkPar 12 6) tab12 [0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0003.g139 ⟨a138, a132, trivial⟩

theorem a140 : GoodAt (mkPar 12 6) tab12 [1, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g140 ⟨trivial, trivial, trivial⟩

theorem a141 : GoodAt (mkPar 12 6) tab12 [4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0003.g141 ⟨a140, a139, trivial⟩

theorem a142 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g142 ⟨trivial, trivial, trivial⟩

theorem a143 : GoodAt (mkPar 12 6) tab12 [2, 0, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a144 : GoodAt (mkPar 12 6) tab12 [0, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0003.g144 ⟨a143, a142, trivial, trivial⟩

theorem a145 : GoodAt (mkPar 12 6) tab12 [1, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0003.g145 ⟨trivial, trivial, trivial, trivial⟩

theorem a146 : GoodAt (mkPar 12 6) tab12 [2, 0, 2, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0003.g146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a147 : GoodAt (mkPar 12 6) tab12 [0, 2, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0003.g147 ⟨a146, trivial, trivial, trivial⟩

theorem a148 : GoodAt (mkPar 12 6) tab12 [2, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g148 ⟨trivial, a147, trivial⟩

theorem a149 : GoodAt (mkPar 12 6) tab12 [0, 3, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a150 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0003.g150 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a151 : GoodAt (mkPar 12 6) tab12 [5, 3, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g151 ⟨trivial, a150, trivial⟩

theorem a152 : GoodAt (mkPar 12 6) tab12 [6, 3, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0003.g152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a153 : GoodAt (mkPar 12 6) tab12 [3, 0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0003.g153 ⟨a152, a151, trivial, trivial, trivial, trivial, a149, trivial⟩

theorem a154 : GoodAt (mkPar 12 6) tab12 [0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0003.g154 ⟨a153, a148, a145, a144, trivial⟩

theorem a155 : GoodAt (mkPar 12 6) tab12 [1, 0, 0, 4, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0003.g155 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a156 : GoodAt (mkPar 12 6) tab12 [0, 0, 4, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0003.g156 ⟨a155, trivial, trivial⟩

theorem a157 : GoodAt (mkPar 12 6) tab12 [0, 4, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0003.g157 ⟨a156, trivial⟩

theorem a158 : GoodAt (mkPar 12 6) tab12 [4, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0003.g158 ⟨trivial, a157, trivial⟩

theorem a159 : GoodAt (mkPar 12 6) tab12 [0, 1, 0, 5, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0003.g159 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6
