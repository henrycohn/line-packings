module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle5.Block0000
public import LinePackings.Census.PackedDisk.Order10.Cycle5.Block0001
public import LinePackings.Census.PackedDisk.Order10.Cycle5.Block0002
public import LinePackings.Census.PackedDisk.Order10.Cycle5.Block0003

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle5

theorem a0 : GoodAt (mkPar 10 5) tab10 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g0 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g1 ⟨a0, trivial, trivial, trivial⟩

theorem a2 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g2 ⟨trivial, a1, trivial⟩

theorem a3 : GoodAt (mkPar 10 5) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g3 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g4 ⟨a3, a2, trivial, trivial⟩

theorem a5 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g5 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g6 ⟨a5, a4, trivial⟩

theorem a7 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g7 ⟨a6, trivial⟩

theorem a8 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g8 ⟨a7, trivial⟩

theorem a9 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g9 ⟨a8, trivial⟩

theorem a10 : GoodAt (mkPar 10 5) tab10 [0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g10 ⟨a9, trivial⟩

theorem a11 : GoodAt (mkPar 10 5) tab10 [1, 0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g11 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12 : GoodAt (mkPar 10 5) tab10 [0, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g12 ⟨a11, trivial, trivial⟩

theorem a13 : GoodAt (mkPar 10 5) tab10 [0, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g13 ⟨trivial, trivial, trivial, trivial⟩

theorem a14 : GoodAt (mkPar 10 5) tab10 [2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g14 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g15 ⟨a14, trivial, trivial, trivial⟩

theorem a16 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g16 ⟨trivial, a15, trivial⟩

theorem a17 : GoodAt (mkPar 10 5) tab10 [2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g17 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18 : GoodAt (mkPar 10 5) tab10 [0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g18 ⟨a17, a16, trivial, trivial⟩

theorem a19 : GoodAt (mkPar 10 5) tab10 [1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g19 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20 : GoodAt (mkPar 10 5) tab10 [0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g20 ⟨a19, a18, trivial⟩

theorem a21 : GoodAt (mkPar 10 5) tab10 [2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g21 ⟨a20, trivial⟩

theorem a22 : GoodAt (mkPar 10 5) tab10 [0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g22 ⟨trivial, trivial, trivial, trivial⟩

theorem a23 : GoodAt (mkPar 10 5) tab10 [2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g23 ⟨trivial, a22, trivial⟩

theorem a24 : GoodAt (mkPar 10 5) tab10 [0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0000.g24 ⟨trivial, a23, trivial, trivial, trivial⟩

theorem a25 : GoodAt (mkPar 10 5) tab10 [3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g25 ⟨a24, trivial⟩

theorem a26 : GoodAt (mkPar 10 5) tab10 [2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0000.g26 ⟨a25, a21, trivial, a13, trivial⟩

theorem a27 : GoodAt (mkPar 10 5) tab10 [1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0000.g27 ⟨a26, trivial, a12, trivial⟩

theorem a28 : GoodAt (mkPar 10 5) tab10 [1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g28 ⟨a27, trivial, trivial⟩

theorem a29 : GoodAt (mkPar 10 5) tab10 [0, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g29 ⟨a28, a10, trivial⟩

theorem a30 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g30 ⟨trivial, trivial, trivial, trivial⟩

theorem a31 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g31 ⟨trivial, a30, trivial⟩

theorem a32 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g32 ⟨a31, trivial⟩

theorem a33 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g33 ⟨trivial, a32, trivial⟩

theorem a34 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g34 ⟨a33, trivial⟩

theorem a35 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0000.g35 ⟨a34, trivial⟩

theorem a36 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0000.g36 ⟨trivial, a35, trivial⟩

theorem a37 : GoodAt (mkPar 10 5) tab10 [3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g37 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0000.g38 ⟨a37, trivial, trivial, trivial, trivial⟩

theorem a39 : GoodAt (mkPar 10 5) tab10 [0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g39 ⟨a38, a36, trivial⟩

theorem a40 : GoodAt (mkPar 10 5) tab10 [2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g40 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0001.g41 ⟨a40, trivial, trivial, trivial⟩

theorem a42 : GoodAt (mkPar 10 5) tab10 [0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0001.g42 ⟨trivial, trivial, trivial⟩

theorem a43 : GoodAt (mkPar 10 5) tab10 [3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g43 ⟨trivial, a42, trivial⟩

theorem a44 : GoodAt (mkPar 10 5) tab10 [1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0001.g44 ⟨trivial, a43, trivial, trivial, trivial, trivial⟩

theorem a45 : GoodAt (mkPar 10 5) tab10 [0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0001.g45 ⟨a44, trivial, trivial⟩

theorem a46 : GoodAt (mkPar 10 5) tab10 [3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g46 ⟨trivial, a45, trivial⟩

theorem a47 : GoodAt (mkPar 10 5) tab10 [0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0001.g47 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48 : GoodAt (mkPar 10 5) tab10 [0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g48 ⟨trivial, trivial, trivial, trivial⟩

theorem a49 : GoodAt (mkPar 10 5) tab10 [5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g49 ⟨trivial, a48, trivial⟩

theorem a50 : GoodAt (mkPar 10 5) tab10 [6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0001.g50 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51 : GoodAt (mkPar 10 5) tab10 [4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0001.g51 ⟨a50, a49, trivial, trivial, trivial, trivial, a47, trivial⟩

theorem a52 : GoodAt (mkPar 10 5) tab10 [1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0001.g52 ⟨a51, a46, trivial, trivial, a41, trivial⟩

theorem a53 : GoodAt (mkPar 10 5) tab10 [0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g53 ⟨a52, a39, trivial⟩

theorem a54 : GoodAt (mkPar 10 5) tab10 [0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0001.g54 ⟨trivial, trivial, trivial⟩

theorem a55 : GoodAt (mkPar 10 5) tab10 [1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g55 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0001.g56 ⟨a55, trivial, trivial⟩

theorem a57 : GoodAt (mkPar 10 5) tab10 [1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g57 ⟨trivial, a56, trivial⟩

theorem a58 : GoodAt (mkPar 10 5) tab10 [0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g58 ⟨trivial, trivial, trivial, trivial⟩

theorem a59 : GoodAt (mkPar 10 5) tab10 [4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g59 ⟨trivial, a58, trivial⟩

theorem a60 : GoodAt (mkPar 10 5) tab10 [2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0001.g60 ⟨trivial, a59, trivial, trivial, trivial, trivial, trivial⟩

theorem a61 : GoodAt (mkPar 10 5) tab10 [0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0001.g61 ⟨a60, a57, a54, trivial⟩

theorem a62 : GoodAt (mkPar 10 5) tab10 [1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g62 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63 : GoodAt (mkPar 10 5) tab10 [0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0001.g63 ⟨a62, trivial, trivial⟩

theorem a64 : GoodAt (mkPar 10 5) tab10 [3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g64 ⟨trivial, a63, trivial⟩

theorem a65 : GoodAt (mkPar 10 5) tab10 [0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g65 ⟨trivial, trivial, trivial, trivial⟩

theorem a66 : GoodAt (mkPar 10 5) tab10 [0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0001.g66 ⟨trivial, trivial, trivial, a65, trivial⟩

theorem a67 : GoodAt (mkPar 10 5) tab10 [2, 0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0001.g67 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0001.g68 ⟨a67, trivial, trivial, trivial⟩

theorem a69 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g69 ⟨trivial, a68, trivial⟩

theorem a70 : GoodAt (mkPar 10 5) tab10 [2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0001.g70 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0001.g71 ⟨a70, a69, trivial, trivial⟩

theorem a72 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0001.g72 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73 : GoodAt (mkPar 10 5) tab10 [0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0001.g73 ⟨a72, a71, trivial⟩

theorem a74 : GoodAt (mkPar 10 5) tab10 [0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0001.g74 ⟨a73, trivial⟩

theorem a75 : GoodAt (mkPar 10 5) tab10 [3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g75 ⟨trivial, a74, trivial⟩

theorem a76 : GoodAt (mkPar 10 5) tab10 [0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g76 ⟨trivial, trivial, trivial, trivial⟩

theorem a77 : GoodAt (mkPar 10 5) tab10 [4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g77 ⟨trivial, a76, trivial⟩

theorem a78 : GoodAt (mkPar 10 5) tab10 [0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0001.g78 ⟨trivial, trivial, trivial, trivial⟩

theorem a79 : GoodAt (mkPar 10 5) tab10 [2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0001.g79 ⟨trivial, a78, trivial⟩

theorem a80 : GoodAt (mkPar 10 5) tab10 [0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0002.g80 ⟨trivial, a79, trivial, trivial, trivial⟩

theorem a81 : GoodAt (mkPar 10 5) tab10 [4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0002.g81 ⟨a80, trivial⟩

theorem a82 : GoodAt (mkPar 10 5) tab10 [5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0002.g82 ⟨trivial, a81, trivial, trivial, trivial, trivial, trivial⟩

theorem a83 : GoodAt (mkPar 10 5) tab10 [4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0002.g83 ⟨a82, a77, a75, trivial, trivial, a66, trivial⟩

theorem a84 : GoodAt (mkPar 10 5) tab10 [3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0002.g84 ⟨a83, a64, trivial, trivial, a61, trivial⟩

theorem a85 : GoodAt (mkPar 10 5) tab10 [1, 0] :=
  good_split _ _ 300 _ 4 6 Block0002.g85 ⟨a84, trivial, trivial, a53, trivial⟩

theorem a86 : GoodAt (mkPar 10 5) tab10 [0] :=
  good_split _ _ 300 _ 2 0 Block0002.g86 ⟨a85, a29, trivial⟩

theorem a87 : GoodAt (mkPar 10 5) tab10 [0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0002.g87 ⟨trivial, trivial, trivial, trivial⟩

theorem a88 : GoodAt (mkPar 10 5) tab10 [3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0002.g88 ⟨a87, trivial⟩

theorem a89 : GoodAt (mkPar 10 5) tab10 [3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0002.g89 ⟨trivial, a88, trivial, trivial, trivial, trivial⟩

theorem a90 : GoodAt (mkPar 10 5) tab10 [1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0002.g90 ⟨a89, trivial, trivial, trivial, trivial⟩

theorem a91 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0002.g91 ⟨a90, trivial, trivial⟩

theorem a92 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0002.g92 ⟨a91, trivial, trivial⟩

theorem a93 : GoodAt (mkPar 10 5) tab10 [1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0002.g93 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0002.g94 ⟨a93, trivial, trivial⟩

theorem a95 : GoodAt (mkPar 10 5) tab10 [1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0002.g95 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96 : GoodAt (mkPar 10 5) tab10 [0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0002.g96 ⟨a95, trivial, trivial⟩

theorem a97 : GoodAt (mkPar 10 5) tab10 [3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0002.g97 ⟨trivial, a96, trivial⟩

theorem a98 : GoodAt (mkPar 10 5) tab10 [0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0002.g98 ⟨trivial, trivial, trivial, trivial⟩

theorem a99 : GoodAt (mkPar 10 5) tab10 [4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0002.g99 ⟨trivial, a98, trivial⟩

theorem a100 : GoodAt (mkPar 10 5) tab10 [5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0002.g100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101 : GoodAt (mkPar 10 5) tab10 [4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0002.g101 ⟨a100, a99, trivial, trivial, trivial, trivial, trivial⟩

theorem a102 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0002.g102 ⟨a101, a97, trivial, trivial, a94, trivial⟩

theorem a103 : GoodAt (mkPar 10 5) tab10 [0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0002.g103 ⟨a102, a92, trivial⟩

theorem a104 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0002.g104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a105 : GoodAt (mkPar 10 5) tab10 [0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0002.g105 ⟨a104, trivial, trivial⟩

theorem a106 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0002.g106 ⟨trivial, trivial, trivial, trivial⟩

theorem a107 : GoodAt (mkPar 10 5) tab10 [0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0002.g107 ⟨trivial, trivial, trivial⟩

theorem a108 : GoodAt (mkPar 10 5) tab10 [3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0002.g108 ⟨trivial, a107, trivial⟩

theorem a109 : GoodAt (mkPar 10 5) tab10 [0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0002.g109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a110 : GoodAt (mkPar 10 5) tab10 [4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0002.g110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a109, trivial⟩

theorem a111 : GoodAt (mkPar 10 5) tab10 [1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0002.g111 ⟨a110, a108, trivial, trivial, a106, trivial⟩

theorem a112 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0002.g112 ⟨a111, a105, trivial⟩

theorem a113 : GoodAt (mkPar 10 5) tab10 [1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0002.g113 ⟨trivial, a112, trivial⟩

theorem a114 : GoodAt (mkPar 10 5) tab10 [0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0002.g114 ⟨trivial, trivial, trivial⟩

theorem a115 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0002.g115 ⟨trivial, trivial, trivial⟩

theorem a116 : GoodAt (mkPar 10 5) tab10 [1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0002.g116 ⟨trivial, a115, trivial⟩

theorem a117 : GoodAt (mkPar 10 5) tab10 [2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0002.g117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a118 : GoodAt (mkPar 10 5) tab10 [0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0002.g118 ⟨a117, a116, a114, trivial⟩

theorem a119 : GoodAt (mkPar 10 5) tab10 [0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0002.g119 ⟨trivial, trivial, trivial⟩

theorem a120 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0003.g120 ⟨trivial, trivial, trivial⟩

theorem a121 : GoodAt (mkPar 10 5) tab10 [1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g121 ⟨trivial, a120, trivial⟩

theorem a122 : GoodAt (mkPar 10 5) tab10 [2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0003.g122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a123 : GoodAt (mkPar 10 5) tab10 [0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0003.g123 ⟨a122, a121, a119, trivial⟩

theorem a124 : GoodAt (mkPar 10 5) tab10 [4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g124 ⟨trivial, a123, trivial⟩

theorem a125 : GoodAt (mkPar 10 5) tab10 [0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0003.g125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a126 : GoodAt (mkPar 10 5) tab10 [0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0003.g126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a127 : GoodAt (mkPar 10 5) tab10 [6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g127 ⟨trivial, a126, trivial⟩

theorem a128 : GoodAt (mkPar 10 5) tab10 [7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0003.g128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a129 : GoodAt (mkPar 10 5) tab10 [5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0003.g129 ⟨a128, a127, trivial, trivial, trivial, trivial, trivial, a125, trivial⟩

theorem a130 : GoodAt (mkPar 10 5) tab10 [2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0003.g130 ⟨a129, a124, trivial, trivial, trivial, a118, trivial⟩

theorem a131 : GoodAt (mkPar 10 5) tab10 [0, 1] :=
  good_split _ _ 300 _ 3 0 Block0003.g131 ⟨a130, a113, a103, trivial⟩

theorem a132 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0003.g132 ⟨trivial, trivial, trivial, trivial⟩

theorem a133 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g133 ⟨trivial, a132, trivial⟩

theorem a134 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0003.g134 ⟨a133, trivial⟩

theorem a135 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g135 ⟨trivial, a134, trivial⟩

theorem a136 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0003.g136 ⟨a135, trivial⟩

theorem a137 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0003.g137 ⟨a136, trivial⟩

theorem a138 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g138 ⟨trivial, a137, trivial⟩

theorem a139 : GoodAt (mkPar 10 5) tab10 [3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0003.g139 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a140 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0003.g140 ⟨a139, trivial, trivial, trivial, trivial⟩

theorem a141 : GoodAt (mkPar 10 5) tab10 [0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0003.g141 ⟨a140, a138, trivial⟩

theorem a142 : GoodAt (mkPar 10 5) tab10 [2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0003.g142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a143 : GoodAt (mkPar 10 5) tab10 [0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0003.g143 ⟨a142, trivial, trivial, trivial⟩

theorem a144 : GoodAt (mkPar 10 5) tab10 [0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0003.g144 ⟨trivial, trivial, trivial⟩

theorem a145 : GoodAt (mkPar 10 5) tab10 [3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g145 ⟨trivial, a144, trivial⟩

theorem a146 : GoodAt (mkPar 10 5) tab10 [1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0003.g146 ⟨trivial, a145, trivial, trivial, trivial, trivial⟩

theorem a147 : GoodAt (mkPar 10 5) tab10 [0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0003.g147 ⟨a146, trivial, trivial⟩

theorem a148 : GoodAt (mkPar 10 5) tab10 [3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g148 ⟨trivial, a147, trivial⟩

theorem a149 : GoodAt (mkPar 10 5) tab10 [0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0003.g149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a150 : GoodAt (mkPar 10 5) tab10 [0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0003.g150 ⟨trivial, trivial, trivial, trivial⟩

theorem a151 : GoodAt (mkPar 10 5) tab10 [5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0003.g151 ⟨trivial, a150, trivial⟩

theorem a152 : GoodAt (mkPar 10 5) tab10 [6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0003.g152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a153 : GoodAt (mkPar 10 5) tab10 [4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0003.g153 ⟨a152, a151, trivial, trivial, trivial, trivial, a149, trivial⟩

theorem a154 : GoodAt (mkPar 10 5) tab10 [1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0003.g154 ⟨a153, a148, trivial, trivial, a143, trivial⟩

theorem a155 : GoodAt (mkPar 10 5) tab10 [0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0003.g155 ⟨a154, a141, trivial⟩

theorem a156 : GoodAt (mkPar 10 5) tab10 [1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0003.g156 ⟨trivial, trivial, trivial⟩

theorem a157 : GoodAt (mkPar 10 5) tab10 [3, 1] :=
  good_split _ _ 300 _ 2 0 Block0003.g157 ⟨a156, a155, trivial⟩

theorem a158 : GoodAt (mkPar 10 5) tab10 [1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0003.g158 ⟨trivial, trivial, trivial, trivial⟩

theorem a159 : GoodAt (mkPar 10 5) tab10 [0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0003.g159 ⟨a158, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle5
