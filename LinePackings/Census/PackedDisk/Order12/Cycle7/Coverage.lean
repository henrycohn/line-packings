module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle7.Block0000
public import LinePackings.Census.PackedDisk.Order12.Cycle7.Block0001
public import LinePackings.Census.PackedDisk.Order12.Cycle7.Block0002

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle7

theorem a0 : GoodAt (mkPar 12 7) tab12 [2, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0000.g0 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 12 7) tab12 [1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g1 ⟨a0, trivial, trivial, trivial⟩

theorem a2 : GoodAt (mkPar 12 7) tab12 [0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g2 ⟨a1, trivial, trivial⟩

theorem a3 : GoodAt (mkPar 12 7) tab12 [1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g3 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 12 7) tab12 [0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g4 ⟨a3, trivial, trivial⟩

theorem a5 : GoodAt (mkPar 12 7) tab12 [1, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g5 ⟨trivial, trivial, trivial⟩

theorem a6 : GoodAt (mkPar 12 7) tab12 [2, 0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g6 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7 : GoodAt (mkPar 12 7) tab12 [0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g7 ⟨a6, a5, trivial, trivial⟩

theorem a8 : GoodAt (mkPar 12 7) tab12 [3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g8 ⟨trivial, trivial, trivial⟩

theorem a9 : GoodAt (mkPar 12 7) tab12 [0, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g9 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10 : GoodAt (mkPar 12 7) tab12 [4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0000.g10 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9, trivial⟩

theorem a11 : GoodAt (mkPar 12 7) tab12 [1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0000.g11 ⟨a10, a8, trivial, trivial, a7, trivial⟩

theorem a12 : GoodAt (mkPar 12 7) tab12 [0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g12 ⟨a11, a4, trivial⟩

theorem a13 : GoodAt (mkPar 12 7) tab12 [1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g13 ⟨trivial, trivial, trivial⟩

theorem a14 : GoodAt (mkPar 12 7) tab12 [2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g14 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15 : GoodAt (mkPar 12 7) tab12 [0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0000.g15 ⟨a14, a13, trivial, trivial⟩

theorem a16 : GoodAt (mkPar 12 7) tab12 [4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g16 ⟨trivial, trivial, trivial⟩

theorem a17 : GoodAt (mkPar 12 7) tab12 [0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g17 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18 : GoodAt (mkPar 12 7) tab12 [5, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0000.g18 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a17, trivial⟩

theorem a19 : GoodAt (mkPar 12 7) tab12 [3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0000.g19 ⟨a18, a16, trivial, trivial, trivial, a15, trivial⟩

theorem a20 : GoodAt (mkPar 12 7) tab12 [1, 0] :=
  good_split _ _ 300 _ 4 6 Block0000.g20 ⟨a19, trivial, trivial, a12, trivial⟩

theorem a21 : GoodAt (mkPar 12 7) tab12 [0] :=
  good_split _ _ 300 _ 2 0 Block0000.g21 ⟨a20, a2, trivial⟩

theorem a22 : GoodAt (mkPar 12 7) tab12 [0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g22 ⟨trivial, trivial, trivial⟩

theorem a23 : GoodAt (mkPar 12 7) tab12 [3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g23 ⟨trivial, trivial, trivial⟩

theorem a24 : GoodAt (mkPar 12 7) tab12 [4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0000.g24 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25 : GoodAt (mkPar 12 7) tab12 [1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0000.g25 ⟨a24, a23, trivial, trivial, a22, trivial⟩

theorem a26 : GoodAt (mkPar 12 7) tab12 [0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0000.g26 ⟨a25, trivial, trivial⟩

theorem a27 : GoodAt (mkPar 12 7) tab12 [1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0000.g27 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28 : GoodAt (mkPar 12 7) tab12 [0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0000.g28 ⟨a27, trivial, trivial⟩

theorem a29 : GoodAt (mkPar 12 7) tab12 [1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g29 ⟨trivial, trivial, trivial⟩

theorem a30 : GoodAt (mkPar 12 7) tab12 [2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0000.g30 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31 : GoodAt (mkPar 12 7) tab12 [0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0000.g31 ⟨a30, a29, trivial, trivial⟩

theorem a32 : GoodAt (mkPar 12 7) tab12 [3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g32 ⟨trivial, trivial, trivial⟩

theorem a33 : GoodAt (mkPar 12 7) tab12 [0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0000.g33 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34 : GoodAt (mkPar 12 7) tab12 [4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0000.g34 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a33, trivial⟩

theorem a35 : GoodAt (mkPar 12 7) tab12 [1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0000.g35 ⟨a34, a32, trivial, trivial, a31, trivial⟩

theorem a36 : GoodAt (mkPar 12 7) tab12 [0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0000.g36 ⟨a35, a28, trivial⟩

theorem a37 : GoodAt (mkPar 12 7) tab12 [1, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g37 ⟨trivial, trivial, trivial⟩

theorem a38 : GoodAt (mkPar 12 7) tab12 [1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0000.g38 ⟨a37, a36, trivial⟩

theorem a39 : GoodAt (mkPar 12 7) tab12 [0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g39 ⟨trivial, trivial, trivial⟩

theorem a40 : GoodAt (mkPar 12 7) tab12 [1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g40 ⟨trivial, a39, trivial⟩

theorem a41 : GoodAt (mkPar 12 7) tab12 [2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0001.g41 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42 : GoodAt (mkPar 12 7) tab12 [0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0001.g42 ⟨a41, a40, trivial, trivial⟩

theorem a43 : GoodAt (mkPar 12 7) tab12 [1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g43 ⟨trivial, trivial, trivial⟩

theorem a44 : GoodAt (mkPar 12 7) tab12 [2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0001.g44 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45 : GoodAt (mkPar 12 7) tab12 [0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0001.g45 ⟨a44, a43, trivial, trivial⟩

theorem a46 : GoodAt (mkPar 12 7) tab12 [4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g46 ⟨trivial, a45, trivial⟩

theorem a47 : GoodAt (mkPar 12 7) tab12 [0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g47 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a48 : GoodAt (mkPar 12 7) tab12 [0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g48 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49 : GoodAt (mkPar 12 7) tab12 [6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g49 ⟨trivial, a48, trivial⟩

theorem a50 : GoodAt (mkPar 12 7) tab12 [5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0001.g50 ⟨trivial, a49, trivial, trivial, trivial, trivial, trivial, a47, trivial⟩

theorem a51 : GoodAt (mkPar 12 7) tab12 [2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0001.g51 ⟨a50, a46, trivial, trivial, trivial, a42, trivial⟩

theorem a52 : GoodAt (mkPar 12 7) tab12 [0, 1] :=
  good_split _ _ 300 _ 3 0 Block0001.g52 ⟨a51, a38, a26, trivial⟩

theorem a53 : GoodAt (mkPar 12 7) tab12 [1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g53 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54 : GoodAt (mkPar 12 7) tab12 [0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0001.g54 ⟨a53, trivial, trivial⟩

theorem a55 : GoodAt (mkPar 12 7) tab12 [1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g55 ⟨trivial, trivial, trivial⟩

theorem a56 : GoodAt (mkPar 12 7) tab12 [2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0001.g56 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57 : GoodAt (mkPar 12 7) tab12 [0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0001.g57 ⟨a56, a55, trivial, trivial⟩

theorem a58 : GoodAt (mkPar 12 7) tab12 [3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g58 ⟨trivial, trivial, trivial⟩

theorem a59 : GoodAt (mkPar 12 7) tab12 [0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g59 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60 : GoodAt (mkPar 12 7) tab12 [4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0001.g60 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a59, trivial⟩

theorem a61 : GoodAt (mkPar 12 7) tab12 [1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0001.g61 ⟨a60, a58, trivial, trivial, a57, trivial⟩

theorem a62 : GoodAt (mkPar 12 7) tab12 [0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0001.g62 ⟨a61, a54, trivial⟩

theorem a63 : GoodAt (mkPar 12 7) tab12 [1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g63 ⟨trivial, trivial, trivial⟩

theorem a64 : GoodAt (mkPar 12 7) tab12 [3, 1] :=
  good_split _ _ 300 _ 2 0 Block0001.g64 ⟨a63, a62, trivial⟩

theorem a65 : GoodAt (mkPar 12 7) tab12 [1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g65 ⟨trivial, trivial, trivial⟩

theorem a66 : GoodAt (mkPar 12 7) tab12 [2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0001.g66 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67 : GoodAt (mkPar 12 7) tab12 [0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0001.g67 ⟨a66, a65, trivial, trivial⟩

theorem a68 : GoodAt (mkPar 12 7) tab12 [1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0001.g68 ⟨trivial, trivial, trivial, trivial⟩

theorem a69 : GoodAt (mkPar 12 7) tab12 [1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g69 ⟨trivial, trivial, trivial⟩

theorem a70 : GoodAt (mkPar 12 7) tab12 [2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0001.g70 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71 : GoodAt (mkPar 12 7) tab12 [0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0001.g71 ⟨a70, a69, trivial, trivial⟩

theorem a72 : GoodAt (mkPar 12 7) tab12 [2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g72 ⟨trivial, a71, trivial⟩

theorem a73 : GoodAt (mkPar 12 7) tab12 [0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g73 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74 : GoodAt (mkPar 12 7) tab12 [0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g74 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75 : GoodAt (mkPar 12 7) tab12 [5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g75 ⟨trivial, a74, trivial⟩

theorem a76 : GoodAt (mkPar 12 7) tab12 [6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0001.g76 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77 : GoodAt (mkPar 12 7) tab12 [3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0001.g77 ⟨a76, a75, trivial, trivial, trivial, trivial, a73, trivial⟩

theorem a78 : GoodAt (mkPar 12 7) tab12 [0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0001.g78 ⟨a77, a72, a68, a67, trivial⟩

theorem a79 : GoodAt (mkPar 12 7) tab12 [0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g79 ⟨trivial, trivial, trivial⟩

theorem a80 : GoodAt (mkPar 12 7) tab12 [4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0002.g80 ⟨trivial, a79, trivial⟩

theorem a81 : GoodAt (mkPar 12 7) tab12 [1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0002.g81 ⟨trivial, trivial, trivial⟩

theorem a82 : GoodAt (mkPar 12 7) tab12 [2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0002.g82 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83 : GoodAt (mkPar 12 7) tab12 [0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0002.g83 ⟨a82, a81, trivial, trivial⟩

theorem a84 : GoodAt (mkPar 12 7) tab12 [5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0002.g84 ⟨trivial, a83, trivial⟩

theorem a85 : GoodAt (mkPar 12 7) tab12 [3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0002.g85 ⟨trivial, trivial, trivial⟩

theorem a86 : GoodAt (mkPar 12 7) tab12 [0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0002.g86 ⟨trivial, a85, trivial, trivial, trivial, trivial⟩

theorem a87 : GoodAt (mkPar 12 7) tab12 [0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0002.g87 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88 : GoodAt (mkPar 12 7) tab12 [7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0002.g88 ⟨trivial, a87, trivial⟩

theorem a89 : GoodAt (mkPar 12 7) tab12 [0, 8, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0002.g89 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90 : GoodAt (mkPar 12 7) tab12 [8, 6, 4, 1] :=
  good_split _ _ 300 _ 11 2046 Block0002.g90 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a89, trivial⟩

theorem a91 : GoodAt (mkPar 12 7) tab12 [6, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block0002.g91 ⟨a90, a88, trivial, trivial, trivial, trivial, trivial, trivial, a86, trivial⟩

theorem a92 : GoodAt (mkPar 12 7) tab12 [4, 1] :=
  good_split _ _ 300 _ 7 14 Block0002.g92 ⟨a91, a84, a80, trivial, trivial, trivial, a78, trivial⟩

theorem a93 : GoodAt (mkPar 12 7) tab12 [1] :=
  good_split _ _ 300 _ 5 6 Block0002.g93 ⟨a92, a64, trivial, trivial, a52, trivial⟩

theorem a94 : GoodAt (mkPar 12 7) tab12 [] :=
  good_split _ _ 300 _ 2 0 Block0002.g94 ⟨a93, a21, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 12 7) tab12 (root (mkPar 12 7)) :=
  good_root _ _ a94

end LinePackings.Census.PackedDisk.Order12.Cycle7
