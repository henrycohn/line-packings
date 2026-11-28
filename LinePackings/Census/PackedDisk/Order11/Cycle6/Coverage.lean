module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle6.Block0000
public import LinePackings.Census.PackedDisk.Order11.Cycle6.Block0001

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle6

theorem a0 : GoodAt (mkPar 11 6) tab11 [2, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g0 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1 : GoodAt (mkPar 11 6) tab11 [1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g1 ⟨a0, trivial, trivial, trivial⟩

theorem a2 : GoodAt (mkPar 11 6) tab11 [0, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g2 ⟨a1, trivial, trivial⟩

theorem a3 : GoodAt (mkPar 11 6) tab11 [1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g3 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4 : GoodAt (mkPar 11 6) tab11 [0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0000.g4 ⟨a3, trivial, trivial⟩

theorem a5 : GoodAt (mkPar 11 6) tab11 [0, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0000.g5 ⟨trivial, trivial, trivial, trivial⟩

theorem a6 : GoodAt (mkPar 11 6) tab11 [3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g6 ⟨trivial, trivial, trivial⟩

theorem a7 : GoodAt (mkPar 11 6) tab11 [4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0000.g7 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8 : GoodAt (mkPar 11 6) tab11 [1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0000.g8 ⟨a7, a6, trivial, trivial, a5, trivial⟩

theorem a9 : GoodAt (mkPar 11 6) tab11 [0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0000.g9 ⟨a8, a4, trivial⟩

theorem a10 : GoodAt (mkPar 11 6) tab11 [2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0000.g10 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a11 : GoodAt (mkPar 11 6) tab11 [0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0000.g11 ⟨a10, trivial, trivial, trivial⟩

theorem a12 : GoodAt (mkPar 11 6) tab11 [4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0000.g12 ⟨trivial, trivial, trivial⟩

theorem a13 : GoodAt (mkPar 11 6) tab11 [0, 5, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0000.g13 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14 : GoodAt (mkPar 11 6) tab11 [5, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0000.g14 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a13, trivial⟩

theorem a15 : GoodAt (mkPar 11 6) tab11 [3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0000.g15 ⟨a14, a12, trivial, trivial, trivial, a11, trivial⟩

theorem a16 : GoodAt (mkPar 11 6) tab11 [1, 0] :=
  good_split _ _ 300 _ 4 6 Block0000.g16 ⟨a15, trivial, trivial, a9, trivial⟩

theorem a17 : GoodAt (mkPar 11 6) tab11 [0] :=
  good_split _ _ 300 _ 2 0 Block0000.g17 ⟨a16, a2, trivial⟩

theorem a18 : GoodAt (mkPar 11 6) tab11 [4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0000.g18 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19 : GoodAt (mkPar 11 6) tab11 [1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0000.g19 ⟨a18, trivial, trivial, trivial, trivial, trivial⟩

theorem a20 : GoodAt (mkPar 11 6) tab11 [0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0000.g20 ⟨a19, trivial, trivial⟩

theorem a21 : GoodAt (mkPar 11 6) tab11 [1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0000.g21 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22 : GoodAt (mkPar 11 6) tab11 [0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0000.g22 ⟨a21, trivial, trivial⟩

theorem a23 : GoodAt (mkPar 11 6) tab11 [0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0000.g23 ⟨trivial, trivial, trivial, trivial⟩

theorem a24 : GoodAt (mkPar 11 6) tab11 [4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0000.g24 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25 : GoodAt (mkPar 11 6) tab11 [1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0000.g25 ⟨a24, trivial, trivial, trivial, a23, trivial⟩

theorem a26 : GoodAt (mkPar 11 6) tab11 [0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0000.g26 ⟨a25, a22, trivial⟩

theorem a27 : GoodAt (mkPar 11 6) tab11 [1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0000.g27 ⟨trivial, a26, trivial⟩

theorem a28 : GoodAt (mkPar 11 6) tab11 [1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0000.g28 ⟨trivial, trivial, trivial⟩

theorem a29 : GoodAt (mkPar 11 6) tab11 [2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0000.g29 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30 : GoodAt (mkPar 11 6) tab11 [0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0000.g30 ⟨a29, a28, trivial, trivial⟩

theorem a31 : GoodAt (mkPar 11 6) tab11 [2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0000.g31 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32 : GoodAt (mkPar 11 6) tab11 [0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0000.g32 ⟨a31, trivial, trivial, trivial⟩

theorem a33 : GoodAt (mkPar 11 6) tab11 [4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0000.g33 ⟨trivial, a32, trivial⟩

theorem a34 : GoodAt (mkPar 11 6) tab11 [0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0000.g34 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a35 : GoodAt (mkPar 11 6) tab11 [0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0000.g35 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a36 : GoodAt (mkPar 11 6) tab11 [6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0000.g36 ⟨trivial, a35, trivial⟩

theorem a37 : GoodAt (mkPar 11 6) tab11 [5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0000.g37 ⟨trivial, a36, trivial, trivial, trivial, trivial, trivial, a34, trivial⟩

theorem a38 : GoodAt (mkPar 11 6) tab11 [2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0000.g38 ⟨a37, a33, trivial, trivial, trivial, a30, trivial⟩

theorem a39 : GoodAt (mkPar 11 6) tab11 [0, 1] :=
  good_split _ _ 300 _ 3 0 Block0000.g39 ⟨a38, a27, a20, trivial⟩

theorem a40 : GoodAt (mkPar 11 6) tab11 [1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g40 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41 : GoodAt (mkPar 11 6) tab11 [0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0001.g41 ⟨a40, trivial, trivial⟩

theorem a42 : GoodAt (mkPar 11 6) tab11 [0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0001.g42 ⟨trivial, trivial, trivial, trivial⟩

theorem a43 : GoodAt (mkPar 11 6) tab11 [3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g43 ⟨trivial, trivial, trivial⟩

theorem a44 : GoodAt (mkPar 11 6) tab11 [4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0001.g44 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45 : GoodAt (mkPar 11 6) tab11 [1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0001.g45 ⟨a44, a43, trivial, trivial, a42, trivial⟩

theorem a46 : GoodAt (mkPar 11 6) tab11 [0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0001.g46 ⟨a45, a41, trivial⟩

theorem a47 : GoodAt (mkPar 11 6) tab11 [3, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g47 ⟨trivial, a46, trivial⟩

theorem a48 : GoodAt (mkPar 11 6) tab11 [0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0001.g48 ⟨trivial, trivial, trivial, trivial⟩

theorem a49 : GoodAt (mkPar 11 6) tab11 [1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0001.g49 ⟨trivial, trivial, trivial, trivial⟩

theorem a50 : GoodAt (mkPar 11 6) tab11 [2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0001.g50 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51 : GoodAt (mkPar 11 6) tab11 [0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0001.g51 ⟨a50, trivial, trivial, trivial⟩

theorem a52 : GoodAt (mkPar 11 6) tab11 [2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g52 ⟨trivial, a51, trivial⟩

theorem a53 : GoodAt (mkPar 11 6) tab11 [0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g53 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54 : GoodAt (mkPar 11 6) tab11 [5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g54 ⟨trivial, a53, trivial⟩

theorem a55 : GoodAt (mkPar 11 6) tab11 [6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0001.g55 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56 : GoodAt (mkPar 11 6) tab11 [3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block0001.g56 ⟨a55, a54, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57 : GoodAt (mkPar 11 6) tab11 [0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0001.g57 ⟨a56, a52, a49, a48, trivial⟩

theorem a58 : GoodAt (mkPar 11 6) tab11 [0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0001.g58 ⟨trivial, trivial, trivial⟩

theorem a59 : GoodAt (mkPar 11 6) tab11 [4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g59 ⟨trivial, a58, trivial⟩

theorem a60 : GoodAt (mkPar 11 6) tab11 [2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0001.g60 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61 : GoodAt (mkPar 11 6) tab11 [0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0001.g61 ⟨a60, trivial, trivial, trivial⟩

theorem a62 : GoodAt (mkPar 11 6) tab11 [5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g62 ⟨trivial, a61, trivial⟩

theorem a63 : GoodAt (mkPar 11 6) tab11 [0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0001.g63 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64 : GoodAt (mkPar 11 6) tab11 [0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0001.g64 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65 : GoodAt (mkPar 11 6) tab11 [7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0001.g65 ⟨trivial, a64, trivial⟩

theorem a66 : GoodAt (mkPar 11 6) tab11 [8, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block0001.g66 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67 : GoodAt (mkPar 11 6) tab11 [6, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block0001.g67 ⟨a66, a65, trivial, trivial, trivial, trivial, trivial, trivial, a63, trivial⟩

theorem a68 : GoodAt (mkPar 11 6) tab11 [4, 1] :=
  good_split _ _ 300 _ 7 14 Block0001.g68 ⟨a67, a62, a59, trivial, trivial, trivial, a57, trivial⟩

theorem a69 : GoodAt (mkPar 11 6) tab11 [1] :=
  good_split _ _ 300 _ 5 6 Block0001.g69 ⟨a68, a47, trivial, trivial, a39, trivial⟩

theorem a70 : GoodAt (mkPar 11 6) tab11 [] :=
  good_split _ _ 300 _ 2 0 Block0001.g70 ⟨a69, a17, trivial⟩

/-- Every reachable leaf from this cycle matches a signed map. -/
theorem census : Good (mkPar 11 6) tab11 (root (mkPar 11 6)) :=
  good_root _ _ a70

end LinePackings.Census.PackedDisk.Order11.Cycle6
