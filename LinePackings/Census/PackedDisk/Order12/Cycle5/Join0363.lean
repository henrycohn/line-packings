module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1452
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1453
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1454
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1455
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0362

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a58080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1452.g58080 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1452.g58081 ⟨trivial, a58080, trivial⟩

theorem a58082 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1452.g58082 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58083 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1452.g58083 ⟨trivial, trivial, trivial, trivial, trivial, a58082, trivial⟩

theorem a58084 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1452.g58084 ⟨a58083, a58081, a58079, trivial⟩

theorem a58085 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1452.g58085 ⟨trivial, a58084, trivial⟩

theorem a58086 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1452.g58086 ⟨trivial, trivial, trivial, trivial⟩

theorem a58087 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1452.g58087 ⟨a58086, a58085, trivial⟩

theorem a58088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1452.g58088 ⟨trivial, trivial, trivial, trivial⟩

theorem a58089 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1452.g58089 ⟨trivial, a58088, trivial⟩

theorem a58090 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1452.g58090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58091 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1452.g58091 ⟨a58090, a58089, trivial, trivial⟩

theorem a58092 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1452.g58092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58093 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1452.g58093 ⟨a58092, a58091, trivial⟩

theorem a58094 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1452.g58094 ⟨trivial, a58093, trivial⟩

theorem a58095 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1452.g58095 ⟨trivial, trivial, trivial, trivial⟩

theorem a58096 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1452.g58096 ⟨trivial, trivial, trivial, trivial⟩

theorem a58097 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1452.g58097 ⟨trivial, a58096, trivial⟩

theorem a58098 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1452.g58098 ⟨trivial, a58097, trivial, a58095, trivial⟩

theorem a58099 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1452.g58099 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58100 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1452.g58100 ⟨a58099, trivial⟩

theorem a58101 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1452.g58101 ⟨trivial, a58100, trivial⟩

theorem a58102 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1452.g58102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58103 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1452.g58103 ⟨trivial, trivial, a58102, trivial⟩

theorem a58104 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1452.g58104 ⟨trivial, a58103, trivial⟩

theorem a58105 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1452.g58105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58106 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1452.g58106 ⟨a58105, a58104, a58101, trivial, trivial, trivial, a58098, trivial⟩

theorem a58107 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1452.g58107 ⟨a58106, a58094, a58087, trivial, trivial, trivial, a58078, trivial⟩

theorem a58108 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1452.g58108 ⟨a58107, a58065, trivial, trivial, a58050, trivial⟩

theorem a58109 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1452.g58109 ⟨a58108, trivial, trivial⟩

theorem a58110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1452.g58110 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58111 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1452.g58111 ⟨a58110, trivial, trivial⟩

theorem a58112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1452.g58112 ⟨trivial, a58111, trivial⟩

theorem a58113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1452.g58113 ⟨trivial, trivial, trivial⟩

theorem a58114 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1452.g58114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58115 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1452.g58115 ⟨a58114, trivial, trivial, a58113, trivial⟩

theorem a58116 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1452.g58116 ⟨a58115, a58112, trivial⟩

theorem a58117 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1452.g58117 ⟨trivial, trivial, trivial, trivial⟩

theorem a58118 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1452.g58118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58119 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1452.g58119 ⟨a58118, trivial, trivial, trivial, a58117, trivial⟩

theorem a58120 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1453.g58120 ⟨a58119, a58116, trivial⟩

theorem a58121 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58121 ⟨trivial, a58120, trivial⟩

theorem a58122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1453.g58122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58123 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1453.g58123 ⟨a58122, trivial, trivial⟩

theorem a58124 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58124 ⟨trivial, a58123, trivial⟩

theorem a58125 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1453.g58125 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58126 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1453.g58126 ⟨a58125, a58124, trivial⟩

theorem a58127 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1453.g58127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58128 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1453.g58128 ⟨a58127, trivial, a58126, trivial⟩

theorem a58129 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1453.g58129 ⟨trivial, trivial, trivial, trivial⟩

theorem a58130 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58130 ⟨trivial, a58129, trivial⟩

theorem a58131 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1453.g58131 ⟨trivial, trivial, trivial, trivial⟩

theorem a58132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58132 ⟨trivial, a58131, trivial⟩

theorem a58133 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1453.g58133 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58134 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1453.g58134 ⟨a58133, a58132, trivial⟩

theorem a58135 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1453.g58135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58136 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1453.g58136 ⟨a58135, trivial, a58134, trivial⟩

theorem a58137 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58137 ⟨trivial, a58136, trivial⟩

theorem a58138 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1453.g58138 ⟨trivial, trivial, trivial, trivial⟩

theorem a58139 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1453.g58139 ⟨trivial, trivial, trivial, a58138, trivial⟩

theorem a58140 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1453.g58140 ⟨trivial, trivial, trivial, trivial⟩

theorem a58141 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1453.g58141 ⟨trivial, trivial, trivial, a58140, trivial⟩

theorem a58142 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58142 ⟨trivial, a58141, trivial⟩

theorem a58143 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1453.g58143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58144 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 126 Block1453.g58144 ⟨a58143, a58142, trivial, trivial, trivial, trivial, trivial, trivial, a58139, trivial⟩

theorem a58145 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 22 Block1453.g58145 ⟨a58144, a58137, trivial, a58130, trivial, trivial, a58128, trivial⟩

theorem a58146 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1453.g58146 ⟨a58145, a58121, trivial, trivial⟩

theorem a58147 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1453.g58147 ⟨trivial, trivial, trivial⟩

theorem a58148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1453.g58148 ⟨trivial, trivial, a58147, trivial⟩

theorem a58149 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1453.g58149 ⟨trivial, trivial, trivial, trivial⟩

theorem a58150 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1453.g58150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58151 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1453.g58151 ⟨a58150, a58149, trivial⟩

theorem a58152 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58152 ⟨trivial, a58151, trivial⟩

theorem a58153 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1453.g58153 ⟨trivial, trivial, trivial, trivial⟩

theorem a58154 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58154 ⟨trivial, a58153, trivial⟩

theorem a58155 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1453.g58155 ⟨trivial, a58154, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58156 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1453.g58156 ⟨a58155, a58152, trivial, trivial, trivial, a58148, trivial⟩

theorem a58157 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1453.g58157 ⟨a58156, trivial, trivial⟩

theorem a58158 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1453.g58158 ⟨trivial, a58157, trivial⟩

theorem a58159 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1453.g58159 ⟨trivial, trivial, trivial, trivial⟩

theorem a58160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58160 ⟨trivial, a58159, trivial⟩

theorem a58161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1454.g58161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58162 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1454.g58162 ⟨a58161, a58160, trivial⟩

theorem a58163 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1454.g58163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58164 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1454.g58164 ⟨a58163, trivial, a58162, trivial⟩

theorem a58165 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58165 ⟨trivial, a58164, trivial⟩

theorem a58166 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1454.g58166 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58167 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1454.g58167 ⟨trivial, trivial, trivial, trivial⟩

theorem a58168 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1454.g58168 ⟨trivial, trivial, trivial, a58167, trivial⟩

theorem a58169 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58169 ⟨trivial, a58168, trivial⟩

theorem a58170 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1454.g58170 ⟨trivial, a58169, trivial, trivial, trivial, trivial, trivial, a58166, trivial⟩

theorem a58171 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1454.g58171 ⟨a58170, a58165, trivial, trivial, trivial⟩

theorem a58172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1454.g58172 ⟨trivial, trivial, trivial, trivial⟩

theorem a58173 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1454.g58173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58174 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1454.g58174 ⟨a58173, trivial, a58172, trivial⟩

theorem a58175 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58175 ⟨trivial, a58174, trivial⟩

theorem a58176 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1454.g58176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58177 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1454.g58177 ⟨a58176, a58175, trivial, trivial, trivial⟩

theorem a58178 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58178 ⟨trivial, a58177, trivial⟩

theorem a58179 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58179 ⟨trivial, a58178, trivial⟩

theorem a58180 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1454.g58180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58181 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1454.g58181 ⟨a58180, trivial, trivial⟩

theorem a58182 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58182 ⟨trivial, a58181, trivial⟩

theorem a58183 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58183 ⟨trivial, a58182, trivial⟩

theorem a58184 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1454.g58184 ⟨trivial, trivial, trivial, trivial⟩

theorem a58185 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58185 ⟨trivial, a58184, trivial⟩

theorem a58186 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1454.g58186 ⟨trivial, a58185, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58187 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1454.g58187 ⟨a58186, a58183, trivial, trivial⟩

theorem a58188 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58188 ⟨trivial, a58187, trivial⟩

theorem a58189 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1454.g58189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58190 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58190 ⟨trivial, a58189, trivial⟩

theorem a58191 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1454.g58191 ⟨trivial, a58190, trivial, trivial, trivial, trivial⟩

theorem a58192 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1454.g58192 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58193 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58193 ⟨trivial, a58192, trivial⟩

theorem a58194 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1454.g58194 ⟨trivial, a58193, trivial, trivial, trivial, trivial⟩

theorem a58195 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58195 ⟨trivial, a58194, trivial⟩

theorem a58196 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58196 ⟨trivial, a58195, trivial⟩

theorem a58197 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1454.g58197 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58198 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1454.g58198 ⟨trivial, a58197, trivial⟩

theorem a58199 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1454.g58199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58200 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1455.g58200 ⟨a58199, a58198, a58196, trivial, trivial, trivial, trivial, a58191, trivial⟩

theorem a58201 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1455.g58201 ⟨a58200, a58188, a58179, trivial, trivial, trivial, a58171, trivial⟩

theorem a58202 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1455.g58202 ⟨a58201, a58158, trivial, trivial, a58146, trivial⟩

theorem a58203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1455.g58203 ⟨a58202, a58109, trivial⟩

theorem a58204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1455.g58204 ⟨trivial, trivial, trivial⟩

theorem a58205 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1455.g58205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58206 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1455.g58206 ⟨a58205, trivial, trivial, trivial, a58204, trivial⟩

theorem a58207 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1455.g58207 ⟨a58206, trivial, trivial⟩

theorem a58208 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1455.g58208 ⟨trivial, trivial, trivial, trivial⟩

theorem a58209 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1455.g58209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58210 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1455.g58210 ⟨a58209, trivial, trivial, trivial, a58208, trivial⟩

theorem a58211 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1455.g58211 ⟨a58210, a58207, trivial⟩

theorem a58212 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1455.g58212 ⟨trivial, a58211, trivial⟩

theorem a58213 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1455.g58213 ⟨a58212, a58203, trivial⟩

theorem a58214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1455.g58214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58215 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1455.g58215 ⟨trivial, a58214, trivial⟩

theorem a58216 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1455.g58216 ⟨trivial, a58215, trivial⟩

theorem a58217 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1455.g58217 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58218 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1455.g58218 ⟨a58217, a58216, trivial⟩

theorem a58219 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1455.g58219 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58220 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1455.g58220 ⟨trivial, trivial, a58219, trivial⟩

theorem a58221 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1455.g58221 ⟨trivial, trivial, trivial⟩

theorem a58222 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1455.g58222 ⟨trivial, trivial, a58221, trivial⟩

theorem a58223 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1455.g58223 ⟨trivial, trivial, trivial, trivial⟩

theorem a58224 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1455.g58224 ⟨trivial, trivial, trivial, trivial⟩

theorem a58225 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1455.g58225 ⟨trivial, a58224, trivial⟩

theorem a58226 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1455.g58226 ⟨trivial, a58225, trivial⟩

theorem a58227 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1455.g58227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58228 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1455.g58228 ⟨a58227, a58226, trivial, a58223, trivial, trivial, trivial, a58222, trivial⟩

theorem a58229 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1455.g58229 ⟨a58228, a58220, trivial, trivial, a58218, trivial⟩

theorem a58230 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1455.g58230 ⟨a58229, trivial, trivial⟩

theorem a58231 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1455.g58231 ⟨trivial, trivial, trivial⟩

theorem a58232 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1455.g58232 ⟨trivial, a58231, trivial⟩

theorem a58233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1455.g58233 ⟨trivial, a58232, trivial⟩

theorem a58234 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1455.g58234 ⟨trivial, trivial, trivial⟩

theorem a58235 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1455.g58235 ⟨trivial, a58234, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58236 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1455.g58236 ⟨a58235, a58233, trivial, trivial⟩

theorem a58237 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1455.g58237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58238 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1455.g58238 ⟨a58237, trivial, trivial⟩

theorem a58239 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1455.g58239 ⟨trivial, a58238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
