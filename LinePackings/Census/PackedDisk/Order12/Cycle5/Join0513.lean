module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2052
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2053
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2054
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2055
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0512

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a82080 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2052.g82080 ⟨trivial, trivial, trivial, a82079, trivial⟩

theorem a82081 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2052.g82081 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2052.g82082 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82083 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2052.g82083 ⟨trivial, a82082, trivial⟩

theorem a82084 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2052.g82084 ⟨trivial, a82083, a82081, trivial⟩

theorem a82085 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2052.g82085 ⟨a82084, trivial⟩

theorem a82086 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2052.g82086 ⟨trivial, a82085, trivial, trivial⟩

theorem a82087 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2052.g82087 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82088 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2052.g82088 ⟨trivial, trivial, a82087, trivial⟩

theorem a82089 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2052.g82089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82090 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2052.g82090 ⟨a82089, trivial, a82088, trivial⟩

theorem a82091 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2052.g82091 ⟨trivial, a82090, trivial⟩

theorem a82092 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2052.g82092 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82093 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2052.g82093 ⟨a82092, a82091, trivial, trivial, trivial⟩

theorem a82094 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2052.g82094 ⟨trivial, trivial, trivial, trivial⟩

theorem a82095 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2052.g82095 ⟨trivial, a82094, trivial⟩

theorem a82096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2052.g82096 ⟨trivial, a82095, trivial, trivial, trivial⟩

theorem a82097 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2052.g82097 ⟨trivial, a82096, trivial⟩

theorem a82098 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2052.g82098 ⟨trivial, a82097, a82093, trivial⟩

theorem a82099 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2052.g82099 ⟨trivial, a82098, trivial⟩

theorem a82100 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2052.g82100 ⟨trivial, trivial, trivial, trivial⟩

theorem a82101 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2052.g82101 ⟨a82100, trivial⟩

theorem a82102 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2052.g82102 ⟨a82101, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82103 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2052.g82103 ⟨a82102, a82099, trivial, a82086, trivial, trivial, trivial, a82080, trivial⟩

theorem a82104 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2052.g82104 ⟨a82103, a82075, a82049, a82039, trivial, trivial, a82026, trivial⟩

theorem a82105 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2052.g82105 ⟨a82104, trivial, trivial, a82023, trivial⟩

theorem a82106 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2052.g82106 ⟨a82105, trivial, trivial⟩

theorem a82107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2052.g82107 ⟨trivial, trivial, trivial, trivial⟩

theorem a82108 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2052.g82108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82109 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2052.g82109 ⟨a82108, trivial, trivial, trivial, a82107, trivial⟩

theorem a82110 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2052.g82110 ⟨a82109, trivial, trivial⟩

theorem a82111 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2052.g82111 ⟨trivial, trivial, trivial, trivial⟩

theorem a82112 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2052.g82112 ⟨trivial, trivial, trivial, trivial, a82111, trivial⟩

theorem a82113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2052.g82113 ⟨a82112, a82110, trivial⟩

theorem a82114 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2052.g82114 ⟨trivial, a82113, trivial⟩

theorem a82115 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2052.g82115 ⟨trivial, trivial, trivial, trivial⟩

theorem a82116 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2052.g82116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82117 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2052.g82117 ⟨a82116, trivial, trivial⟩

theorem a82118 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2052.g82118 ⟨trivial, trivial, a82117, trivial⟩

theorem a82119 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2052.g82119 ⟨trivial, a82118, trivial⟩

theorem a82120 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2053.g82120 ⟨trivial, trivial, trivial, trivial⟩

theorem a82121 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2053.g82121 ⟨trivial, trivial, trivial, a82120, trivial⟩

theorem a82122 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82122 ⟨trivial, a82121, trivial⟩

theorem a82123 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 767 Block2053.g82123 ⟨trivial, a82122, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82124 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2053.g82124 ⟨a82123, a82119, trivial, trivial, trivial, a82115, trivial⟩

theorem a82125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2053.g82125 ⟨a82124, a82114, trivial, trivial⟩

theorem a82126 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2053.g82126 ⟨trivial, trivial, trivial, trivial⟩

theorem a82127 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2053.g82127 ⟨trivial, trivial, trivial, trivial⟩

theorem a82128 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2053.g82128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2053.g82129 ⟨a82128, trivial, a82127, trivial⟩

theorem a82130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82130 ⟨trivial, a82129, trivial⟩

theorem a82131 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2053.g82131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82132 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2053.g82132 ⟨a82131, a82130, trivial, trivial⟩

theorem a82133 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82133 ⟨trivial, a82132, trivial⟩

theorem a82134 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82134 ⟨trivial, a82133, trivial⟩

theorem a82135 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2053.g82135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82136 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2053.g82136 ⟨trivial, trivial, a82135, trivial⟩

theorem a82137 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82137 ⟨trivial, a82136, trivial⟩

theorem a82138 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2053.g82138 ⟨trivial, a82137, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82139 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2053.g82139 ⟨a82138, a82134, trivial, trivial, a82126, trivial⟩

theorem a82140 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2053.g82140 ⟨a82139, trivial, trivial⟩

theorem a82141 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82141 ⟨trivial, a82140, trivial⟩

theorem a82142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2053.g82142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82143 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2053.g82143 ⟨a82142, trivial, trivial⟩

theorem a82144 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2053.g82144 ⟨trivial, trivial, a82143, trivial⟩

theorem a82145 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82145 ⟨trivial, a82144, trivial⟩

theorem a82146 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2053.g82146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82147 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2053.g82147 ⟨a82146, a82145, trivial, trivial, trivial⟩

theorem a82148 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2053.g82148 ⟨trivial, trivial, trivial, trivial⟩

theorem a82149 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82149 ⟨trivial, a82148, trivial⟩

theorem a82150 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2053.g82150 ⟨trivial, a82149, trivial, trivial⟩

theorem a82151 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2053.g82151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82152 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2053.g82152 ⟨a82151, trivial, trivial⟩

theorem a82153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82153 ⟨trivial, a82152, trivial⟩

theorem a82154 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82154 ⟨trivial, a82153, trivial⟩

theorem a82155 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2053.g82155 ⟨trivial, trivial, trivial, trivial⟩

theorem a82156 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2053.g82156 ⟨trivial, trivial, a82155, trivial⟩

theorem a82157 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2053.g82157 ⟨trivial, a82156, trivial⟩

theorem a82158 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2053.g82158 ⟨trivial, a82157, trivial, trivial, trivial, trivial, trivial⟩

theorem a82159 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2053.g82159 ⟨a82158, a82154, trivial, trivial⟩

theorem a82160 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82160 ⟨trivial, a82159, trivial⟩

theorem a82161 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2054.g82161 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82162 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82162 ⟨trivial, a82161, trivial⟩

theorem a82163 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2054.g82163 ⟨trivial, a82162, trivial, trivial, trivial⟩

theorem a82164 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2054.g82164 ⟨a82163, trivial⟩

theorem a82165 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2054.g82165 ⟨trivial, a82164, trivial, trivial⟩

theorem a82166 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2054.g82166 ⟨trivial, trivial, a82165, trivial⟩

theorem a82167 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2054.g82167 ⟨trivial, trivial, trivial, trivial⟩

theorem a82168 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2054.g82168 ⟨trivial, trivial, a82167, trivial⟩

theorem a82169 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82169 ⟨trivial, a82168, trivial⟩

theorem a82170 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2054.g82170 ⟨trivial, a82169, trivial, trivial, trivial⟩

theorem a82171 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82171 ⟨trivial, a82170, trivial⟩

theorem a82172 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 367 Block2054.g82172 ⟨trivial, a82171, trivial, trivial, a82166, trivial, trivial, trivial, trivial, trivial⟩

theorem a82173 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2054.g82173 ⟨a82172, a82160, trivial, a82150, trivial, trivial, trivial, a82147, trivial⟩

theorem a82174 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2054.g82174 ⟨a82173, a82141, trivial, trivial, a82125, trivial⟩

theorem a82175 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2054.g82175 ⟨a82174, a82106, trivial⟩

theorem a82176 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2054.g82176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82177 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2054.g82177 ⟨a82176, trivial, trivial⟩

theorem a82178 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82178 ⟨trivial, a82177, trivial⟩

theorem a82179 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82179 ⟨trivial, a82178, trivial⟩

theorem a82180 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2054.g82180 ⟨trivial, trivial, trivial⟩

theorem a82181 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2054.g82181 ⟨trivial, trivial, trivial, trivial⟩

theorem a82182 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82182 ⟨trivial, a82181, trivial⟩

theorem a82183 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82183 ⟨trivial, a82182, trivial⟩

theorem a82184 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2054.g82184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82185 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 63 Block2054.g82185 ⟨a82184, a82183, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82186 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2054.g82186 ⟨a82185, a82180, trivial, trivial, a82179, trivial⟩

theorem a82187 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2054.g82187 ⟨a82186, trivial, trivial⟩

theorem a82188 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2054.g82188 ⟨trivial, trivial, trivial⟩

theorem a82189 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82189 ⟨trivial, a82188, trivial⟩

theorem a82190 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2054.g82190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2054.g82191 ⟨a82190, a82189, trivial, trivial⟩

theorem a82192 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2054.g82192 ⟨trivial, trivial, trivial⟩

theorem a82193 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82193 ⟨trivial, a82192, trivial⟩

theorem a82194 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2054.g82194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82195 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2054.g82195 ⟨a82194, a82193, trivial, trivial, a82191, trivial⟩

theorem a82196 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2054.g82196 ⟨a82195, a82187, trivial⟩

theorem a82197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2054.g82197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82198 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2054.g82198 ⟨a82197, trivial, trivial⟩

theorem a82199 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2054.g82199 ⟨trivial, a82198, trivial⟩

theorem a82200 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2055.g82200 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82201 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2055.g82201 ⟨a82200, a82199, trivial⟩

theorem a82202 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2055.g82202 ⟨trivial, trivial, trivial, trivial⟩

theorem a82203 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82203 ⟨trivial, a82202, trivial⟩

theorem a82204 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2055.g82204 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82205 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2055.g82205 ⟨a82204, a82203, trivial⟩

theorem a82206 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82206 ⟨trivial, a82205, trivial⟩

theorem a82207 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2055.g82207 ⟨trivial, trivial, trivial, trivial⟩

theorem a82208 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2055.g82208 ⟨trivial, trivial, a82207, trivial⟩

theorem a82209 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82209 ⟨trivial, a82208, trivial⟩

theorem a82210 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2055.g82210 ⟨trivial, a82209, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82211 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2055.g82211 ⟨a82210, a82206, trivial, trivial, trivial, a82201, trivial⟩

theorem a82212 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2055.g82212 ⟨a82211, trivial, trivial⟩

theorem a82213 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2055.g82213 ⟨trivial, trivial, trivial⟩

theorem a82214 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82214 ⟨trivial, a82213, trivial⟩

theorem a82215 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82215 ⟨trivial, a82214, trivial⟩

theorem a82216 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2055.g82216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2055.g82217 ⟨a82216, a82215, trivial, trivial⟩

theorem a82218 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2055.g82218 ⟨trivial, trivial, trivial⟩

theorem a82219 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82219 ⟨trivial, a82218, trivial⟩

theorem a82220 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2055.g82220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82221 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2055.g82221 ⟨a82220, a82219, trivial, trivial⟩

theorem a82222 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82222 ⟨trivial, a82221, trivial⟩

theorem a82223 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2055.g82223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82224 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2055.g82224 ⟨a82223, a82222, trivial, trivial, a82217, trivial⟩

theorem a82225 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2055.g82225 ⟨a82224, a82212, trivial⟩

theorem a82226 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82226 ⟨trivial, a82225, trivial⟩

theorem a82227 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2055.g82227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82228 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2055.g82228 ⟨a82227, trivial, trivial⟩

theorem a82229 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2055.g82229 ⟨trivial, trivial, a82228, trivial⟩

theorem a82230 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2055.g82230 ⟨trivial, trivial, trivial⟩

theorem a82231 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2055.g82231 ⟨trivial, trivial, trivial, trivial⟩

theorem a82232 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82232 ⟨trivial, a82231, trivial⟩

theorem a82233 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2055.g82233 ⟨trivial, trivial, trivial, trivial⟩

theorem a82234 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2055.g82234 ⟨trivial, trivial, trivial, trivial, a82233, trivial⟩

theorem a82235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2055.g82235 ⟨a82234, a82232, trivial⟩

theorem a82236 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82236 ⟨trivial, a82235, trivial⟩

theorem a82237 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2055.g82237 ⟨trivial, trivial, trivial, trivial⟩

theorem a82238 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2055.g82238 ⟨trivial, a82237, trivial⟩

theorem a82239 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2055.g82239 ⟨trivial, a82238, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
