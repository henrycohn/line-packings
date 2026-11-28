module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1652
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1653
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1654
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1655
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0412

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a66080 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1652.g66080 ⟨trivial, trivial, a66079, trivial⟩

theorem a66081 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1652.g66081 ⟨trivial, a66080, trivial⟩

theorem a66082 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1652.g66082 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66083 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1652.g66083 ⟨trivial, trivial, trivial, trivial⟩

theorem a66084 : GoodAt (mkPar 12 5) tab12 [7, 7, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1652.g66084 ⟨a66083, trivial⟩

theorem a66085 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block1652.g66085 ⟨a66084, trivial, trivial, trivial, trivial, trivial, trivial, a66082, trivial⟩

theorem a66086 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1652.g66086 ⟨a66085, a66081, trivial, trivial, trivial, trivial, trivial, a66077, trivial⟩

theorem a66087 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1652.g66087 ⟨a66086, a66073, trivial, trivial⟩

theorem a66088 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1652.g66088 ⟨trivial, a66087, trivial⟩

theorem a66089 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1652.g66089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66090 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1652.g66090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66091 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1652.g66091 ⟨a66090, a66089, trivial, trivial⟩

theorem a66092 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1652.g66092 ⟨trivial, trivial, trivial, trivial⟩

theorem a66093 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1652.g66093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66094 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1652.g66094 ⟨trivial, trivial, a66093, trivial⟩

theorem a66095 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1652.g66095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66096 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1652.g66096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66097 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1652.g66097 ⟨trivial, trivial, a66096, trivial⟩

theorem a66098 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1652.g66098 ⟨trivial, trivial, a66097, trivial⟩

theorem a66099 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1652.g66099 ⟨trivial, a66098, trivial⟩

theorem a66100 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1652.g66100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66101 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1652.g66101 ⟨a66100, a66099, a66095, trivial, trivial⟩

theorem a66102 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1652.g66102 ⟨trivial, a66101, trivial⟩

theorem a66103 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1652.g66103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66104 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1652.g66104 ⟨a66103, a66102, a66094, a66092, trivial, trivial, a66091, trivial⟩

theorem a66105 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block1652.g66105 ⟨a66104, a66088, a66071, a66067, trivial, trivial⟩

theorem a66106 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1652.g66106 ⟨a66105, trivial, trivial⟩

theorem a66107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1652.g66107 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66108 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1652.g66108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66109 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1652.g66109 ⟨a66108, trivial, trivial, trivial⟩

theorem a66110 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1652.g66110 ⟨trivial, a66109, trivial⟩

theorem a66111 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1652.g66111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66112 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1652.g66112 ⟨a66111, a66110, trivial, trivial, trivial, trivial, trivial, a66107, trivial⟩

theorem a66113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1652.g66113 ⟨a66112, trivial, trivial⟩

theorem a66114 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1652.g66114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66115 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1652.g66115 ⟨a66114, trivial, trivial, trivial⟩

theorem a66116 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1652.g66116 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66117 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1652.g66117 ⟨trivial, trivial, a66116, trivial⟩

theorem a66118 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1652.g66118 ⟨trivial, trivial, trivial, a66117, trivial⟩

theorem a66119 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1652.g66119 ⟨trivial, trivial, trivial, trivial⟩

theorem a66120 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66120 ⟨trivial, a66119, trivial⟩

theorem a66121 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1653.g66121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66122 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1653.g66122 ⟨a66121, a66120, trivial, trivial, trivial, trivial, trivial, a66118, trivial⟩

theorem a66123 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1653.g66123 ⟨a66122, a66115, trivial, trivial⟩

theorem a66124 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66124 ⟨trivial, a66123, trivial⟩

theorem a66125 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1653.g66125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66126 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1653.g66126 ⟨trivial, trivial, trivial, trivial⟩

theorem a66127 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66127 ⟨trivial, a66126, trivial⟩

theorem a66128 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1653.g66128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66129 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1653.g66129 ⟨a66128, a66127, trivial, trivial, trivial⟩

theorem a66130 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66130 ⟨trivial, a66129, trivial⟩

theorem a66131 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1653.g66131 ⟨trivial, a66130, trivial, trivial, trivial, trivial, trivial, a66125, trivial⟩

theorem a66132 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1653.g66132 ⟨a66131, a66124, trivial, trivial⟩

theorem a66133 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66133 ⟨trivial, a66132, trivial⟩

theorem a66134 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1653.g66134 ⟨trivial, trivial, trivial, trivial⟩

theorem a66135 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66135 ⟨trivial, a66134, trivial⟩

theorem a66136 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1653.g66136 ⟨trivial, a66135, trivial, trivial⟩

theorem a66137 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1653.g66137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66138 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1653.g66138 ⟨a66137, trivial, trivial, trivial, trivial⟩

theorem a66139 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66139 ⟨trivial, a66138, trivial⟩

theorem a66140 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1653.g66140 ⟨trivial, a66139, trivial, trivial, trivial⟩

theorem a66141 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66141 ⟨trivial, a66140, trivial⟩

theorem a66142 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1653.g66142 ⟨trivial, a66141, trivial, trivial, trivial, trivial, a66136, trivial⟩

theorem a66143 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1653.g66143 ⟨a66142, a66133, trivial, trivial, a66113, trivial⟩

theorem a66144 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1653.g66144 ⟨a66143, a66106, trivial⟩

theorem a66145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1653.g66145 ⟨trivial, trivial, trivial⟩

theorem a66146 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66146 ⟨trivial, a66145, trivial⟩

theorem a66147 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1653.g66147 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66148 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1653.g66148 ⟨a66147, trivial⟩

theorem a66149 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1653.g66149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66150 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block1653.g66150 ⟨trivial, trivial, a66149, a66148, trivial⟩

theorem a66151 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1653.g66151 ⟨trivial, trivial, trivial, trivial⟩

theorem a66152 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1653.g66152 ⟨trivial, trivial, trivial, trivial⟩

theorem a66153 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1653.g66153 ⟨trivial, a66152, trivial, trivial⟩

theorem a66154 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1653.g66154 ⟨trivial, a66153, trivial⟩

theorem a66155 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1653.g66155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66156 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1653.g66156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a66155, trivial⟩

theorem a66157 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1653.g66157 ⟨a66156, a66154, a66151, trivial, trivial, trivial, a66150, trivial⟩

theorem a66158 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1653.g66158 ⟨a66157, a66146, trivial, trivial⟩

theorem a66159 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1653.g66159 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66160 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66160 ⟨trivial, a66159, trivial⟩

theorem a66161 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1654.g66161 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66162 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1654.g66162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1654.g66163 ⟨a66162, a66161, a66160, trivial⟩

theorem a66164 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66164 ⟨trivial, a66163, trivial⟩

theorem a66165 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1654.g66165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66166 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1654.g66166 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66167 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66167 ⟨trivial, a66166, trivial⟩

theorem a66168 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1654.g66168 ⟨trivial, a66167, trivial, trivial, trivial, trivial, trivial, a66165, trivial⟩

theorem a66169 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1654.g66169 ⟨a66168, a66164, trivial, trivial, trivial⟩

theorem a66170 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66170 ⟨trivial, a66169, trivial⟩

theorem a66171 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1654.g66171 ⟨trivial, trivial, trivial, trivial⟩

theorem a66172 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1654.g66172 ⟨a66171, a66170, trivial⟩

theorem a66173 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1654.g66173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66174 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1654.g66174 ⟨a66173, trivial, trivial⟩

theorem a66175 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1654.g66175 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66176 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66176 ⟨trivial, a66175, trivial⟩

theorem a66177 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1654.g66177 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66178 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block1654.g66178 ⟨trivial, trivial, a66177, a66176, trivial⟩

theorem a66179 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1654.g66179 ⟨trivial, trivial, trivial, trivial⟩

theorem a66180 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66180 ⟨trivial, a66179, trivial⟩

theorem a66181 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1654.g66181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66182 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1654.g66182 ⟨a66181, a66180, trivial, trivial, trivial, trivial, trivial, a66178, trivial⟩

theorem a66183 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1654.g66183 ⟨a66182, a66174, trivial, trivial⟩

theorem a66184 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66184 ⟨trivial, a66183, trivial⟩

theorem a66185 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1654.g66185 ⟨trivial, trivial, trivial, trivial⟩

theorem a66186 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66186 ⟨trivial, a66185, trivial⟩

theorem a66187 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1654.g66187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66188 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1654.g66188 ⟨a66187, a66186, trivial, trivial, trivial⟩

theorem a66189 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1654.g66189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66190 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66190 ⟨trivial, a66189, trivial⟩

theorem a66191 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1654.g66191 ⟨trivial, a66190, trivial, trivial, trivial, trivial⟩

theorem a66192 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66192 ⟨trivial, a66191, trivial⟩

theorem a66193 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66193 ⟨trivial, a66192, trivial⟩

theorem a66194 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1654.g66194 ⟨trivial, trivial, trivial, trivial⟩

theorem a66195 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66195 ⟨trivial, a66194, trivial⟩

theorem a66196 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1654.g66196 ⟨trivial, a66195, trivial, trivial, trivial⟩

theorem a66197 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1654.g66197 ⟨trivial, a66196, trivial⟩

theorem a66198 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1654.g66198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66199 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1654.g66199 ⟨a66198, a66197, a66193, trivial, trivial, trivial, trivial, a66188, trivial⟩

theorem a66200 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1655.g66200 ⟨a66199, a66184, a66172, trivial, trivial, trivial, a66158, trivial⟩

theorem a66201 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1655.g66201 ⟨a66200, trivial, trivial⟩

theorem a66202 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1655.g66202 ⟨trivial, trivial, trivial⟩

theorem a66203 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1655.g66203 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66204 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1655.g66204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66205 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block1655.g66205 ⟨a66204, trivial, trivial, trivial, trivial, trivial, a66203, trivial⟩

theorem a66206 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1655.g66206 ⟨a66205, a66202, trivial, trivial⟩

theorem a66207 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66207 ⟨trivial, a66206, trivial⟩

theorem a66208 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1655.g66208 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66209 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66209 ⟨trivial, a66208, trivial⟩

theorem a66210 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1655.g66210 ⟨trivial, a66209, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1655.g66211 ⟨a66210, a66207, trivial, trivial⟩

theorem a66212 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1655.g66212 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66213 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1655.g66213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a66212, trivial⟩

theorem a66214 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1655.g66214 ⟨a66213, trivial, trivial, trivial⟩

theorem a66215 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66215 ⟨trivial, a66214, trivial⟩

theorem a66216 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1655.g66216 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66217 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66217 ⟨trivial, a66216, trivial⟩

theorem a66218 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1655.g66218 ⟨trivial, a66217, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66219 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1655.g66219 ⟨a66218, a66215, trivial, trivial⟩

theorem a66220 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66220 ⟨trivial, a66219, trivial⟩

theorem a66221 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1655.g66221 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66222 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66222 ⟨trivial, a66221, trivial⟩

theorem a66223 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1655.g66223 ⟨trivial, a66222, trivial, trivial, trivial⟩

theorem a66224 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1655.g66224 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66225 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66225 ⟨trivial, a66224, trivial⟩

theorem a66226 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1655.g66226 ⟨trivial, a66225, trivial, trivial, trivial⟩

theorem a66227 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66227 ⟨trivial, a66226, trivial⟩

theorem a66228 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66228 ⟨trivial, a66227, trivial⟩

theorem a66229 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1655.g66229 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66230 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66230 ⟨trivial, a66229, trivial⟩

theorem a66231 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1655.g66231 ⟨trivial, a66230, trivial, trivial, trivial⟩

theorem a66232 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66232 ⟨trivial, a66231, trivial⟩

theorem a66233 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block1655.g66233 ⟨trivial, a66232, a66228, trivial, trivial, trivial, trivial, a66223, trivial⟩

theorem a66234 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1655.g66234 ⟨a66233, a66220, trivial, trivial, a66211, trivial⟩

theorem a66235 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1655.g66235 ⟨a66234, a66201, trivial⟩

theorem a66236 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1655.g66236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66237 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1655.g66237 ⟨a66236, trivial, trivial⟩

theorem a66238 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66238 ⟨trivial, a66237, trivial⟩

theorem a66239 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1655.g66239 ⟨trivial, a66238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
