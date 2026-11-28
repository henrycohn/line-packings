module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1552
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1553
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1554
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1555
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0387

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a62080 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1552.g62080 ⟨a62079, trivial⟩

theorem a62081 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1552.g62081 ⟨a62080, trivial, trivial⟩

theorem a62082 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62082 ⟨trivial, a62081, trivial⟩

theorem a62083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62083 ⟨trivial, a62082, trivial⟩

theorem a62084 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1552.g62084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62085 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1552.g62085 ⟨a62084, trivial, trivial, trivial⟩

theorem a62086 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1552.g62086 ⟨a62085, a62083, trivial⟩

theorem a62087 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62087 ⟨trivial, a62086, trivial⟩

theorem a62088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1552.g62088 ⟨trivial, trivial, trivial, trivial⟩

theorem a62089 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1552.g62089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62090 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1552.g62090 ⟨a62089, trivial, trivial, trivial, a62088, trivial⟩

theorem a62091 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1552.g62091 ⟨a62090, a62087, trivial⟩

theorem a62092 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62092 ⟨trivial, a62091, trivial⟩

theorem a62093 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1552.g62093 ⟨trivial, trivial, trivial, trivial⟩

theorem a62094 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1552.g62094 ⟨trivial, trivial, trivial, trivial⟩

theorem a62095 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1552.g62095 ⟨trivial, trivial, trivial⟩

theorem a62096 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62096 ⟨trivial, a62095, trivial⟩

theorem a62097 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62097 ⟨trivial, a62096, trivial⟩

theorem a62098 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62098 ⟨trivial, a62097, trivial⟩

theorem a62099 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1552.g62099 ⟨trivial, a62098, trivial, trivial⟩

theorem a62100 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1552.g62100 ⟨trivial, trivial, trivial⟩

theorem a62101 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62101 ⟨trivial, a62100, trivial⟩

theorem a62102 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62102 ⟨trivial, a62101, trivial⟩

theorem a62103 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62103 ⟨trivial, a62102, trivial⟩

theorem a62104 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1552.g62104 ⟨trivial, trivial, a62103, trivial⟩

theorem a62105 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62105 ⟨trivial, a62104, trivial⟩

theorem a62106 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1552.g62106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62107 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1552.g62107 ⟨a62106, a62105, a62099, a62094, trivial, trivial, a62093, trivial⟩

theorem a62108 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1552.g62108 ⟨a62107, a62092, trivial, trivial⟩

theorem a62109 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62109 ⟨trivial, a62108, trivial⟩

theorem a62110 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1552.g62110 ⟨trivial, trivial, trivial⟩

theorem a62111 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62111 ⟨trivial, a62110, trivial⟩

theorem a62112 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1552.g62112 ⟨trivial, a62111, trivial, trivial, trivial⟩

theorem a62113 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1552.g62113 ⟨trivial, trivial, trivial⟩

theorem a62114 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62114 ⟨trivial, a62113, trivial⟩

theorem a62115 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62115 ⟨trivial, a62114, trivial⟩

theorem a62116 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62116 ⟨trivial, a62115, trivial⟩

theorem a62117 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1552.g62117 ⟨trivial, a62116, trivial⟩

theorem a62118 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1552.g62118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62119 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1552.g62119 ⟨a62118, a62117, a62112, trivial, trivial⟩

theorem a62120 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1553.g62120 ⟨trivial, trivial, trivial⟩

theorem a62121 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1553.g62121 ⟨trivial, trivial, a62120, trivial⟩

theorem a62122 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1553.g62122 ⟨trivial, a62121, trivial⟩

theorem a62123 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1553.g62123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62124 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1553.g62124 ⟨a62123, a62122, trivial, trivial, trivial⟩

theorem a62125 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1553.g62125 ⟨trivial, a62124, trivial⟩

theorem a62126 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1553.g62126 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62127 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1553.g62127 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62128 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1553.g62128 ⟨trivial, a62127, trivial⟩

theorem a62129 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 382 Block1553.g62129 ⟨trivial, a62128, trivial, trivial, trivial, trivial, trivial, trivial, a62126, trivial⟩

theorem a62130 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1553.g62130 ⟨a62129, a62125, trivial, trivial, trivial, trivial, a62119, trivial⟩

theorem a62131 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1553.g62131 ⟨a62130, a62109, a62078, a62075, trivial⟩

theorem a62132 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1553.g62132 ⟨trivial, trivial, trivial, trivial⟩

theorem a62133 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1553.g62133 ⟨a62132, trivial, trivial⟩

theorem a62134 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1553.g62134 ⟨trivial, trivial, trivial⟩

theorem a62135 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1553.g62135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62136 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1553.g62136 ⟨a62135, a62134, trivial⟩

theorem a62137 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1553.g62137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62138 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1553.g62138 ⟨a62137, trivial, trivial, trivial, trivial, trivial⟩

theorem a62139 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1553.g62139 ⟨a62138, a62136, trivial⟩

theorem a62140 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1553.g62140 ⟨trivial, trivial, trivial, trivial⟩

theorem a62141 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1553.g62141 ⟨a62140, trivial, a62139, trivial⟩

theorem a62142 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1553.g62142 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62143 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1553.g62143 ⟨a62142, trivial, trivial, trivial⟩

theorem a62144 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1553.g62144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62145 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1553.g62145 ⟨a62144, a62143, trivial⟩

theorem a62146 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1553.g62146 ⟨trivial, trivial, trivial, trivial⟩

theorem a62147 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1553.g62147 ⟨trivial, a62146, trivial, trivial, trivial, trivial, trivial⟩

theorem a62148 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1553.g62148 ⟨a62147, trivial, trivial, trivial⟩

theorem a62149 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1553.g62149 ⟨a62148, a62145, trivial⟩

theorem a62150 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1553.g62150 ⟨trivial, trivial, trivial⟩

theorem a62151 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1553.g62151 ⟨trivial, a62150, trivial⟩

theorem a62152 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1553.g62152 ⟨trivial, trivial, trivial, trivial⟩

theorem a62153 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1553.g62153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62154 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 47 Block1553.g62154 ⟨a62153, trivial, a62152, trivial, trivial, trivial, trivial, trivial⟩

theorem a62155 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1553.g62155 ⟨a62154, trivial, trivial, a62151, trivial⟩

theorem a62156 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1553.g62156 ⟨a62155, a62149, trivial⟩

theorem a62157 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1553.g62157 ⟨trivial, trivial, trivial⟩

theorem a62158 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1553.g62158 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62159 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1553.g62159 ⟨a62158, a62157, trivial⟩

theorem a62160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1554.g62160 ⟨trivial, trivial, trivial⟩

theorem a62161 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62161 ⟨trivial, a62160, trivial⟩

theorem a62162 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1554.g62162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62163 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1554.g62163 ⟨a62162, a62161, a62159, trivial⟩

theorem a62164 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1554.g62164 ⟨trivial, trivial, trivial⟩

theorem a62165 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62165 ⟨trivial, a62164, trivial⟩

theorem a62166 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1554.g62166 ⟨trivial, a62165, trivial, trivial⟩

theorem a62167 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1554.g62167 ⟨trivial, trivial, trivial⟩

theorem a62168 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62168 ⟨trivial, a62167, trivial⟩

theorem a62169 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62169 ⟨trivial, a62168, trivial⟩

theorem a62170 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1554.g62170 ⟨trivial, trivial, trivial, trivial⟩

theorem a62171 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1554.g62171 ⟨trivial, trivial, trivial, a62170, trivial⟩

theorem a62172 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1554.g62172 ⟨trivial, trivial, trivial, trivial⟩

theorem a62173 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62173 ⟨trivial, a62172, trivial⟩

theorem a62174 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1554.g62174 ⟨trivial, a62173, trivial, trivial⟩

theorem a62175 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1554.g62175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62176 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 94 Block1554.g62176 ⟨a62175, trivial, a62174, trivial, trivial, trivial, trivial, a62171, trivial⟩

theorem a62177 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1554.g62177 ⟨a62176, a62169, a62166, trivial, trivial, a62163, trivial⟩

theorem a62178 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1554.g62178 ⟨a62177, a62156, trivial⟩

theorem a62179 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1554.g62179 ⟨trivial, trivial, trivial⟩

theorem a62180 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62180 ⟨trivial, a62179, trivial⟩

theorem a62181 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1554.g62181 ⟨a62180, a62178, trivial⟩

theorem a62182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1554.g62182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62183 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1554.g62183 ⟨trivial, trivial, a62182, trivial⟩

theorem a62184 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62184 ⟨trivial, a62183, trivial⟩

theorem a62185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62185 ⟨trivial, a62184, trivial⟩

theorem a62186 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62186 ⟨trivial, a62185, trivial⟩

theorem a62187 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1554.g62187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62188 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1554.g62188 ⟨a62187, a62186, trivial⟩

theorem a62189 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1554.g62189 ⟨trivial, trivial, trivial, trivial⟩

theorem a62190 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1554.g62190 ⟨trivial, trivial, a62189, trivial⟩

theorem a62191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1554.g62191 ⟨trivial, trivial, trivial, trivial⟩

theorem a62192 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62192 ⟨trivial, a62191, trivial⟩

theorem a62193 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62193 ⟨trivial, a62192, trivial⟩

theorem a62194 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1554.g62194 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62195 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1554.g62195 ⟨a62194, a62193, trivial⟩

theorem a62196 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1554.g62196 ⟨trivial, trivial, trivial⟩

theorem a62197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62197 ⟨trivial, a62196, trivial⟩

theorem a62198 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1554.g62198 ⟨trivial, a62197, trivial⟩

theorem a62199 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1554.g62199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62200 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1555.g62200 ⟨a62199, a62198, a62195, trivial⟩

theorem a62201 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1555.g62201 ⟨trivial, a62200, trivial⟩

theorem a62202 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1555.g62202 ⟨trivial, trivial, trivial, trivial⟩

theorem a62203 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1555.g62203 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62204 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1555.g62204 ⟨trivial, a62203, trivial⟩

theorem a62205 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1555.g62205 ⟨trivial, a62204, trivial, trivial, trivial, trivial, trivial, a62202, trivial⟩

theorem a62206 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1555.g62206 ⟨a62205, a62201, a62190, trivial, trivial, trivial, a62188, trivial⟩

theorem a62207 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1555.g62207 ⟨a62206, a62181, a62141, trivial, trivial⟩

theorem a62208 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1555.g62208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62209 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1555.g62209 ⟨a62208, trivial, trivial, trivial⟩

theorem a62210 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1555.g62210 ⟨a62209, trivial, trivial⟩

theorem a62211 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1555.g62211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62212 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1555.g62212 ⟨a62211, a62210, trivial⟩

theorem a62213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1555.g62213 ⟨trivial, trivial, trivial, trivial⟩

theorem a62214 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1555.g62214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62215 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1555.g62215 ⟨a62214, trivial, trivial, trivial, a62213, trivial⟩

theorem a62216 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1555.g62216 ⟨a62215, a62212, trivial⟩

theorem a62217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1555.g62217 ⟨trivial, a62216, trivial⟩

theorem a62218 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1555.g62218 ⟨trivial, a62217, trivial⟩

theorem a62219 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1555.g62219 ⟨trivial, trivial, trivial⟩

theorem a62220 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1555.g62220 ⟨trivial, a62219, trivial⟩

theorem a62221 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1555.g62221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62222 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1555.g62222 ⟨a62221, trivial, trivial, trivial⟩

theorem a62223 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1555.g62223 ⟨a62222, a62220, trivial⟩

theorem a62224 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1555.g62224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62225 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1555.g62225 ⟨a62224, trivial, trivial, trivial, trivial⟩

theorem a62226 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1555.g62226 ⟨a62225, a62223, trivial⟩

theorem a62227 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1555.g62227 ⟨trivial, trivial, trivial⟩

theorem a62228 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1555.g62228 ⟨trivial, trivial, a62227, trivial⟩

theorem a62229 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1555.g62229 ⟨trivial, trivial, trivial, trivial⟩

theorem a62230 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1555.g62230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62231 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1555.g62231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a62230, trivial⟩

theorem a62232 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block1555.g62232 ⟨a62231, trivial, a62229, trivial, trivial, a62228, trivial⟩

theorem a62233 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1555.g62233 ⟨a62232, a62226, trivial⟩

theorem a62234 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1555.g62234 ⟨trivial, a62233, trivial⟩

theorem a62235 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1555.g62235 ⟨trivial, trivial, trivial⟩

theorem a62236 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1555.g62236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62237 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1555.g62237 ⟨a62236, trivial, a62235, trivial⟩

theorem a62238 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1555.g62238 ⟨trivial, trivial, trivial, trivial⟩

theorem a62239 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1555.g62239 ⟨trivial, a62238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
