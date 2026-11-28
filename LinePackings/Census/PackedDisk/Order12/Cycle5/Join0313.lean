module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1252
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1253
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1254
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1255
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0311
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0312

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a50080 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1252.g50080 ⟨a50079, a50078, trivial, trivial, a50076, trivial⟩

theorem a50081 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1252.g50081 ⟨a50080, a50075, trivial⟩

theorem a50082 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1252.g50082 ⟨trivial, a50081, trivial⟩

theorem a50083 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1252.g50083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50084 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1252.g50084 ⟨a50083, trivial, trivial⟩

theorem a50085 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1252.g50085 ⟨trivial, trivial, trivial⟩

theorem a50086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1252.g50086 ⟨trivial, trivial, trivial⟩

theorem a50087 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1252.g50087 ⟨trivial, a50086, trivial⟩

theorem a50088 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1252.g50088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50089 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1252.g50089 ⟨a50088, a50087, a50085, trivial⟩

theorem a50090 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1252.g50090 ⟨trivial, a50089, trivial⟩

theorem a50091 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1252.g50091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50092 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1252.g50092 ⟨trivial, a50091, trivial⟩

theorem a50093 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1252.g50093 ⟨trivial, a50092, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50094 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1252.g50094 ⟨a50093, a50090, trivial, trivial, trivial, a50084, trivial⟩

theorem a50095 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1252.g50095 ⟨a50094, a50082, a50070, trivial⟩

theorem a50096 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1252.g50096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1252.g50097 ⟨a50096, trivial, trivial, trivial, trivial⟩

theorem a50098 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1252.g50098 ⟨a50097, trivial, trivial⟩

theorem a50099 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1252.g50099 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50100 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1252.g50100 ⟨a50099, trivial, trivial⟩

theorem a50101 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1252.g50101 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1252.g50102 ⟨a50101, trivial, trivial, trivial, trivial, trivial⟩

theorem a50103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1252.g50103 ⟨a50102, a50100, trivial⟩

theorem a50104 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1252.g50104 ⟨trivial, a50103, trivial⟩

theorem a50105 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1252.g50105 ⟨trivial, trivial, trivial⟩

theorem a50106 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1252.g50106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50107 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1252.g50107 ⟨a50106, trivial, a50105, trivial⟩

theorem a50108 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1252.g50108 ⟨trivial, trivial, trivial⟩

theorem a50109 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1252.g50109 ⟨trivial, trivial, trivial, trivial⟩

theorem a50110 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1252.g50110 ⟨trivial, a50109, trivial⟩

theorem a50111 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1252.g50111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50112 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1252.g50112 ⟨a50111, a50110, a50108, trivial, trivial, a50107, trivial⟩

theorem a50113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1252.g50113 ⟨a50112, a50104, a50098, trivial⟩

theorem a50114 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1252.g50114 ⟨trivial, a50113, trivial⟩

theorem a50115 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1252.g50115 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50116 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1252.g50116 ⟨trivial, trivial, trivial⟩

theorem a50117 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1252.g50117 ⟨trivial, a50116, trivial⟩

theorem a50118 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1252.g50118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50119 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1252.g50119 ⟨a50118, a50117, a50115, trivial, trivial⟩

theorem a50120 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1253.g50120 ⟨trivial, trivial, trivial, trivial⟩

theorem a50121 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1253.g50121 ⟨trivial, trivial, trivial⟩

theorem a50122 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1253.g50122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50123 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1253.g50123 ⟨a50122, trivial, a50121, trivial⟩

theorem a50124 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50124 ⟨trivial, a50123, trivial⟩

theorem a50125 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1253.g50125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50126 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50126 ⟨trivial, a50125, trivial⟩

theorem a50127 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1253.g50127 ⟨trivial, a50126, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50128 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1253.g50128 ⟨a50127, a50124, trivial, a50120, trivial⟩

theorem a50129 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50129 ⟨trivial, a50128, trivial⟩

theorem a50130 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1253.g50130 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50131 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1253.g50131 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50132 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50132 ⟨trivial, a50131, trivial⟩

theorem a50133 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1253.g50133 ⟨trivial, a50132, trivial, trivial, trivial, trivial, trivial, a50130, trivial⟩

theorem a50134 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1253.g50134 ⟨a50133, a50129, trivial, trivial, trivial, a50119, trivial⟩

theorem a50135 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1253.g50135 ⟨a50134, a50114, a50095, trivial⟩

theorem a50136 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1253.g50136 ⟨trivial, trivial, trivial, trivial⟩

theorem a50137 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1253.g50137 ⟨trivial, trivial, trivial⟩

theorem a50138 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1253.g50138 ⟨trivial, a50137, a50136, trivial⟩

theorem a50139 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50139 ⟨trivial, a50138, trivial⟩

theorem a50140 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1253.g50140 ⟨a50139, a50135, trivial⟩

theorem a50141 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1253.g50141 ⟨trivial, trivial, trivial⟩

theorem a50142 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50142 ⟨trivial, a50141, trivial⟩

theorem a50143 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50143 ⟨trivial, a50142, trivial⟩

theorem a50144 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1253.g50144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50145 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1253.g50145 ⟨a50144, a50143, trivial, trivial⟩

theorem a50146 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1253.g50146 ⟨trivial, trivial, trivial⟩

theorem a50147 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1253.g50147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1253.g50148 ⟨a50147, a50146, trivial, trivial⟩

theorem a50149 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50149 ⟨trivial, a50148, trivial⟩

theorem a50150 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1253.g50150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50151 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1253.g50151 ⟨a50150, a50149, trivial, a50145, trivial⟩

theorem a50152 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1253.g50152 ⟨trivial, trivial, trivial, trivial⟩

theorem a50153 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1253.g50153 ⟨trivial, trivial, trivial, trivial⟩

theorem a50154 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1253.g50154 ⟨trivial, trivial, a50153, trivial⟩

theorem a50155 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1253.g50155 ⟨trivial, trivial, trivial⟩

theorem a50156 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1253.g50156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50157 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1253.g50157 ⟨a50156, a50155, trivial⟩

theorem a50158 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1253.g50158 ⟨trivial, a50157, trivial⟩

theorem a50159 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1253.g50159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50160 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1254.g50160 ⟨a50159, a50158, trivial, trivial, trivial⟩

theorem a50161 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1254.g50161 ⟨trivial, trivial, trivial, trivial⟩

theorem a50162 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1254.g50162 ⟨trivial, trivial, trivial, trivial⟩

theorem a50163 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1254.g50163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50164 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1254.g50164 ⟨a50163, trivial, trivial⟩

theorem a50165 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50165 ⟨trivial, a50164, trivial⟩

theorem a50166 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1254.g50166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50167 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1254.g50167 ⟨a50166, a50165, a50162, trivial, trivial⟩

theorem a50168 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50168 ⟨trivial, a50167, trivial⟩

theorem a50169 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1254.g50169 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50170 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1254.g50170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50171 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50171 ⟨trivial, a50170, trivial⟩

theorem a50172 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1254.g50172 ⟨trivial, a50171, trivial, trivial, trivial, trivial, a50169, trivial⟩

theorem a50173 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1254.g50173 ⟨a50172, a50168, a50161, a50160, trivial⟩

theorem a50174 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50174 ⟨trivial, a50173, trivial⟩

theorem a50175 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1254.g50175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50176 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1254.g50176 ⟨trivial, trivial, trivial, trivial⟩

theorem a50177 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1254.g50177 ⟨trivial, trivial, trivial, trivial⟩

theorem a50178 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50178 ⟨trivial, a50177, trivial⟩

theorem a50179 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1254.g50179 ⟨trivial, a50178, trivial, trivial, trivial, trivial⟩

theorem a50180 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1254.g50180 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50181 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50181 ⟨trivial, a50180, trivial⟩

theorem a50182 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1254.g50182 ⟨trivial, a50181, trivial, trivial, a50179, trivial⟩

theorem a50183 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50183 ⟨trivial, a50182, trivial⟩

theorem a50184 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1254.g50184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50185 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block1254.g50185 ⟨a50184, a50183, trivial, a50176, trivial, trivial, trivial, trivial, a50175, trivial⟩

theorem a50186 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1254.g50186 ⟨a50185, a50174, a50154, a50152, trivial, trivial, trivial, a50151, trivial⟩

theorem a50187 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1254.g50187 ⟨a50186, a50140, a50062, trivial, trivial, a50058, trivial⟩

theorem a50188 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1254.g50188 ⟨a50187, a50019, a49908, trivial⟩

theorem a50189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1254.g50189 ⟨trivial, trivial, trivial, trivial⟩

theorem a50190 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1254.g50190 ⟨a50189, trivial, trivial⟩

theorem a50191 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1254.g50191 ⟨trivial, trivial, trivial, trivial⟩

theorem a50192 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50192 ⟨trivial, a50191, trivial⟩

theorem a50193 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1254.g50193 ⟨trivial, a50192, trivial, trivial, trivial, trivial⟩

theorem a50194 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1254.g50194 ⟨a50193, a50190, trivial⟩

theorem a50195 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1254.g50195 ⟨trivial, trivial, trivial⟩

theorem a50196 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1254.g50196 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1254.g50197 ⟨a50196, a50195, trivial⟩

theorem a50198 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1254.g50198 ⟨trivial, a50197, trivial⟩

theorem a50199 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1254.g50199 ⟨trivial, trivial, trivial, trivial⟩

theorem a50200 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1255.g50200 ⟨trivial, trivial, trivial, trivial⟩

theorem a50201 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1255.g50201 ⟨trivial, trivial, a50200, trivial⟩

theorem a50202 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1255.g50202 ⟨trivial, a50201, trivial⟩

theorem a50203 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1255.g50203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50204 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1255.g50204 ⟨a50203, a50202, trivial, trivial, trivial, a50199, trivial⟩

theorem a50205 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1255.g50205 ⟨a50204, a50198, a50194, trivial⟩

theorem a50206 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1255.g50206 ⟨trivial, a50205, trivial⟩

theorem a50207 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1255.g50207 ⟨a50206, a50188, trivial⟩

theorem a50208 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1255.g50208 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1255.g50209 ⟨trivial, a50208, trivial⟩

theorem a50210 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1255.g50210 ⟨a50209, trivial⟩

theorem a50211 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1255.g50211 ⟨trivial, a50210, trivial, trivial⟩

theorem a50212 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1255.g50212 ⟨a50211, trivial⟩

theorem a50213 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1255.g50213 ⟨a50212, trivial⟩

theorem a50214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1255.g50214 ⟨trivial, trivial, trivial, trivial⟩

theorem a50215 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1255.g50215 ⟨trivial, a50214, trivial⟩

theorem a50216 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1255.g50216 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50217 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1255.g50217 ⟨a50216, a50215, trivial⟩

theorem a50218 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1255.g50218 ⟨trivial, a50217, trivial⟩

theorem a50219 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1255.g50219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50220 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1255.g50220 ⟨a50219, a50218, trivial, trivial⟩

theorem a50221 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1255.g50221 ⟨a50220, a50213, trivial⟩

theorem a50222 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1255.g50222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50223 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1255.g50223 ⟨trivial, trivial, trivial, trivial, a50222, trivial⟩

theorem a50224 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1255.g50224 ⟨trivial, trivial, a50223, trivial⟩

theorem a50225 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1255.g50225 ⟨a50224, trivial⟩

theorem a50226 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1255.g50226 ⟨trivial, a50225, trivial⟩

theorem a50227 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1255.g50227 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50228 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1255.g50228 ⟨trivial, trivial, a50227, trivial⟩

theorem a50229 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1255.g50229 ⟨a50228, trivial⟩

theorem a50230 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1255.g50230 ⟨trivial, a50229, trivial, trivial, trivial, trivial⟩

theorem a50231 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1255.g50231 ⟨a50230, a50226, trivial, trivial, trivial⟩

theorem a50232 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1255.g50232 ⟨a50231, trivial, trivial⟩

theorem a50233 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1255.g50233 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50234 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1255.g50234 ⟨a50233, trivial⟩

theorem a50235 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1255.g50235 ⟨trivial, a50234, trivial⟩

theorem a50236 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1255.g50236 ⟨trivial, a50235, trivial, trivial, trivial, trivial, trivial⟩

theorem a50237 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1255.g50237 ⟨a50236, trivial, trivial, trivial⟩

theorem a50238 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1255.g50238 ⟨a50237, a50232, trivial⟩

theorem a50239 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1255.g50239 ⟨trivial, a50238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
