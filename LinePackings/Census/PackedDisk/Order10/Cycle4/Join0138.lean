module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0552
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0553
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0554
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0555
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0131
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0134
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0135
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0137

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a22080 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0552.g22080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22081 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block0552.g22081 ⟨a22080, a22079, a22077, trivial, trivial, trivial⟩

theorem a22082 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0552.g22082 ⟨trivial, trivial, trivial, trivial⟩

theorem a22083 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0552.g22083 ⟨trivial, trivial, a22082, trivial⟩

theorem a22084 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22084 ⟨trivial, a22083, trivial⟩

theorem a22085 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0552.g22085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22086 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0552.g22086 ⟨a22085, a22084, trivial, trivial, trivial, trivial⟩

theorem a22087 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22087 ⟨trivial, a22086, trivial⟩

theorem a22088 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0552.g22088 ⟨trivial, a22087, trivial, trivial, trivial, trivial, a22081, trivial⟩

theorem a22089 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0552.g22089 ⟨a22088, a22076, a22049, a22046, trivial⟩

theorem a22090 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0552.g22090 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22091 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0552.g22091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22092 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22092 ⟨trivial, a22091, trivial⟩

theorem a22093 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0552.g22093 ⟨trivial, a22092, trivial, a22090, trivial⟩

theorem a22094 : GoodAt (mkPar 10 4) tab10 [1, 5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22094 ⟨trivial, a22093, trivial⟩

theorem a22095 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0552.g22095 ⟨a22094, a22089, trivial⟩

theorem a22096 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0552.g22096 ⟨trivial, trivial, trivial, trivial⟩

theorem a22097 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22097 ⟨trivial, a22096, trivial⟩

theorem a22098 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22098 ⟨trivial, a22097, trivial⟩

theorem a22099 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0552.g22099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22100 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0552.g22100 ⟨a22099, a22098, trivial, trivial, trivial⟩

theorem a22101 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0552.g22101 ⟨trivial, trivial, trivial, trivial⟩

theorem a22102 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0552.g22102 ⟨trivial, trivial, trivial, trivial⟩

theorem a22103 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22103 ⟨trivial, a22102, trivial⟩

theorem a22104 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22104 ⟨trivial, a22103, trivial⟩

theorem a22105 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0552.g22105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22106 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0552.g22106 ⟨a22105, a22104, a22101, trivial, trivial⟩

theorem a22107 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22107 ⟨trivial, a22106, trivial⟩

theorem a22108 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0552.g22108 ⟨trivial, a22107, trivial, trivial, a22100, trivial⟩

theorem a22109 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0552.g22109 ⟨trivial, trivial, trivial, trivial⟩

theorem a22110 : GoodAt (mkPar 10 4) tab10 [0, 3, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0552.g22110 ⟨trivial, trivial, a22109, trivial⟩

theorem a22111 : GoodAt (mkPar 10 4) tab10 [3, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0552.g22111 ⟨trivial, trivial, a22110, trivial⟩

theorem a22112 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0552.g22112 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22113 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0552.g22113 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22114 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0552.g22114 ⟨trivial, a22113, trivial⟩

theorem a22115 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0552.g22115 ⟨trivial, a22114, trivial, a22112, trivial⟩

theorem a22116 : GoodAt (mkPar 10 4) tab10 [4, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0552.g22116 ⟨trivial, trivial, a22115, trivial⟩

theorem a22117 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0552.g22117 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22118 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0552.g22118 ⟨trivial, trivial, trivial, trivial⟩

theorem a22119 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0552.g22119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22120 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0553.g22120 ⟨a22119, a22118, a22117, trivial⟩

theorem a22121 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0553.g22121 ⟨trivial, a22120, trivial⟩

theorem a22122 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0553.g22122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22123 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0553.g22123 ⟨a22122, a22121, trivial, trivial, trivial, trivial⟩

theorem a22124 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0553.g22124 ⟨trivial, trivial, trivial, trivial⟩

theorem a22125 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0553.g22125 ⟨trivial, trivial, trivial, trivial⟩

theorem a22126 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0553.g22126 ⟨trivial, a22125, trivial⟩

theorem a22127 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0553.g22127 ⟨trivial, a22126, trivial, trivial⟩

theorem a22128 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0553.g22128 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22129 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0553.g22129 ⟨trivial, trivial, a22128, trivial⟩

theorem a22130 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0553.g22130 ⟨trivial, a22129, trivial⟩

theorem a22131 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0553.g22131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22132 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block0553.g22132 ⟨a22131, a22130, a22127, trivial, trivial, trivial⟩

theorem a22133 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0553.g22133 ⟨trivial, a22132, trivial⟩

theorem a22134 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0553.g22134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22135 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0553.g22135 ⟨a22134, a22133, a22124, trivial, a22123, trivial⟩

theorem a22136 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0553.g22136 ⟨trivial, a22135, trivial⟩

theorem a22137 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0553.g22137 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22138 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0553.g22138 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22139 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0553.g22139 ⟨a22138, trivial⟩

theorem a22140 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0553.g22140 ⟨a22139, trivial, trivial, trivial, trivial, trivial⟩

theorem a22141 : GoodAt (mkPar 10 4) tab10 [5, 6, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0553.g22141 ⟨a22140, trivial⟩

theorem a22142 : GoodAt (mkPar 10 4) tab10 [6, 6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block0553.g22142 ⟨a22141, trivial, trivial, trivial, trivial, a22137, trivial⟩

theorem a22143 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0553.g22143 ⟨a22142, a22136, a22116, a22111, trivial, trivial, a22108, trivial⟩

theorem a22144 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0553.g22144 ⟨a22143, a22095, a22019, a21998, trivial, trivial, a21991, trivial⟩

theorem a22145 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0553.g22145 ⟨a22144, a21927, a21689, trivial, trivial, a21653, trivial⟩

theorem a22146 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0553.g22146 ⟨a22145, a21462, a21064, trivial⟩

theorem a22147 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0553.g22147 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22148 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0553.g22148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22149 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0553.g22149 ⟨a22148, a22147, trivial⟩

theorem a22150 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0553.g22150 ⟨trivial, a22149, trivial⟩

theorem a22151 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0553.g22151 ⟨trivial, trivial, trivial, trivial⟩

theorem a22152 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0553.g22152 ⟨trivial, a22151, trivial⟩

theorem a22153 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0553.g22153 ⟨trivial, a22152, trivial, trivial, trivial⟩

theorem a22154 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0553.g22154 ⟨a22153, a22150, trivial, trivial⟩

theorem a22155 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0553.g22155 ⟨a22154, trivial⟩

theorem a22156 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0553.g22156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22157 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0553.g22157 ⟨a22156, trivial, trivial⟩

theorem a22158 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0553.g22158 ⟨trivial, trivial, trivial⟩

theorem a22159 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0553.g22159 ⟨trivial, a22158, trivial⟩

theorem a22160 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0554.g22160 ⟨trivial, a22159, trivial, trivial⟩

theorem a22161 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22161 ⟨trivial, a22160, trivial⟩

theorem a22162 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0554.g22162 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22163 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22163 ⟨trivial, a22162, trivial⟩

theorem a22164 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0554.g22164 ⟨trivial, a22163, trivial, trivial, trivial, trivial⟩

theorem a22165 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0554.g22165 ⟨a22164, a22161, trivial, a22157, trivial⟩

theorem a22166 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0554.g22166 ⟨a22165, a22155, trivial⟩

theorem a22167 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0554.g22167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22168 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0554.g22168 ⟨a22167, trivial, trivial⟩

theorem a22169 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0554.g22169 ⟨a22168, trivial⟩

theorem a22170 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0554.g22170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22171 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0554.g22171 ⟨a22170, trivial, trivial⟩

theorem a22172 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0554.g22172 ⟨trivial, trivial, trivial, trivial⟩

theorem a22173 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22173 ⟨trivial, a22172, trivial⟩

theorem a22174 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22174 ⟨trivial, a22173, trivial⟩

theorem a22175 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0554.g22175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22176 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0554.g22176 ⟨a22175, trivial, trivial⟩

theorem a22177 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22177 ⟨trivial, a22176, trivial⟩

theorem a22178 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0554.g22178 ⟨trivial, trivial, trivial, trivial⟩

theorem a22179 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0554.g22179 ⟨trivial, trivial, trivial, trivial, a22178, trivial⟩

theorem a22180 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0554.g22180 ⟨a22179, a22177, a22174, trivial, a22171, trivial⟩

theorem a22181 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0554.g22181 ⟨a22180, a22169, trivial⟩

theorem a22182 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0554.g22182 ⟨trivial, trivial, trivial, trivial⟩

theorem a22183 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0554.g22183 ⟨trivial, trivial, trivial, trivial⟩

theorem a22184 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22184 ⟨trivial, a22183, trivial⟩

theorem a22185 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0554.g22185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22186 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0554.g22186 ⟨a22185, a22184, trivial, trivial, a22182, trivial⟩

theorem a22187 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0554.g22187 ⟨a22186, a22181, trivial⟩

theorem a22188 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22188 ⟨trivial, a22187, trivial⟩

theorem a22189 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0554.g22189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22190 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0554.g22190 ⟨a22189, trivial, trivial⟩

theorem a22191 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0554.g22191 ⟨trivial, trivial, trivial⟩

theorem a22192 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22192 ⟨trivial, a22191, trivial⟩

theorem a22193 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0554.g22193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22194 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0554.g22194 ⟨a22193, a22192, a22190, trivial⟩

theorem a22195 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0554.g22195 ⟨trivial, trivial, trivial, trivial⟩

theorem a22196 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0554.g22196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22197 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0554.g22197 ⟨a22196, trivial, trivial⟩

theorem a22198 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0554.g22198 ⟨trivial, a22197, trivial⟩

theorem a22199 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0554.g22199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22200 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0555.g22200 ⟨a22199, a22198, trivial, trivial⟩

theorem a22201 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0555.g22201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22202 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0555.g22202 ⟨a22201, trivial, trivial, trivial⟩

theorem a22203 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22203 ⟨trivial, a22202, trivial⟩

theorem a22204 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0555.g22204 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22205 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0555.g22205 ⟨a22204, a22203, a22200, trivial⟩

theorem a22206 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22206 ⟨trivial, a22205, trivial⟩

theorem a22207 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0555.g22207 ⟨trivial, trivial, trivial, trivial⟩

theorem a22208 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0555.g22208 ⟨trivial, trivial, trivial, a22207, trivial⟩

theorem a22209 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0555.g22209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22210 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0555.g22210 ⟨trivial, trivial, trivial, a22209, trivial⟩

theorem a22211 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22211 ⟨trivial, a22210, trivial⟩

theorem a22212 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0555.g22212 ⟨trivial, a22211, trivial, trivial, trivial, trivial, a22208, trivial⟩

theorem a22213 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0555.g22213 ⟨a22212, a22206, a22195, trivial, trivial, a22194, trivial⟩

theorem a22214 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0555.g22214 ⟨a22213, a22188, a22166, trivial⟩

theorem a22215 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0555.g22215 ⟨trivial, trivial, trivial⟩

theorem a22216 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22216 ⟨trivial, a22215, trivial⟩

theorem a22217 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0555.g22217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22218 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0555.g22218 ⟨a22217, a22216, trivial, trivial⟩

theorem a22219 : GoodAt (mkPar 10 4) tab10 [1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22219 ⟨trivial, a22218, trivial⟩

theorem a22220 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0555.g22220 ⟨a22219, a22214, trivial⟩

theorem a22221 : GoodAt (mkPar 10 4) tab10 [4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0555.g22221 ⟨a22220, a22146, trivial⟩

theorem a22222 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0555.g22222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22223 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22223 ⟨trivial, a22222, trivial⟩

theorem a22224 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0555.g22224 ⟨trivial, a22223, trivial, trivial, trivial⟩

theorem a22225 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22225 ⟨trivial, a22224, trivial⟩

theorem a22226 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0555.g22226 ⟨trivial, trivial, trivial, trivial⟩

theorem a22227 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0555.g22227 ⟨a22226, trivial, a22225, trivial⟩

theorem a22228 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0555.g22228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22229 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0555.g22229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a22228, trivial⟩

theorem a22230 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0555.g22230 ⟨a22229, trivial, trivial, trivial, trivial, trivial⟩

theorem a22231 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22231 ⟨trivial, a22230, trivial⟩

theorem a22232 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0555.g22232 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22233 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0555.g22233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22234 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0555.g22234 ⟨trivial, a22233, trivial⟩

theorem a22235 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0555.g22235 ⟨trivial, a22234, trivial, trivial, trivial, trivial, a22232, trivial⟩

theorem a22236 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0555.g22236 ⟨a22235, a22231, trivial, trivial, trivial, trivial⟩

theorem a22237 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0555.g22237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22238 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0555.g22238 ⟨trivial, trivial, trivial⟩

theorem a22239 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0555.g22239 ⟨trivial, a22238, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
