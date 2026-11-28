module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0352
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0353
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0354
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0355
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0087

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a14080 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0352.g14080 ⟨a14079, a14064, a14054, trivial⟩

theorem a14081 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0352.g14081 ⟨trivial, trivial, trivial, trivial⟩

theorem a14082 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14082 ⟨trivial, a14081, trivial⟩

theorem a14083 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0352.g14083 ⟨a14082, a14080, trivial⟩

theorem a14084 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0352.g14084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14085 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14085 ⟨trivial, a14084, trivial⟩

theorem a14086 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14086 ⟨trivial, a14085, trivial⟩

theorem a14087 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14087 ⟨trivial, a14086, trivial⟩

theorem a14088 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14088 ⟨trivial, a14087, trivial⟩

theorem a14089 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0352.g14089 ⟨trivial, trivial, trivial⟩

theorem a14090 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14090 ⟨trivial, a14089, trivial⟩

theorem a14091 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14091 ⟨trivial, a14090, trivial⟩

theorem a14092 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0352.g14092 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14093 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0352.g14093 ⟨a14092, a14091, a14088, trivial⟩

theorem a14094 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0352.g14094 ⟨trivial, trivial, trivial⟩

theorem a14095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0352.g14095 ⟨trivial, trivial, trivial⟩

theorem a14096 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14096 ⟨trivial, a14095, trivial⟩

theorem a14097 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0352.g14097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14098 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0352.g14098 ⟨a14097, a14096, a14094, trivial⟩

theorem a14099 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0352.g14099 ⟨trivial, trivial, trivial⟩

theorem a14100 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0352.g14100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14101 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0352.g14101 ⟨a14100, trivial, a14099, trivial⟩

theorem a14102 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14102 ⟨trivial, a14101, trivial⟩

theorem a14103 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0352.g14103 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14104 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0352.g14104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14105 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14105 ⟨trivial, a14104, trivial⟩

theorem a14106 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0352.g14106 ⟨trivial, a14105, trivial, trivial, trivial, trivial, a14103, trivial⟩

theorem a14107 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0352.g14107 ⟨a14106, a14102, trivial, a14098, trivial⟩

theorem a14108 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14108 ⟨trivial, a14107, trivial⟩

theorem a14109 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0352.g14109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14110 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0352.g14110 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14111 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0352.g14111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14112 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14112 ⟨trivial, a14111, trivial⟩

theorem a14113 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0352.g14113 ⟨trivial, a14112, trivial, trivial, a14110, trivial⟩

theorem a14114 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0352.g14114 ⟨trivial, a14113, trivial⟩

theorem a14115 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0352.g14115 ⟨trivial, a14114, trivial, trivial, trivial, trivial, a14109, trivial⟩

theorem a14116 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0352.g14116 ⟨a14115, a14108, trivial, trivial, trivial, trivial, a14093, trivial⟩

theorem a14117 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0352.g14117 ⟨a14116, a14083, a14038, trivial, trivial, a14037, trivial⟩

theorem a14118 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0352.g14118 ⟨a14117, a14004, trivial, trivial⟩

theorem a14119 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0352.g14119 ⟨trivial, trivial, trivial⟩

theorem a14120 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0353.g14120 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14121 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0353.g14121 ⟨a14120, a14119, trivial⟩

theorem a14122 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14122 ⟨trivial, a14121, trivial⟩

theorem a14123 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0353.g14123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14124 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0353.g14124 ⟨a14123, a14122, trivial, trivial⟩

theorem a14125 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0353.g14125 ⟨trivial, trivial, trivial⟩

theorem a14126 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14126 ⟨trivial, a14125, trivial⟩

theorem a14127 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14127 ⟨trivial, a14126, trivial⟩

theorem a14128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14128 ⟨trivial, a14127, trivial⟩

theorem a14129 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0353.g14129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0353.g14130 ⟨a14129, trivial, trivial, trivial, trivial⟩

theorem a14131 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0353.g14131 ⟨a14130, a14128, trivial⟩

theorem a14132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0353.g14132 ⟨trivial, trivial, trivial⟩

theorem a14133 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14133 ⟨trivial, a14132, trivial⟩

theorem a14134 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0353.g14134 ⟨trivial, trivial, a14133, trivial⟩

theorem a14135 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0353.g14135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14136 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0353.g14136 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14137 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0353.g14137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a14136, trivial⟩

theorem a14138 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 22 Block0353.g14138 ⟨a14137, trivial, a14135, trivial, trivial, a14134, trivial⟩

theorem a14139 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0353.g14139 ⟨a14138, a14131, trivial⟩

theorem a14140 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14140 ⟨trivial, a14139, trivial⟩

theorem a14141 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0353.g14141 ⟨trivial, trivial, trivial⟩

theorem a14142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14142 ⟨trivial, a14141, trivial⟩

theorem a14143 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0353.g14143 ⟨a14142, trivial⟩

theorem a14144 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14144 ⟨trivial, a14143, trivial⟩

theorem a14145 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14145 ⟨trivial, a14144, trivial⟩

theorem a14146 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0353.g14146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14147 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0353.g14147 ⟨a14146, trivial, a14145, trivial⟩

theorem a14148 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0353.g14148 ⟨trivial, trivial, trivial, trivial⟩

theorem a14149 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14149 ⟨trivial, a14148, trivial⟩

theorem a14150 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0353.g14150 ⟨trivial, a14149, trivial, trivial⟩

theorem a14151 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0353.g14151 ⟨trivial, trivial, trivial, trivial⟩

theorem a14152 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14152 ⟨trivial, a14151, trivial⟩

theorem a14153 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14153 ⟨trivial, a14152, trivial⟩

theorem a14154 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14154 ⟨trivial, a14153, trivial⟩

theorem a14155 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14155 ⟨trivial, a14154, trivial⟩

theorem a14156 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0353.g14156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14157 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0353.g14157 ⟨a14156, trivial, a14155, trivial⟩

theorem a14158 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0353.g14158 ⟨trivial, a14157, trivial⟩

theorem a14159 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0353.g14159 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14160 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0354.g14160 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14161 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0354.g14161 ⟨trivial, a14160, trivial⟩

theorem a14162 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 766 Block0354.g14162 ⟨trivial, a14161, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a14159, trivial⟩

theorem a14163 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0354.g14163 ⟨a14162, a14158, trivial, a14150, trivial, trivial, trivial, a14147, trivial⟩

theorem a14164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0354.g14164 ⟨a14163, a14140, a14124, trivial, trivial⟩

theorem a14165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0354.g14165 ⟨trivial, trivial, trivial⟩

theorem a14166 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0354.g14166 ⟨trivial, trivial, trivial, trivial⟩

theorem a14167 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0354.g14167 ⟨a14166, a14165, trivial⟩

theorem a14168 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0354.g14168 ⟨trivial, trivial, trivial⟩

theorem a14169 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0354.g14169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14170 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0354.g14170 ⟨a14169, trivial, trivial, trivial, a14168, trivial⟩

theorem a14171 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0354.g14171 ⟨a14170, a14167, trivial⟩

theorem a14172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0354.g14172 ⟨trivial, trivial, trivial⟩

theorem a14173 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0354.g14173 ⟨trivial, trivial, a14172, trivial⟩

theorem a14174 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0354.g14174 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14175 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0354.g14175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a14174, trivial⟩

theorem a14176 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0354.g14176 ⟨a14175, trivial, trivial, trivial, trivial, a14173, trivial⟩

theorem a14177 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0354.g14177 ⟨a14176, trivial, a14171, trivial⟩

theorem a14178 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0354.g14178 ⟨trivial, a14177, trivial⟩

theorem a14179 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0354.g14179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14180 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0354.g14180 ⟨a14179, trivial, trivial, trivial, trivial⟩

theorem a14181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0354.g14181 ⟨trivial, trivial, trivial⟩

theorem a14182 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0354.g14182 ⟨trivial, trivial, a14181, trivial⟩

theorem a14183 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0354.g14183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14184 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0354.g14184 ⟨a14183, trivial, trivial, a14182, trivial⟩

theorem a14185 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0354.g14185 ⟨trivial, a14184, trivial⟩

theorem a14186 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0354.g14186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14187 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0354.g14187 ⟨trivial, a14186, trivial⟩

theorem a14188 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0354.g14188 ⟨trivial, a14187, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14189 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0354.g14189 ⟨a14188, a14185, trivial, trivial, trivial, trivial, a14180, trivial⟩

theorem a14190 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0354.g14190 ⟨a14189, a14178, trivial, trivial, trivial⟩

theorem a14191 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0354.g14191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14192 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0354.g14192 ⟨trivial, a14191, trivial⟩

theorem a14193 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0354.g14193 ⟨a14192, a14190, trivial⟩

theorem a14194 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0354.g14194 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14195 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0354.g14195 ⟨trivial, trivial, trivial⟩

theorem a14196 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0354.g14196 ⟨trivial, a14195, trivial⟩

theorem a14197 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0354.g14197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14198 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0354.g14198 ⟨a14197, trivial, a14196, trivial⟩

theorem a14199 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0354.g14199 ⟨trivial, a14198, trivial⟩

theorem a14200 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0355.g14200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14201 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0355.g14201 ⟨a14200, a14199, trivial, a14194, trivial, trivial⟩

theorem a14202 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0355.g14202 ⟨trivial, trivial, trivial⟩

theorem a14203 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0355.g14203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14204 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0355.g14204 ⟨a14203, trivial, trivial, a14202, trivial⟩

theorem a14205 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0355.g14205 ⟨trivial, a14204, trivial⟩

theorem a14206 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0355.g14206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14207 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0355.g14207 ⟨a14206, a14205, trivial, trivial, trivial, trivial⟩

theorem a14208 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0355.g14208 ⟨trivial, a14207, trivial⟩

theorem a14209 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0355.g14209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14210 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0355.g14210 ⟨trivial, trivial, trivial⟩

theorem a14211 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0355.g14211 ⟨trivial, a14210, trivial, trivial, trivial, trivial, trivial⟩

theorem a14212 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0355.g14212 ⟨trivial, a14211, trivial⟩

theorem a14213 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0355.g14213 ⟨trivial, a14212, trivial, trivial, trivial, trivial, trivial, a14209, trivial⟩

theorem a14214 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0355.g14214 ⟨a14213, a14208, trivial, trivial, trivial, trivial, a14201, trivial⟩

theorem a14215 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0355.g14215 ⟨a14214, a14193, trivial, trivial, a14164, trivial⟩

theorem a14216 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0355.g14216 ⟨a14215, a14118, trivial⟩

theorem a14217 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0355.g14217 ⟨trivial, trivial, trivial⟩

theorem a14218 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0355.g14218 ⟨trivial, a14217, trivial⟩

theorem a14219 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0355.g14219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14220 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0355.g14220 ⟨a14219, trivial, trivial, trivial, trivial, trivial⟩

theorem a14221 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0355.g14221 ⟨a14220, a14218, trivial⟩

theorem a14222 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0355.g14222 ⟨trivial, a14221, trivial⟩

theorem a14223 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0355.g14223 ⟨trivial, trivial, trivial⟩

theorem a14224 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0355.g14224 ⟨trivial, trivial, trivial, trivial⟩

theorem a14225 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0355.g14225 ⟨trivial, a14224, trivial⟩

theorem a14226 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0355.g14226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14227 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0355.g14227 ⟨a14226, a14225, trivial, trivial, trivial, a14223, trivial⟩

theorem a14228 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0355.g14228 ⟨a14227, a14222, trivial, trivial⟩

theorem a14229 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0355.g14229 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14230 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0355.g14230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14231 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0355.g14231 ⟨trivial, a14230, trivial⟩

theorem a14232 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0355.g14232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0355.g14233 ⟨a14232, a14231, trivial, trivial, a14229, trivial⟩

theorem a14234 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0355.g14234 ⟨a14233, a14228, trivial⟩

theorem a14235 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0355.g14235 ⟨trivial, trivial, trivial⟩

theorem a14236 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0355.g14236 ⟨trivial, a14235, trivial⟩

theorem a14237 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0355.g14237 ⟨a14236, a14234, trivial⟩

theorem a14238 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0355.g14238 ⟨a14237, a14216, trivial⟩

theorem a14239 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0355.g14239 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
