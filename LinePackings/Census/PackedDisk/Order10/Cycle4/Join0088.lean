module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0352
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0353
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0354
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0355
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0087

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a14080 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block0352.g14080 ⟨a14079, a14078, trivial, trivial, trivial, trivial, trivial⟩

theorem a14081 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0352.g14081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14082 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14082 ⟨trivial, a14081, trivial⟩

theorem a14083 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0352.g14083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14084 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0352.g14084 ⟨a14083, a14082, trivial, trivial, trivial, trivial, a14080, trivial⟩

theorem a14085 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0352.g14085 ⟨a14084, a14076, a14068, trivial, trivial, a14066, trivial⟩

theorem a14086 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0352.g14086 ⟨a14085, a14054, a14030, trivial⟩

theorem a14087 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0352.g14087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14088 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0352.g14088 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14089 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14089 ⟨trivial, a14088, trivial⟩

theorem a14090 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0352.g14090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14091 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0352.g14091 ⟨a14090, a14089, a14087, trivial⟩

theorem a14092 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0352.g14092 ⟨a14091, trivial⟩

theorem a14093 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0352.g14093 ⟨a14092, a14086, trivial⟩

theorem a14094 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0352.g14094 ⟨trivial, trivial, trivial, trivial⟩

theorem a14095 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0352.g14095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14096 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0352.g14096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14097 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0352.g14097 ⟨a14096, trivial, trivial, a14095, trivial⟩

theorem a14098 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14098 ⟨trivial, a14097, trivial⟩

theorem a14099 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0352.g14099 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14100 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0352.g14100 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14101 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14101 ⟨trivial, a14100, trivial⟩

theorem a14102 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0352.g14102 ⟨trivial, a14101, trivial, trivial, trivial, trivial, a14099, trivial⟩

theorem a14103 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0352.g14103 ⟨a14102, a14098, a14094, trivial, trivial⟩

theorem a14104 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0352.g14104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14105 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14105 ⟨trivial, a14104, trivial⟩

theorem a14106 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14106 ⟨trivial, a14105, trivial⟩

theorem a14107 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0352.g14107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14108 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0352.g14108 ⟨a14107, trivial, trivial, trivial, trivial⟩

theorem a14109 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14109 ⟨trivial, a14108, trivial⟩

theorem a14110 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0352.g14110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14111 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0352.g14111 ⟨a14110, a14109, a14106, trivial, trivial⟩

theorem a14112 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14112 ⟨trivial, a14111, trivial⟩

theorem a14113 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0352.g14113 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14114 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0352.g14114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14115 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0352.g14115 ⟨trivial, a14114, trivial⟩

theorem a14116 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0352.g14116 ⟨trivial, a14115, trivial, trivial, trivial, a14113, trivial⟩

theorem a14117 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0352.g14117 ⟨a14116, a14112, a14103, trivial⟩

theorem a14118 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0352.g14118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14119 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0352.g14119 ⟨a14118, trivial, trivial, trivial, trivial⟩

theorem a14120 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0353.g14120 ⟨trivial, a14119, trivial⟩

theorem a14121 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0353.g14121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14122 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0353.g14122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14121, trivial⟩

theorem a14123 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0353.g14123 ⟨a14122, a14120, trivial, trivial, trivial, trivial⟩

theorem a14124 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0353.g14124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14125 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0353.g14125 ⟨trivial, trivial, a14124, trivial⟩

theorem a14126 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0353.g14126 ⟨trivial, trivial, trivial, trivial⟩

theorem a14127 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0353.g14127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14128 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0353.g14128 ⟨trivial, a14127, trivial⟩

theorem a14129 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0353.g14129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14130 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 3 Block0353.g14130 ⟨a14129, a14128, a14126, trivial, trivial, trivial⟩

theorem a14131 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0353.g14131 ⟨trivial, a14130, trivial⟩

theorem a14132 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0353.g14132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14133 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0353.g14133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14134 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0353.g14134 ⟨trivial, a14133, trivial⟩

theorem a14135 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0353.g14135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14136 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0353.g14136 ⟨a14135, a14134, trivial, trivial, trivial, trivial, a14132, trivial⟩

theorem a14137 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block0353.g14137 ⟨a14136, a14131, a14125, a14123, trivial⟩

theorem a14138 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0353.g14138 ⟨a14137, trivial⟩

theorem a14139 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0353.g14139 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14140 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0353.g14140 ⟨trivial, a14139, trivial⟩

theorem a14141 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0353.g14141 ⟨trivial, a14140, trivial, trivial, trivial, trivial⟩

theorem a14142 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0353.g14142 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14143 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0353.g14143 ⟨trivial, a14142, trivial⟩

theorem a14144 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0353.g14144 ⟨trivial, a14143, trivial, a14141, trivial⟩

theorem a14145 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0353.g14145 ⟨a14144, trivial⟩

theorem a14146 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0353.g14146 ⟨a14145, a14138, a14117, trivial⟩

theorem a14147 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0353.g14147 ⟨a14146, a14093, a14009, trivial⟩

theorem a14148 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0353.g14148 ⟨a14147, a13948, trivial⟩

theorem a14149 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0353.g14149 ⟨a14148, trivial⟩

theorem a14150 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0353.g14150 ⟨trivial, trivial, trivial⟩

theorem a14151 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0353.g14151 ⟨trivial, a14150, trivial⟩

theorem a14152 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0353.g14152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14153 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0353.g14153 ⟨a14152, a14151, trivial, trivial⟩

theorem a14154 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0353.g14154 ⟨a14153, trivial⟩

theorem a14155 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0353.g14155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14156 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0353.g14156 ⟨a14155, trivial, trivial, trivial⟩

theorem a14157 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0353.g14157 ⟨a14156, trivial⟩

theorem a14158 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0353.g14158 ⟨trivial, a14157, trivial⟩

theorem a14159 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0353.g14159 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14160 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0354.g14160 ⟨a14159, a14158, trivial, trivial, a14154, trivial⟩

theorem a14161 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0354.g14161 ⟨a14160, trivial, trivial⟩

theorem a14162 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0354.g14162 ⟨trivial, trivial, trivial, trivial⟩

theorem a14163 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0354.g14163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14164 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0354.g14164 ⟨a14163, trivial, trivial, a14162, trivial⟩

theorem a14165 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0354.g14165 ⟨a14164, trivial, a14161, trivial⟩

theorem a14166 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0354.g14166 ⟨trivial, trivial, trivial⟩

theorem a14167 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0354.g14167 ⟨trivial, trivial, trivial, trivial⟩

theorem a14168 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0354.g14168 ⟨a14167, a14166, trivial⟩

theorem a14169 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0354.g14169 ⟨trivial, trivial, trivial⟩

theorem a14170 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0354.g14170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14171 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0354.g14171 ⟨a14170, trivial, trivial, trivial, a14169, trivial⟩

theorem a14172 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0354.g14172 ⟨a14171, trivial, trivial, trivial⟩

theorem a14173 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0354.g14173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14174 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0354.g14174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14175 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0354.g14175 ⟨a14174, trivial, trivial, trivial, a14173, trivial⟩

theorem a14176 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0354.g14176 ⟨a14175, a14172, trivial⟩

theorem a14177 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0354.g14177 ⟨trivial, a14176, trivial⟩

theorem a14178 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0354.g14178 ⟨trivial, trivial, trivial⟩

theorem a14179 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0354.g14179 ⟨trivial, a14178, trivial⟩

theorem a14180 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0354.g14180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14181 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0354.g14181 ⟨a14180, a14179, trivial, trivial, trivial⟩

theorem a14182 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0354.g14182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14183 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0354.g14183 ⟨a14182, a14181, trivial⟩

theorem a14184 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0354.g14184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14185 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0354.g14185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14186 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0354.g14186 ⟨a14185, trivial, a14184, trivial⟩

theorem a14187 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0354.g14187 ⟨trivial, a14186, trivial⟩

theorem a14188 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0354.g14188 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14189 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0354.g14189 ⟨trivial, trivial, a14188, trivial⟩

theorem a14190 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0354.g14190 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14191 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0354.g14191 ⟨trivial, a14190, trivial⟩

theorem a14192 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0354.g14192 ⟨trivial, a14191, trivial, trivial, trivial, a14189, trivial⟩

theorem a14193 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0354.g14193 ⟨a14192, a14187, trivial, trivial, trivial, a14183, trivial⟩

theorem a14194 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0354.g14194 ⟨a14193, a14177, trivial, trivial⟩

theorem a14195 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0354.g14195 ⟨trivial, trivial, trivial, trivial⟩

theorem a14196 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0354.g14196 ⟨trivial, a14195, trivial⟩

theorem a14197 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0354.g14197 ⟨trivial, a14196, trivial⟩

theorem a14198 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0354.g14198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14199 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0354.g14199 ⟨a14198, a14197, trivial, trivial, trivial⟩

theorem a14200 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0355.g14200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14201 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14201 ⟨trivial, a14200, trivial⟩

theorem a14202 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0355.g14202 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14203 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0355.g14203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a14202, trivial⟩

theorem a14204 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0355.g14204 ⟨a14203, a14201, trivial, trivial, a14199, trivial⟩

theorem a14205 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0355.g14205 ⟨a14204, a14194, trivial⟩

theorem a14206 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0355.g14206 ⟨trivial, trivial, trivial⟩

theorem a14207 : GoodAt (mkPar 10 4) tab10 [1, 4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14207 ⟨trivial, a14206, trivial⟩

theorem a14208 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0355.g14208 ⟨a14207, a14205, trivial⟩

theorem a14209 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0355.g14209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14210 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0355.g14210 ⟨a14209, trivial, trivial, trivial⟩

theorem a14211 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0355.g14211 ⟨a14210, trivial⟩

theorem a14212 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14212 ⟨trivial, a14211, trivial⟩

theorem a14213 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0355.g14213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14214 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0355.g14214 ⟨a14213, a14212, trivial, trivial⟩

theorem a14215 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0355.g14215 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14216 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0355.g14216 ⟨a14215, trivial, trivial, a14214, trivial⟩

theorem a14217 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0355.g14217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14218 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0355.g14218 ⟨a14217, trivial, trivial, trivial, trivial⟩

theorem a14219 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0355.g14219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14220 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0355.g14220 ⟨a14219, a14218, trivial⟩

theorem a14221 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14221 ⟨trivial, a14220, trivial⟩

theorem a14222 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0355.g14222 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14223 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14223 ⟨trivial, a14222, trivial⟩

theorem a14224 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0355.g14224 ⟨trivial, trivial, trivial, trivial⟩

theorem a14225 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14225 ⟨trivial, a14224, trivial⟩

theorem a14226 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0355.g14226 ⟨trivial, a14225, trivial, trivial, trivial, trivial, a14223, trivial⟩

theorem a14227 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0355.g14227 ⟨a14226, a14221, trivial, trivial, trivial⟩

theorem a14228 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0355.g14228 ⟨trivial, trivial, trivial⟩

theorem a14229 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14229 ⟨trivial, a14228, trivial⟩

theorem a14230 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0355.g14230 ⟨trivial, a14229, trivial, trivial, trivial⟩

theorem a14231 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14231 ⟨trivial, a14230, trivial⟩

theorem a14232 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0355.g14232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14233 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0355.g14233 ⟨a14232, a14231, a14227, trivial⟩

theorem a14234 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14234 ⟨trivial, a14233, trivial⟩

theorem a14235 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0355.g14235 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14236 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0355.g14236 ⟨trivial, trivial, trivial, trivial, a14235, trivial⟩

theorem a14237 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 6, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0355.g14237 ⟨trivial, trivial, trivial, trivial⟩

theorem a14238 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 6, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0355.g14238 ⟨trivial, a14237, trivial⟩

theorem a14239 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 5, 1, 0, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0355.g14239 ⟨trivial, a14238, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
