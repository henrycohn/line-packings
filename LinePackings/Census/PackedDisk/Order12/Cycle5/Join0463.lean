module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1852
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1853
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1854
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1855
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0462

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a74080 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1852.g74080 ⟨trivial, trivial, trivial, trivial⟩

theorem a74081 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74081 ⟨trivial, a74080, trivial⟩

theorem a74082 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1852.g74082 ⟨trivial, a74081, a74079, trivial⟩

theorem a74083 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1852.g74083 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74084 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1852.g74084 ⟨a74083, trivial⟩

theorem a74085 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1852.g74085 ⟨trivial, trivial, trivial, trivial⟩

theorem a74086 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 447 Block1852.g74086 ⟨trivial, trivial, a74085, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74087 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1852.g74087 ⟨a74086, a74084, a74082, trivial, trivial, trivial, trivial, a74078, trivial⟩

theorem a74088 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1852.g74088 ⟨a74087, a74074, a74062, trivial, trivial, a74055, trivial⟩

theorem a74089 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1852.g74089 ⟨a74088, a74042, a74017, trivial⟩

theorem a74090 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1852.g74090 ⟨trivial, trivial, trivial⟩

theorem a74091 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1852.g74091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74092 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1852.g74092 ⟨a74091, trivial, a74090, trivial⟩

theorem a74093 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74093 ⟨trivial, a74092, trivial⟩

theorem a74094 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1852.g74094 ⟨a74093, a74089, trivial⟩

theorem a74095 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1852.g74095 ⟨a74094, a73974, trivial⟩

theorem a74096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1852.g74096 ⟨trivial, trivial, trivial, trivial⟩

theorem a74097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74097 ⟨trivial, a74096, trivial⟩

theorem a74098 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1852.g74098 ⟨trivial, a74097, trivial, trivial⟩

theorem a74099 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74099 ⟨trivial, a74098, trivial⟩

theorem a74100 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1852.g74100 ⟨a74099, trivial⟩

theorem a74101 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1852.g74101 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74102 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74102 ⟨trivial, a74101, trivial⟩

theorem a74103 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74103 ⟨trivial, a74102, trivial⟩

theorem a74104 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1852.g74104 ⟨trivial, a74103, trivial, trivial, trivial, trivial⟩

theorem a74105 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74105 ⟨trivial, a74104, trivial⟩

theorem a74106 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1852.g74106 ⟨trivial, a74105, trivial, trivial, trivial⟩

theorem a74107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74107 ⟨trivial, a74106, trivial⟩

theorem a74108 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1852.g74108 ⟨a74107, trivial⟩

theorem a74109 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1852.g74109 ⟨a74108, a74100, trivial⟩

theorem a74110 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1852.g74110 ⟨a74109, trivial⟩

theorem a74111 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1852.g74111 ⟨a74110, trivial⟩

theorem a74112 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1852.g74112 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74113 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1852.g74113 ⟨a74112, trivial, trivial, trivial⟩

theorem a74114 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1852.g74114 ⟨trivial, a74113, trivial⟩

theorem a74115 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1852.g74115 ⟨trivial, trivial, trivial⟩

theorem a74116 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1852.g74116 ⟨trivial, a74115, trivial, trivial, trivial, trivial⟩

theorem a74117 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1852.g74117 ⟨a74116, a74114, trivial⟩

theorem a74118 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1852.g74118 ⟨trivial, trivial, trivial⟩

theorem a74119 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1852.g74119 ⟨trivial, trivial, trivial⟩

theorem a74120 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1853.g74120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74121 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1853.g74121 ⟨a74120, a74119, trivial, trivial, trivial⟩

theorem a74122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74122 ⟨trivial, a74121, trivial⟩

theorem a74123 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1853.g74123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74124 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1853.g74124 ⟨a74123, a74122, trivial, trivial⟩

theorem a74125 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1853.g74125 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74126 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1853.g74126 ⟨a74125, a74124, trivial⟩

theorem a74127 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1853.g74127 ⟨a74126, trivial⟩

theorem a74128 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1853.g74128 ⟨trivial, a74127, trivial, a74118, trivial⟩

theorem a74129 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1853.g74129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74130 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74130 ⟨trivial, a74129, trivial⟩

theorem a74131 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1853.g74131 ⟨trivial, a74130, trivial, trivial, trivial, trivial, trivial⟩

theorem a74132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1853.g74132 ⟨a74131, trivial, trivial, trivial⟩

theorem a74133 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1853.g74133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74134 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74134 ⟨trivial, a74133, trivial⟩

theorem a74135 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1853.g74135 ⟨trivial, a74134, trivial, trivial, trivial, trivial, trivial⟩

theorem a74136 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1853.g74136 ⟨a74135, a74132, trivial⟩

theorem a74137 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1853.g74137 ⟨trivial, trivial, trivial, trivial⟩

theorem a74138 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74138 ⟨trivial, a74137, trivial⟩

theorem a74139 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1853.g74139 ⟨trivial, a74138, trivial, trivial, trivial, trivial⟩

theorem a74140 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1853.g74140 ⟨a74139, a74136, trivial⟩

theorem a74141 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74141 ⟨trivial, a74140, trivial⟩

theorem a74142 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1853.g74142 ⟨trivial, trivial, trivial, trivial⟩

theorem a74143 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1853.g74143 ⟨trivial, trivial, trivial, trivial⟩

theorem a74144 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1853.g74144 ⟨a74143, trivial⟩

theorem a74145 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1853.g74145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74146 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74146 ⟨trivial, a74145, trivial⟩

theorem a74147 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74147 ⟨trivial, a74146, trivial⟩

theorem a74148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1853.g74148 ⟨trivial, a74147, trivial, trivial, trivial⟩

theorem a74149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74149 ⟨trivial, a74148, trivial⟩

theorem a74150 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1853.g74150 ⟨trivial, a74149, trivial, trivial⟩

theorem a74151 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1853.g74151 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74152 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1853.g74152 ⟨trivial, trivial, trivial⟩

theorem a74153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1853.g74153 ⟨trivial, a74152, trivial, trivial, trivial⟩

theorem a74154 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74154 ⟨trivial, a74153, trivial⟩

theorem a74155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1853.g74155 ⟨trivial, a74154, a74151, trivial⟩

theorem a74156 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1853.g74156 ⟨trivial, a74155, trivial⟩

theorem a74157 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1853.g74157 ⟨trivial, a74156, a74150, trivial⟩

theorem a74158 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1853.g74158 ⟨a74157, trivial⟩

theorem a74159 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 86 Block1853.g74159 ⟨trivial, a74158, trivial, a74144, trivial, trivial, a74142, trivial⟩

theorem a74160 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1854.g74160 ⟨a74159, a74141, a74128, trivial, a74117, trivial⟩

theorem a74161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1854.g74161 ⟨a74160, trivial, trivial⟩

theorem a74162 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1854.g74162 ⟨a74161, a74111, trivial⟩

theorem a74163 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1854.g74163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74164 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1854.g74164 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1854.g74165 ⟨a74164, a74163, trivial⟩

theorem a74166 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74166 ⟨trivial, a74165, trivial⟩

theorem a74167 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74167 ⟨trivial, a74166, trivial⟩

theorem a74168 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74168 ⟨trivial, a74167, trivial⟩

theorem a74169 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1854.g74169 ⟨a74168, trivial⟩

theorem a74170 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1854.g74170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74171 ⟨trivial, a74170, trivial⟩

theorem a74172 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74172 ⟨trivial, a74171, trivial⟩

theorem a74173 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74173 ⟨trivial, a74172, trivial⟩

theorem a74174 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74174 ⟨trivial, a74173, trivial⟩

theorem a74175 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1854.g74175 ⟨a74174, trivial⟩

theorem a74176 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1854.g74176 ⟨a74175, a74169, trivial, trivial⟩

theorem a74177 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1854.g74177 ⟨trivial, trivial, trivial, trivial⟩

theorem a74178 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74178 ⟨trivial, a74177, trivial⟩

theorem a74179 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1854.g74179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74180 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1854.g74180 ⟨a74179, a74178, trivial, trivial, trivial, trivial⟩

theorem a74181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74181 ⟨trivial, a74180, trivial⟩

theorem a74182 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74182 ⟨trivial, a74181, trivial⟩

theorem a74183 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74183 ⟨trivial, a74182, trivial⟩

theorem a74184 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1854.g74184 ⟨a74183, trivial⟩

theorem a74185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1854.g74185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74186 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74186 ⟨trivial, a74185, trivial⟩

theorem a74187 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74187 ⟨trivial, a74186, trivial⟩

theorem a74188 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74188 ⟨trivial, a74187, trivial⟩

theorem a74189 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1854.g74189 ⟨a74188, trivial⟩

theorem a74190 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1854.g74190 ⟨a74189, a74184, trivial, trivial, trivial⟩

theorem a74191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1854.g74191 ⟨a74190, a74176, trivial⟩

theorem a74192 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1854.g74192 ⟨trivial, trivial, trivial⟩

theorem a74193 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1854.g74193 ⟨a74192, trivial⟩

theorem a74194 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1854.g74194 ⟨trivial, a74193, trivial, trivial⟩

theorem a74195 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1854.g74195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74196 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1854.g74196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74197 : GoodAt (mkPar 12 5) tab12 [6, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1854.g74197 ⟨trivial, a74196, trivial⟩

theorem a74198 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1854.g74198 ⟨trivial, a74197, trivial, trivial, trivial, trivial, trivial, a74195, trivial⟩

theorem a74199 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1854.g74199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74200 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1855.g74200 ⟨trivial, a74199, trivial⟩

theorem a74201 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1855.g74201 ⟨trivial, a74200, trivial, trivial, a74198, trivial⟩

theorem a74202 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1855.g74202 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74203 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1855.g74203 ⟨trivial, a74202, trivial⟩

theorem a74204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1855.g74204 ⟨trivial, a74203, trivial⟩

theorem a74205 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1855.g74205 ⟨trivial, trivial, trivial, trivial, trivial, a74204, trivial⟩

theorem a74206 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1855.g74206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74207 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block1855.g74207 ⟨a74206, trivial, a74205, a74201, trivial⟩

theorem a74208 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1855.g74208 ⟨a74207, trivial⟩

theorem a74209 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1855.g74209 ⟨trivial, trivial, trivial, trivial⟩

theorem a74210 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1855.g74210 ⟨a74209, trivial⟩

theorem a74211 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1855.g74211 ⟨a74210, a74208, trivial, trivial, trivial, trivial⟩

theorem a74212 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1855.g74212 ⟨a74211, a74194, trivial, trivial⟩

theorem a74213 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1855.g74213 ⟨a74212, a74191, trivial⟩

theorem a74214 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1855.g74214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74215 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1855.g74215 ⟨a74214, trivial⟩

theorem a74216 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1855.g74216 ⟨trivial, a74215, trivial, trivial⟩

theorem a74217 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1855.g74217 ⟨trivial, a74216, trivial⟩

theorem a74218 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1855.g74218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74219 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1855.g74219 ⟨a74218, trivial, trivial, trivial, trivial, trivial⟩

theorem a74220 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1855.g74220 ⟨a74219, a74217, trivial, trivial⟩

theorem a74221 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1855.g74221 ⟨a74220, a74213, trivial⟩

theorem a74222 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1855.g74222 ⟨trivial, trivial, trivial⟩

theorem a74223 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1855.g74223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74224 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1855.g74224 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74225 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1855.g74225 ⟨trivial, a74224, trivial⟩

theorem a74226 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1855.g74226 ⟨trivial, a74225, trivial, trivial, trivial⟩

theorem a74227 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1855.g74227 ⟨trivial, a74226, trivial⟩

theorem a74228 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1855.g74228 ⟨trivial, a74227, trivial⟩

theorem a74229 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1855.g74229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74230 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block1855.g74230 ⟨a74229, a74228, a74223, trivial, trivial, trivial, trivial⟩

theorem a74231 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1855.g74231 ⟨a74230, trivial, trivial, a74222, trivial⟩

theorem a74232 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1855.g74232 ⟨a74231, a74221, trivial⟩

theorem a74233 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1855.g74233 ⟨trivial, trivial, trivial, trivial⟩

theorem a74234 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1855.g74234 ⟨a74233, trivial⟩

theorem a74235 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1855.g74235 ⟨trivial, a74234, trivial, trivial, trivial, trivial⟩

theorem a74236 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1855.g74236 ⟨a74235, trivial, trivial, trivial⟩

theorem a74237 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1855.g74237 ⟨trivial, a74236, trivial⟩

theorem a74238 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1855.g74238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74239 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1855.g74239 ⟨a74238, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
