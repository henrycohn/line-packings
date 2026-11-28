module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1952
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1953
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1954
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1955
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0486
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0487

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a78080 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1952.g78080 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78081 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1952.g78081 ⟨a78080, a78079, trivial⟩

theorem a78082 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1952.g78082 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78083 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1952.g78083 ⟨a78082, a78081, trivial⟩

theorem a78084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78084 ⟨trivial, a78083, trivial⟩

theorem a78085 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78085 ⟨trivial, trivial, trivial, trivial⟩

theorem a78086 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78086 ⟨trivial, a78085, trivial⟩

theorem a78087 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1952.g78087 ⟨trivial, a78086, trivial, trivial, trivial, trivial, trivial⟩

theorem a78088 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1952.g78088 ⟨a78087, a78084, a78075, trivial⟩

theorem a78089 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78089 ⟨trivial, trivial, trivial, trivial⟩

theorem a78090 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1952.g78090 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78091 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1952.g78091 ⟨a78090, trivial, trivial⟩

theorem a78092 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78092 ⟨trivial, trivial, trivial, trivial⟩

theorem a78093 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1952.g78093 ⟨a78092, a78091, trivial⟩

theorem a78094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1952.g78094 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78095 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1952.g78095 ⟨a78094, a78093, trivial⟩

theorem a78096 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78096 ⟨trivial, trivial, trivial, trivial⟩

theorem a78097 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78097 ⟨trivial, a78096, trivial⟩

theorem a78098 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78098 ⟨trivial, a78097, trivial⟩

theorem a78099 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78099 ⟨trivial, a78098, trivial⟩

theorem a78100 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78100 ⟨trivial, trivial, trivial, trivial⟩

theorem a78101 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1952.g78101 ⟨trivial, trivial, trivial, trivial, trivial, a78100, trivial⟩

theorem a78102 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1952.g78102 ⟨a78101, a78099, a78095, trivial⟩

theorem a78103 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78103 ⟨trivial, a78102, trivial⟩

theorem a78104 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1952.g78104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78105 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78105 ⟨trivial, trivial, trivial, trivial⟩

theorem a78106 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78106 ⟨trivial, trivial, trivial, trivial⟩

theorem a78107 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78107 ⟨trivial, a78106, trivial⟩

theorem a78108 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1952.g78108 ⟨trivial, a78107, trivial, a78105, trivial⟩

theorem a78109 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78109 ⟨trivial, a78108, trivial⟩

theorem a78110 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1952.g78110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78111 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1952.g78111 ⟨a78110, a78109, trivial, trivial, trivial, trivial, trivial, a78104, trivial⟩

theorem a78112 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1952.g78112 ⟨a78111, a78103, a78089, a78088, trivial⟩

theorem a78113 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1952.g78113 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78114 : GoodAt (mkPar 12 5) tab12 [1, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78114 ⟨trivial, a78113, trivial⟩

theorem a78115 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1952.g78115 ⟨a78114, a78112, trivial⟩

theorem a78116 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78116 ⟨trivial, trivial, trivial, trivial⟩

theorem a78117 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1952.g78117 ⟨trivial, trivial, trivial, trivial⟩

theorem a78118 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1952.g78118 ⟨trivial, a78117, trivial⟩

theorem a78119 : GoodAt (mkPar 12 5) tab12 [0, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1952.g78119 ⟨trivial, a78118, trivial, trivial, a78116, trivial⟩

theorem a78120 : GoodAt (mkPar 12 5) tab12 [6, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1953.g78120 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78121 : GoodAt (mkPar 12 5) tab12 [8, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1953.g78121 ⟨trivial, trivial, trivial, trivial⟩

theorem a78122 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78122 ⟨trivial, trivial, trivial⟩

theorem a78123 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1953.g78123 ⟨trivial, a78122, trivial⟩

theorem a78124 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1953.g78124 ⟨trivial, a78123, trivial, trivial, trivial⟩

theorem a78125 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1953.g78125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78126 : GoodAt (mkPar 12 5) tab12 [3, 0, 9, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1953.g78126 ⟨trivial, a78125, trivial⟩

theorem a78127 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1953.g78127 ⟨trivial, a78126, trivial, trivial, a78124, trivial⟩

theorem a78128 : GoodAt (mkPar 12 5) tab12 [9, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1953.g78128 ⟨trivial, a78127, trivial⟩

theorem a78129 : GoodAt (mkPar 12 5) tab12 [10, 8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block1953.g78129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78130 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 190 Block1953.g78130 ⟨a78129, a78128, a78121, trivial, a78120, trivial, trivial, trivial, trivial, trivial, a78119, trivial⟩

theorem a78131 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 38 Block1953.g78131 ⟨a78130, a78115, a78072, trivial, a78067, a78062, trivial, trivial, a78061, trivial⟩

theorem a78132 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1953.g78132 ⟨a78131, a78036, a77923, a77908, a77883, trivial⟩

theorem a78133 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1953.g78133 ⟨trivial, trivial, trivial, trivial⟩

theorem a78134 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78134 ⟨trivial, trivial, trivial⟩

theorem a78135 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78135 ⟨trivial, trivial, trivial⟩

theorem a78136 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1953.g78136 ⟨trivial, a78135, trivial⟩

theorem a78137 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1953.g78137 ⟨trivial, a78136, trivial, trivial, trivial, trivial⟩

theorem a78138 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1953.g78138 ⟨a78137, a78134, trivial⟩

theorem a78139 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1953.g78139 ⟨trivial, trivial, a78138, trivial⟩

theorem a78140 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78140 ⟨trivial, trivial, trivial⟩

theorem a78141 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1953.g78141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78142 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1953.g78142 ⟨a78141, a78140, trivial⟩

theorem a78143 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1953.g78143 ⟨trivial, a78142, trivial⟩

theorem a78144 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1953.g78144 ⟨trivial, a78143, a78139, trivial⟩

theorem a78145 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78145 ⟨trivial, trivial, trivial⟩

theorem a78146 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78146 ⟨trivial, trivial, trivial⟩

theorem a78147 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1953.g78147 ⟨trivial, a78146, trivial, trivial, trivial, trivial⟩

theorem a78148 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1953.g78148 ⟨a78147, a78145, trivial⟩

theorem a78149 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1953.g78149 ⟨trivial, trivial, a78148, trivial⟩

theorem a78150 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78150 ⟨trivial, trivial, trivial⟩

theorem a78151 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1953.g78151 ⟨trivial, a78150, trivial⟩

theorem a78152 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78152 ⟨trivial, trivial, trivial⟩

theorem a78153 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1953.g78153 ⟨trivial, a78152, trivial⟩

theorem a78154 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1953.g78154 ⟨trivial, a78153, trivial, trivial, trivial, trivial⟩

theorem a78155 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1953.g78155 ⟨a78154, a78151, trivial⟩

theorem a78156 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1953.g78156 ⟨trivial, a78155, trivial⟩

theorem a78157 : GoodAt (mkPar 12 5) tab12 [3, 4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1953.g78157 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78158 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1953.g78158 ⟨a78157, a78156, a78149, a78144, trivial⟩

theorem a78159 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1953.g78159 ⟨trivial, trivial, trivial⟩

theorem a78160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1954.g78160 ⟨trivial, trivial, trivial⟩

theorem a78161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1954.g78161 ⟨trivial, a78160, trivial⟩

theorem a78162 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1954.g78162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78163 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1954.g78163 ⟨a78162, a78161, a78159, trivial⟩

theorem a78164 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1954.g78164 ⟨trivial, trivial, a78163, trivial⟩

theorem a78165 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1954.g78165 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78166 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1954.g78166 ⟨a78165, trivial, trivial, trivial⟩

theorem a78167 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1954.g78167 ⟨trivial, a78166, trivial⟩

theorem a78168 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1954.g78168 ⟨trivial, a78167, a78164, trivial⟩

theorem a78169 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1954.g78169 ⟨trivial, trivial, trivial, trivial⟩

theorem a78170 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1954.g78170 ⟨trivial, a78169, trivial⟩

theorem a78171 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1954.g78171 ⟨a78170, trivial⟩

theorem a78172 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1954.g78172 ⟨trivial, a78171, trivial, trivial⟩

theorem a78173 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1954.g78173 ⟨a78172, trivial⟩

theorem a78174 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1954.g78174 ⟨a78173, trivial⟩

theorem a78175 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1954.g78175 ⟨trivial, trivial, trivial⟩

theorem a78176 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1954.g78176 ⟨trivial, a78175, trivial⟩

theorem a78177 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1954.g78177 ⟨trivial, a78176, trivial, trivial⟩

theorem a78178 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1954.g78178 ⟨a78177, a78174, trivial⟩

theorem a78179 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1954.g78179 ⟨trivial, trivial, trivial⟩

theorem a78180 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1954.g78180 ⟨a78179, trivial⟩

theorem a78181 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1954.g78181 ⟨trivial, a78180, trivial⟩

theorem a78182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1954.g78182 ⟨trivial, a78181, trivial, trivial⟩

theorem a78183 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1954.g78183 ⟨a78182, trivial⟩

theorem a78184 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1954.g78184 ⟨trivial, a78183, trivial⟩

theorem a78185 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1954.g78185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78186 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1954.g78186 ⟨a78185, a78184, trivial⟩

theorem a78187 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1954.g78187 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78188 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1954.g78188 ⟨a78187, a78186, trivial⟩

theorem a78189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1954.g78189 ⟨trivial, a78188, trivial⟩

theorem a78190 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1954.g78190 ⟨trivial, trivial, trivial⟩

theorem a78191 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1954.g78191 ⟨trivial, trivial, trivial, trivial⟩

theorem a78192 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1954.g78192 ⟨trivial, a78191, trivial⟩

theorem a78193 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1954.g78193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78194 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1954.g78194 ⟨a78193, a78192, trivial, trivial, trivial, a78190, trivial⟩

theorem a78195 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1954.g78195 ⟨a78194, a78189, a78178, trivial⟩

theorem a78196 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1954.g78196 ⟨trivial, trivial, trivial⟩

theorem a78197 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1954.g78197 ⟨trivial, trivial, a78196, trivial⟩

theorem a78198 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1954.g78198 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78199 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1954.g78199 ⟨a78198, trivial, trivial⟩

theorem a78200 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1955.g78200 ⟨a78199, trivial, trivial⟩

theorem a78201 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1955.g78201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78202 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1955.g78202 ⟨a78201, trivial, trivial, trivial, trivial, trivial⟩

theorem a78203 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1955.g78203 ⟨a78202, a78200, trivial⟩

theorem a78204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1955.g78204 ⟨trivial, trivial, trivial⟩

theorem a78205 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78205 ⟨trivial, a78204, trivial⟩

theorem a78206 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1955.g78206 ⟨trivial, trivial, trivial, trivial⟩

theorem a78207 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1955.g78207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78208 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block1955.g78208 ⟨a78207, trivial, trivial, trivial, trivial, a78206, trivial⟩

theorem a78209 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1955.g78209 ⟨a78208, a78205, a78203, trivial⟩

theorem a78210 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78210 ⟨trivial, a78209, trivial⟩

theorem a78211 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1955.g78211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78212 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1955.g78212 ⟨trivial, trivial, trivial⟩

theorem a78213 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78213 ⟨trivial, a78212, trivial⟩

theorem a78214 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1955.g78214 ⟨trivial, a78213, trivial, trivial⟩

theorem a78215 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1955.g78215 ⟨trivial, trivial, trivial, trivial⟩

theorem a78216 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78216 ⟨trivial, a78215, trivial⟩

theorem a78217 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1955.g78217 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78218 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1955.g78218 ⟨a78217, a78216, trivial, a78214, trivial⟩

theorem a78219 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78219 ⟨trivial, a78218, trivial⟩

theorem a78220 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1955.g78220 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78221 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78221 ⟨trivial, a78220, trivial⟩

theorem a78222 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1955.g78222 ⟨trivial, a78221, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78223 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1955.g78223 ⟨a78222, a78219, trivial, trivial, trivial, trivial, a78211, trivial⟩

theorem a78224 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1955.g78224 ⟨a78223, a78210, a78197, a78195, trivial⟩

theorem a78225 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1955.g78225 ⟨trivial, trivial, trivial, trivial⟩

theorem a78226 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1955.g78226 ⟨trivial, trivial, trivial, trivial⟩

theorem a78227 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78227 ⟨trivial, a78226, trivial⟩

theorem a78228 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1955.g78228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78229 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1955.g78229 ⟨a78228, a78227, trivial, a78225, trivial⟩

theorem a78230 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78230 ⟨trivial, a78229, trivial⟩

theorem a78231 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1955.g78231 ⟨a78230, trivial⟩

theorem a78232 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1955.g78232 ⟨trivial, trivial, trivial, trivial⟩

theorem a78233 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1955.g78233 ⟨trivial, trivial, trivial, trivial⟩

theorem a78234 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78234 ⟨trivial, a78233, trivial⟩

theorem a78235 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1955.g78235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78236 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1955.g78236 ⟨a78235, a78234, trivial, a78232, trivial⟩

theorem a78237 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1955.g78237 ⟨trivial, trivial, trivial, trivial⟩

theorem a78238 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1955.g78238 ⟨trivial, trivial, trivial, trivial⟩

theorem a78239 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 6, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1955.g78239 ⟨trivial, a78238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
