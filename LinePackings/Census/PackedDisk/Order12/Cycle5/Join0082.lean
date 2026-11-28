module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0328
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0329
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0330
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0331
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0081

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a13120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0328.g13120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13121 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0328.g13121 ⟨a13120, trivial, trivial⟩

theorem a13122 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0328.g13122 ⟨trivial, trivial, trivial, trivial⟩

theorem a13123 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0328.g13123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13124 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0328.g13124 ⟨a13123, trivial, trivial, trivial, a13122, trivial⟩

theorem a13125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0328.g13125 ⟨a13124, a13121, trivial⟩

theorem a13126 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0328.g13126 ⟨trivial, a13125, trivial⟩

theorem a13127 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0328.g13127 ⟨trivial, trivial, trivial⟩

theorem a13128 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0328.g13128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13129 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0328.g13129 ⟨a13128, a13127, trivial⟩

theorem a13130 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0328.g13130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13131 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0328.g13131 ⟨a13130, trivial, trivial, trivial⟩

theorem a13132 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0328.g13132 ⟨trivial, a13131, trivial⟩

theorem a13133 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0328.g13133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13134 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0328.g13134 ⟨trivial, a13133, trivial⟩

theorem a13135 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0328.g13135 ⟨trivial, a13134, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13136 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0328.g13136 ⟨a13135, a13132, trivial, trivial, trivial, a13129, trivial⟩

theorem a13137 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0328.g13137 ⟨a13136, a13126, trivial, trivial⟩

theorem a13138 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0328.g13138 ⟨trivial, trivial, trivial⟩

theorem a13139 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0328.g13139 ⟨trivial, a13138, trivial⟩

theorem a13140 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0328.g13140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0328.g13141 ⟨a13140, a13139, trivial, trivial, trivial⟩

theorem a13142 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0328.g13142 ⟨trivial, trivial, trivial, trivial⟩

theorem a13143 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0328.g13143 ⟨trivial, a13142, trivial⟩

theorem a13144 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0328.g13144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13145 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0328.g13145 ⟨a13144, a13143, trivial, trivial, trivial⟩

theorem a13146 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0328.g13146 ⟨trivial, a13145, trivial⟩

theorem a13147 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0328.g13147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13148 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0328.g13148 ⟨a13147, a13146, trivial, trivial, a13141, trivial⟩

theorem a13149 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0328.g13149 ⟨a13148, a13137, trivial⟩

theorem a13150 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0328.g13150 ⟨trivial, trivial, trivial⟩

theorem a13151 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0328.g13151 ⟨trivial, a13150, trivial⟩

theorem a13152 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0328.g13152 ⟨a13151, a13149, trivial⟩

theorem a13153 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0328.g13153 ⟨trivial, trivial, trivial⟩

theorem a13154 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0328.g13154 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0328.g13155 ⟨a13154, a13153, trivial⟩

theorem a13156 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0328.g13156 ⟨trivial, a13155, trivial⟩

theorem a13157 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0328.g13157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13158 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0328.g13158 ⟨a13157, a13156, trivial, trivial⟩

theorem a13159 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0328.g13159 ⟨trivial, trivial, trivial⟩

theorem a13160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13160 ⟨trivial, a13159, trivial⟩

theorem a13161 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13161 ⟨trivial, a13160, trivial⟩

theorem a13162 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0329.g13162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0329.g13163 ⟨a13162, a13161, trivial, trivial⟩

theorem a13164 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13164 ⟨trivial, a13163, trivial⟩

theorem a13165 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0329.g13165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13166 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0329.g13166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a13165, trivial⟩

theorem a13167 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0329.g13167 ⟨a13166, a13164, trivial, a13158, trivial⟩

theorem a13168 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0329.g13168 ⟨trivial, trivial, trivial⟩

theorem a13169 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0329.g13169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13170 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0329.g13170 ⟨a13169, a13168, trivial⟩

theorem a13171 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13171 ⟨trivial, a13170, trivial⟩

theorem a13172 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0329.g13172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13173 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0329.g13173 ⟨a13172, a13171, trivial, trivial, trivial⟩

theorem a13174 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0329.g13174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13175 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0329.g13175 ⟨a13174, trivial, trivial⟩

theorem a13176 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13176 ⟨trivial, a13175, trivial⟩

theorem a13177 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0329.g13177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13178 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0329.g13178 ⟨a13177, a13176, trivial, trivial, trivial⟩

theorem a13179 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13179 ⟨trivial, a13178, trivial⟩

theorem a13180 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0329.g13180 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13181 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0329.g13181 ⟨trivial, trivial, trivial, trivial, trivial, a13180, trivial⟩

theorem a13182 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0329.g13182 ⟨a13181, a13179, a13173, trivial⟩

theorem a13183 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13183 ⟨trivial, a13182, trivial⟩

theorem a13184 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0329.g13184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13185 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0329.g13185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13186 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13186 ⟨trivial, a13185, trivial⟩

theorem a13187 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0329.g13187 ⟨trivial, a13186, trivial, trivial, a13184, trivial⟩

theorem a13188 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0329.g13188 ⟨trivial, trivial, trivial, trivial⟩

theorem a13189 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13189 ⟨trivial, a13188, trivial⟩

theorem a13190 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0329.g13190 ⟨trivial, a13189, trivial, trivial, trivial, trivial⟩

theorem a13191 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0329.g13191 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13192 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13192 ⟨trivial, a13191, trivial⟩

theorem a13193 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0329.g13193 ⟨trivial, a13192, trivial, a13190, trivial⟩

theorem a13194 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0329.g13194 ⟨trivial, a13193, trivial⟩

theorem a13195 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0329.g13195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13196 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0329.g13196 ⟨a13195, a13194, trivial, trivial, trivial, trivial, trivial, a13187, trivial⟩

theorem a13197 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0329.g13197 ⟨a13196, a13183, trivial, trivial, trivial, trivial, a13167, trivial⟩

theorem a13198 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0329.g13198 ⟨a13197, a13152, trivial, trivial, a13119, trivial⟩

theorem a13199 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0329.g13199 ⟨a13198, a13080, trivial⟩

theorem a13200 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0330.g13200 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13201 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0330.g13201 ⟨a13200, trivial, trivial⟩

theorem a13202 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0330.g13202 ⟨trivial, a13201, trivial⟩

theorem a13203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0330.g13203 ⟨trivial, trivial, trivial, trivial⟩

theorem a13204 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0330.g13204 ⟨trivial, trivial, trivial⟩

theorem a13205 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0330.g13205 ⟨trivial, a13204, trivial⟩

theorem a13206 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0330.g13206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13207 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0330.g13207 ⟨a13206, a13205, trivial, trivial, a13203, trivial⟩

theorem a13208 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0330.g13208 ⟨a13207, a13202, trivial⟩

theorem a13209 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0330.g13209 ⟨trivial, a13208, trivial⟩

theorem a13210 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0330.g13210 ⟨a13209, a13199, trivial⟩

theorem a13211 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0330.g13211 ⟨trivial, trivial, trivial⟩

theorem a13212 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0330.g13212 ⟨trivial, a13211, trivial, trivial, trivial⟩

theorem a13213 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0330.g13213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13214 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0330.g13214 ⟨a13213, a13212, trivial⟩

theorem a13215 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0330.g13215 ⟨trivial, a13214, trivial⟩

theorem a13216 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0330.g13216 ⟨trivial, trivial, trivial⟩

theorem a13217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0330.g13217 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13218 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0330.g13218 ⟨trivial, a13217, trivial⟩

theorem a13219 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0330.g13219 ⟨trivial, a13218, trivial, trivial⟩

theorem a13220 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0330.g13220 ⟨trivial, a13219, trivial⟩

theorem a13221 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0330.g13221 ⟨trivial, a13220, trivial, trivial, trivial, trivial, a13216, trivial⟩

theorem a13222 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0330.g13222 ⟨a13221, a13215, trivial, trivial, trivial⟩

theorem a13223 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0330.g13223 ⟨a13222, trivial, trivial⟩

theorem a13224 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0330.g13224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13225 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0330.g13225 ⟨a13224, trivial, trivial, trivial, trivial⟩

theorem a13226 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0330.g13226 ⟨a13225, a13223, trivial⟩

theorem a13227 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0330.g13227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13228 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0330.g13228 ⟨a13227, trivial, trivial⟩

theorem a13229 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0330.g13229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13230 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0330.g13230 ⟨a13229, trivial, a13228, trivial⟩

theorem a13231 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0330.g13231 ⟨trivial, trivial, trivial, trivial⟩

theorem a13232 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0330.g13232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13233 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0330.g13233 ⟨a13232, a13231, trivial⟩

theorem a13234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0330.g13234 ⟨trivial, a13233, trivial⟩

theorem a13235 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0330.g13235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13236 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0330.g13236 ⟨a13235, a13234, trivial, trivial⟩

theorem a13237 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0330.g13237 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13238 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0330.g13238 ⟨a13237, a13236, trivial⟩

theorem a13239 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0330.g13239 ⟨trivial, a13238, trivial⟩

theorem a13240 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0331.g13240 ⟨trivial, trivial, trivial, trivial⟩

theorem a13241 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0331.g13241 ⟨trivial, trivial, trivial, a13240, trivial⟩

theorem a13242 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0331.g13242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13243 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0331.g13243 ⟨trivial, trivial, a13242, trivial⟩

theorem a13244 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0331.g13244 ⟨trivial, a13243, trivial⟩

theorem a13245 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0331.g13245 ⟨trivial, a13244, trivial, trivial, trivial, trivial, trivial, a13241, trivial⟩

theorem a13246 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0331.g13246 ⟨a13245, a13239, trivial, trivial, a13230, trivial⟩

theorem a13247 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0331.g13247 ⟨a13246, a13226, trivial⟩

theorem a13248 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0331.g13248 ⟨trivial, trivial, trivial⟩

theorem a13249 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0331.g13249 ⟨a13248, trivial⟩

theorem a13250 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0331.g13250 ⟨a13249, trivial, trivial⟩

theorem a13251 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0331.g13251 ⟨trivial, trivial, trivial, trivial⟩

theorem a13252 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0331.g13252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13253 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0331.g13253 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13254 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0331.g13254 ⟨trivial, trivial, trivial, trivial, trivial, a13253, trivial⟩

theorem a13255 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0331.g13255 ⟨a13254, a13252, trivial⟩

theorem a13256 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0331.g13256 ⟨trivial, a13255, trivial⟩

theorem a13257 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0331.g13257 ⟨trivial, trivial, trivial⟩

theorem a13258 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0331.g13258 ⟨trivial, trivial, trivial, trivial⟩

theorem a13259 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0331.g13259 ⟨trivial, a13258, trivial⟩

theorem a13260 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0331.g13260 ⟨trivial, a13259, trivial, trivial, trivial, trivial, a13257, trivial⟩

theorem a13261 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0331.g13261 ⟨a13260, a13256, a13251, trivial, trivial, trivial⟩

theorem a13262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0331.g13262 ⟨a13261, trivial, trivial⟩

theorem a13263 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0331.g13263 ⟨trivial, trivial, trivial⟩

theorem a13264 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0331.g13264 ⟨trivial, a13263, trivial⟩

theorem a13265 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0331.g13265 ⟨trivial, a13264, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13266 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0331.g13266 ⟨a13265, trivial, trivial⟩

theorem a13267 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0331.g13267 ⟨trivial, trivial, trivial, trivial⟩

theorem a13268 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0331.g13268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0331.g13269 ⟨a13268, a13267, trivial⟩

theorem a13270 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0331.g13270 ⟨trivial, a13269, trivial⟩

theorem a13271 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0331.g13271 ⟨trivial, trivial, trivial⟩

theorem a13272 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0331.g13272 ⟨trivial, a13271, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13273 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0331.g13273 ⟨a13272, a13270, trivial, trivial⟩

theorem a13274 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0331.g13274 ⟨trivial, a13273, trivial⟩

theorem a13275 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0331.g13275 ⟨trivial, trivial, trivial, trivial⟩

theorem a13276 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0331.g13276 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13277 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0331.g13277 ⟨trivial, a13276, trivial⟩

theorem a13278 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0331.g13278 ⟨trivial, a13277, trivial, trivial, trivial, trivial, a13275, trivial⟩

theorem a13279 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0331.g13279 ⟨a13278, a13274, trivial, trivial, a13266, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
