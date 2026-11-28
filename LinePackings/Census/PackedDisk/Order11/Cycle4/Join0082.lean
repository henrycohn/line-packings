module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0328
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0329
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0330
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0331
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0081

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a13120 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0328.g13120 ⟨a13119, trivial, trivial, trivial, trivial⟩

theorem a13121 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0328.g13121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13122 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0328.g13122 ⟨a13121, trivial, a13120, trivial⟩

theorem a13123 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13123 ⟨trivial, a13122, trivial⟩

theorem a13124 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0328.g13124 ⟨trivial, trivial, trivial, trivial⟩

theorem a13125 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0328.g13125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13126 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13126 ⟨trivial, a13125, trivial⟩

theorem a13127 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0328.g13127 ⟨trivial, a13126, trivial, trivial, trivial, a13124, trivial⟩

theorem a13128 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0328.g13128 ⟨a13127, a13123, trivial, a13118, trivial⟩

theorem a13129 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0328.g13129 ⟨a13128, trivial⟩

theorem a13130 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0328.g13130 ⟨a13129, a13114, trivial⟩

theorem a13131 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0328.g13131 ⟨trivial, trivial, trivial, trivial⟩

theorem a13132 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0328.g13132 ⟨trivial, trivial, a13131, trivial⟩

theorem a13133 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0328.g13133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13134 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0328.g13134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13135 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0328.g13135 ⟨trivial, trivial, a13134, trivial⟩

theorem a13136 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13136 ⟨trivial, a13135, trivial⟩

theorem a13137 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0328.g13137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13138 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 11 Block0328.g13138 ⟨a13137, a13136, trivial, a13133, trivial, trivial, trivial⟩

theorem a13139 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0328.g13139 ⟨a13138, trivial, a13132, trivial⟩

theorem a13140 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0328.g13140 ⟨trivial, trivial, trivial, trivial⟩

theorem a13141 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13141 ⟨trivial, a13140, trivial⟩

theorem a13142 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0328.g13142 ⟨trivial, a13141, trivial, trivial, trivial, trivial⟩

theorem a13143 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13143 ⟨trivial, a13142, trivial⟩

theorem a13144 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0328.g13144 ⟨trivial, a13143, trivial, trivial, trivial, trivial⟩

theorem a13145 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0328.g13145 ⟨a13144, trivial, a13139, trivial⟩

theorem a13146 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0328.g13146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13147 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0328.g13147 ⟨a13146, trivial, trivial, trivial⟩

theorem a13148 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13148 ⟨trivial, a13147, trivial⟩

theorem a13149 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0328.g13149 ⟨trivial, trivial, a13148, trivial⟩

theorem a13150 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0328.g13150 ⟨trivial, trivial, trivial, trivial⟩

theorem a13151 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0328.g13151 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13152 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0328.g13152 ⟨trivial, trivial, trivial, a13151, trivial⟩

theorem a13153 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0328.g13153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13154 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0328.g13154 ⟨a13153, a13152, trivial⟩

theorem a13155 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13155 ⟨trivial, a13154, trivial⟩

theorem a13156 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13156 ⟨trivial, a13155, trivial⟩

theorem a13157 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0328.g13157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13158 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0328.g13158 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13159 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0328.g13159 ⟨trivial, a13158, trivial⟩

theorem a13160 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0329.g13160 ⟨trivial, a13159, trivial, trivial⟩

theorem a13161 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0329.g13161 ⟨trivial, trivial, trivial, trivial⟩

theorem a13162 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13162 ⟨trivial, a13161, trivial⟩

theorem a13163 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0329.g13163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13164 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 7 Block0329.g13164 ⟨a13163, a13162, a13160, a13157, trivial, trivial, trivial, trivial⟩

theorem a13165 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0329.g13165 ⟨a13164, a13156, a13150, trivial, trivial⟩

theorem a13166 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0329.g13166 ⟨trivial, trivial, trivial⟩

theorem a13167 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13167 ⟨trivial, a13166, trivial⟩

theorem a13168 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0329.g13168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13169 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0329.g13169 ⟨a13168, a13167, trivial, trivial⟩

theorem a13170 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13170 ⟨trivial, a13169, trivial⟩

theorem a13171 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0329.g13171 ⟨trivial, a13170, trivial, trivial⟩

theorem a13172 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0329.g13172 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13173 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13173 ⟨trivial, a13172, trivial⟩

theorem a13174 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0329.g13174 ⟨trivial, a13173, trivial, trivial⟩

theorem a13175 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0329.g13175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13176 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13176 ⟨trivial, a13175, trivial⟩

theorem a13177 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block0329.g13177 ⟨trivial, a13176, a13174, trivial, trivial, trivial, trivial⟩

theorem a13178 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0329.g13178 ⟨a13177, a13171, a13165, trivial⟩

theorem a13179 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0329.g13179 ⟨trivial, trivial, trivial, trivial⟩

theorem a13180 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13180 ⟨trivial, a13179, trivial⟩

theorem a13181 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0329.g13181 ⟨a13180, a13178, trivial⟩

theorem a13182 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0329.g13182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13183 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0329.g13183 ⟨trivial, trivial, a13182, trivial⟩

theorem a13184 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0329.g13184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13185 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0329.g13185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13186 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13186 ⟨trivial, a13185, trivial⟩

theorem a13187 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0329.g13187 ⟨trivial, a13186, trivial, a13184, trivial⟩

theorem a13188 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13188 ⟨trivial, a13187, trivial⟩

theorem a13189 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0329.g13189 ⟨trivial, a13188, trivial, trivial, trivial, trivial, a13183, trivial⟩

theorem a13190 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0329.g13190 ⟨a13189, a13181, a13149, trivial, a13145, trivial⟩

theorem a13191 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0329.g13191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13192 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0329.g13192 ⟨trivial, trivial, trivial, trivial⟩

theorem a13193 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0329.g13193 ⟨trivial, trivial, a13192, trivial⟩

theorem a13194 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0329.g13194 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13195 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0329.g13195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13196 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0329.g13196 ⟨trivial, a13195, trivial⟩

theorem a13197 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0329.g13197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13198 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 11 Block0329.g13198 ⟨a13197, a13196, trivial, a13194, trivial, trivial, trivial⟩

theorem a13199 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 4 Block0329.g13199 ⟨a13198, trivial, a13193, a13191, trivial⟩

theorem a13200 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0330.g13200 ⟨trivial, trivial, trivial, trivial⟩

theorem a13201 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0330.g13201 ⟨trivial, trivial, a13200, trivial⟩

theorem a13202 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0330.g13202 ⟨trivial, trivial, trivial, trivial⟩

theorem a13203 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0330.g13203 ⟨a13202, trivial, trivial⟩

theorem a13204 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0330.g13204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13205 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0330.g13205 ⟨trivial, trivial, trivial, trivial⟩

theorem a13206 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0330.g13206 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13207 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0330.g13207 ⟨trivial, a13206, trivial⟩

theorem a13208 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0330.g13208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13209 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0330.g13209 ⟨a13208, a13207, trivial, trivial, trivial, trivial, trivial⟩

theorem a13210 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0330.g13210 ⟨trivial, a13209, trivial⟩

theorem a13211 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0330.g13211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13212 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 3 Block0330.g13212 ⟨a13211, a13210, a13205, a13204, trivial, trivial, trivial⟩

theorem a13213 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0330.g13213 ⟨a13212, a13203, a13201, a13199, trivial⟩

theorem a13214 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0330.g13214 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13215 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0330.g13215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13216 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0330.g13216 ⟨a13215, trivial, trivial, trivial, trivial⟩

theorem a13217 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0330.g13217 ⟨trivial, trivial, trivial⟩

theorem a13218 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0330.g13218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13219 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0330.g13219 ⟨a13218, a13217, a13216, trivial⟩

theorem a13220 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0330.g13220 ⟨trivial, trivial, trivial, trivial⟩

theorem a13221 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0330.g13221 ⟨a13220, trivial, a13219, trivial⟩

theorem a13222 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0330.g13222 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13223 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0330.g13223 ⟨trivial, trivial, trivial, trivial⟩

theorem a13224 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0330.g13224 ⟨trivial, trivial, a13223, trivial⟩

theorem a13225 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0330.g13225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13226 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0330.g13226 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13227 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0330.g13227 ⟨a13226, trivial, a13225, trivial⟩

theorem a13228 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0330.g13228 ⟨trivial, a13227, trivial⟩

theorem a13229 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0330.g13229 ⟨trivial, a13228, trivial⟩

theorem a13230 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0330.g13230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13231 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0330.g13231 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13232 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0330.g13232 ⟨trivial, a13231, trivial⟩

theorem a13233 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0330.g13233 ⟨trivial, a13232, trivial, trivial⟩

theorem a13234 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0330.g13234 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13235 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0330.g13235 ⟨trivial, a13234, trivial⟩

theorem a13236 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0330.g13236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13237 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 7 Block0330.g13237 ⟨a13236, a13235, a13233, a13230, trivial, trivial, trivial, trivial⟩

theorem a13238 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 1 Block0330.g13238 ⟨a13237, a13229, a13224, a13222, trivial, trivial⟩

theorem a13239 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0330.g13239 ⟨trivial, trivial, trivial, trivial⟩

theorem a13240 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0331.g13240 ⟨trivial, trivial, a13239, trivial⟩

theorem a13241 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0331.g13241 ⟨trivial, trivial, trivial, trivial⟩

theorem a13242 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0331.g13242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13243 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0331.g13243 ⟨a13242, a13241, trivial, trivial, trivial⟩

theorem a13244 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0331.g13244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13245 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0331.g13245 ⟨trivial, a13244, trivial⟩

theorem a13246 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0331.g13246 ⟨trivial, a13245, trivial, trivial⟩

theorem a13247 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0331.g13247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13248 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0331.g13248 ⟨a13247, trivial, trivial, trivial⟩

theorem a13249 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0331.g13249 ⟨trivial, a13248, trivial⟩

theorem a13250 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0331.g13250 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13251 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0331.g13251 ⟨trivial, trivial, trivial⟩

theorem a13252 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0331.g13252 ⟨trivial, a13251, trivial, trivial, trivial, trivial, a13250, trivial⟩

theorem a13253 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0331.g13253 ⟨a13252, a13249, a13246, trivial, trivial, trivial⟩

theorem a13254 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0331.g13254 ⟨trivial, a13253, trivial⟩

theorem a13255 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0331.g13255 ⟨trivial, trivial, trivial, trivial⟩

theorem a13256 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0331.g13256 ⟨a13255, a13254, a13243, trivial⟩

theorem a13257 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0331.g13257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13258 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0331.g13258 ⟨a13257, trivial, trivial, trivial, trivial, trivial⟩

theorem a13259 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0331.g13259 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13260 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0331.g13260 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13261 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 4, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0331.g13261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13262 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 4, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0331.g13262 ⟨trivial, a13261, trivial⟩

theorem a13263 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0331.g13263 ⟨trivial, a13262, trivial, trivial, trivial, trivial, trivial⟩

theorem a13264 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0331.g13264 ⟨trivial, a13263, trivial⟩

theorem a13265 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0331.g13265 ⟨trivial, a13264, a13260, trivial⟩

theorem a13266 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0331.g13266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13267 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0331.g13267 ⟨trivial, a13266, trivial⟩

theorem a13268 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0331.g13268 ⟨trivial, a13267, trivial, trivial, trivial, trivial, trivial⟩

theorem a13269 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0331.g13269 ⟨trivial, a13268, trivial⟩

theorem a13270 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0331.g13270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13271 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0331.g13271 ⟨a13270, a13269, a13265, a13259, trivial, trivial, a13258, trivial⟩

theorem a13272 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0331.g13272 ⟨a13271, a13256, a13240, a13238, trivial⟩

theorem a13273 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0331.g13273 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13274 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0331.g13274 ⟨trivial, a13273, trivial⟩

theorem a13275 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0331.g13275 ⟨a13274, a13272, trivial⟩

theorem a13276 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0331.g13276 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13277 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0331.g13277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13278 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block0331.g13278 ⟨trivial, trivial, a13277, trivial, trivial⟩

theorem a13279 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0331.g13279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
