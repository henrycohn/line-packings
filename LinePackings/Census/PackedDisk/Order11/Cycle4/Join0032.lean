module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0128
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0129
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0130
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0131
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0031

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a5120 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0128.g5120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5121 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0128.g5121 ⟨a5120, trivial, trivial, trivial⟩

theorem a5122 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5122 ⟨trivial, a5121, trivial⟩

theorem a5123 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0128.g5123 ⟨trivial, trivial, trivial, trivial⟩

theorem a5124 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0128.g5124 ⟨trivial, trivial, trivial, trivial, trivial, a5123, trivial⟩

theorem a5125 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0128.g5125 ⟨a5124, a5122, a5119, trivial⟩

theorem a5126 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5126 ⟨trivial, a5125, trivial⟩

theorem a5127 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0128.g5127 ⟨trivial, a5126, a5117, trivial⟩

theorem a5128 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0128.g5128 ⟨trivial, trivial, trivial, trivial⟩

theorem a5129 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5129 ⟨trivial, a5128, trivial⟩

theorem a5130 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0128.g5130 ⟨trivial, trivial, trivial⟩

theorem a5131 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0128.g5131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5132 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0128.g5132 ⟨a5131, a5130, a5129, trivial⟩

theorem a5133 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0128.g5133 ⟨trivial, trivial, trivial⟩

theorem a5134 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0128.g5134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5135 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0128.g5135 ⟨a5134, trivial, a5133, trivial⟩

theorem a5136 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5136 ⟨trivial, a5135, trivial⟩

theorem a5137 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0128.g5137 ⟨trivial, trivial, trivial, trivial⟩

theorem a5138 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0128.g5138 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5139 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5139 ⟨trivial, a5138, trivial⟩

theorem a5140 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0128.g5140 ⟨trivial, a5139, trivial, trivial, trivial, trivial, a5137, trivial⟩

theorem a5141 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0128.g5141 ⟨a5140, a5136, a5132, trivial⟩

theorem a5142 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5142 ⟨trivial, a5141, trivial⟩

theorem a5143 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0128.g5143 ⟨trivial, trivial, trivial, trivial⟩

theorem a5144 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0128.g5144 ⟨trivial, trivial, a5143, trivial⟩

theorem a5145 : GoodAt (mkPar 11 4) tab11 [3, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0128.g5145 ⟨trivial, trivial, trivial, trivial⟩

theorem a5146 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0128.g5146 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5147 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5147 ⟨trivial, a5146, trivial⟩

theorem a5148 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0128.g5148 ⟨trivial, a5147, trivial, trivial, trivial⟩

theorem a5149 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5149 ⟨trivial, a5148, trivial⟩

theorem a5150 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0128.g5150 ⟨trivial, a5149, trivial, trivial⟩

theorem a5151 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0128.g5151 ⟨trivial, trivial, trivial, trivial⟩

theorem a5152 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0128.g5152 ⟨trivial, trivial, trivial, trivial⟩

theorem a5153 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5153 ⟨trivial, a5152, trivial⟩

theorem a5154 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0128.g5154 ⟨trivial, a5153, trivial, a5151, trivial⟩

theorem a5155 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0128.g5155 ⟨trivial, a5154, trivial⟩

theorem a5156 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0128.g5156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5157 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 22 Block0128.g5157 ⟨a5156, a5155, a5150, trivial, a5145, trivial, trivial, a5144, trivial⟩

theorem a5158 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0128.g5158 ⟨a5157, a5142, a5127, a5116, a5115, trivial, a5113, trivial⟩

theorem a5159 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0128.g5159 ⟨a5158, a5099, trivial, trivial⟩

theorem a5160 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5160 ⟨trivial, trivial, trivial, trivial⟩

theorem a5161 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0129.g5161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5162 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0129.g5162 ⟨a5161, a5160, trivial, trivial⟩

theorem a5163 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0129.g5163 ⟨trivial, a5162, trivial⟩

theorem a5164 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0129.g5164 ⟨a5163, a5159, trivial⟩

theorem a5165 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0129.g5165 ⟨trivial, trivial, trivial⟩

theorem a5166 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0129.g5166 ⟨trivial, a5165, trivial, trivial, trivial⟩

theorem a5167 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0129.g5167 ⟨trivial, trivial, a5166, trivial, trivial⟩

theorem a5168 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5168 ⟨trivial, trivial, trivial, trivial⟩

theorem a5169 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0129.g5169 ⟨trivial, a5168, trivial⟩

theorem a5170 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0129.g5170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5171 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0129.g5171 ⟨trivial, trivial, trivial, a5170, trivial, trivial⟩

theorem a5172 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5172 ⟨trivial, trivial, trivial, trivial⟩

theorem a5173 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0129.g5173 ⟨trivial, a5172, trivial⟩

theorem a5174 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0129.g5174 ⟨trivial, a5173, trivial, trivial, trivial⟩

theorem a5175 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5175 ⟨trivial, trivial, trivial, trivial⟩

theorem a5176 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0129.g5176 ⟨trivial, trivial, a5175, trivial⟩

theorem a5177 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0129.g5177 ⟨trivial, a5176, trivial⟩

theorem a5178 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0129.g5178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5179 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0129.g5179 ⟨a5178, a5177, a5174, a5171, trivial, trivial, trivial, a5169, trivial⟩

theorem a5180 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0129.g5180 ⟨a5179, a5167, trivial, trivial⟩

theorem a5181 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5181 ⟨trivial, trivial, trivial, trivial⟩

theorem a5182 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5182 ⟨trivial, trivial, trivial, trivial⟩

theorem a5183 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0129.g5183 ⟨trivial, trivial, a5182, trivial⟩

theorem a5184 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0129.g5184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5185 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0129.g5185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5186 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0129.g5186 ⟨a5185, trivial, trivial, trivial⟩

theorem a5187 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0129.g5187 ⟨trivial, a5186, trivial⟩

theorem a5188 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5188 ⟨trivial, trivial, trivial, trivial⟩

theorem a5189 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0129.g5189 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5190 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0129.g5190 ⟨a5189, a5188, a5187, trivial⟩

theorem a5191 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5191 ⟨trivial, trivial, trivial, trivial⟩

theorem a5192 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0129.g5192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5193 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0129.g5193 ⟨a5192, trivial, trivial, trivial, trivial, trivial, a5191, trivial⟩

theorem a5194 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0129.g5194 ⟨a5193, a5190, trivial⟩

theorem a5195 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0129.g5195 ⟨trivial, a5194, trivial⟩

theorem a5196 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5196 ⟨trivial, trivial, trivial, trivial⟩

theorem a5197 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0129.g5197 ⟨trivial, a5196, trivial⟩

theorem a5198 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0129.g5198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5199 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0129.g5199 ⟨trivial, trivial, trivial, trivial⟩

theorem a5200 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0130.g5200 ⟨trivial, trivial, a5199, trivial⟩

theorem a5201 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5201 ⟨trivial, a5200, trivial⟩

theorem a5202 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0130.g5202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5203 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0130.g5203 ⟨a5202, a5201, trivial, a5198, trivial, trivial, trivial, a5197, trivial⟩

theorem a5204 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0130.g5204 ⟨a5203, a5195, a5184, trivial, trivial⟩

theorem a5205 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0130.g5205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5206 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5206 ⟨trivial, a5205, trivial⟩

theorem a5207 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0130.g5207 ⟨a5206, a5204, trivial⟩

theorem a5208 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0130.g5208 ⟨trivial, trivial, trivial, trivial⟩

theorem a5209 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5209 ⟨trivial, a5208, trivial⟩

theorem a5210 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5210 ⟨trivial, a5209, trivial⟩

theorem a5211 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0130.g5211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5212 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0130.g5212 ⟨a5211, a5210, trivial, trivial, trivial⟩

theorem a5213 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0130.g5213 ⟨trivial, trivial, trivial, trivial⟩

theorem a5214 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0130.g5214 ⟨trivial, trivial, a5213, trivial⟩

theorem a5215 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5215 ⟨trivial, a5214, trivial⟩

theorem a5216 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0130.g5216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5217 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0130.g5217 ⟨a5216, a5215, trivial, trivial, trivial, trivial⟩

theorem a5218 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5218 ⟨trivial, a5217, trivial⟩

theorem a5219 : GoodAt (mkPar 11 4) tab11 [7, 5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0130.g5219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5220 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0130.g5220 ⟨a5219, a5218, trivial, trivial, trivial, trivial, trivial, a5212, trivial⟩

theorem a5221 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0130.g5221 ⟨a5220, a5207, a5183, a5181, trivial, a5180, trivial⟩

theorem a5222 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0130.g5222 ⟨a5221, a5164, a5080, a5073, trivial⟩

theorem a5223 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0130.g5223 ⟨trivial, trivial, trivial, trivial⟩

theorem a5224 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5224 ⟨trivial, a5223, trivial⟩

theorem a5225 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0130.g5225 ⟨trivial, a5224, trivial, trivial, trivial, trivial, trivial⟩

theorem a5226 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0130.g5226 ⟨a5225, trivial, trivial, trivial⟩

theorem a5227 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0130.g5227 ⟨trivial, trivial, trivial, trivial⟩

theorem a5228 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0130.g5228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5229 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0130.g5229 ⟨a5228, a5227, trivial, trivial⟩

theorem a5230 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5230 ⟨trivial, a5229, trivial⟩

theorem a5231 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0130.g5231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5232 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5232 ⟨trivial, a5231, trivial⟩

theorem a5233 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0130.g5233 ⟨trivial, a5232, trivial, trivial, trivial, trivial, trivial⟩

theorem a5234 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0130.g5234 ⟨a5233, a5230, trivial, a5226, trivial⟩

theorem a5235 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0130.g5235 ⟨trivial, a5234, trivial⟩

theorem a5236 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0130.g5236 ⟨a5235, a5222, trivial⟩

theorem a5237 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0130.g5237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5238 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0130.g5238 ⟨trivial, trivial, trivial, trivial⟩

theorem a5239 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0130.g5239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5240 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0131.g5240 ⟨trivial, trivial, a5239, trivial⟩

theorem a5241 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0131.g5241 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5242 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0131.g5242 ⟨trivial, a5241, a5240, trivial⟩

theorem a5243 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0131.g5243 ⟨trivial, trivial, trivial, trivial⟩

theorem a5244 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5244 ⟨trivial, a5243, trivial⟩

theorem a5245 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0131.g5245 ⟨trivial, a5244, a5242, trivial⟩

theorem a5246 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5246 ⟨trivial, a5245, trivial⟩

theorem a5247 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0131.g5247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5248 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 11 Block0131.g5248 ⟨a5247, a5246, a5238, trivial, a5237, trivial, trivial, trivial⟩

theorem a5249 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0131.g5249 ⟨a5248, trivial, trivial, trivial⟩

theorem a5250 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0131.g5250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5251 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0131.g5251 ⟨a5250, trivial, trivial⟩

theorem a5252 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0131.g5252 ⟨trivial, trivial, a5251, trivial⟩

theorem a5253 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0131.g5253 ⟨trivial, trivial, trivial, trivial⟩

theorem a5254 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5254 ⟨trivial, a5253, trivial⟩

theorem a5255 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0131.g5255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5256 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0131.g5256 ⟨a5255, trivial, trivial, trivial⟩

theorem a5257 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5257 ⟨trivial, a5256, trivial⟩

theorem a5258 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5258 ⟨trivial, a5257, trivial⟩

theorem a5259 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0131.g5259 ⟨trivial, a5258, a5254, trivial⟩

theorem a5260 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0131.g5260 ⟨trivial, trivial, trivial, trivial⟩

theorem a5261 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5261 ⟨trivial, a5260, trivial⟩

theorem a5262 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0131.g5262 ⟨trivial, trivial, trivial, trivial⟩

theorem a5263 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0131.g5263 ⟨trivial, trivial, a5262, trivial⟩

theorem a5264 : GoodAt (mkPar 11 4) tab11 [1, 5, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5264 ⟨trivial, a5263, trivial⟩

theorem a5265 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0131.g5265 ⟨trivial, a5264, trivial, trivial⟩

theorem a5266 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0131.g5266 ⟨trivial, trivial, trivial, trivial⟩

theorem a5267 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0131.g5267 ⟨trivial, trivial, a5266, trivial⟩

theorem a5268 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5268 ⟨trivial, a5267, trivial⟩

theorem a5269 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0131.g5269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5270 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0131.g5270 ⟨a5269, a5268, a5265, trivial, trivial, trivial, trivial, a5261, trivial⟩

theorem a5271 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0131.g5271 ⟨a5270, a5259, trivial, trivial⟩

theorem a5272 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5272 ⟨trivial, a5271, trivial⟩

theorem a5273 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0131.g5273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5274 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0131.g5274 ⟨a5273, trivial, trivial, trivial⟩

theorem a5275 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0131.g5275 ⟨trivial, trivial, trivial, trivial⟩

theorem a5276 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5276 ⟨trivial, a5275, trivial⟩

theorem a5277 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5277 ⟨trivial, a5276, trivial⟩

theorem a5278 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0131.g5278 ⟨trivial, a5277, trivial, trivial, trivial⟩

theorem a5279 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 6, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0131.g5279 ⟨trivial, a5278, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
