module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0228
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0229
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0230
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0231
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0055
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0056

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a9120 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0228.g9120 ⟨a9119, trivial, a9111, a9107, trivial, trivial⟩

theorem a9121 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0228.g9121 ⟨trivial, a9120, trivial⟩

theorem a9122 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0228.g9122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9123 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0228.g9123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9124 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0228.g9124 ⟨trivial, a9123, trivial⟩

theorem a9125 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0228.g9125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9126 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0228.g9126 ⟨a9125, a9124, trivial, trivial, trivial, trivial, trivial, a9122, trivial⟩

theorem a9127 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0228.g9127 ⟨a9126, a9121, a9106, a9103, trivial, trivial⟩

theorem a9128 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0228.g9128 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9129 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0228.g9129 ⟨trivial, a9128, trivial⟩

theorem a9130 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0228.g9130 ⟨a9129, a9127, trivial⟩

theorem a9131 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0228.g9131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9132 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0228.g9132 ⟨a9131, trivial, trivial, trivial, trivial, trivial⟩

theorem a9133 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0228.g9133 ⟨trivial, a9132, trivial⟩

theorem a9134 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0228.g9134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9135 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0228.g9135 ⟨a9134, a9133, trivial, trivial, trivial, trivial, trivial⟩

theorem a9136 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0228.g9136 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9137 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0228.g9137 ⟨trivial, a9136, trivial⟩

theorem a9138 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0228.g9138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9139 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0228.g9139 ⟨a9138, a9137, trivial, trivial, trivial, trivial, trivial⟩

theorem a9140 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0228.g9140 ⟨trivial, a9139, trivial⟩

theorem a9141 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0228.g9141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9142 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0228.g9142 ⟨a9141, a9140, trivial, trivial, trivial, trivial, trivial, a9135, trivial⟩

theorem a9143 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0228.g9143 ⟨a9142, a9130, a9102, trivial, trivial, trivial, a9101, trivial⟩

theorem a9144 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0228.g9144 ⟨a9143, a9071, trivial, trivial, a8993, trivial⟩

theorem a9145 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0228.g9145 ⟨a9144, a8847, trivial⟩

theorem a9146 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0228.g9146 ⟨a9145, trivial⟩

theorem a9147 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0228.g9147 ⟨trivial, trivial, trivial⟩

theorem a9148 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0228.g9148 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9149 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0228.g9149 ⟨a9148, trivial, trivial, trivial, a9147, trivial⟩

theorem a9150 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0228.g9150 ⟨a9149, trivial, trivial, trivial, trivial⟩

theorem a9151 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0228.g9151 ⟨trivial, trivial, trivial⟩

theorem a9152 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0228.g9152 ⟨trivial, a9151, trivial⟩

theorem a9153 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0228.g9153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9154 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0228.g9154 ⟨a9153, a9152, trivial, trivial, trivial, trivial⟩

theorem a9155 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0228.g9155 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9156 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0228.g9156 ⟨trivial, a9155, trivial⟩

theorem a9157 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0228.g9157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9158 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0228.g9158 ⟨trivial, trivial, trivial, trivial, trivial, a9157, trivial⟩

theorem a9159 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0228.g9159 ⟨a9158, a9156, trivial, trivial, trivial, a9154, trivial⟩

theorem a9160 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0229.g9160 ⟨a9159, trivial, a9150, trivial⟩

theorem a9161 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0229.g9161 ⟨trivial, trivial, trivial, trivial⟩

theorem a9162 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0229.g9162 ⟨trivial, a9161, trivial⟩

theorem a9163 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0229.g9163 ⟨a9162, a9160, trivial⟩

theorem a9164 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0229.g9164 ⟨trivial, trivial, trivial, trivial⟩

theorem a9165 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0229.g9165 ⟨trivial, trivial, trivial⟩

theorem a9166 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0229.g9166 ⟨trivial, a9165, a9164, trivial⟩

theorem a9167 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0229.g9167 ⟨a9166, a9163, trivial⟩

theorem a9168 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0229.g9168 ⟨trivial, trivial, trivial⟩

theorem a9169 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0229.g9169 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9170 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0229.g9170 ⟨trivial, a9169, trivial⟩

theorem a9171 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0229.g9171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9170, trivial⟩

theorem a9172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0229.g9172 ⟨a9171, trivial, a9168, trivial, trivial⟩

theorem a9173 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0229.g9173 ⟨trivial, trivial, trivial⟩

theorem a9174 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0229.g9174 ⟨trivial, a9173, trivial⟩

theorem a9175 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0229.g9175 ⟨trivial, a9174, trivial, trivial, trivial, trivial⟩

theorem a9176 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0229.g9176 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9177 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0229.g9177 ⟨trivial, a9176, trivial⟩

theorem a9178 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0229.g9178 ⟨trivial, a9177, trivial, trivial, trivial, trivial, trivial, a9175, trivial⟩

theorem a9179 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0229.g9179 ⟨a9178, trivial, trivial, a9172, trivial⟩

theorem a9180 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0229.g9180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0229.g9181 ⟨a9180, trivial, trivial, trivial, trivial, trivial⟩

theorem a9182 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0229.g9182 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9183 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0229.g9183 ⟨trivial, a9182, trivial⟩

theorem a9184 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0229.g9184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9185 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0229.g9185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9184, trivial⟩

theorem a9186 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0229.g9186 ⟨a9185, a9183, trivial, a9181, trivial⟩

theorem a9187 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0229.g9187 ⟨trivial, a9186, trivial⟩

theorem a9188 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0229.g9188 ⟨trivial, trivial, trivial, trivial⟩

theorem a9189 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0229.g9189 ⟨a9188, a9187, trivial⟩

theorem a9190 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0229.g9190 ⟨trivial, trivial, trivial⟩

theorem a9191 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0229.g9191 ⟨trivial, a9190, trivial⟩

theorem a9192 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0229.g9192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9193 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0229.g9193 ⟨a9192, a9191, trivial, trivial, trivial, trivial⟩

theorem a9194 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0229.g9194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9195 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0229.g9195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9194, trivial⟩

theorem a9196 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0229.g9196 ⟨a9195, trivial, a9193, trivial⟩

theorem a9197 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0229.g9197 ⟨trivial, a9196, trivial⟩

theorem a9198 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0229.g9198 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9199 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0229.g9199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9200 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9200 ⟨trivial, a9199, trivial⟩

theorem a9201 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0230.g9201 ⟨trivial, a9200, trivial, trivial, a9198, trivial⟩

theorem a9202 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0230.g9202 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9203 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9203 ⟨trivial, a9202, trivial⟩

theorem a9204 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9204 ⟨trivial, a9203, trivial⟩

theorem a9205 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0230.g9205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9206 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0230.g9206 ⟨trivial, trivial, trivial, a9205, trivial⟩

theorem a9207 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9207 ⟨trivial, a9206, trivial⟩

theorem a9208 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0230.g9208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9209 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0230.g9209 ⟨a9208, a9207, a9204, trivial, trivial, trivial, trivial, a9201, trivial⟩

theorem a9210 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0230.g9210 ⟨a9209, a9197, a9189, trivial, trivial, trivial, a9179, trivial⟩

theorem a9211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0230.g9211 ⟨a9210, a9167, trivial, trivial⟩

theorem a9212 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0230.g9212 ⟨trivial, trivial, trivial, trivial⟩

theorem a9213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9213 ⟨trivial, a9212, trivial⟩

theorem a9214 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9214 ⟨trivial, a9213, trivial⟩

theorem a9215 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0230.g9215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9216 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0230.g9216 ⟨a9215, a9214, trivial, trivial⟩

theorem a9217 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9217 ⟨trivial, a9216, trivial⟩

theorem a9218 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0230.g9218 ⟨a9217, a9211, trivial⟩

theorem a9219 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0230.g9219 ⟨trivial, trivial, trivial, trivial⟩

theorem a9220 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0230.g9220 ⟨trivial, trivial, trivial, trivial⟩

theorem a9221 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9221 ⟨trivial, a9220, trivial⟩

theorem a9222 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0230.g9222 ⟨trivial, a9221, trivial, a9219, trivial⟩

theorem a9223 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0230.g9223 ⟨trivial, trivial, trivial, trivial⟩

theorem a9224 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9224 ⟨trivial, a9223, trivial⟩

theorem a9225 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0230.g9225 ⟨trivial, a9224, a9222, trivial⟩

theorem a9226 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0230.g9226 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0230.g9227 ⟨trivial, trivial, trivial, a9226, trivial⟩

theorem a9228 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0230.g9228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9229 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0230.g9229 ⟨trivial, trivial, a9228, trivial⟩

theorem a9230 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0230.g9230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9231 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0230.g9231 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9232 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0230.g9232 ⟨trivial, trivial, a9231, trivial⟩

theorem a9233 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0230.g9233 ⟨trivial, a9232, trivial⟩

theorem a9234 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0230.g9234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9235 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0230.g9235 ⟨a9234, a9233, a9230, a9229, trivial, trivial, trivial, a9227, trivial⟩

theorem a9236 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0230.g9236 ⟨a9235, a9225, trivial, trivial⟩

theorem a9237 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0230.g9237 ⟨trivial, trivial, trivial⟩

theorem a9238 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0230.g9238 ⟨trivial, trivial, trivial, trivial⟩

theorem a9239 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0230.g9239 ⟨trivial, trivial, a9238, trivial⟩

theorem a9240 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0231.g9240 ⟨trivial, trivial, trivial, trivial⟩

theorem a9241 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9241 ⟨trivial, a9240, trivial⟩

theorem a9242 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0231.g9242 ⟨trivial, a9241, a9239, trivial⟩

theorem a9243 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0231.g9243 ⟨trivial, trivial, trivial⟩

theorem a9244 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0231.g9244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9243, trivial⟩

theorem a9245 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0231.g9245 ⟨a9244, trivial, trivial, trivial, trivial⟩

theorem a9246 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0231.g9246 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9247 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0231.g9247 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9246, trivial⟩

theorem a9248 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0231.g9248 ⟨a9247, trivial, a9245, trivial⟩

theorem a9249 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9249 ⟨trivial, a9248, trivial⟩

theorem a9250 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0231.g9250 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9251 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0231.g9251 ⟨trivial, trivial, trivial, a9250, trivial⟩

theorem a9252 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0231.g9252 ⟨trivial, trivial, trivial, trivial⟩

theorem a9253 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0231.g9253 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9254 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0231.g9254 ⟨trivial, trivial, trivial, a9253, trivial⟩

theorem a9255 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9255 ⟨trivial, a9254, trivial⟩

theorem a9256 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0231.g9256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9257 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0231.g9257 ⟨a9256, a9255, trivial, a9252, trivial, trivial, trivial, a9251, trivial⟩

theorem a9258 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0231.g9258 ⟨a9257, a9249, a9242, trivial, trivial⟩

theorem a9259 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9259 ⟨trivial, a9258, trivial⟩

theorem a9260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0231.g9260 ⟨trivial, trivial, trivial, trivial⟩

theorem a9261 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9261 ⟨trivial, a9260, trivial⟩

theorem a9262 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0231.g9262 ⟨trivial, a9261, trivial, trivial, trivial⟩

theorem a9263 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0231.g9263 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9264 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9264 ⟨trivial, a9263, trivial⟩

theorem a9265 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0231.g9265 ⟨trivial, a9264, trivial, trivial, trivial, trivial⟩

theorem a9266 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9266 ⟨trivial, a9265, trivial⟩

theorem a9267 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0231.g9267 ⟨trivial, a9266, trivial, trivial, trivial, trivial, trivial, a9262, trivial⟩

theorem a9268 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0231.g9268 ⟨a9267, a9259, a9237, trivial, trivial, a9236, trivial⟩

theorem a9269 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0231.g9269 ⟨a9268, a9218, trivial, trivial⟩

theorem a9270 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0231.g9270 ⟨trivial, trivial, trivial⟩

theorem a9271 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0231.g9271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9272 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0231.g9272 ⟨a9271, a9270, trivial, trivial⟩

theorem a9273 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9273 ⟨trivial, a9272, trivial⟩

theorem a9274 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0231.g9274 ⟨trivial, a9273, trivial, trivial⟩

theorem a9275 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0231.g9275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9276 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0231.g9276 ⟨trivial, a9275, trivial⟩

theorem a9277 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0231.g9277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9278 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0231.g9278 ⟨trivial, trivial, trivial, a9277, trivial⟩

theorem a9279 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0231.g9279 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
