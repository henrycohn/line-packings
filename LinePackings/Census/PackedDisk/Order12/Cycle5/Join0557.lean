module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2228
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2229
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2230
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2231
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0556

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a89120 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89120 ⟨trivial, a89119, trivial⟩

theorem a89121 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2228.g89121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89122 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89122 ⟨trivial, a89121, trivial⟩

theorem a89123 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2228.g89123 ⟨trivial, a89122, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89124 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2228.g89124 ⟨a89123, a89120, trivial, a89112, trivial⟩

theorem a89125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2228.g89125 ⟨trivial, trivial, trivial, trivial⟩

theorem a89126 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89126 ⟨trivial, a89125, trivial⟩

theorem a89127 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2228.g89127 ⟨trivial, a89126, trivial, trivial⟩

theorem a89128 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2228.g89128 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89129 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2228.g89129 ⟨a89128, a89127, trivial⟩

theorem a89130 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2228.g89130 ⟨trivial, trivial, a89129, trivial⟩

theorem a89131 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2228.g89131 ⟨trivial, trivial, trivial⟩

theorem a89132 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2228.g89132 ⟨a89131, trivial⟩

theorem a89133 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2228.g89133 ⟨trivial, a89132, a89130, trivial⟩

theorem a89134 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2228.g89134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2228.g89135 ⟨a89134, trivial, trivial⟩

theorem a89136 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89136 ⟨trivial, a89135, trivial⟩

theorem a89137 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2228.g89137 ⟨trivial, a89136, trivial, trivial⟩

theorem a89138 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2228.g89138 ⟨trivial, trivial, trivial, trivial⟩

theorem a89139 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89139 ⟨trivial, a89138, trivial⟩

theorem a89140 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2228.g89140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89141 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2228.g89141 ⟨a89140, a89139, a89137, trivial⟩

theorem a89142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2228.g89142 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89143 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2228.g89143 ⟨a89142, trivial, trivial⟩

theorem a89144 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2228.g89144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2228.g89145 ⟨a89144, trivial, trivial⟩

theorem a89146 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89146 ⟨trivial, a89145, trivial⟩

theorem a89147 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2228.g89147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89148 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2228.g89148 ⟨a89147, a89146, a89143, trivial⟩

theorem a89149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2228.g89149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89150 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2228.g89150 ⟨a89149, trivial, trivial⟩

theorem a89151 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2228.g89151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89152 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2228.g89152 ⟨a89151, trivial, trivial⟩

theorem a89153 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89153 ⟨trivial, a89152, trivial⟩

theorem a89154 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2228.g89154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2228.g89155 ⟨a89154, a89153, a89150, trivial⟩

theorem a89156 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89156 ⟨trivial, a89155, trivial⟩

theorem a89157 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2228.g89157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89158 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2228.g89158 ⟨trivial, a89157, trivial⟩

theorem a89159 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2228.g89159 ⟨trivial, a89158, trivial, trivial, trivial, trivial, trivial⟩

theorem a89160 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2229.g89160 ⟨a89159, a89156, a89148, trivial⟩

theorem a89161 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2229.g89161 ⟨trivial, a89160, trivial⟩

theorem a89162 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2229.g89162 ⟨trivial, a89161, a89141, trivial⟩

theorem a89163 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2229.g89163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89164 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2229.g89164 ⟨a89163, trivial, trivial⟩

theorem a89165 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2229.g89165 ⟨trivial, a89164, trivial⟩

theorem a89166 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2229.g89166 ⟨trivial, trivial, trivial⟩

theorem a89167 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2229.g89167 ⟨trivial, a89166, trivial⟩

theorem a89168 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2229.g89168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89169 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2229.g89169 ⟨a89168, a89167, a89165, trivial⟩

theorem a89170 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2229.g89170 ⟨a89169, trivial⟩

theorem a89171 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2229.g89171 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89172 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2229.g89172 ⟨trivial, trivial, trivial, trivial, a89171, trivial⟩

theorem a89173 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2229.g89173 ⟨trivial, trivial, trivial, trivial⟩

theorem a89174 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2229.g89174 ⟨trivial, trivial, a89173, trivial⟩

theorem a89175 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2229.g89175 ⟨trivial, trivial, a89174, trivial⟩

theorem a89176 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2229.g89176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89177 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2229.g89177 ⟨trivial, trivial, trivial, trivial⟩

theorem a89178 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2229.g89178 ⟨trivial, a89177, trivial⟩

theorem a89179 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2229.g89179 ⟨trivial, a89178, trivial, trivial, trivial⟩

theorem a89180 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2229.g89180 ⟨trivial, trivial, trivial, trivial⟩

theorem a89181 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2229.g89181 ⟨trivial, a89180, trivial⟩

theorem a89182 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2229.g89182 ⟨trivial, a89181, trivial, trivial, trivial⟩

theorem a89183 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2229.g89183 ⟨trivial, a89182, trivial⟩

theorem a89184 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2229.g89184 ⟨trivial, a89183, trivial, a89179, trivial⟩

theorem a89185 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2229.g89185 ⟨trivial, a89184, trivial⟩

theorem a89186 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2229.g89186 ⟨trivial, a89185, a89176, trivial⟩

theorem a89187 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2229.g89187 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89188 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2229.g89188 ⟨a89187, trivial⟩

theorem a89189 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2229.g89189 ⟨trivial, trivial, trivial⟩

theorem a89190 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2229.g89190 ⟨trivial, a89189, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89191 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2229.g89191 ⟨a89190, a89188, a89186, a89175, trivial, trivial, trivial, trivial, a89172, trivial⟩

theorem a89192 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2229.g89192 ⟨a89191, a89170, a89162, a89133, trivial, trivial, trivial, a89124, trivial⟩

theorem a89193 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2229.g89193 ⟨a89192, a89103, a89086, trivial, trivial, a89045, trivial⟩

theorem a89194 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2229.g89194 ⟨a89193, a88995, trivial⟩

theorem a89195 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2229.g89195 ⟨trivial, trivial, trivial, trivial⟩

theorem a89196 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2229.g89196 ⟨a89195, trivial⟩

theorem a89197 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2229.g89197 ⟨trivial, a89196, trivial, trivial⟩

theorem a89198 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2229.g89198 ⟨trivial, a89197, trivial, trivial, trivial, trivial⟩

theorem a89199 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2229.g89199 ⟨a89198, trivial, trivial⟩

theorem a89200 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2230.g89200 ⟨a89199, trivial, trivial⟩

theorem a89201 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2230.g89201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89202 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2230.g89202 ⟨a89201, a89200, trivial⟩

theorem a89203 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2230.g89203 ⟨trivial, trivial, trivial, trivial⟩

theorem a89204 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2230.g89204 ⟨trivial, trivial, trivial, trivial⟩

theorem a89205 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2230.g89205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89206 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2230.g89206 ⟨a89205, a89204, trivial, trivial, a89203, trivial⟩

theorem a89207 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2230.g89207 ⟨a89206, a89202, trivial⟩

theorem a89208 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2230.g89208 ⟨trivial, a89207, trivial⟩

theorem a89209 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2230.g89209 ⟨a89208, a89194, trivial⟩

theorem a89210 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2230.g89210 ⟨trivial, trivial, trivial⟩

theorem a89211 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2230.g89211 ⟨trivial, a89210, trivial⟩

theorem a89212 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2230.g89212 ⟨a89211, trivial⟩

theorem a89213 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2230.g89213 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89214 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2230.g89214 ⟨trivial, trivial, trivial, trivial⟩

theorem a89215 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2230.g89215 ⟨a89214, trivial⟩

theorem a89216 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2230.g89216 ⟨trivial, trivial, trivial, trivial⟩

theorem a89217 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2230.g89217 ⟨a89216, trivial⟩

theorem a89218 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2230.g89218 ⟨trivial, a89217, trivial, a89215, trivial, trivial⟩

theorem a89219 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2230.g89219 ⟨trivial, trivial, trivial⟩

theorem a89220 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2230.g89220 ⟨trivial, a89219, trivial⟩

theorem a89221 : GoodAt (mkPar 12 5) tab12 [5, 1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2230.g89221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89222 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 3 Block2230.g89222 ⟨a89221, a89220, a89218, a89213, trivial, trivial, trivial⟩

theorem a89223 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2230.g89223 ⟨a89222, trivial, trivial⟩

theorem a89224 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2230.g89224 ⟨a89223, a89212, trivial⟩

theorem a89225 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2230.g89225 ⟨trivial, trivial, trivial⟩

theorem a89226 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2230.g89226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89227 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2230.g89227 ⟨a89226, a89225, trivial⟩

theorem a89228 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2230.g89228 ⟨trivial, trivial, trivial⟩

theorem a89229 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2230.g89229 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89230 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2230.g89230 ⟨a89229, a89228, trivial⟩

theorem a89231 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2230.g89231 ⟨trivial, a89230, trivial⟩

theorem a89232 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 4, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2230.g89232 ⟨trivial, trivial, trivial, trivial⟩

theorem a89233 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 4, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2230.g89233 ⟨a89232, trivial⟩

theorem a89234 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2230.g89234 ⟨trivial, a89233, trivial, trivial, trivial⟩

theorem a89235 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2230.g89235 ⟨trivial, trivial, trivial, a89234, trivial, trivial⟩

theorem a89236 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2230.g89236 ⟨trivial, trivial, trivial, trivial⟩

theorem a89237 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2230.g89237 ⟨trivial, a89236, trivial⟩

theorem a89238 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2230.g89238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89239 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 55 Block2230.g89239 ⟨a89238, a89237, trivial, trivial, a89235, trivial, trivial, trivial, trivial⟩

theorem a89240 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2231.g89240 ⟨a89239, a89231, trivial, trivial, a89227, trivial⟩

theorem a89241 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2231.g89241 ⟨a89240, a89224, trivial⟩

theorem a89242 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2231.g89242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89243 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89243 ⟨trivial, a89242, trivial⟩

theorem a89244 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89244 ⟨trivial, a89243, trivial⟩

theorem a89245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89245 ⟨trivial, a89244, trivial⟩

theorem a89246 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2231.g89246 ⟨a89245, trivial⟩

theorem a89247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2231.g89247 ⟨a89246, trivial, trivial⟩

theorem a89248 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89248 ⟨trivial, a89247, trivial⟩

theorem a89249 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2231.g89249 ⟨trivial, trivial, trivial, trivial⟩

theorem a89250 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2231.g89250 ⟨a89249, a89248, trivial⟩

theorem a89251 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2231.g89251 ⟨trivial, trivial, trivial⟩

theorem a89252 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2231.g89252 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89253 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2231.g89253 ⟨a89252, a89251, trivial, trivial⟩

theorem a89254 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2231.g89254 ⟨a89253, a89250, trivial⟩

theorem a89255 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2231.g89255 ⟨trivial, trivial, trivial, trivial⟩

theorem a89256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89256 ⟨trivial, a89255, trivial⟩

theorem a89257 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2231.g89257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89258 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2231.g89258 ⟨trivial, trivial, trivial, trivial⟩

theorem a89259 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2231.g89259 ⟨a89258, trivial⟩

theorem a89260 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2231.g89260 ⟨trivial, a89259, trivial, trivial⟩

theorem a89261 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2231.g89261 ⟨trivial, trivial, trivial, a89260, trivial⟩

theorem a89262 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2231.g89262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89263 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block2231.g89263 ⟨a89262, trivial, a89261, a89257, trivial, trivial, trivial, trivial⟩

theorem a89264 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2231.g89264 ⟨a89263, trivial, trivial, a89256, trivial⟩

theorem a89265 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2231.g89265 ⟨a89264, a89254, trivial⟩

theorem a89266 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2231.g89266 ⟨trivial, trivial, trivial, trivial⟩

theorem a89267 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89267 ⟨trivial, a89266, trivial⟩

theorem a89268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2231.g89268 ⟨trivial, trivial, trivial, trivial⟩

theorem a89269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89269 ⟨trivial, a89268, trivial⟩

theorem a89270 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89270 ⟨trivial, a89269, trivial⟩

theorem a89271 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2231.g89271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2231.g89272 ⟨a89271, a89270, a89267, trivial⟩

theorem a89273 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2231.g89273 ⟨trivial, trivial, trivial⟩

theorem a89274 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89274 ⟨trivial, a89273, trivial⟩

theorem a89275 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2231.g89275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89276 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2231.g89276 ⟨trivial, trivial, trivial, trivial⟩

theorem a89277 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2231.g89277 ⟨trivial, a89276, trivial⟩

theorem a89278 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2231.g89278 ⟨trivial, a89277, trivial, trivial⟩

theorem a89279 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 3, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2231.g89279 ⟨trivial, trivial, trivial, a89278, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
