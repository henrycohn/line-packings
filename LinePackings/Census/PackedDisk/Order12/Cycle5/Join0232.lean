module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0928
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0929
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0930
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0931
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0231

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a37120 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37120 ⟨trivial, a37119, trivial⟩

theorem a37121 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0928.g37121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37122 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0928.g37122 ⟨trivial, trivial, trivial, trivial⟩

theorem a37123 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37123 ⟨trivial, a37122, trivial⟩

theorem a37124 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0928.g37124 ⟨trivial, a37123, trivial, trivial, trivial, trivial, a37121, trivial⟩

theorem a37125 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0928.g37125 ⟨a37124, a37120, trivial, trivial, a37117, trivial⟩

theorem a37126 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0928.g37126 ⟨a37125, a37113, trivial⟩

theorem a37127 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37127 ⟨trivial, a37126, trivial⟩

theorem a37128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0928.g37128 ⟨trivial, trivial, trivial⟩

theorem a37129 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37129 ⟨trivial, a37128, trivial⟩

theorem a37130 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37130 ⟨trivial, a37129, trivial⟩

theorem a37131 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0928.g37131 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37132 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0928.g37132 ⟨a37131, a37130, trivial⟩

theorem a37133 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0928.g37133 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37134 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0928.g37134 ⟨a37133, trivial, trivial⟩

theorem a37135 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0928.g37135 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37136 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0928.g37136 ⟨a37135, a37134, trivial⟩

theorem a37137 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0928.g37137 ⟨trivial, trivial, trivial⟩

theorem a37138 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37138 ⟨trivial, a37137, trivial⟩

theorem a37139 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37139 ⟨trivial, a37138, trivial⟩

theorem a37140 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0928.g37140 ⟨trivial, trivial, trivial, trivial⟩

theorem a37141 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0928.g37141 ⟨trivial, trivial, trivial, trivial⟩

theorem a37142 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37142 ⟨trivial, a37141, trivial⟩

theorem a37143 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0928.g37143 ⟨trivial, a37142, trivial, trivial, trivial, a37140, trivial⟩

theorem a37144 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0928.g37144 ⟨a37143, a37139, a37136, trivial⟩

theorem a37145 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37145 ⟨trivial, a37144, trivial⟩

theorem a37146 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0928.g37146 ⟨trivial, trivial, trivial, trivial⟩

theorem a37147 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0928.g37147 ⟨trivial, trivial, trivial, trivial⟩

theorem a37148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0928.g37148 ⟨trivial, trivial, trivial, trivial⟩

theorem a37149 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37149 ⟨trivial, a37148, trivial⟩

theorem a37150 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0928.g37150 ⟨trivial, a37149, trivial, a37147, trivial⟩

theorem a37151 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0928.g37151 ⟨a37150, trivial⟩

theorem a37152 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0928.g37152 ⟨trivial, a37151, trivial, trivial, trivial, a37146, trivial⟩

theorem a37153 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0928.g37153 ⟨a37152, a37145, trivial, trivial, trivial, a37132, trivial⟩

theorem a37154 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0928.g37154 ⟨a37153, a37127, trivial, trivial⟩

theorem a37155 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0928.g37155 ⟨a37154, trivial, trivial⟩

theorem a37156 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0928.g37156 ⟨trivial, trivial, trivial⟩

theorem a37157 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0928.g37157 ⟨trivial, a37156, trivial⟩

theorem a37158 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0928.g37158 ⟨trivial, trivial, a37157, trivial⟩

theorem a37159 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0928.g37159 ⟨trivial, trivial, trivial, trivial⟩

theorem a37160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0929.g37160 ⟨trivial, trivial, trivial⟩

theorem a37161 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37161 ⟨trivial, a37160, trivial⟩

theorem a37162 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37162 ⟨trivial, a37161, trivial⟩

theorem a37163 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0929.g37163 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37164 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0929.g37164 ⟨a37163, a37162, trivial⟩

theorem a37165 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37165 ⟨trivial, a37164, trivial⟩

theorem a37166 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0929.g37166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37167 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0929.g37167 ⟨a37166, a37165, a37159, trivial, trivial, a37158, trivial⟩

theorem a37168 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0929.g37168 ⟨a37167, trivial, trivial⟩

theorem a37169 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0929.g37169 ⟨trivial, trivial, trivial⟩

theorem a37170 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0929.g37170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37171 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0929.g37171 ⟨a37170, trivial, trivial, trivial⟩

theorem a37172 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0929.g37172 ⟨a37171, a37169, trivial⟩

theorem a37173 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0929.g37173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37174 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0929.g37174 ⟨a37173, trivial, trivial, trivial, trivial⟩

theorem a37175 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0929.g37175 ⟨a37174, a37172, trivial⟩

theorem a37176 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0929.g37176 ⟨trivial, trivial, trivial⟩

theorem a37177 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0929.g37177 ⟨trivial, trivial, a37176, trivial⟩

theorem a37178 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0929.g37178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37179 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0929.g37179 ⟨a37178, trivial, trivial, trivial, a37177, trivial⟩

theorem a37180 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0929.g37180 ⟨a37179, a37175, trivial⟩

theorem a37181 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37181 ⟨trivial, a37180, trivial⟩

theorem a37182 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0929.g37182 ⟨trivial, trivial, trivial⟩

theorem a37183 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0929.g37183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37184 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0929.g37184 ⟨a37183, trivial, a37182, trivial⟩

theorem a37185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0929.g37185 ⟨trivial, trivial, trivial⟩

theorem a37186 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37186 ⟨trivial, a37185, trivial⟩

theorem a37187 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0929.g37187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37188 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0929.g37188 ⟨a37187, trivial, a37186, trivial⟩

theorem a37189 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37189 ⟨trivial, a37188, trivial⟩

theorem a37190 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0929.g37190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37191 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0929.g37191 ⟨a37190, a37189, trivial, trivial, trivial, a37184, trivial⟩

theorem a37192 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0929.g37192 ⟨a37191, a37181, trivial, trivial⟩

theorem a37193 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37193 ⟨trivial, a37192, trivial⟩

theorem a37194 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0929.g37194 ⟨trivial, trivial, trivial⟩

theorem a37195 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37195 ⟨trivial, a37194, trivial⟩

theorem a37196 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37196 ⟨trivial, a37195, trivial⟩

theorem a37197 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0929.g37197 ⟨trivial, a37196, trivial⟩

theorem a37198 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0929.g37198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37199 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0929.g37199 ⟨a37198, a37197, trivial, trivial⟩

theorem a37200 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0930.g37200 ⟨trivial, trivial, trivial⟩

theorem a37201 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37201 ⟨trivial, a37200, trivial⟩

theorem a37202 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0930.g37202 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37203 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0930.g37203 ⟨a37202, trivial, a37201, trivial⟩

theorem a37204 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37204 ⟨trivial, a37203, trivial⟩

theorem a37205 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0930.g37205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37206 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37206 ⟨trivial, a37205, trivial⟩

theorem a37207 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0930.g37207 ⟨trivial, a37206, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37208 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0930.g37208 ⟨a37207, a37204, trivial, trivial, trivial⟩

theorem a37209 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37209 ⟨trivial, a37208, trivial⟩

theorem a37210 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0930.g37210 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37211 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37211 ⟨trivial, a37210, trivial⟩

theorem a37212 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0930.g37212 ⟨trivial, a37211, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37213 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0930.g37213 ⟨a37212, a37209, trivial, trivial, trivial, a37199, trivial⟩

theorem a37214 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0930.g37214 ⟨a37213, a37193, trivial, trivial, a37168, trivial⟩

theorem a37215 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0930.g37215 ⟨a37214, a37155, trivial⟩

theorem a37216 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0930.g37216 ⟨trivial, trivial, trivial⟩

theorem a37217 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0930.g37217 ⟨trivial, trivial, trivial⟩

theorem a37218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37218 ⟨trivial, a37217, trivial⟩

theorem a37219 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37219 ⟨trivial, a37218, trivial⟩

theorem a37220 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37220 ⟨trivial, a37219, trivial⟩

theorem a37221 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37221 ⟨trivial, a37220, trivial⟩

theorem a37222 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0930.g37222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37223 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0930.g37223 ⟨a37222, a37221, trivial, trivial, trivial, a37216, trivial⟩

theorem a37224 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0930.g37224 ⟨a37223, trivial, trivial⟩

theorem a37225 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0930.g37225 ⟨trivial, trivial, trivial⟩

theorem a37226 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37226 ⟨trivial, a37225, trivial⟩

theorem a37227 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0930.g37227 ⟨trivial, trivial, a37226, trivial⟩

theorem a37228 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0930.g37228 ⟨trivial, trivial, trivial⟩

theorem a37229 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37229 ⟨trivial, a37228, trivial⟩

theorem a37230 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37230 ⟨trivial, a37229, trivial⟩

theorem a37231 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37231 ⟨trivial, a37230, trivial⟩

theorem a37232 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0930.g37232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0930.g37233 ⟨a37232, a37231, trivial, trivial, trivial, a37227, trivial⟩

theorem a37234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0930.g37234 ⟨a37233, trivial, trivial⟩

theorem a37235 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37235 ⟨trivial, a37234, trivial⟩

theorem a37236 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0930.g37236 ⟨trivial, trivial, trivial⟩

theorem a37237 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0930.g37237 ⟨trivial, a37236, trivial⟩

theorem a37238 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0930.g37238 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37239 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0930.g37239 ⟨a37238, a37237, trivial, trivial⟩

theorem a37240 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0931.g37240 ⟨trivial, trivial, trivial, trivial⟩

theorem a37241 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0931.g37241 ⟨trivial, trivial, trivial⟩

theorem a37242 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0931.g37242 ⟨trivial, a37241, trivial⟩

theorem a37243 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0931.g37243 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37244 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0931.g37244 ⟨a37243, a37242, trivial, trivial⟩

theorem a37245 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0931.g37245 ⟨trivial, a37244, trivial⟩

theorem a37246 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0931.g37246 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37247 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0931.g37247 ⟨a37246, a37245, trivial, a37240, trivial, trivial, a37239, trivial⟩

theorem a37248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0931.g37248 ⟨a37247, a37235, a37224, trivial⟩

theorem a37249 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0931.g37249 ⟨trivial, trivial, trivial⟩

theorem a37250 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0931.g37250 ⟨trivial, a37249, trivial⟩

theorem a37251 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0931.g37251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37252 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0931.g37252 ⟨a37251, a37250, trivial⟩

theorem a37253 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0931.g37253 ⟨trivial, trivial, trivial, trivial⟩

theorem a37254 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0931.g37254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37255 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0931.g37255 ⟨a37254, trivial, trivial, trivial, a37253, trivial⟩

theorem a37256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0931.g37256 ⟨a37255, a37252, trivial⟩

theorem a37257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0931.g37257 ⟨trivial, a37256, trivial⟩

theorem a37258 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0931.g37258 ⟨trivial, trivial, trivial⟩

theorem a37259 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0931.g37259 ⟨trivial, trivial, trivial⟩

theorem a37260 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0931.g37260 ⟨trivial, trivial, a37259, trivial⟩

theorem a37261 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0931.g37261 ⟨trivial, a37260, trivial⟩

theorem a37262 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0931.g37262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37263 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0931.g37263 ⟨a37262, a37261, trivial, trivial, trivial, a37258, trivial⟩

theorem a37264 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0931.g37264 ⟨a37263, a37257, trivial, trivial⟩

theorem a37265 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0931.g37265 ⟨trivial, trivial, trivial⟩

theorem a37266 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0931.g37266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37267 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0931.g37267 ⟨a37266, a37265, trivial⟩

theorem a37268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0931.g37268 ⟨trivial, trivial, trivial, trivial⟩

theorem a37269 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0931.g37269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37270 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0931.g37270 ⟨a37269, trivial, trivial, trivial, a37268, trivial⟩

theorem a37271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0931.g37271 ⟨a37270, a37267, trivial⟩

theorem a37272 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0931.g37272 ⟨trivial, a37271, trivial⟩

theorem a37273 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0931.g37273 ⟨trivial, trivial, trivial⟩

theorem a37274 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0931.g37274 ⟨trivial, trivial, a37273, trivial⟩

theorem a37275 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0931.g37275 ⟨trivial, trivial, trivial⟩

theorem a37276 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0931.g37276 ⟨trivial, trivial, a37275, trivial⟩

theorem a37277 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0931.g37277 ⟨trivial, a37276, trivial⟩

theorem a37278 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0931.g37278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37279 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0931.g37279 ⟨a37278, a37277, trivial, trivial, trivial, a37274, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
