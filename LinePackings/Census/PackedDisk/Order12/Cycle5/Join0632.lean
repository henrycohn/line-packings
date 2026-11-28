module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2528
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2529
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2530
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2531
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0631

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a101120 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2528.g101120 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101121 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2528.g101121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101122 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2528.g101122 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101123 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101123 ⟨trivial, a101122, trivial⟩

theorem a101124 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2528.g101124 ⟨trivial, a101123, trivial, a101121, trivial⟩

theorem a101125 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2528.g101125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101126 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101126 ⟨trivial, a101125, trivial⟩

theorem a101127 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2528.g101127 ⟨trivial, a101126, trivial, a101124, trivial, trivial⟩

theorem a101128 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2528.g101128 ⟨trivial, trivial, trivial, trivial⟩

theorem a101129 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101129 ⟨trivial, a101128, trivial⟩

theorem a101130 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2528.g101130 ⟨trivial, a101129, trivial, trivial, trivial⟩

theorem a101131 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2528.g101131 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101132 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2528.g101132 ⟨trivial, trivial, a101131, trivial⟩

theorem a101133 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2528.g101133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101134 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2528.g101134 ⟨a101133, a101132, trivial, trivial⟩

theorem a101135 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101135 ⟨trivial, a101134, trivial⟩

theorem a101136 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2528.g101136 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101137 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2528.g101137 ⟨a101136, a101135, a101130, a101127, a101120, trivial, trivial, a101119, trivial⟩

theorem a101138 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2528.g101138 ⟨a101137, a101115, trivial, trivial⟩

theorem a101139 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2528.g101139 ⟨trivial, trivial, trivial⟩

theorem a101140 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2528.g101140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101141 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2528.g101141 ⟨a101140, a101139, trivial, trivial⟩

theorem a101142 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101142 ⟨trivial, a101141, trivial⟩

theorem a101143 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101143 ⟨trivial, a101142, trivial⟩

theorem a101144 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2528.g101144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101145 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2528.g101145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101146 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101146 ⟨trivial, a101145, trivial⟩

theorem a101147 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101147 ⟨trivial, a101146, trivial⟩

theorem a101148 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2528.g101148 ⟨trivial, trivial, a101147, trivial, trivial, trivial, a101144, trivial⟩

theorem a101149 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2528.g101149 ⟨a101148, a101143, trivial, trivial⟩

theorem a101150 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2528.g101150 ⟨trivial, trivial, trivial, trivial⟩

theorem a101151 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101151 ⟨trivial, a101150, trivial⟩

theorem a101152 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101152 ⟨trivial, a101151, trivial⟩

theorem a101153 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2528.g101153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101154 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2528.g101154 ⟨a101153, a101152, trivial, trivial⟩

theorem a101155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101155 ⟨trivial, a101154, trivial⟩

theorem a101156 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101156 ⟨trivial, a101155, trivial⟩

theorem a101157 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2528.g101157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101158 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101158 ⟨trivial, a101157, trivial⟩

theorem a101159 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2528.g101159 ⟨trivial, a101158, trivial⟩

theorem a101160 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2529.g101160 ⟨trivial, trivial, a101159, trivial, trivial, trivial, trivial, trivial⟩

theorem a101161 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2529.g101161 ⟨a101160, a101156, trivial, trivial⟩

theorem a101162 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2529.g101162 ⟨trivial, a101161, trivial⟩

theorem a101163 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2529.g101163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101164 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2529.g101164 ⟨a101163, a101162, trivial, a101149, trivial⟩

theorem a101165 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2529.g101165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101166 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2529.g101166 ⟨a101165, trivial, trivial, trivial⟩

theorem a101167 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2529.g101167 ⟨trivial, trivial, trivial⟩

theorem a101168 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2529.g101168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101169 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2529.g101169 ⟨a101168, a101167, trivial, trivial⟩

theorem a101170 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2529.g101170 ⟨trivial, a101169, trivial⟩

theorem a101171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2529.g101171 ⟨trivial, a101170, trivial, a101166, trivial⟩

theorem a101172 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2529.g101172 ⟨trivial, trivial, trivial⟩

theorem a101173 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2529.g101173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101174 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2529.g101174 ⟨a101173, a101172, trivial, trivial⟩

theorem a101175 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2529.g101175 ⟨trivial, a101174, trivial⟩

theorem a101176 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2529.g101176 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101177 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2529.g101177 ⟨a101176, a101175, a101171, trivial⟩

theorem a101178 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2529.g101178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101179 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2529.g101179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101180 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2529.g101180 ⟨trivial, a101179, trivial⟩

theorem a101181 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2529.g101181 ⟨trivial, a101180, trivial, trivial, trivial⟩

theorem a101182 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2529.g101182 ⟨trivial, trivial, trivial, a101181, trivial⟩

theorem a101183 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2529.g101183 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101184 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2529.g101184 ⟨trivial, trivial, trivial, trivial⟩

theorem a101185 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2529.g101185 ⟨trivial, a101184, trivial⟩

theorem a101186 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2529.g101186 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101187 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2529.g101187 ⟨a101186, a101185, a101183, a101182, trivial, trivial, trivial, a101178, trivial⟩

theorem a101188 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2529.g101188 ⟨a101187, a101177, trivial, trivial⟩

theorem a101189 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2529.g101189 ⟨trivial, trivial, trivial, trivial⟩

theorem a101190 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2529.g101190 ⟨trivial, a101189, trivial⟩

theorem a101191 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2529.g101191 ⟨a101190, a101188, trivial⟩

theorem a101192 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2529.g101192 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101193 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2529.g101193 ⟨trivial, trivial, trivial, trivial, a101192, trivial⟩

theorem a101194 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2529.g101194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101195 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2529.g101195 ⟨trivial, a101194, trivial⟩

theorem a101196 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2529.g101196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101197 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2529.g101197 ⟨a101196, a101195, trivial, trivial⟩

theorem a101198 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2529.g101198 ⟨trivial, a101197, trivial⟩

theorem a101199 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2529.g101199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101200 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2530.g101200 ⟨a101199, a101198, a101193, trivial, trivial⟩

theorem a101201 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2530.g101201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101202 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2530.g101202 ⟨trivial, trivial, trivial, a101201, trivial, trivial⟩

theorem a101203 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2530.g101203 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101204 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2530.g101204 ⟨trivial, trivial, trivial⟩

theorem a101205 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2530.g101205 ⟨trivial, a101204, trivial, trivial, trivial⟩

theorem a101206 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101206 ⟨trivial, a101205, trivial⟩

theorem a101207 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2530.g101207 ⟨trivial, a101206, trivial, a101203, trivial⟩

theorem a101208 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2530.g101208 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101209 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2530.g101209 ⟨trivial, trivial, trivial, trivial⟩

theorem a101210 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101210 ⟨trivial, a101209, trivial⟩

theorem a101211 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2530.g101211 ⟨trivial, a101210, a101208, trivial, trivial⟩

theorem a101212 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101212 ⟨trivial, a101211, trivial⟩

theorem a101213 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2530.g101213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101214 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2530.g101214 ⟨a101213, a101212, trivial, a101207, a101202, trivial, trivial, a101200, trivial⟩

theorem a101215 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2530.g101215 ⟨a101214, a101191, a101164, a101138, trivial⟩

theorem a101216 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2530.g101216 ⟨trivial, trivial, trivial, trivial⟩

theorem a101217 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101217 ⟨trivial, a101216, trivial⟩

theorem a101218 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2530.g101218 ⟨trivial, trivial, a101217, trivial⟩

theorem a101219 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2530.g101219 ⟨trivial, trivial, trivial⟩

theorem a101220 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101220 ⟨trivial, a101219, trivial⟩

theorem a101221 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2530.g101221 ⟨trivial, a101220, a101218, trivial, trivial⟩

theorem a101222 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2530.g101222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2530.g101223 ⟨a101222, trivial, trivial⟩

theorem a101224 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101224 ⟨trivial, a101223, trivial⟩

theorem a101225 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2530.g101225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101226 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2530.g101226 ⟨a101225, a101224, trivial, trivial⟩

theorem a101227 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2530.g101227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101228 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2530.g101228 ⟨a101227, trivial, trivial⟩

theorem a101229 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101229 ⟨trivial, a101228, trivial⟩

theorem a101230 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2530.g101230 ⟨trivial, a101229, trivial, trivial⟩

theorem a101231 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101231 ⟨trivial, a101230, trivial⟩

theorem a101232 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2530.g101232 ⟨trivial, a101231, a101226, trivial⟩

theorem a101233 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2530.g101233 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101234 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2530.g101234 ⟨trivial, trivial, trivial⟩

theorem a101235 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2530.g101235 ⟨trivial, a101234, a101233, trivial⟩

theorem a101236 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2530.g101236 ⟨trivial, a101235, trivial⟩

theorem a101237 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2530.g101237 ⟨a101236, trivial⟩

theorem a101238 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2530.g101238 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101239 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2530.g101239 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101240 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101240 ⟨trivial, a101239, trivial⟩

theorem a101241 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2531.g101241 ⟨trivial, a101240, a101238, trivial⟩

theorem a101242 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2531.g101242 ⟨trivial, trivial, trivial, trivial⟩

theorem a101243 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101243 ⟨trivial, a101242, trivial⟩

theorem a101244 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2531.g101244 ⟨trivial, a101243, a101241, trivial⟩

theorem a101245 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2531.g101245 ⟨a101244, a101237, a101232, trivial⟩

theorem a101246 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2531.g101246 ⟨trivial, trivial, trivial⟩

theorem a101247 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101247 ⟨trivial, a101246, trivial⟩

theorem a101248 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2531.g101248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101249 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2531.g101249 ⟨a101248, a101247, trivial, trivial⟩

theorem a101250 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2531.g101250 ⟨trivial, trivial, trivial, trivial⟩

theorem a101251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101251 ⟨trivial, a101250, trivial⟩

theorem a101252 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101252 ⟨trivial, a101251, trivial⟩

theorem a101253 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2531.g101253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101254 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2531.g101254 ⟨a101253, a101252, trivial, trivial⟩

theorem a101255 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2531.g101255 ⟨trivial, trivial, a101254, trivial⟩

theorem a101256 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2531.g101256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101257 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2531.g101257 ⟨a101256, trivial, trivial, trivial⟩

theorem a101258 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101258 ⟨trivial, a101257, trivial⟩

theorem a101259 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101259 ⟨trivial, a101258, trivial⟩

theorem a101260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2531.g101260 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101261 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2531.g101261 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a101260, trivial⟩

theorem a101262 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2531.g101262 ⟨a101261, a101259, trivial, trivial⟩

theorem a101263 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101263 ⟨trivial, a101262, trivial⟩

theorem a101264 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2531.g101264 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101265 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2531.g101265 ⟨a101264, a101263, a101255, a101249, trivial⟩

theorem a101266 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2531.g101266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101267 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2531.g101267 ⟨a101266, trivial, trivial, trivial⟩

theorem a101268 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2531.g101268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101269 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2531.g101269 ⟨a101268, trivial, trivial, trivial⟩

theorem a101270 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101270 ⟨trivial, a101269, trivial⟩

theorem a101271 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2531.g101271 ⟨trivial, a101270, trivial, a101267, trivial⟩

theorem a101272 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2531.g101272 ⟨trivial, trivial, trivial⟩

theorem a101273 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2531.g101273 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101274 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2531.g101274 ⟨a101273, a101272, a101271, trivial⟩

theorem a101275 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2531.g101275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101276 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2531.g101276 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101277 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2531.g101277 ⟨trivial, a101276, trivial⟩

theorem a101278 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2531.g101278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101279 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 5, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2531.g101279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a101278, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
