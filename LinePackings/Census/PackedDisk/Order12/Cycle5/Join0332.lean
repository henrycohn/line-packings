module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1328
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1329
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1330
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1331
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0329
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0330
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0331

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a53120 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1328.g53120 ⟨trivial, a53119, trivial⟩

theorem a53121 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1328.g53121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53122 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1328.g53122 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53123 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1328.g53123 ⟨trivial, a53122, trivial⟩

theorem a53124 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1328.g53124 ⟨trivial, a53123, trivial, trivial, trivial, trivial, a53121, trivial⟩

theorem a53125 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1328.g53125 ⟨a53124, a53120, trivial, a53108, trivial⟩

theorem a53126 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1328.g53126 ⟨trivial, a53125, trivial⟩

theorem a53127 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1328.g53127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53128 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1328.g53128 ⟨trivial, trivial, trivial, trivial⟩

theorem a53129 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1328.g53129 ⟨a53128, trivial⟩

theorem a53130 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1328.g53130 ⟨trivial, trivial, a53129, trivial, trivial⟩

theorem a53131 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1328.g53131 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53132 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1328.g53132 ⟨trivial, trivial, a53131, trivial⟩

theorem a53133 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1328.g53133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53134 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1328.g53134 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53135 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1328.g53135 ⟨trivial, a53134, trivial⟩

theorem a53136 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1328.g53136 ⟨trivial, a53135, trivial, trivial, a53133, trivial⟩

theorem a53137 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1328.g53137 ⟨trivial, a53136, trivial⟩

theorem a53138 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1328.g53138 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53139 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1328.g53139 ⟨a53138, trivial⟩

theorem a53140 : GoodAt (mkPar 12 5) tab12 [7, 6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1328.g53140 ⟨a53139, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53141 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1328.g53141 ⟨a53140, a53137, a53132, a53130, trivial, trivial, trivial, a53127, trivial⟩

theorem a53142 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1328.g53142 ⟨a53141, a53126, a53101, a53095, trivial, trivial, a53094, trivial⟩

theorem a53143 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1328.g53143 ⟨a53142, a53082, a52986, trivial, trivial, a52978, trivial⟩

theorem a53144 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1328.g53144 ⟨a53143, a52922, a52666, trivial⟩

theorem a53145 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1328.g53145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53146 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1328.g53146 ⟨a53145, trivial, trivial, trivial, trivial⟩

theorem a53147 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1328.g53147 ⟨a53146, trivial, trivial⟩

theorem a53148 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1328.g53148 ⟨a53147, trivial, trivial⟩

theorem a53149 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1328.g53149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53150 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1328.g53150 ⟨a53149, trivial, trivial, trivial, trivial, trivial⟩

theorem a53151 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1328.g53151 ⟨a53150, trivial, trivial, trivial, trivial⟩

theorem a53152 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1328.g53152 ⟨a53151, a53148, trivial⟩

theorem a53153 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1328.g53153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53154 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1328.g53154 ⟨a53153, trivial, trivial, trivial⟩

theorem a53155 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1328.g53155 ⟨trivial, trivial, trivial⟩

theorem a53156 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1328.g53156 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53157 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1328.g53157 ⟨a53156, a53155, trivial⟩

theorem a53158 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1328.g53158 ⟨a53157, trivial⟩

theorem a53159 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1328.g53159 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53160 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1329.g53160 ⟨trivial, trivial, trivial, trivial⟩

theorem a53161 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1329.g53161 ⟨a53160, trivial⟩

theorem a53162 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1329.g53162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53163 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1329.g53163 ⟨a53162, a53161, trivial, trivial, trivial, trivial, a53159, trivial⟩

theorem a53164 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1329.g53164 ⟨a53163, a53158, trivial, trivial, a53154, trivial⟩

theorem a53165 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1329.g53165 ⟨a53164, a53152, trivial⟩

theorem a53166 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1329.g53166 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53167 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1329.g53167 ⟨a53166, trivial, trivial⟩

theorem a53168 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1329.g53168 ⟨trivial, a53167, trivial⟩

theorem a53169 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1329.g53169 ⟨a53168, trivial⟩

theorem a53170 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1329.g53170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53171 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1329.g53171 ⟨a53170, trivial, trivial⟩

theorem a53172 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1329.g53172 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53173 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1329.g53173 ⟨a53172, trivial, trivial⟩

theorem a53174 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1329.g53174 ⟨trivial, a53173, trivial⟩

theorem a53175 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1329.g53175 ⟨trivial, a53174, a53171, trivial⟩

theorem a53176 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1329.g53176 ⟨a53175, a53169, a53165, trivial⟩

theorem a53177 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1329.g53177 ⟨trivial, trivial, trivial, trivial⟩

theorem a53178 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1329.g53178 ⟨trivial, a53177, trivial⟩

theorem a53179 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1329.g53179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53180 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1329.g53180 ⟨a53179, a53178, trivial, trivial⟩

theorem a53181 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1329.g53181 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53182 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1329.g53182 ⟨a53181, a53180, trivial⟩

theorem a53183 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1329.g53183 ⟨a53182, trivial⟩

theorem a53184 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1329.g53184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53185 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1329.g53185 ⟨trivial, a53184, trivial⟩

theorem a53186 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1329.g53186 ⟨trivial, a53185, trivial, trivial, trivial⟩

theorem a53187 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1329.g53187 ⟨trivial, a53186, trivial⟩

theorem a53188 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1329.g53188 ⟨a53187, trivial⟩

theorem a53189 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1329.g53189 ⟨a53188, a53183, trivial, trivial⟩

theorem a53190 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1329.g53190 ⟨a53189, trivial⟩

theorem a53191 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1329.g53191 ⟨a53190, trivial⟩

theorem a53192 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1329.g53192 ⟨trivial, trivial, trivial⟩

theorem a53193 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1329.g53193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53194 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1329.g53194 ⟨a53193, a53192, trivial⟩

theorem a53195 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1329.g53195 ⟨trivial, trivial, trivial, trivial⟩

theorem a53196 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1329.g53196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1329.g53197 ⟨a53196, trivial, trivial, trivial, trivial⟩

theorem a53198 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1329.g53198 ⟨trivial, a53197, trivial⟩

theorem a53199 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1329.g53199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53200 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1330.g53200 ⟨a53199, a53198, trivial, trivial⟩

theorem a53201 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1330.g53201 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53202 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1330.g53202 ⟨a53201, trivial, trivial, trivial, trivial⟩

theorem a53203 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1330.g53203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1330.g53204 ⟨a53203, trivial, trivial, trivial, trivial⟩

theorem a53205 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1330.g53205 ⟨trivial, a53204, trivial⟩

theorem a53206 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1330.g53206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53207 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1330.g53207 ⟨a53206, a53205, a53202, trivial⟩

theorem a53208 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1330.g53208 ⟨trivial, a53207, trivial⟩

theorem a53209 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1330.g53209 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53210 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1330.g53210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53211 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1330.g53211 ⟨trivial, a53210, trivial⟩

theorem a53212 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1330.g53212 ⟨trivial, a53211, trivial, trivial, trivial, a53209, trivial⟩

theorem a53213 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1330.g53213 ⟨a53212, a53208, a53200, trivial⟩

theorem a53214 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1330.g53214 ⟨a53213, trivial⟩

theorem a53215 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1330.g53215 ⟨trivial, a53214, a53195, trivial⟩

theorem a53216 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1330.g53216 ⟨trivial, trivial, trivial⟩

theorem a53217 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1330.g53217 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53218 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1330.g53218 ⟨a53217, a53216, trivial⟩

theorem a53219 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1330.g53219 ⟨trivial, a53218, trivial⟩

theorem a53220 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1330.g53220 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53221 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1330.g53221 ⟨a53220, trivial⟩

theorem a53222 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1330.g53222 ⟨trivial, trivial, trivial, trivial⟩

theorem a53223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1330.g53223 ⟨trivial, trivial, trivial, trivial⟩

theorem a53224 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1330.g53224 ⟨trivial, a53223, trivial⟩

theorem a53225 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1330.g53225 ⟨trivial, a53224, a53222, trivial⟩

theorem a53226 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1330.g53226 ⟨a53225, trivial⟩

theorem a53227 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1330.g53227 ⟨trivial, a53226, a53221, trivial, trivial, trivial, trivial⟩

theorem a53228 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1330.g53228 ⟨a53227, a53219, a53215, trivial, a53194, trivial⟩

theorem a53229 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1330.g53229 ⟨a53228, trivial, trivial⟩

theorem a53230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1330.g53230 ⟨a53229, a53191, trivial⟩

theorem a53231 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1330.g53231 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53232 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1330.g53232 ⟨trivial, trivial, a53231, trivial⟩

theorem a53233 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1330.g53233 ⟨a53232, trivial⟩

theorem a53234 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1330.g53234 ⟨trivial, a53233, trivial, trivial, trivial, trivial⟩

theorem a53235 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1330.g53235 ⟨a53234, trivial, trivial, trivial⟩

theorem a53236 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1330.g53236 ⟨a53235, trivial, trivial⟩

theorem a53237 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1330.g53237 ⟨trivial, a53236, trivial⟩

theorem a53238 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1330.g53238 ⟨trivial, trivial, trivial, trivial⟩

theorem a53239 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1330.g53239 ⟨a53238, trivial⟩

theorem a53240 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1331.g53240 ⟨trivial, a53239, trivial, trivial⟩

theorem a53241 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1331.g53241 ⟨trivial, trivial, a53240, trivial⟩

theorem a53242 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1331.g53242 ⟨trivial, trivial, a53241, trivial, trivial, trivial, trivial, trivial⟩

theorem a53243 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1331.g53243 ⟨a53242, trivial, trivial, trivial, trivial⟩

theorem a53244 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1331.g53244 ⟨a53243, a53237, trivial⟩

theorem a53245 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1331.g53245 ⟨trivial, trivial, trivial, trivial⟩

theorem a53246 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53246 ⟨trivial, a53245, trivial⟩

theorem a53247 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1331.g53247 ⟨trivial, trivial, a53246, trivial⟩

theorem a53248 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1331.g53248 ⟨trivial, trivial, trivial, trivial⟩

theorem a53249 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53249 ⟨trivial, a53248, trivial⟩

theorem a53250 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53250 ⟨trivial, a53249, trivial⟩

theorem a53251 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53251 ⟨trivial, a53250, trivial⟩

theorem a53252 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1331.g53252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53253 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1331.g53253 ⟨a53252, a53251, trivial, trivial, a53247, trivial⟩

theorem a53254 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1331.g53254 ⟨a53253, a53244, trivial⟩

theorem a53255 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1331.g53255 ⟨trivial, trivial, trivial⟩

theorem a53256 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1331.g53256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53257 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1331.g53257 ⟨a53256, trivial, trivial, trivial, trivial⟩

theorem a53258 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1331.g53258 ⟨a53257, a53255, trivial⟩

theorem a53259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1331.g53259 ⟨trivial, trivial, trivial, trivial⟩

theorem a53260 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1331.g53260 ⟨trivial, trivial, trivial⟩

theorem a53261 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53261 ⟨trivial, a53260, trivial⟩

theorem a53262 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1331.g53262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53263 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1331.g53263 ⟨a53262, a53261, trivial, trivial, a53259, trivial⟩

theorem a53264 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1331.g53264 ⟨a53263, a53258, trivial⟩

theorem a53265 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53265 ⟨trivial, a53264, trivial⟩

theorem a53266 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1331.g53266 ⟨trivial, trivial, trivial⟩

theorem a53267 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1331.g53267 ⟨trivial, trivial, trivial, trivial⟩

theorem a53268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53268 ⟨trivial, a53267, trivial⟩

theorem a53269 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1331.g53269 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1331.g53270 ⟨a53269, a53268, trivial⟩

theorem a53271 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53271 ⟨trivial, a53270, trivial⟩

theorem a53272 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1331.g53272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53273 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1331.g53273 ⟨a53272, a53271, a53266, trivial⟩

theorem a53274 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1331.g53274 ⟨trivial, trivial, trivial, trivial⟩

theorem a53275 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1331.g53275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53276 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1331.g53276 ⟨a53275, trivial, trivial⟩

theorem a53277 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1331.g53277 ⟨trivial, a53276, trivial⟩

theorem a53278 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1331.g53278 ⟨trivial, a53277, trivial, trivial⟩

theorem a53279 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1331.g53279 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
