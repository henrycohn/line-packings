module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1228
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1229
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1230
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1231
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0306

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a49120 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1228.g49120 ⟨trivial, a49119, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49121 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1228.g49121 ⟨a49120, a49117, trivial, trivial, trivial, trivial, a49113, trivial⟩

theorem a49122 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1228.g49122 ⟨a49121, a49112, trivial, trivial, a49095, trivial⟩

theorem a49123 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1228.g49123 ⟨a49122, a49085, trivial⟩

theorem a49124 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1228.g49124 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49125 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1228.g49125 ⟨a49124, trivial, trivial⟩

theorem a49126 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49126 ⟨trivial, a49125, trivial⟩

theorem a49127 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1228.g49127 ⟨a49126, a49123, trivial⟩

theorem a49128 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1228.g49128 ⟨trivial, trivial, trivial⟩

theorem a49129 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49129 ⟨trivial, a49128, trivial⟩

theorem a49130 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49130 ⟨trivial, a49129, trivial⟩

theorem a49131 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1228.g49131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49132 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1228.g49132 ⟨a49131, a49130, trivial, trivial⟩

theorem a49133 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1228.g49133 ⟨a49132, trivial, trivial⟩

theorem a49134 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1228.g49134 ⟨trivial, trivial, trivial, trivial⟩

theorem a49135 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1228.g49135 ⟨a49134, trivial⟩

theorem a49136 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49136 ⟨trivial, a49135, trivial⟩

theorem a49137 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1228.g49137 ⟨trivial, a49136, trivial, trivial, trivial⟩

theorem a49138 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1228.g49138 ⟨a49137, trivial, trivial⟩

theorem a49139 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49139 ⟨trivial, a49138, trivial⟩

theorem a49140 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49140 ⟨trivial, a49139, trivial⟩

theorem a49141 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1228.g49141 ⟨trivial, trivial, trivial⟩

theorem a49142 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49142 ⟨trivial, a49141, trivial⟩

theorem a49143 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1228.g49143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49144 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1228.g49144 ⟨a49143, a49142, trivial, trivial, trivial, trivial⟩

theorem a49145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1228.g49145 ⟨a49144, a49140, trivial⟩

theorem a49146 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49146 ⟨trivial, a49145, trivial⟩

theorem a49147 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1228.g49147 ⟨trivial, trivial, trivial⟩

theorem a49148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1228.g49148 ⟨trivial, trivial, trivial⟩

theorem a49149 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49149 ⟨trivial, a49148, trivial⟩

theorem a49150 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1228.g49150 ⟨trivial, a49149, trivial, trivial⟩

theorem a49151 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1228.g49151 ⟨trivial, a49150, trivial⟩

theorem a49152 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1228.g49152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49153 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1228.g49153 ⟨a49152, a49151, trivial, trivial, trivial, a49147, trivial⟩

theorem a49154 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1228.g49154 ⟨a49153, a49146, a49133, trivial⟩

theorem a49155 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1228.g49155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49156 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1228.g49156 ⟨a49155, trivial, trivial, trivial, trivial⟩

theorem a49157 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1228.g49157 ⟨a49156, trivial, trivial⟩

theorem a49158 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1228.g49158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1228.g49159 ⟨a49158, trivial, trivial, trivial, trivial, trivial⟩

theorem a49160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1229.g49160 ⟨a49159, trivial, trivial⟩

theorem a49161 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49161 ⟨trivial, a49160, trivial⟩

theorem a49162 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1229.g49162 ⟨trivial, trivial, trivial, trivial⟩

theorem a49163 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49163 ⟨trivial, a49162, trivial⟩

theorem a49164 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1229.g49164 ⟨trivial, a49163, trivial, trivial, trivial, trivial, trivial⟩

theorem a49165 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1229.g49165 ⟨a49164, a49161, a49157, trivial⟩

theorem a49166 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49166 ⟨trivial, a49165, trivial⟩

theorem a49167 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1229.g49167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49168 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1229.g49168 ⟨trivial, trivial, trivial, trivial⟩

theorem a49169 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49169 ⟨trivial, a49168, trivial⟩

theorem a49170 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1229.g49170 ⟨trivial, a49169, trivial, trivial, trivial⟩

theorem a49171 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49171 ⟨trivial, a49170, trivial⟩

theorem a49172 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1229.g49172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49173 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1229.g49173 ⟨a49172, a49171, trivial, trivial, trivial, trivial, a49167, trivial⟩

theorem a49174 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1229.g49174 ⟨a49173, a49166, trivial, a49154, trivial⟩

theorem a49175 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1229.g49175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49176 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1229.g49176 ⟨a49175, trivial, trivial⟩

theorem a49177 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49177 ⟨trivial, a49176, trivial⟩

theorem a49178 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1229.g49178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49179 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1229.g49179 ⟨a49178, a49177, trivial, trivial, trivial⟩

theorem a49180 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1229.g49180 ⟨a49179, trivial, trivial⟩

theorem a49181 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1229.g49181 ⟨trivial, trivial, trivial⟩

theorem a49182 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1229.g49182 ⟨trivial, trivial, trivial, trivial⟩

theorem a49183 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49183 ⟨trivial, a49182, trivial⟩

theorem a49184 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1229.g49184 ⟨trivial, a49183, trivial, trivial, a49181, trivial⟩

theorem a49185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1229.g49185 ⟨a49184, a49180, trivial⟩

theorem a49186 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1229.g49186 ⟨trivial, trivial, trivial, trivial⟩

theorem a49187 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1229.g49187 ⟨trivial, trivial, trivial⟩

theorem a49188 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1229.g49188 ⟨trivial, a49187, trivial, trivial⟩

theorem a49189 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49189 ⟨trivial, a49188, trivial⟩

theorem a49190 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1229.g49190 ⟨trivial, a49189, trivial, trivial, a49186, trivial⟩

theorem a49191 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1229.g49191 ⟨a49190, a49185, trivial⟩

theorem a49192 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49192 ⟨trivial, a49191, trivial⟩

theorem a49193 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49193 ⟨trivial, a49192, trivial⟩

theorem a49194 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1229.g49194 ⟨trivial, trivial, trivial⟩

theorem a49195 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1229.g49195 ⟨trivial, a49194, trivial⟩

theorem a49196 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1229.g49196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49197 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1229.g49197 ⟨a49196, a49195, trivial, trivial⟩

theorem a49198 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1229.g49198 ⟨a49197, trivial, trivial⟩

theorem a49199 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1229.g49199 ⟨trivial, trivial, trivial⟩

theorem a49200 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1230.g49200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49201 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1230.g49201 ⟨a49200, trivial, trivial, trivial⟩

theorem a49202 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1230.g49202 ⟨a49201, a49199, trivial⟩

theorem a49203 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1230.g49203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49204 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1230.g49204 ⟨a49203, trivial, trivial, trivial, trivial, trivial⟩

theorem a49205 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1230.g49205 ⟨a49204, a49202, trivial⟩

theorem a49206 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1230.g49206 ⟨trivial, a49205, trivial⟩

theorem a49207 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1230.g49207 ⟨trivial, trivial, trivial⟩

theorem a49208 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1230.g49208 ⟨trivial, trivial, trivial⟩

theorem a49209 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1230.g49209 ⟨trivial, a49208, trivial⟩

theorem a49210 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1230.g49210 ⟨trivial, a49209, trivial, trivial⟩

theorem a49211 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1230.g49211 ⟨trivial, a49210, trivial⟩

theorem a49212 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1230.g49212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49213 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1230.g49213 ⟨a49212, a49211, trivial, trivial, trivial, a49207, trivial⟩

theorem a49214 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1230.g49214 ⟨a49213, a49206, a49198, trivial⟩

theorem a49215 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1230.g49215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49216 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1230.g49216 ⟨a49215, trivial, trivial, trivial, trivial⟩

theorem a49217 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1230.g49217 ⟨a49216, trivial, trivial⟩

theorem a49218 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1230.g49218 ⟨trivial, trivial, trivial⟩

theorem a49219 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1230.g49219 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49220 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1230.g49220 ⟨a49219, trivial, trivial, trivial, trivial, trivial⟩

theorem a49221 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1230.g49221 ⟨a49220, a49218, trivial⟩

theorem a49222 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1230.g49222 ⟨trivial, a49221, trivial⟩

theorem a49223 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1230.g49223 ⟨trivial, trivial, trivial⟩

theorem a49224 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1230.g49224 ⟨trivial, a49223, trivial, trivial, trivial, trivial, trivial⟩

theorem a49225 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1230.g49225 ⟨a49224, a49222, a49217, trivial⟩

theorem a49226 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1230.g49226 ⟨trivial, a49225, trivial⟩

theorem a49227 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1230.g49227 ⟨trivial, trivial, trivial⟩

theorem a49228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1230.g49228 ⟨trivial, a49227, trivial, trivial, trivial⟩

theorem a49229 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1230.g49229 ⟨trivial, trivial, trivial, trivial⟩

theorem a49230 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1230.g49230 ⟨trivial, a49229, trivial⟩

theorem a49231 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1230.g49231 ⟨trivial, a49230, trivial, trivial, trivial⟩

theorem a49232 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1230.g49232 ⟨trivial, a49231, trivial⟩

theorem a49233 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1230.g49233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49234 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1230.g49234 ⟨a49233, a49232, trivial, trivial, trivial, a49228, trivial⟩

theorem a49235 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1230.g49235 ⟨a49234, a49226, a49214, trivial⟩

theorem a49236 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1230.g49236 ⟨trivial, trivial, trivial, trivial⟩

theorem a49237 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1230.g49237 ⟨trivial, a49236, trivial⟩

theorem a49238 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1230.g49238 ⟨a49237, a49235, trivial⟩

theorem a49239 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1230.g49239 ⟨trivial, trivial, trivial⟩

theorem a49240 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49240 ⟨trivial, a49239, trivial⟩

theorem a49241 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49241 ⟨trivial, a49240, trivial⟩

theorem a49242 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1231.g49242 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49243 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1231.g49243 ⟨a49242, a49241, trivial, trivial, trivial⟩

theorem a49244 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1231.g49244 ⟨trivial, trivial, trivial⟩

theorem a49245 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49245 ⟨trivial, a49244, trivial⟩

theorem a49246 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1231.g49246 ⟨trivial, a49245, trivial, trivial, trivial⟩

theorem a49247 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49247 ⟨trivial, a49246, trivial⟩

theorem a49248 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1231.g49248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49249 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1231.g49249 ⟨a49248, a49247, trivial, trivial, a49243, trivial⟩

theorem a49250 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1231.g49250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1231.g49251 ⟨a49250, trivial, trivial, trivial⟩

theorem a49252 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49252 ⟨trivial, a49251, trivial⟩

theorem a49253 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1231.g49253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49254 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1231.g49254 ⟨a49253, a49252, trivial, trivial⟩

theorem a49255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1231.g49255 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49256 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1231.g49256 ⟨a49255, a49254, trivial⟩

theorem a49257 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1231.g49257 ⟨a49256, trivial⟩

theorem a49258 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49258 ⟨trivial, a49257, trivial⟩

theorem a49259 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49259 ⟨trivial, a49258, trivial⟩

theorem a49260 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1231.g49260 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49261 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1231.g49261 ⟨a49260, trivial, trivial, trivial⟩

theorem a49262 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1231.g49262 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49263 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1231.g49263 ⟨a49262, trivial, trivial⟩

theorem a49264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49264 ⟨trivial, a49263, trivial⟩

theorem a49265 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49265 ⟨trivial, a49264, trivial⟩

theorem a49266 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1231.g49266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49267 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1231.g49267 ⟨a49266, a49265, trivial, trivial⟩

theorem a49268 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49268 ⟨trivial, a49267, trivial⟩

theorem a49269 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1231.g49269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49270 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1231.g49270 ⟨a49269, a49268, a49261, trivial⟩

theorem a49271 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1231.g49271 ⟨trivial, trivial, trivial⟩

theorem a49272 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1231.g49272 ⟨trivial, a49271, trivial, trivial⟩

theorem a49273 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1231.g49273 ⟨trivial, trivial, trivial, trivial⟩

theorem a49274 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49274 ⟨trivial, a49273, trivial⟩

theorem a49275 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1231.g49275 ⟨trivial, a49274, a49272, trivial⟩

theorem a49276 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1231.g49276 ⟨trivial, a49275, trivial⟩

theorem a49277 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1231.g49277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49278 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1231.g49278 ⟨trivial, trivial, trivial, trivial, trivial, a49277, trivial⟩

theorem a49279 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1231.g49279 ⟨a49278, a49276, a49270, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
