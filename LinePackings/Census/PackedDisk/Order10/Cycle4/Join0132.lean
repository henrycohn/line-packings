module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0528
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0529
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0530
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0531
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0131

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a21120 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0528.g21120 ⟨trivial, trivial, trivial⟩

theorem a21121 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0528.g21121 ⟨trivial, a21120, a21119, trivial⟩

theorem a21122 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0528.g21122 ⟨trivial, a21121, trivial⟩

theorem a21123 : GoodAt (mkPar 10 4) tab10 [0, 7, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0528.g21123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21124 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0528.g21124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a21123, trivial⟩

theorem a21125 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0528.g21125 ⟨a21124, a21122, trivial, trivial, trivial, trivial, trivial, a21118, trivial⟩

theorem a21126 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0528.g21126 ⟨a21125, a21111, a21102, trivial, trivial, a21101, trivial⟩

theorem a21127 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0528.g21127 ⟨a21126, a21081, trivial⟩

theorem a21128 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0528.g21128 ⟨trivial, trivial, trivial⟩

theorem a21129 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0528.g21129 ⟨trivial, trivial, trivial, trivial, a21128, trivial⟩

theorem a21130 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0528.g21130 ⟨a21129, trivial, trivial, trivial⟩

theorem a21131 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0528.g21131 ⟨trivial, trivial, trivial, trivial⟩

theorem a21132 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0528.g21132 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21133 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0528.g21133 ⟨a21132, trivial, trivial, trivial, a21131, trivial⟩

theorem a21134 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0528.g21134 ⟨a21133, trivial, trivial, trivial⟩

theorem a21135 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0528.g21135 ⟨trivial, a21134, trivial⟩

theorem a21136 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0528.g21136 ⟨trivial, trivial, trivial⟩

theorem a21137 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0528.g21137 ⟨trivial, trivial, trivial⟩

theorem a21138 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0528.g21138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21139 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0528.g21139 ⟨a21138, a21137, trivial, a21136, trivial⟩

theorem a21140 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0528.g21140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21141 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0528.g21141 ⟨a21140, trivial, trivial, trivial, trivial⟩

theorem a21142 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0528.g21142 ⟨trivial, a21141, trivial⟩

theorem a21143 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0528.g21143 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21144 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0528.g21144 ⟨trivial, trivial, trivial, trivial, trivial, a21143, trivial⟩

theorem a21145 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0528.g21145 ⟨a21144, a21142, trivial, trivial, trivial, a21139, trivial⟩

theorem a21146 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0528.g21146 ⟨a21145, a21135, a21130, trivial⟩

theorem a21147 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0528.g21147 ⟨trivial, trivial, trivial, trivial⟩

theorem a21148 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0528.g21148 ⟨trivial, a21147, trivial⟩

theorem a21149 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0528.g21149 ⟨a21148, a21146, trivial⟩

theorem a21150 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0528.g21150 ⟨trivial, trivial, trivial, trivial⟩

theorem a21151 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0528.g21151 ⟨trivial, trivial, trivial, trivial⟩

theorem a21152 : GoodAt (mkPar 10 4) tab10 [1, 1, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0528.g21152 ⟨trivial, a21151, trivial⟩

theorem a21153 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0528.g21153 ⟨trivial, a21152, a21150, trivial⟩

theorem a21154 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0528.g21154 ⟨a21153, a21149, trivial⟩

theorem a21155 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0528.g21155 ⟨trivial, trivial, trivial, trivial⟩

theorem a21156 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0528.g21156 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21157 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0528.g21157 ⟨a21156, a21155, trivial⟩

theorem a21158 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0528.g21158 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21159 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0528.g21159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21160 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0529.g21160 ⟨a21159, a21158, trivial⟩

theorem a21161 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21161 ⟨trivial, trivial, trivial, trivial⟩

theorem a21162 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0529.g21162 ⟨trivial, a21161, trivial⟩

theorem a21163 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21163 ⟨trivial, trivial, trivial, trivial⟩

theorem a21164 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0529.g21164 ⟨trivial, trivial, trivial, trivial, trivial, a21163, trivial⟩

theorem a21165 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0529.g21165 ⟨a21164, a21162, trivial, trivial, a21160, trivial⟩

theorem a21166 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0529.g21166 ⟨a21165, a21157, trivial⟩

theorem a21167 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0529.g21167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21168 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0529.g21168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21169 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0529.g21169 ⟨a21168, a21167, trivial⟩

theorem a21170 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0529.g21170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21171 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0529.g21171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21172 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0529.g21172 ⟨a21171, a21170, trivial⟩

theorem a21173 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0529.g21173 ⟨trivial, a21172, trivial⟩

theorem a21174 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21174 ⟨trivial, trivial, trivial, trivial⟩

theorem a21175 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21175 ⟨trivial, trivial, trivial, trivial⟩

theorem a21176 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0529.g21176 ⟨trivial, a21175, trivial⟩

theorem a21177 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0529.g21177 ⟨trivial, a21176, trivial, trivial, trivial, trivial, a21174, trivial⟩

theorem a21178 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0529.g21178 ⟨a21177, a21173, a21169, trivial⟩

theorem a21179 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21179 ⟨trivial, trivial, trivial, trivial⟩

theorem a21180 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21180 ⟨trivial, trivial, trivial, trivial⟩

theorem a21181 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21181 ⟨trivial, trivial, trivial, trivial⟩

theorem a21182 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0529.g21182 ⟨trivial, a21181, trivial⟩

theorem a21183 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0529.g21183 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21184 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0529.g21184 ⟨trivial, trivial, trivial, trivial, trivial, a21183, trivial⟩

theorem a21185 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0529.g21185 ⟨a21184, a21182, a21180, trivial⟩

theorem a21186 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0529.g21186 ⟨trivial, a21185, trivial⟩

theorem a21187 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21187 ⟨trivial, trivial, trivial, trivial⟩

theorem a21188 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0529.g21188 ⟨trivial, trivial, trivial, trivial⟩

theorem a21189 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0529.g21189 ⟨trivial, a21188, trivial⟩

theorem a21190 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0529.g21190 ⟨trivial, a21189, trivial, a21187, trivial⟩

theorem a21191 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0529.g21191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21192 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0529.g21192 ⟨trivial, a21191, trivial⟩

theorem a21193 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0529.g21193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21194 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0529.g21194 ⟨a21193, a21192, trivial, trivial, trivial, trivial, a21190, trivial⟩

theorem a21195 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0529.g21195 ⟨a21194, a21186, a21179, trivial, trivial, a21178, trivial⟩

theorem a21196 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0529.g21196 ⟨a21195, a21166, trivial⟩

theorem a21197 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0529.g21197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21198 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0529.g21198 ⟨a21197, trivial, trivial⟩

theorem a21199 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0529.g21199 ⟨trivial, a21198, trivial⟩

theorem a21200 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0530.g21200 ⟨a21199, a21196, trivial⟩

theorem a21201 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0530.g21201 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21202 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0530.g21202 ⟨a21201, trivial, trivial, trivial, trivial⟩

theorem a21203 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0530.g21203 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21204 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0530.g21204 ⟨a21203, a21202, trivial⟩

theorem a21205 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0530.g21205 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21206 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0530.g21206 ⟨a21205, a21204, trivial⟩

theorem a21207 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0530.g21207 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21208 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0530.g21208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21209 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0530.g21209 ⟨a21208, a21207, trivial⟩

theorem a21210 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0530.g21210 ⟨trivial, trivial, trivial, trivial⟩

theorem a21211 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0530.g21211 ⟨trivial, trivial, trivial, trivial, a21210, trivial⟩

theorem a21212 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0530.g21212 ⟨a21211, a21209, trivial⟩

theorem a21213 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0530.g21213 ⟨trivial, a21212, trivial⟩

theorem a21214 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0530.g21214 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21215 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0530.g21215 ⟨trivial, a21214, trivial⟩

theorem a21216 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0530.g21216 ⟨trivial, trivial, a21215, trivial⟩

theorem a21217 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0530.g21217 ⟨trivial, trivial, trivial, trivial⟩

theorem a21218 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0530.g21218 ⟨trivial, trivial, a21217, trivial⟩

theorem a21219 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0530.g21219 ⟨trivial, a21218, trivial⟩

theorem a21220 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0530.g21220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21221 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0530.g21221 ⟨a21220, a21219, trivial, trivial, trivial, trivial, a21216, trivial⟩

theorem a21222 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0530.g21222 ⟨a21221, a21213, a21206, trivial⟩

theorem a21223 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0530.g21223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21224 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0530.g21224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21225 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0530.g21225 ⟨a21224, trivial, trivial, trivial, trivial⟩

theorem a21226 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0530.g21226 ⟨trivial, a21225, trivial⟩

theorem a21227 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0530.g21227 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21228 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0530.g21228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a21227, trivial⟩

theorem a21229 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0530.g21229 ⟨a21228, a21226, trivial, a21223, trivial⟩

theorem a21230 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0530.g21230 ⟨trivial, a21229, trivial⟩

theorem a21231 : GoodAt (mkPar 10 4) tab10 [1, 2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0530.g21231 ⟨trivial, trivial, trivial, trivial⟩

theorem a21232 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0530.g21232 ⟨a21231, a21230, trivial⟩

theorem a21233 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0530.g21233 ⟨trivial, trivial, trivial, trivial⟩

theorem a21234 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0530.g21234 ⟨trivial, a21233, trivial⟩

theorem a21235 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0530.g21235 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21236 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0530.g21236 ⟨a21235, a21234, trivial, trivial⟩

theorem a21237 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0530.g21237 ⟨trivial, trivial, trivial, trivial⟩

theorem a21238 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0530.g21238 ⟨trivial, trivial, trivial⟩

theorem a21239 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0530.g21239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21240 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0531.g21240 ⟨a21239, a21238, a21237, trivial⟩

theorem a21241 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0531.g21241 ⟨trivial, a21240, trivial⟩

theorem a21242 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0531.g21242 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21243 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0531.g21243 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21244 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0531.g21244 ⟨trivial, a21243, trivial⟩

theorem a21245 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0531.g21245 ⟨trivial, a21244, trivial, trivial, trivial, trivial, a21242, trivial⟩

theorem a21246 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0531.g21246 ⟨a21245, a21241, a21236, trivial⟩

theorem a21247 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0531.g21247 ⟨trivial, a21246, trivial⟩

theorem a21248 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0531.g21248 ⟨trivial, trivial, trivial, trivial⟩

theorem a21249 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0531.g21249 ⟨trivial, trivial, trivial, trivial⟩

theorem a21250 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0531.g21250 ⟨trivial, trivial, a21249, trivial⟩

theorem a21251 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0531.g21251 ⟨trivial, a21250, trivial⟩

theorem a21252 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0531.g21252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21253 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0531.g21253 ⟨a21252, a21251, trivial, a21248, trivial⟩

theorem a21254 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0531.g21254 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21255 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0531.g21255 ⟨a21254, trivial⟩

theorem a21256 : GoodAt (mkPar 10 4) tab10 [2, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0531.g21256 ⟨trivial, a21255, trivial⟩

theorem a21257 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0531.g21257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21258 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0531.g21258 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21259 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0531.g21259 ⟨trivial, a21258, trivial⟩

theorem a21260 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0531.g21260 ⟨trivial, a21259, trivial, a21257, trivial⟩

theorem a21261 : GoodAt (mkPar 10 4) tab10 [3, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0531.g21261 ⟨trivial, a21260, trivial⟩

theorem a21262 : GoodAt (mkPar 10 4) tab10 [4, 4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0531.g21262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21263 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0531.g21263 ⟨a21262, a21261, a21256, trivial, a21253, trivial⟩

theorem a21264 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0531.g21264 ⟨a21263, a21247, a21232, trivial, a21222, trivial⟩

theorem a21265 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0531.g21265 ⟨a21264, a21200, a21154, trivial, a21127, trivial⟩

theorem a21266 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0531.g21266 ⟨a21265, trivial, trivial⟩

theorem a21267 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0531.g21267 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21268 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0531.g21268 ⟨trivial, trivial, trivial, a21267, trivial⟩

theorem a21269 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0531.g21269 ⟨a21268, trivial, trivial⟩

theorem a21270 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0531.g21270 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21271 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0531.g21271 ⟨a21270, trivial, trivial, trivial⟩

theorem a21272 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0531.g21272 ⟨a21271, a21269, trivial⟩

theorem a21273 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0531.g21273 ⟨trivial, trivial, trivial⟩

theorem a21274 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0531.g21274 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21275 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0531.g21275 ⟨a21274, trivial, trivial, a21273, trivial⟩

theorem a21276 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0531.g21276 ⟨a21275, a21272, trivial⟩

theorem a21277 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0531.g21277 ⟨trivial, trivial, trivial, trivial⟩

theorem a21278 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0531.g21278 ⟨trivial, a21277, trivial⟩

theorem a21279 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0531.g21279 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
