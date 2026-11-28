module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1728
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1729
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1730
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1731
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0431

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a69120 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1728.g69120 ⟨trivial, a69119, trivial, a69115, trivial⟩

theorem a69121 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1728.g69121 ⟨trivial, a69120, trivial⟩

theorem a69122 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1728.g69122 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69123 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1728.g69123 ⟨a69122, trivial⟩

theorem a69124 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1728.g69124 ⟨a69123, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69125 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1728.g69125 ⟨a69124, a69121, trivial, a69112, trivial, trivial, a69105, trivial⟩

theorem a69126 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1728.g69126 ⟨a69125, a69104, a69085, trivial, trivial, a69084, trivial⟩

theorem a69127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1728.g69127 ⟨a69126, a69077, trivial, trivial, a69050, trivial⟩

theorem a69128 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1728.g69128 ⟨a69127, a69021, trivial⟩

theorem a69129 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1728.g69129 ⟨trivial, trivial, trivial⟩

theorem a69130 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1728.g69130 ⟨trivial, trivial, trivial, trivial, a69129, trivial⟩

theorem a69131 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1728.g69131 ⟨a69130, trivial, trivial, trivial⟩

theorem a69132 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1728.g69132 ⟨trivial, trivial, trivial, trivial⟩

theorem a69133 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1728.g69133 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69134 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1728.g69134 ⟨a69133, trivial, trivial, trivial, a69132, trivial⟩

theorem a69135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1728.g69135 ⟨a69134, trivial, trivial, trivial⟩

theorem a69136 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1728.g69136 ⟨trivial, a69135, trivial⟩

theorem a69137 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1728.g69137 ⟨trivial, trivial, trivial⟩

theorem a69138 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1728.g69138 ⟨trivial, trivial, trivial⟩

theorem a69139 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1728.g69139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69140 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1728.g69140 ⟨a69139, a69138, trivial, a69137, trivial⟩

theorem a69141 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1728.g69141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69142 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1728.g69142 ⟨a69141, trivial, trivial, trivial, trivial⟩

theorem a69143 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1728.g69143 ⟨trivial, a69142, trivial⟩

theorem a69144 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1728.g69144 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69145 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1728.g69145 ⟨trivial, trivial, trivial, trivial, trivial, a69144, trivial⟩

theorem a69146 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1728.g69146 ⟨a69145, a69143, trivial, trivial, trivial, a69140, trivial⟩

theorem a69147 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1728.g69147 ⟨a69146, a69136, a69131, trivial⟩

theorem a69148 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1728.g69148 ⟨a69147, trivial⟩

theorem a69149 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1728.g69149 ⟨trivial, trivial, trivial, trivial⟩

theorem a69150 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1728.g69150 ⟨a69149, trivial⟩

theorem a69151 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1728.g69151 ⟨a69150, a69148, trivial⟩

theorem a69152 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1728.g69152 ⟨trivial, trivial, trivial, trivial⟩

theorem a69153 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1728.g69153 ⟨a69152, trivial⟩

theorem a69154 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1728.g69154 ⟨trivial, a69153, trivial, trivial⟩

theorem a69155 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1728.g69155 ⟨a69154, a69151, trivial⟩

theorem a69156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1728.g69156 ⟨trivial, trivial, trivial, trivial⟩

theorem a69157 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1728.g69157 ⟨trivial, a69156, trivial⟩

theorem a69158 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1728.g69158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69159 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1728.g69159 ⟨a69158, a69157, trivial, trivial⟩

theorem a69160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69160 ⟨trivial, a69159, trivial⟩

theorem a69161 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69161 ⟨trivial, a69160, trivial⟩

theorem a69162 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1729.g69162 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69163 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69163 ⟨trivial, a69162, trivial⟩

theorem a69164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1729.g69164 ⟨trivial, trivial, a69163, trivial⟩

theorem a69165 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1729.g69165 ⟨trivial, trivial, trivial, trivial⟩

theorem a69166 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69166 ⟨trivial, a69165, trivial⟩

theorem a69167 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69167 ⟨trivial, a69166, trivial⟩

theorem a69168 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1729.g69168 ⟨trivial, a69167, trivial, trivial, trivial, a69164, trivial⟩

theorem a69169 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1729.g69169 ⟨a69168, a69161, trivial⟩

theorem a69170 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1729.g69170 ⟨trivial, trivial, trivial, trivial⟩

theorem a69171 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69171 ⟨trivial, a69170, trivial⟩

theorem a69172 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1729.g69172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69173 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1729.g69173 ⟨a69172, a69171, trivial, trivial⟩

theorem a69174 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1729.g69174 ⟨trivial, trivial, trivial, trivial⟩

theorem a69175 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1729.g69175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69176 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1729.g69176 ⟨a69175, trivial, a69174, trivial⟩

theorem a69177 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69177 ⟨trivial, a69176, trivial⟩

theorem a69178 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1729.g69178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69179 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1729.g69179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69180 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69180 ⟨trivial, a69179, trivial⟩

theorem a69181 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1729.g69181 ⟨trivial, a69180, trivial, trivial, trivial, trivial, a69178, trivial⟩

theorem a69182 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1729.g69182 ⟨a69181, a69177, a69173, trivial⟩

theorem a69183 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1729.g69183 ⟨a69182, trivial⟩

theorem a69184 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69184 ⟨trivial, a69183, trivial⟩

theorem a69185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1729.g69185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69186 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69186 ⟨trivial, a69185, trivial⟩

theorem a69187 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1729.g69187 ⟨trivial, trivial, trivial⟩

theorem a69188 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1729.g69188 ⟨trivial, trivial, trivial, trivial, a69187, trivial⟩

theorem a69189 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1729.g69189 ⟨a69188, a69186, trivial⟩

theorem a69190 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1729.g69190 ⟨trivial, trivial, trivial, trivial⟩

theorem a69191 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1729.g69191 ⟨trivial, trivial, trivial, trivial⟩

theorem a69192 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69192 ⟨trivial, a69191, trivial⟩

theorem a69193 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1729.g69193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69194 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1729.g69194 ⟨a69193, a69192, trivial, trivial, trivial, a69190, trivial⟩

theorem a69195 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1729.g69195 ⟨a69194, a69189, trivial⟩

theorem a69196 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69196 ⟨trivial, a69195, trivial⟩

theorem a69197 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1729.g69197 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69198 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69198 ⟨trivial, a69197, trivial⟩

theorem a69199 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1729.g69199 ⟨trivial, a69198, trivial⟩

theorem a69200 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1730.g69200 ⟨trivial, trivial, trivial⟩

theorem a69201 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69201 ⟨trivial, a69200, trivial⟩

theorem a69202 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69202 ⟨trivial, a69201, trivial⟩

theorem a69203 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1730.g69203 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69204 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1730.g69204 ⟨a69203, a69202, a69199, trivial⟩

theorem a69205 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1730.g69205 ⟨trivial, trivial, trivial, trivial⟩

theorem a69206 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1730.g69206 ⟨trivial, trivial, trivial, trivial⟩

theorem a69207 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69207 ⟨trivial, a69206, trivial⟩

theorem a69208 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1730.g69208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69209 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1730.g69209 ⟨a69208, a69207, a69205, trivial⟩

theorem a69210 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1730.g69210 ⟨a69209, trivial⟩

theorem a69211 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1730.g69211 ⟨trivial, a69210, trivial, trivial, trivial, a69204, trivial⟩

theorem a69212 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1730.g69212 ⟨a69211, a69196, a69184, trivial, trivial, a69169, trivial⟩

theorem a69213 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1730.g69213 ⟨a69212, a69155, trivial, trivial⟩

theorem a69214 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1730.g69214 ⟨a69213, trivial, trivial⟩

theorem a69215 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1730.g69215 ⟨trivial, trivial, trivial⟩

theorem a69216 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1730.g69216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69217 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1730.g69217 ⟨a69216, trivial, a69215, trivial⟩

theorem a69218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1730.g69218 ⟨trivial, trivial, trivial, trivial⟩

theorem a69219 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69219 ⟨trivial, a69218, trivial⟩

theorem a69220 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69220 ⟨trivial, a69219, trivial⟩

theorem a69221 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1730.g69221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69222 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1730.g69222 ⟨a69221, a69220, trivial⟩

theorem a69223 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69223 ⟨trivial, a69222, trivial⟩

theorem a69224 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1730.g69224 ⟨trivial, trivial, trivial, trivial⟩

theorem a69225 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69225 ⟨trivial, a69224, trivial⟩

theorem a69226 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 10 767 Block1730.g69226 ⟨trivial, a69225, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69227 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1730.g69227 ⟨a69226, a69223, trivial, trivial, trivial, a69217, trivial⟩

theorem a69228 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1730.g69228 ⟨a69227, trivial, trivial⟩

theorem a69229 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1730.g69229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69230 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1730.g69230 ⟨a69229, trivial, trivial⟩

theorem a69231 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69231 ⟨trivial, a69230, trivial⟩

theorem a69232 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69232 ⟨trivial, a69231, trivial⟩

theorem a69233 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1730.g69233 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69234 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1730.g69234 ⟨a69233, a69232, trivial⟩

theorem a69235 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1730.g69235 ⟨trivial, a69234, trivial⟩

theorem a69236 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1730.g69236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69237 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1730.g69237 ⟨a69236, a69235, trivial, trivial⟩

theorem a69238 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1730.g69238 ⟨trivial, trivial, trivial, trivial⟩

theorem a69239 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1730.g69239 ⟨trivial, trivial, trivial, trivial⟩

theorem a69240 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1731.g69240 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69241 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 4 Block1731.g69241 ⟨a69240, trivial, a69239, a69238, trivial⟩

theorem a69242 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69242 ⟨trivial, a69241, trivial⟩

theorem a69243 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1731.g69243 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69244 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1731.g69244 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69245 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69245 ⟨trivial, a69244, trivial⟩

theorem a69246 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1731.g69246 ⟨trivial, a69245, trivial, trivial, trivial, trivial, a69243, trivial⟩

theorem a69247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1731.g69247 ⟨a69246, a69242, trivial, trivial, trivial⟩

theorem a69248 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1731.g69248 ⟨a69247, trivial⟩

theorem a69249 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69249 ⟨trivial, a69248, trivial⟩

theorem a69250 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69250 ⟨trivial, a69249, trivial⟩

theorem a69251 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1731.g69251 ⟨trivial, trivial, trivial⟩

theorem a69252 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1731.g69252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69253 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1731.g69253 ⟨a69252, a69251, trivial⟩

theorem a69254 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69254 ⟨trivial, a69253, trivial⟩

theorem a69255 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1731.g69255 ⟨trivial, trivial, trivial, trivial⟩

theorem a69256 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69256 ⟨trivial, a69255, trivial⟩

theorem a69257 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1731.g69257 ⟨trivial, a69256, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69258 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1731.g69258 ⟨a69257, a69254, trivial, trivial⟩

theorem a69259 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69259 ⟨trivial, a69258, trivial⟩

theorem a69260 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1731.g69260 ⟨trivial, trivial, trivial, trivial⟩

theorem a69261 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69261 ⟨trivial, a69260, trivial⟩

theorem a69262 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1731.g69262 ⟨trivial, a69261, trivial, trivial, trivial⟩

theorem a69263 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1731.g69263 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69264 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69264 ⟨trivial, a69263, trivial⟩

theorem a69265 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1731.g69265 ⟨trivial, a69264, trivial, trivial, trivial⟩

theorem a69266 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1731.g69266 ⟨a69265, trivial⟩

theorem a69267 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69267 ⟨trivial, a69266, trivial⟩

theorem a69268 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1731.g69268 ⟨trivial, trivial, trivial, trivial⟩

theorem a69269 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69269 ⟨trivial, a69268, trivial⟩

theorem a69270 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1731.g69270 ⟨trivial, a69269, trivial, trivial, trivial⟩

theorem a69271 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1731.g69271 ⟨trivial, a69270, trivial⟩

theorem a69272 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block1731.g69272 ⟨trivial, a69271, a69267, trivial, trivial, trivial, a69262, trivial⟩

theorem a69273 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1731.g69273 ⟨a69272, a69259, a69250, trivial, trivial, a69237, trivial⟩

theorem a69274 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1731.g69274 ⟨a69273, trivial, trivial, a69228, trivial⟩

theorem a69275 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1731.g69275 ⟨a69274, a69214, trivial⟩

theorem a69276 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1731.g69276 ⟨trivial, trivial, trivial⟩

theorem a69277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1731.g69277 ⟨trivial, trivial, trivial, trivial⟩

theorem a69278 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1731.g69278 ⟨a69277, trivial⟩

theorem a69279 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1731.g69279 ⟨trivial, a69278, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
