module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0728
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0729
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0730
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0731
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0181

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a29120 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29120 ⟨trivial, a29119, trivial⟩

theorem a29121 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0728.g29121 ⟨trivial, trivial, trivial, trivial⟩

theorem a29122 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0728.g29122 ⟨trivial, trivial, trivial, trivial⟩

theorem a29123 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0728.g29123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29124 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 79 Block0728.g29124 ⟨a29123, trivial, a29122, a29121, trivial, trivial, trivial, trivial, trivial⟩

theorem a29125 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0728.g29125 ⟨a29124, trivial, trivial, trivial⟩

theorem a29126 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29126 ⟨trivial, a29125, trivial⟩

theorem a29127 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0728.g29127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29128 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29128 ⟨trivial, a29127, trivial⟩

theorem a29129 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0728.g29129 ⟨trivial, a29128, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29130 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0728.g29130 ⟨a29129, a29126, trivial, trivial, trivial⟩

theorem a29131 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0728.g29131 ⟨trivial, trivial, trivial⟩

theorem a29132 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0728.g29132 ⟨trivial, trivial, trivial⟩

theorem a29133 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29133 ⟨trivial, a29132, trivial⟩

theorem a29134 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0728.g29134 ⟨trivial, a29133, a29131, trivial⟩

theorem a29135 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0728.g29135 ⟨trivial, trivial, trivial, trivial⟩

theorem a29136 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 223 Block0728.g29136 ⟨trivial, trivial, a29135, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29137 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0728.g29137 ⟨a29136, trivial, a29134, trivial, trivial⟩

theorem a29138 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29138 ⟨trivial, a29137, trivial⟩

theorem a29139 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0728.g29139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29140 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0728.g29140 ⟨a29139, a29138, trivial, trivial, trivial⟩

theorem a29141 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29141 ⟨trivial, a29140, trivial⟩

theorem a29142 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29142 ⟨trivial, a29141, trivial⟩

theorem a29143 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0728.g29143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29144 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0728.g29144 ⟨a29143, trivial, trivial, trivial⟩

theorem a29145 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29145 ⟨trivial, a29144, trivial⟩

theorem a29146 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0728.g29146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29147 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0728.g29147 ⟨a29146, a29145, trivial, trivial, trivial⟩

theorem a29148 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29148 ⟨trivial, a29147, trivial⟩

theorem a29149 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0728.g29149 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29150 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0728.g29150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29151 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29151 ⟨trivial, a29150, trivial⟩

theorem a29152 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0728.g29152 ⟨trivial, a29151, trivial, trivial, trivial, trivial⟩

theorem a29153 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29153 ⟨trivial, a29152, trivial⟩

theorem a29154 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29154 ⟨trivial, a29153, trivial⟩

theorem a29155 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0728.g29155 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29156 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0728.g29156 ⟨trivial, a29155, trivial⟩

theorem a29157 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 158 Block0728.g29157 ⟨trivial, a29156, a29154, trivial, trivial, trivial, trivial, a29149, trivial⟩

theorem a29158 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0728.g29158 ⟨a29157, a29148, a29142, trivial, trivial, trivial, a29130, trivial⟩

theorem a29159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0728.g29159 ⟨a29158, a29120, trivial, trivial, a29083, trivial⟩

theorem a29160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0729.g29160 ⟨a29159, a29019, trivial⟩

theorem a29161 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0729.g29161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0729.g29162 ⟨a29161, trivial, trivial⟩

theorem a29163 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0729.g29163 ⟨trivial, trivial, trivial⟩

theorem a29164 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29164 ⟨trivial, a29163, trivial⟩

theorem a29165 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0729.g29165 ⟨trivial, a29164, trivial, trivial⟩

theorem a29166 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29166 ⟨trivial, a29165, trivial⟩

theorem a29167 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29167 ⟨trivial, a29166, trivial⟩

theorem a29168 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0729.g29168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29169 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0729.g29169 ⟨a29168, trivial, trivial⟩

theorem a29170 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0729.g29170 ⟨a29169, trivial⟩

theorem a29171 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0729.g29171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29172 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0729.g29172 ⟨a29171, a29170, a29167, trivial, trivial, a29162, trivial⟩

theorem a29173 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0729.g29173 ⟨a29172, trivial, trivial⟩

theorem a29174 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0729.g29174 ⟨trivial, trivial, trivial, trivial⟩

theorem a29175 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0729.g29175 ⟨trivial, trivial, trivial, trivial, a29174, trivial⟩

theorem a29176 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0729.g29176 ⟨a29175, a29173, trivial⟩

theorem a29177 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29177 ⟨trivial, a29176, trivial⟩

theorem a29178 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0729.g29178 ⟨a29177, a29160, trivial⟩

theorem a29179 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0729.g29179 ⟨trivial, trivial, trivial, trivial⟩

theorem a29180 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0729.g29180 ⟨trivial, trivial, a29179, trivial⟩

theorem a29181 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0729.g29181 ⟨trivial, trivial, trivial, trivial⟩

theorem a29182 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0729.g29182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29183 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0729.g29183 ⟨trivial, trivial, trivial, trivial⟩

theorem a29184 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0729.g29184 ⟨trivial, trivial, a29183, trivial⟩

theorem a29185 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29185 ⟨trivial, a29184, trivial⟩

theorem a29186 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29186 ⟨trivial, a29185, trivial⟩

theorem a29187 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0729.g29187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29188 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0729.g29188 ⟨a29187, a29186, a29182, a29181, trivial, trivial, a29180, trivial⟩

theorem a29189 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0729.g29189 ⟨a29188, trivial, trivial⟩

theorem a29190 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0729.g29190 ⟨trivial, trivial, trivial⟩

theorem a29191 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29191 ⟨trivial, a29190, trivial⟩

theorem a29192 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0729.g29192 ⟨trivial, a29191, trivial, trivial⟩

theorem a29193 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0729.g29193 ⟨trivial, trivial, trivial, trivial⟩

theorem a29194 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29194 ⟨trivial, a29193, trivial⟩

theorem a29195 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29195 ⟨trivial, a29194, trivial⟩

theorem a29196 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0729.g29196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29197 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0729.g29197 ⟨a29196, a29195, trivial, trivial⟩

theorem a29198 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0729.g29198 ⟨trivial, a29197, trivial⟩

theorem a29199 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0729.g29199 ⟨trivial, a29198, trivial, a29192, trivial⟩

theorem a29200 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0730.g29200 ⟨trivial, trivial, trivial⟩

theorem a29201 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0730.g29201 ⟨trivial, a29200, trivial⟩

theorem a29202 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0730.g29202 ⟨trivial, a29201, trivial, trivial⟩

theorem a29203 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0730.g29203 ⟨trivial, a29202, trivial⟩

theorem a29204 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0730.g29204 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29205 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0730.g29205 ⟨a29204, a29203, trivial, a29199, trivial⟩

theorem a29206 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0730.g29206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29207 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0730.g29207 ⟨a29206, trivial, trivial⟩

theorem a29208 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 4, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0730.g29208 ⟨trivial, trivial, trivial⟩

theorem a29209 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 4, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0730.g29209 ⟨trivial, a29208, trivial⟩

theorem a29210 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0730.g29210 ⟨trivial, a29209, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29211 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0730.g29211 ⟨a29210, trivial, trivial⟩

theorem a29212 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0730.g29212 ⟨trivial, a29211, trivial⟩

theorem a29213 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0730.g29213 ⟨trivial, a29212, trivial, a29207, trivial⟩

theorem a29214 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0730.g29214 ⟨trivial, trivial, trivial, trivial⟩

theorem a29215 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0730.g29215 ⟨trivial, trivial, a29214, trivial⟩

theorem a29216 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0730.g29216 ⟨trivial, trivial, trivial, trivial⟩

theorem a29217 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0730.g29217 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29218 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0730.g29218 ⟨trivial, trivial, trivial, trivial⟩

theorem a29219 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0730.g29219 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29220 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0730.g29220 ⟨a29219, a29218, trivial⟩

theorem a29221 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0730.g29221 ⟨trivial, a29220, trivial⟩

theorem a29222 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0730.g29222 ⟨trivial, trivial, trivial, trivial⟩

theorem a29223 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0730.g29223 ⟨trivial, trivial, trivial⟩

theorem a29224 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0730.g29224 ⟨a29223, trivial⟩

theorem a29225 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 254 Block0730.g29225 ⟨a29224, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a29222, trivial⟩

theorem a29226 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0730.g29226 ⟨a29225, a29221, a29217, a29216, trivial, trivial, a29215, trivial⟩

theorem a29227 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0730.g29227 ⟨a29226, trivial, trivial⟩

theorem a29228 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0730.g29228 ⟨trivial, a29227, trivial⟩

theorem a29229 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0730.g29229 ⟨trivial, trivial, trivial⟩

theorem a29230 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0730.g29230 ⟨trivial, a29229, trivial, trivial⟩

theorem a29231 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0730.g29231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29232 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0730.g29232 ⟨a29231, trivial⟩

theorem a29233 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0730.g29233 ⟨trivial, a29232, trivial, trivial, trivial⟩

theorem a29234 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0730.g29234 ⟨trivial, trivial, trivial, a29233, trivial⟩

theorem a29235 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0730.g29235 ⟨trivial, trivial, trivial, trivial⟩

theorem a29236 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0730.g29236 ⟨trivial, a29235, trivial⟩

theorem a29237 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0730.g29237 ⟨trivial, a29236, trivial, trivial, trivial⟩

theorem a29238 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0730.g29238 ⟨trivial, trivial, trivial, trivial⟩

theorem a29239 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0730.g29239 ⟨trivial, a29238, trivial⟩

theorem a29240 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29240 ⟨trivial, a29239, trivial⟩

theorem a29241 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0731.g29241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29242 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0731.g29242 ⟨a29241, a29240, trivial, trivial⟩

theorem a29243 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29243 ⟨trivial, a29242, trivial⟩

theorem a29244 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 334 Block0731.g29244 ⟨trivial, a29243, trivial, a29237, a29234, trivial, trivial, trivial, a29230, trivial⟩

theorem a29245 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0731.g29245 ⟨a29244, a29228, a29213, a29205, trivial, trivial, a29189, trivial⟩

theorem a29246 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0731.g29246 ⟨a29245, trivial, trivial⟩

theorem a29247 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0731.g29247 ⟨trivial, trivial, trivial, trivial⟩

theorem a29248 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0731.g29248 ⟨trivial, trivial, a29247, trivial⟩

theorem a29249 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0731.g29249 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29250 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0731.g29250 ⟨a29249, trivial, trivial, trivial, trivial, trivial, a29248, trivial⟩

theorem a29251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0731.g29251 ⟨a29250, trivial, trivial, trivial⟩

theorem a29252 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0731.g29252 ⟨trivial, trivial, trivial, trivial⟩

theorem a29253 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29253 ⟨trivial, a29252, trivial⟩

theorem a29254 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29254 ⟨trivial, a29253, trivial⟩

theorem a29255 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0731.g29255 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29256 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0731.g29256 ⟨a29255, a29254, trivial, trivial⟩

theorem a29257 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29257 ⟨trivial, a29256, trivial⟩

theorem a29258 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0731.g29258 ⟨trivial, a29257, trivial, trivial⟩

theorem a29259 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0731.g29259 ⟨trivial, trivial, a29258, trivial⟩

theorem a29260 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0731.g29260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29261 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0731.g29261 ⟨a29260, trivial, trivial⟩

theorem a29262 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29262 ⟨trivial, a29261, trivial⟩

theorem a29263 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0731.g29263 ⟨trivial, a29262, trivial, trivial⟩

theorem a29264 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0731.g29264 ⟨trivial, trivial, trivial, trivial⟩

theorem a29265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0731.g29265 ⟨trivial, trivial, a29264, trivial⟩

theorem a29266 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0731.g29266 ⟨trivial, trivial, trivial, trivial⟩

theorem a29267 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0731.g29267 ⟨trivial, trivial, trivial, trivial⟩

theorem a29268 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29268 ⟨trivial, a29267, trivial⟩

theorem a29269 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29269 ⟨trivial, a29268, trivial⟩

theorem a29270 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0731.g29270 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29271 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0731.g29271 ⟨a29270, a29269, a29266, trivial, trivial, trivial, a29265, trivial⟩

theorem a29272 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0731.g29272 ⟨a29271, trivial, trivial⟩

theorem a29273 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29273 ⟨trivial, a29272, trivial⟩

theorem a29274 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0731.g29274 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29275 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0731.g29275 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29276 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0731.g29276 ⟨trivial, a29275, trivial⟩

theorem a29277 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0731.g29277 ⟨trivial, a29276, trivial, trivial⟩

theorem a29278 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0731.g29278 ⟨trivial, trivial, a29277, trivial⟩

theorem a29279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0731.g29279 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
