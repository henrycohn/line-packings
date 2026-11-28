module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0728
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0729
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0730
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0731
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0179
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0181

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a29120 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 6, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0728.g29120 ⟨trivial, trivial, trivial, trivial⟩

theorem a29121 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29121 ⟨a29120, trivial⟩

theorem a29122 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0728.g29122 ⟨a29121, trivial, trivial, trivial, trivial, trivial⟩

theorem a29123 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29123 ⟨a29122, trivial⟩

theorem a29124 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0728.g29124 ⟨a29123, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29125 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0728.g29125 ⟨a29124, a29119, a29104, a29100, trivial, trivial, a29095, trivial⟩

theorem a29126 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0728.g29126 ⟨a29125, a29084, a29021, a29003, trivial, trivial, a28997, trivial⟩

theorem a29127 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0728.g29127 ⟨a29126, a28964, a28753, a28725, trivial, trivial⟩

theorem a29128 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0728.g29128 ⟨a29127, a28715, a28702, trivial⟩

theorem a29129 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0728.g29129 ⟨trivial, trivial, trivial⟩

theorem a29130 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0728.g29130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29131 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0728.g29131 ⟨a29130, trivial, trivial, trivial, trivial⟩

theorem a29132 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0728.g29132 ⟨trivial, a29131, trivial⟩

theorem a29133 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0728.g29133 ⟨trivial, a29132, trivial, trivial, trivial⟩

theorem a29134 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29134 ⟨a29133, trivial⟩

theorem a29135 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0728.g29135 ⟨trivial, a29134, trivial⟩

theorem a29136 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0728.g29136 ⟨trivial, trivial, trivial⟩

theorem a29137 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29137 ⟨a29136, trivial⟩

theorem a29138 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0728.g29138 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29139 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29139 ⟨a29138, trivial⟩

theorem a29140 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0728.g29140 ⟨trivial, a29139, trivial, trivial, trivial⟩

theorem a29141 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0728.g29141 ⟨a29140, a29137, a29135, a29129, trivial⟩

theorem a29142 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29142 ⟨a29141, trivial⟩

theorem a29143 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29143 ⟨a29142, trivial⟩

theorem a29144 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0728.g29144 ⟨trivial, trivial, trivial⟩

theorem a29145 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0728.g29145 ⟨trivial, trivial, a29144, trivial⟩

theorem a29146 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0728.g29146 ⟨trivial, trivial, trivial, trivial⟩

theorem a29147 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0728.g29147 ⟨trivial, a29146, trivial⟩

theorem a29148 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0728.g29148 ⟨trivial, a29147, trivial⟩

theorem a29149 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0728.g29149 ⟨trivial, trivial, trivial⟩

theorem a29150 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0728.g29150 ⟨trivial, a29149, trivial⟩

theorem a29151 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0728.g29151 ⟨trivial, a29150, trivial, trivial⟩

theorem a29152 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29152 ⟨a29151, trivial⟩

theorem a29153 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0728.g29153 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29154 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29154 ⟨a29153, trivial⟩

theorem a29155 : GoodAt (mkPar 11 4) tab11 [2, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0728.g29155 ⟨trivial, a29154, trivial⟩

theorem a29156 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0728.g29156 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29157 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0728.g29157 ⟨a29156, trivial⟩

theorem a29158 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 19 Block0728.g29158 ⟨trivial, a29157, a29155, trivial, trivial, trivial⟩

theorem a29159 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0728.g29159 ⟨a29158, a29152, a29148, trivial, a29145, trivial⟩

theorem a29160 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0729.g29160 ⟨a29159, trivial, trivial⟩

theorem a29161 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0729.g29161 ⟨a29160, a29143, trivial⟩

theorem a29162 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0729.g29162 ⟨trivial, trivial, trivial⟩

theorem a29163 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0729.g29163 ⟨a29162, trivial⟩

theorem a29164 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0729.g29164 ⟨trivial, trivial, trivial⟩

theorem a29165 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0729.g29165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29166 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0729.g29166 ⟨a29165, a29164, trivial, trivial⟩

theorem a29167 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0729.g29167 ⟨a29166, a29163, trivial⟩

theorem a29168 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0729.g29168 ⟨trivial, trivial, trivial⟩

theorem a29169 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0729.g29169 ⟨trivial, trivial, trivial, trivial⟩

theorem a29170 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29170 ⟨trivial, a29169, trivial⟩

theorem a29171 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0729.g29171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29172 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0729.g29172 ⟨a29171, a29170, trivial, a29168, trivial⟩

theorem a29173 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0729.g29173 ⟨a29172, a29167, trivial⟩

theorem a29174 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0729.g29174 ⟨trivial, trivial, trivial, trivial⟩

theorem a29175 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0729.g29175 ⟨a29174, trivial, trivial⟩

theorem a29176 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29176 ⟨trivial, a29175, trivial⟩

theorem a29177 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29177 ⟨trivial, a29176, trivial⟩

theorem a29178 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29178 ⟨trivial, a29177, trivial⟩

theorem a29179 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0729.g29179 ⟨trivial, trivial, trivial, trivial⟩

theorem a29180 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0729.g29180 ⟨a29179, trivial, trivial⟩

theorem a29181 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0729.g29181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29182 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0729.g29182 ⟨a29181, a29180, trivial⟩

theorem a29183 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0729.g29183 ⟨a29182, trivial⟩

theorem a29184 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0729.g29184 ⟨trivial, trivial, trivial⟩

theorem a29185 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29185 ⟨trivial, a29184, trivial⟩

theorem a29186 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0729.g29186 ⟨trivial, a29185, trivial, trivial⟩

theorem a29187 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0729.g29187 ⟨trivial, trivial, trivial, trivial⟩

theorem a29188 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29188 ⟨trivial, a29187, trivial⟩

theorem a29189 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29189 ⟨trivial, a29188, trivial⟩

theorem a29190 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0729.g29190 ⟨trivial, trivial, trivial⟩

theorem a29191 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0729.g29191 ⟨trivial, trivial, trivial⟩

theorem a29192 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29192 ⟨trivial, a29191, trivial⟩

theorem a29193 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0729.g29193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29194 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0729.g29194 ⟨a29193, a29192, a29190, trivial⟩

theorem a29195 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0729.g29195 ⟨a29194, trivial⟩

theorem a29196 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0729.g29196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29197 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29197 ⟨trivial, a29196, trivial⟩

theorem a29198 : GoodAt (mkPar 11 4) tab11 [4, 6, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0729.g29198 ⟨trivial, a29197, trivial⟩

theorem a29199 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0729.g29199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29200 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0730.g29200 ⟨a29199, trivial⟩

theorem a29201 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 79 Block0730.g29201 ⟨trivial, a29200, a29198, trivial, trivial, trivial, trivial, trivial⟩

theorem a29202 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0730.g29202 ⟨a29201, a29195, a29189, trivial, trivial, trivial, a29186, trivial⟩

theorem a29203 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0730.g29203 ⟨a29202, a29183, a29178, trivial, a29173, trivial⟩

theorem a29204 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0730.g29204 ⟨a29203, a29161, trivial⟩

theorem a29205 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0730.g29205 ⟨trivial, trivial, trivial⟩

theorem a29206 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0730.g29206 ⟨a29205, trivial⟩

theorem a29207 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0730.g29207 ⟨trivial, trivial, trivial, trivial⟩

theorem a29208 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0730.g29208 ⟨a29207, a29206, trivial⟩

theorem a29209 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0730.g29209 ⟨trivial, trivial, trivial⟩

theorem a29210 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0730.g29210 ⟨trivial, a29209, trivial⟩

theorem a29211 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0730.g29211 ⟨trivial, a29210, trivial⟩

theorem a29212 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0730.g29212 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29213 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0730.g29213 ⟨a29212, a29211, a29208, trivial⟩

theorem a29214 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0730.g29214 ⟨trivial, a29213, trivial⟩

theorem a29215 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0730.g29215 ⟨a29214, trivial⟩

theorem a29216 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0730.g29216 ⟨trivial, trivial, trivial⟩

theorem a29217 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0730.g29217 ⟨a29216, trivial⟩

theorem a29218 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0730.g29218 ⟨trivial, trivial, trivial, trivial⟩

theorem a29219 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0730.g29219 ⟨a29218, a29217, trivial⟩

theorem a29220 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0730.g29220 ⟨trivial, trivial, trivial⟩

theorem a29221 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0730.g29221 ⟨a29220, trivial⟩

theorem a29222 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0730.g29222 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29223 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0730.g29223 ⟨a29222, a29221, a29219, trivial⟩

theorem a29224 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0730.g29224 ⟨trivial, trivial, trivial⟩

theorem a29225 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0730.g29225 ⟨a29224, trivial⟩

theorem a29226 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0730.g29226 ⟨trivial, trivial, trivial, trivial⟩

theorem a29227 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0730.g29227 ⟨a29226, a29225, trivial⟩

theorem a29228 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0730.g29228 ⟨trivial, trivial, trivial⟩

theorem a29229 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0730.g29229 ⟨a29228, trivial⟩

theorem a29230 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0730.g29230 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29231 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0730.g29231 ⟨a29230, a29229, a29227, trivial⟩

theorem a29232 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0730.g29232 ⟨trivial, a29231, trivial⟩

theorem a29233 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0730.g29233 ⟨trivial, a29232, a29223, trivial⟩

theorem a29234 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0730.g29234 ⟨a29233, a29215, a29204, trivial⟩

theorem a29235 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0730.g29235 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29236 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0730.g29236 ⟨a29235, trivial, trivial, trivial⟩

theorem a29237 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0730.g29237 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29238 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0730.g29238 ⟨a29237, trivial, a29236, trivial⟩

theorem a29239 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0730.g29239 ⟨trivial, trivial, a29238, trivial⟩

theorem a29240 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0731.g29240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29241 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0731.g29241 ⟨a29240, a29239, trivial⟩

theorem a29242 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0731.g29242 ⟨trivial, trivial, trivial, trivial⟩

theorem a29243 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0731.g29243 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29244 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0731.g29244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29245 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0731.g29245 ⟨a29244, trivial, a29243, trivial⟩

theorem a29246 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0731.g29246 ⟨trivial, a29245, trivial⟩

theorem a29247 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0731.g29247 ⟨trivial, trivial, trivial, trivial⟩

theorem a29248 : GoodAt (mkPar 11 4) tab11 [4, 4, 3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0731.g29248 ⟨trivial, trivial, trivial⟩

theorem a29249 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0731.g29249 ⟨trivial, a29248, trivial, trivial, trivial, a29247, trivial⟩

theorem a29250 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0731.g29250 ⟨a29249, a29246, trivial, trivial, trivial, trivial⟩

theorem a29251 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0731.g29251 ⟨a29250, trivial, a29242, trivial, trivial⟩

theorem a29252 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0731.g29252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29253 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0731.g29253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29254 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0731.g29254 ⟨trivial, a29253, trivial⟩

theorem a29255 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0731.g29255 ⟨trivial, trivial, trivial, trivial⟩

theorem a29256 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0731.g29256 ⟨trivial, a29255, trivial⟩

theorem a29257 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0731.g29257 ⟨trivial, a29256, trivial, trivial, trivial, trivial, a29254, trivial⟩

theorem a29258 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0731.g29258 ⟨a29257, trivial, a29252, trivial, trivial⟩

theorem a29259 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0731.g29259 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29260 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0731.g29260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29261 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0731.g29261 ⟨a29260, a29259, trivial⟩

theorem a29262 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0731.g29262 ⟨trivial, a29261, trivial⟩

theorem a29263 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0731.g29263 ⟨trivial, trivial, trivial⟩

theorem a29264 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0731.g29264 ⟨trivial, trivial, trivial⟩

theorem a29265 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0731.g29265 ⟨trivial, a29264, trivial, trivial, trivial, trivial, a29263, trivial⟩

theorem a29266 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0731.g29266 ⟨a29265, a29262, trivial, trivial, trivial, trivial⟩

theorem a29267 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0731.g29267 ⟨trivial, a29266, trivial⟩

theorem a29268 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0731.g29268 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29269 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0731.g29269 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29270 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0731.g29270 ⟨trivial, a29269, trivial⟩

theorem a29271 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0731.g29271 ⟨trivial, a29270, trivial, trivial, trivial, trivial, a29268, trivial⟩

theorem a29272 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0731.g29272 ⟨a29271, a29267, trivial, trivial, trivial, a29258, trivial⟩

theorem a29273 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0731.g29273 ⟨a29272, a29251, trivial⟩

theorem a29274 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0731.g29274 ⟨trivial, trivial, trivial⟩

theorem a29275 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0731.g29275 ⟨a29274, trivial⟩

theorem a29276 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0731.g29276 ⟨a29275, a29273, trivial⟩

theorem a29277 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0731.g29277 ⟨trivial, trivial, trivial⟩

theorem a29278 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0731.g29278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29279 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0731.g29279 ⟨a29278, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
