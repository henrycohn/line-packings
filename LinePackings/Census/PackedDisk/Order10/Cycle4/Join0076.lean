module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0304
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0305
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0306
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0307
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0072
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0074
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0075

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a12160 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12160 ⟨trivial, a12159, trivial⟩

theorem a12161 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12161 ⟨trivial, trivial, trivial, trivial⟩

theorem a12162 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12162 ⟨trivial, a12161, trivial⟩

theorem a12163 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0304.g12163 ⟨trivial, a12162, trivial, trivial, trivial, trivial⟩

theorem a12164 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0304.g12164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12165 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12165 ⟨trivial, a12164, trivial⟩

theorem a12166 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0304.g12166 ⟨trivial, a12165, trivial, trivial, trivial, trivial⟩

theorem a12167 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12167 ⟨trivial, a12166, trivial⟩

theorem a12168 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0304.g12168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12169 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0304.g12169 ⟨a12168, a12167, trivial, trivial, trivial, trivial, a12163, trivial⟩

theorem a12170 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0304.g12170 ⟨a12169, a12160, a12147, trivial, trivial, a12145, trivial⟩

theorem a12171 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0304.g12171 ⟨a12170, a12133, a12086, trivial⟩

theorem a12172 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12172 ⟨trivial, trivial, trivial, trivial⟩

theorem a12173 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12173 ⟨trivial, trivial, trivial, trivial⟩

theorem a12174 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12174 ⟨trivial, a12173, trivial⟩

theorem a12175 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0304.g12175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12176 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0304.g12176 ⟨a12175, a12174, a12172, trivial⟩

theorem a12177 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12177 ⟨trivial, a12176, trivial⟩

theorem a12178 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12178 ⟨a12177, a12171, trivial⟩

theorem a12179 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12179 ⟨trivial, trivial, trivial, trivial⟩

theorem a12180 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0304.g12180 ⟨a12179, trivial⟩

theorem a12181 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0304.g12181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12182 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0304.g12182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12183 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0304.g12183 ⟨a12182, trivial, a12181, trivial⟩

theorem a12184 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0304.g12184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12185 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12185 ⟨a12184, a12183, trivial⟩

theorem a12186 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12186 ⟨trivial, a12185, trivial⟩

theorem a12187 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0304.g12187 ⟨trivial, trivial, trivial⟩

theorem a12188 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12188 ⟨trivial, trivial, trivial, trivial⟩

theorem a12189 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12189 ⟨trivial, a12188, trivial⟩

theorem a12190 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0304.g12190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12191 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0304.g12191 ⟨a12190, a12189, trivial, trivial, trivial, a12187, trivial⟩

theorem a12192 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0304.g12192 ⟨a12191, a12186, a12180, trivial⟩

theorem a12193 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0304.g12193 ⟨trivial, trivial, trivial⟩

theorem a12194 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0304.g12194 ⟨trivial, trivial, a12193, trivial⟩

theorem a12195 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0304.g12195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12196 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0304.g12196 ⟨a12195, trivial, trivial⟩

theorem a12197 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12197 ⟨trivial, a12196, trivial⟩

theorem a12198 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12198 ⟨trivial, trivial, trivial, trivial⟩

theorem a12199 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12199 ⟨trivial, a12198, trivial⟩

theorem a12200 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12200 ⟨trivial, a12199, trivial⟩

theorem a12201 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12201 ⟨trivial, trivial, trivial, trivial⟩

theorem a12202 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0305.g12202 ⟨trivial, trivial, a12201, trivial⟩

theorem a12203 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12203 ⟨trivial, trivial, trivial, trivial⟩

theorem a12204 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0305.g12204 ⟨trivial, trivial, trivial⟩

theorem a12205 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0305.g12205 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12206 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0305.g12206 ⟨a12205, a12204, a12203, trivial, trivial, trivial, a12202, trivial⟩

theorem a12207 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0305.g12207 ⟨a12206, a12200, a12197, trivial⟩

theorem a12208 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12208 ⟨trivial, a12207, trivial⟩

theorem a12209 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0305.g12209 ⟨trivial, trivial, trivial⟩

theorem a12210 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12210 ⟨trivial, a12209, trivial⟩

theorem a12211 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0305.g12211 ⟨trivial, a12210, trivial, trivial, trivial⟩

theorem a12212 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12212 ⟨trivial, trivial, trivial, trivial⟩

theorem a12213 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12213 ⟨trivial, a12212, trivial⟩

theorem a12214 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0305.g12214 ⟨trivial, a12213, trivial, trivial, trivial⟩

theorem a12215 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12215 ⟨trivial, a12214, trivial⟩

theorem a12216 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0305.g12216 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12217 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0305.g12217 ⟨a12216, a12215, trivial, trivial, trivial, trivial, trivial, a12211, trivial⟩

theorem a12218 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0305.g12218 ⟨a12217, a12208, a12194, a12192, trivial⟩

theorem a12219 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12219 ⟨trivial, trivial, trivial, trivial⟩

theorem a12220 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12220 ⟨trivial, a12219, trivial⟩

theorem a12221 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0305.g12221 ⟨trivial, trivial, a12220, trivial⟩

theorem a12222 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12222 ⟨trivial, trivial, trivial, trivial⟩

theorem a12223 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0305.g12223 ⟨a12222, trivial⟩

theorem a12224 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12224 ⟨trivial, a12223, trivial⟩

theorem a12225 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0305.g12225 ⟨trivial, a12224, a12221, trivial⟩

theorem a12226 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0305.g12226 ⟨trivial, trivial, trivial⟩

theorem a12227 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0305.g12227 ⟨trivial, a12226, trivial, trivial⟩

theorem a12228 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12228 ⟨trivial, trivial, trivial, trivial⟩

theorem a12229 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12229 ⟨trivial, a12228, trivial⟩

theorem a12230 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0305.g12230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12231 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0305.g12231 ⟨a12230, a12229, a12227, trivial⟩

theorem a12232 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0305.g12232 ⟨trivial, trivial, a12231, trivial⟩

theorem a12233 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0305.g12233 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12234 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0305.g12234 ⟨a12233, trivial⟩

theorem a12235 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12235 ⟨trivial, trivial, trivial, trivial⟩

theorem a12236 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0305.g12236 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12237 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0305.g12237 ⟨trivial, trivial, a12236, trivial⟩

theorem a12238 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0305.g12238 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12239 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0305.g12239 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a12238, trivial⟩

theorem a12240 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0306.g12240 ⟨a12239, a12237, trivial⟩

theorem a12241 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12241 ⟨trivial, a12240, trivial⟩

theorem a12242 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0306.g12242 ⟨trivial, trivial, trivial⟩

theorem a12243 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12243 ⟨trivial, trivial, trivial, trivial⟩

theorem a12244 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12244 ⟨trivial, a12243, trivial⟩

theorem a12245 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0306.g12245 ⟨trivial, a12244, trivial, trivial, trivial, a12242, trivial⟩

theorem a12246 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0306.g12246 ⟨a12245, a12241, a12235, a12234, trivial⟩

theorem a12247 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12247 ⟨trivial, trivial, trivial, trivial⟩

theorem a12248 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0306.g12248 ⟨trivial, trivial, a12247, trivial⟩

theorem a12249 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0306.g12249 ⟨trivial, trivial, trivial⟩

theorem a12250 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0306.g12250 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12251 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0306.g12251 ⟨a12250, a12249, trivial⟩

theorem a12252 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0306.g12252 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12253 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0306.g12253 ⟨a12252, trivial, trivial⟩

theorem a12254 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12254 ⟨trivial, a12253, trivial⟩

theorem a12255 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0306.g12255 ⟨trivial, a12254, trivial, trivial⟩

theorem a12256 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12256 ⟨trivial, trivial, trivial, trivial⟩

theorem a12257 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0306.g12257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12258 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0306.g12258 ⟨a12257, a12256, trivial⟩

theorem a12259 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12259 ⟨trivial, a12258, trivial⟩

theorem a12260 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12260 ⟨trivial, trivial, trivial, trivial⟩

theorem a12261 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12261 ⟨trivial, trivial, trivial, trivial⟩

theorem a12262 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12262 ⟨trivial, a12261, trivial⟩

theorem a12263 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0306.g12263 ⟨trivial, a12262, trivial, trivial⟩

theorem a12264 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12264 ⟨trivial, trivial, trivial, trivial⟩

theorem a12265 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12265 ⟨trivial, a12264, trivial⟩

theorem a12266 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0306.g12266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12267 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0306.g12267 ⟨a12266, a12265, a12263, trivial, trivial, trivial, a12260, trivial⟩

theorem a12268 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0306.g12268 ⟨a12267, a12259, a12255, a12251, trivial⟩

theorem a12269 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12269 ⟨trivial, a12268, trivial⟩

theorem a12270 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0306.g12270 ⟨trivial, trivial, trivial⟩

theorem a12271 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0306.g12271 ⟨trivial, a12270, trivial, trivial, trivial, trivial⟩

theorem a12272 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12272 ⟨trivial, trivial, trivial, trivial⟩

theorem a12273 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12273 ⟨trivial, a12272, trivial⟩

theorem a12274 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0306.g12274 ⟨trivial, a12273, trivial, trivial, trivial, trivial⟩

theorem a12275 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12275 ⟨trivial, a12274, trivial⟩

theorem a12276 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0306.g12276 ⟨trivial, a12275, trivial, trivial, trivial, trivial, a12271, trivial⟩

theorem a12277 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0306.g12277 ⟨a12276, a12269, a12248, a12246, trivial⟩

theorem a12278 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0306.g12278 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12279 : GoodAt (mkPar 10 4) tab10 [1, 5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12279 ⟨trivial, a12278, trivial⟩

theorem a12280 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0307.g12280 ⟨a12279, a12277, trivial⟩

theorem a12281 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0307.g12281 ⟨trivial, trivial, trivial⟩

theorem a12282 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12282 ⟨trivial, a12281, trivial⟩

theorem a12283 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0307.g12283 ⟨trivial, a12282, trivial, trivial, trivial⟩

theorem a12284 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0307.g12284 ⟨trivial, trivial, trivial⟩

theorem a12285 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0307.g12285 ⟨trivial, a12284, trivial, trivial, trivial⟩

theorem a12286 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12286 ⟨trivial, a12285, trivial⟩

theorem a12287 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0307.g12287 ⟨trivial, a12286, trivial, trivial, a12283, trivial⟩

theorem a12288 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0307.g12288 ⟨trivial, trivial, trivial, trivial⟩

theorem a12289 : GoodAt (mkPar 10 4) tab10 [0, 3, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0307.g12289 ⟨trivial, trivial, a12288, trivial⟩

theorem a12290 : GoodAt (mkPar 10 4) tab10 [3, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0307.g12290 ⟨trivial, trivial, a12289, trivial⟩

theorem a12291 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0307.g12291 ⟨trivial, trivial, trivial⟩

theorem a12292 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0307.g12292 ⟨trivial, a12291, trivial, trivial, trivial⟩

theorem a12293 : GoodAt (mkPar 10 4) tab10 [4, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0307.g12293 ⟨trivial, trivial, a12292, trivial⟩

theorem a12294 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0307.g12294 ⟨trivial, trivial, trivial, trivial⟩

theorem a12295 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12295 ⟨trivial, a12294, trivial⟩

theorem a12296 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0307.g12296 ⟨trivial, a12295, trivial, trivial, trivial, trivial⟩

theorem a12297 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0307.g12297 ⟨trivial, trivial, trivial, trivial⟩

theorem a12298 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0307.g12298 ⟨trivial, trivial, trivial⟩

theorem a12299 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0307.g12299 ⟨trivial, a12298, trivial, trivial⟩

theorem a12300 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0307.g12300 ⟨trivial, trivial, trivial, trivial⟩

theorem a12301 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12301 ⟨trivial, a12300, trivial⟩

theorem a12302 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 18 Block0307.g12302 ⟨trivial, a12301, a12299, trivial, a12297, trivial⟩

theorem a12303 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12303 ⟨trivial, a12302, trivial⟩

theorem a12304 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0307.g12304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12305 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0307.g12305 ⟨a12304, a12303, trivial, trivial, a12296, trivial⟩

theorem a12306 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12306 ⟨trivial, a12305, trivial⟩

theorem a12307 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0307.g12307 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12308 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0307.g12308 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12309 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0307.g12309 ⟨a12308, trivial⟩

theorem a12310 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0307.g12310 ⟨a12309, trivial, trivial, trivial, trivial, trivial⟩

theorem a12311 : GoodAt (mkPar 10 4) tab10 [5, 6, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0307.g12311 ⟨a12310, trivial⟩

theorem a12312 : GoodAt (mkPar 10 4) tab10 [6, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0307.g12312 ⟨a12311, trivial, trivial, trivial, trivial, a12307, trivial⟩

theorem a12313 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0307.g12313 ⟨a12312, a12306, a12293, a12290, trivial, trivial, a12287, trivial⟩

theorem a12314 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0307.g12314 ⟨a12313, a12280, a12232, a12225, trivial, trivial, a12218, trivial⟩

theorem a12315 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0307.g12315 ⟨a12314, a12178, a12030, trivial, trivial, a12023, trivial⟩

theorem a12316 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0307.g12316 ⟨a12315, a11894, a11626, trivial⟩

theorem a12317 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0307.g12317 ⟨trivial, trivial, trivial⟩

theorem a12318 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12318 ⟨trivial, a12317, trivial⟩

theorem a12319 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0307.g12319 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
