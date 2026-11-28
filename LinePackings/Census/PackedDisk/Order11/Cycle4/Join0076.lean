module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0304
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0305
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0306
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0307
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0075

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a12160 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12160 ⟨a12159, a12156, trivial⟩

theorem a12161 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12161 ⟨trivial, trivial, trivial, trivial⟩

theorem a12162 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12162 ⟨trivial, a12161, trivial⟩

theorem a12163 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0304.g12163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12164 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0304.g12164 ⟨a12163, trivial, trivial⟩

theorem a12165 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12165 ⟨trivial, a12164, trivial⟩

theorem a12166 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0304.g12166 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12167 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0304.g12167 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12168 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12168 ⟨a12167, a12166, trivial⟩

theorem a12169 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12169 ⟨trivial, trivial, trivial, trivial⟩

theorem a12170 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12170 ⟨trivial, a12169, trivial⟩

theorem a12171 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12171 ⟨trivial, trivial, trivial, trivial⟩

theorem a12172 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0304.g12172 ⟨trivial, trivial, trivial, trivial, trivial, a12171, trivial⟩

theorem a12173 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0304.g12173 ⟨a12172, a12170, trivial, trivial, trivial, a12168, trivial⟩

theorem a12174 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0304.g12174 ⟨a12173, a12165, a12162, trivial⟩

theorem a12175 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12175 ⟨trivial, a12174, trivial⟩

theorem a12176 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12176 ⟨trivial, trivial, trivial, trivial⟩

theorem a12177 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12177 ⟨trivial, a12176, trivial⟩

theorem a12178 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12178 ⟨trivial, a12177, trivial⟩

theorem a12179 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12179 ⟨a12178, a12175, trivial⟩

theorem a12180 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0304.g12180 ⟨trivial, trivial, trivial, trivial⟩

theorem a12181 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0304.g12181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12182 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0304.g12182 ⟨trivial, trivial, trivial, a12181, trivial⟩

theorem a12183 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12183 ⟨a12182, a12180, trivial⟩

theorem a12184 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0304.g12184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12185 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0304.g12185 ⟨a12184, trivial, trivial, trivial⟩

theorem a12186 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12186 ⟨a12185, a12183, trivial⟩

theorem a12187 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0304.g12187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12188 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0304.g12188 ⟨a12187, trivial, trivial, trivial⟩

theorem a12189 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0304.g12189 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12190 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12190 ⟨a12189, a12188, trivial⟩

theorem a12191 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0304.g12191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12192 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0304.g12192 ⟨trivial, trivial, a12191, trivial⟩

theorem a12193 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0304.g12193 ⟨trivial, trivial, trivial⟩

theorem a12194 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0304.g12194 ⟨trivial, a12193, trivial, trivial, trivial, trivial, a12192, trivial⟩

theorem a12195 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0304.g12195 ⟨a12194, trivial, trivial, trivial, a12190, trivial⟩

theorem a12196 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0304.g12196 ⟨a12195, a12186, trivial⟩

theorem a12197 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0304.g12197 ⟨trivial, a12196, trivial⟩

theorem a12198 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0304.g12198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12199 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0304.g12199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12200 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0305.g12200 ⟨a12199, trivial, a12198, trivial⟩

theorem a12201 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0305.g12201 ⟨a12200, trivial⟩

theorem a12202 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0305.g12202 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12203 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0305.g12203 ⟨a12202, trivial⟩

theorem a12204 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0305.g12204 ⟨trivial, trivial, trivial, trivial, trivial, a12203, trivial⟩

theorem a12205 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0305.g12205 ⟨a12204, trivial, a12201, trivial⟩

theorem a12206 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0305.g12206 ⟨trivial, trivial, trivial⟩

theorem a12207 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0305.g12207 ⟨trivial, trivial, trivial⟩

theorem a12208 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12208 ⟨trivial, a12207, trivial⟩

theorem a12209 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0305.g12209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12210 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0305.g12210 ⟨a12209, a12208, trivial, a12206, trivial⟩

theorem a12211 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12211 ⟨trivial, a12210, trivial⟩

theorem a12212 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12212 ⟨trivial, a12211, trivial⟩

theorem a12213 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12213 ⟨trivial, trivial, trivial, trivial⟩

theorem a12214 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12214 ⟨trivial, a12213, trivial⟩

theorem a12215 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0305.g12215 ⟨trivial, trivial, trivial⟩

theorem a12216 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12216 ⟨trivial, a12215, trivial⟩

theorem a12217 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0305.g12217 ⟨trivial, trivial, trivial⟩

theorem a12218 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0305.g12218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a12217, trivial⟩

theorem a12219 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0305.g12219 ⟨a12218, a12216, a12214, trivial⟩

theorem a12220 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12220 ⟨trivial, a12219, trivial⟩

theorem a12221 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0305.g12221 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12222 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 5, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0305.g12222 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12223 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0305.g12223 ⟨a12222, trivial⟩

theorem a12224 : GoodAt (mkPar 11 4) tab11 [3, 5, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12224 ⟨trivial, a12223, trivial⟩

theorem a12225 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0305.g12225 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12226 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12226 ⟨trivial, a12225, trivial⟩

theorem a12227 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block0305.g12227 ⟨trivial, a12226, a12224, trivial, trivial, a12221, trivial⟩

theorem a12228 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0305.g12228 ⟨a12227, a12220, a12212, trivial, trivial, a12205, trivial⟩

theorem a12229 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0305.g12229 ⟨a12228, a12197, a12179, trivial, trivial, trivial⟩

theorem a12230 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0305.g12230 ⟨a12229, a12160, trivial, trivial⟩

theorem a12231 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0305.g12231 ⟨trivial, trivial, trivial⟩

theorem a12232 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0305.g12232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12233 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0305.g12233 ⟨trivial, a12232, trivial⟩

theorem a12234 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0305.g12234 ⟨a12233, trivial⟩

theorem a12235 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12235 ⟨trivial, trivial, trivial, trivial⟩

theorem a12236 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0305.g12236 ⟨a12235, trivial⟩

theorem a12237 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0305.g12237 ⟨trivial, trivial, trivial, trivial, trivial, a12236, trivial⟩

theorem a12238 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0305.g12238 ⟨a12237, a12234, trivial⟩

theorem a12239 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0305.g12239 ⟨trivial, trivial, trivial, trivial⟩

theorem a12240 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12240 ⟨trivial, a12239, trivial⟩

theorem a12241 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0306.g12241 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12242 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12242 ⟨trivial, a12241, trivial⟩

theorem a12243 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0306.g12243 ⟨a12242, trivial⟩

theorem a12244 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12244 ⟨trivial, trivial, trivial, trivial⟩

theorem a12245 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0306.g12245 ⟨a12244, trivial⟩

theorem a12246 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0306.g12246 ⟨trivial, trivial, trivial, trivial, trivial, a12245, trivial⟩

theorem a12247 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0306.g12247 ⟨a12246, trivial, a12243, trivial⟩

theorem a12248 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12248 ⟨trivial, a12247, trivial⟩

theorem a12249 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12249 ⟨trivial, trivial, trivial, trivial⟩

theorem a12250 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12250 ⟨trivial, trivial, trivial, trivial⟩

theorem a12251 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0306.g12251 ⟨a12250, trivial⟩

theorem a12252 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0306.g12252 ⟨trivial, trivial, trivial, a12251, trivial⟩

theorem a12253 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12253 ⟨trivial, a12252, trivial⟩

theorem a12254 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0306.g12254 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12255 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0306.g12255 ⟨a12254, a12253, trivial, trivial, trivial, trivial, a12249, trivial⟩

theorem a12256 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0306.g12256 ⟨a12255, a12248, trivial, a12240, trivial, trivial, a12238, trivial⟩

theorem a12257 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0306.g12257 ⟨a12256, a12231, trivial, trivial⟩

theorem a12258 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0306.g12258 ⟨trivial, trivial, trivial⟩

theorem a12259 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12259 ⟨trivial, trivial, trivial, trivial⟩

theorem a12260 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12260 ⟨trivial, a12259, trivial⟩

theorem a12261 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0306.g12261 ⟨trivial, trivial, trivial, trivial⟩

theorem a12262 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0306.g12262 ⟨trivial, trivial, trivial, trivial, trivial, a12261, trivial⟩

theorem a12263 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0306.g12263 ⟨a12262, trivial, trivial, trivial, trivial, a12260, trivial⟩

theorem a12264 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0306.g12264 ⟨a12263, a12258, trivial⟩

theorem a12265 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12265 ⟨trivial, a12264, trivial⟩

theorem a12266 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0306.g12266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12267 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0306.g12267 ⟨a12266, trivial, trivial⟩

theorem a12268 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0306.g12268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12269 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0306.g12269 ⟨a12268, trivial, trivial, trivial⟩

theorem a12270 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12270 ⟨trivial, a12269, trivial⟩

theorem a12271 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0306.g12271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12272 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0306.g12272 ⟨a12271, a12270, trivial, trivial, trivial, a12267, trivial⟩

theorem a12273 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0306.g12273 ⟨a12272, a12265, trivial, trivial⟩

theorem a12274 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12274 ⟨trivial, a12273, trivial⟩

theorem a12275 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0306.g12275 ⟨trivial, trivial, trivial⟩

theorem a12276 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0306.g12276 ⟨a12275, a12274, trivial⟩

theorem a12277 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0306.g12277 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12278 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0306.g12278 ⟨a12277, trivial, trivial⟩

theorem a12279 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0306.g12279 ⟨trivial, a12278, trivial⟩

theorem a12280 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0307.g12280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12281 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0307.g12281 ⟨a12280, trivial, trivial, trivial⟩

theorem a12282 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0307.g12282 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12283 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0307.g12283 ⟨a12282, a12281, trivial⟩

theorem a12284 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0307.g12284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12285 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0307.g12285 ⟨trivial, trivial, a12284, trivial⟩

theorem a12286 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0307.g12286 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a12285, trivial⟩

theorem a12287 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0307.g12287 ⟨a12286, trivial, trivial, trivial, a12283, trivial⟩

theorem a12288 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0307.g12288 ⟨a12287, a12279, trivial⟩

theorem a12289 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12289 ⟨trivial, a12288, trivial⟩

theorem a12290 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0307.g12290 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12291 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12291 ⟨trivial, a12290, trivial⟩

theorem a12292 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12292 ⟨trivial, a12291, trivial⟩

theorem a12293 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0307.g12293 ⟨trivial, trivial, trivial, trivial⟩

theorem a12294 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12294 ⟨trivial, a12293, trivial⟩

theorem a12295 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0307.g12295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a12294, trivial⟩

theorem a12296 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0307.g12296 ⟨a12295, a12292, trivial⟩

theorem a12297 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0307.g12297 ⟨trivial, trivial, trivial, trivial⟩

theorem a12298 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12298 ⟨trivial, a12297, trivial⟩

theorem a12299 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0307.g12299 ⟨trivial, a12298, trivial, trivial⟩

theorem a12300 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0307.g12300 ⟨trivial, trivial, trivial⟩

theorem a12301 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12301 ⟨trivial, a12300, trivial⟩

theorem a12302 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0307.g12302 ⟨trivial, trivial, trivial⟩

theorem a12303 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12303 ⟨trivial, a12302, trivial⟩

theorem a12304 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0307.g12304 ⟨trivial, trivial, trivial, trivial⟩

theorem a12305 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12305 ⟨trivial, a12304, trivial⟩

theorem a12306 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0307.g12306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a12305, trivial⟩

theorem a12307 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0307.g12307 ⟨a12306, a12303, a12301, trivial⟩

theorem a12308 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12308 ⟨trivial, a12307, trivial⟩

theorem a12309 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0307.g12309 ⟨trivial, trivial, trivial, trivial⟩

theorem a12310 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0307.g12310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12311 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12311 ⟨trivial, a12310, trivial⟩

theorem a12312 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0307.g12312 ⟨trivial, a12311, trivial, trivial, trivial, trivial, trivial, a12309, trivial⟩

theorem a12313 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0307.g12313 ⟨a12312, a12308, trivial, a12299, trivial, trivial, a12296, trivial⟩

theorem a12314 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0307.g12314 ⟨a12313, a12289, trivial, trivial, trivial⟩

theorem a12315 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0307.g12315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12316 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12316 ⟨trivial, a12315, trivial⟩

theorem a12317 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0307.g12317 ⟨a12316, a12314, trivial⟩

theorem a12318 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0307.g12318 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12319 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0307.g12319 ⟨trivial, a12318, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
