module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0404
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0405
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0406
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0407
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0100

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a16160 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0404.g16160 ⟨trivial, trivial, trivial⟩

theorem a16161 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0404.g16161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16162 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0404.g16162 ⟨a16161, a16160, trivial⟩

theorem a16163 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16163 ⟨trivial, a16162, trivial⟩

theorem a16164 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0404.g16164 ⟨trivial, trivial, trivial, trivial⟩

theorem a16165 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16165 ⟨trivial, a16164, trivial⟩

theorem a16166 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0404.g16166 ⟨trivial, a16165, trivial, trivial, trivial, trivial, trivial⟩

theorem a16167 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0404.g16167 ⟨a16166, a16163, trivial, a16159, trivial⟩

theorem a16168 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16168 ⟨trivial, a16167, trivial⟩

theorem a16169 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0404.g16169 ⟨trivial, trivial, trivial⟩

theorem a16170 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0404.g16170 ⟨trivial, a16169, trivial, trivial, trivial⟩

theorem a16171 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0404.g16171 ⟨trivial, trivial, trivial, trivial⟩

theorem a16172 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16172 ⟨trivial, a16171, trivial⟩

theorem a16173 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0404.g16173 ⟨trivial, a16172, trivial, trivial, trivial, trivial⟩

theorem a16174 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16174 ⟨trivial, a16173, trivial⟩

theorem a16175 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0404.g16175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16176 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0404.g16176 ⟨a16175, a16174, trivial, trivial, trivial, trivial, a16170, trivial⟩

theorem a16177 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0404.g16177 ⟨a16176, a16168, a16157, trivial, trivial, trivial, a16155, trivial⟩

theorem a16178 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0404.g16178 ⟨a16177, a16150, trivial, trivial, a16120, trivial⟩

theorem a16179 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0404.g16179 ⟨a16178, a16091, a16014, trivial⟩

theorem a16180 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0404.g16180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16181 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0404.g16181 ⟨a16180, trivial, trivial, trivial⟩

theorem a16182 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0404.g16182 ⟨a16181, trivial, trivial⟩

theorem a16183 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0404.g16183 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16184 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0404.g16184 ⟨a16183, trivial, trivial⟩

theorem a16185 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16185 ⟨trivial, a16184, trivial⟩

theorem a16186 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0404.g16186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16187 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0404.g16187 ⟨a16186, a16185, a16182, trivial⟩

theorem a16188 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16188 ⟨trivial, a16187, trivial⟩

theorem a16189 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0404.g16189 ⟨a16188, a16179, trivial⟩

theorem a16190 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0404.g16190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16191 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0404.g16191 ⟨a16190, trivial⟩

theorem a16192 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0404.g16192 ⟨a16191, trivial⟩

theorem a16193 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0404.g16193 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16194 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16194 ⟨trivial, a16193, trivial⟩

theorem a16195 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0404.g16195 ⟨trivial, trivial, trivial, trivial⟩

theorem a16196 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0404.g16196 ⟨trivial, a16195, trivial⟩

theorem a16197 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0404.g16197 ⟨trivial, a16196, trivial, trivial, trivial, trivial⟩

theorem a16198 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0404.g16198 ⟨a16197, a16194, trivial⟩

theorem a16199 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0404.g16199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16200 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0405.g16200 ⟨a16199, a16198, trivial⟩

theorem a16201 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16201 ⟨trivial, a16200, trivial⟩

theorem a16202 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0405.g16202 ⟨trivial, trivial, trivial, trivial⟩

theorem a16203 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0405.g16203 ⟨trivial, trivial, trivial, trivial⟩

theorem a16204 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16204 ⟨trivial, a16203, trivial⟩

theorem a16205 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0405.g16205 ⟨trivial, a16204, trivial, trivial, trivial, trivial, trivial, a16202, trivial⟩

theorem a16206 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0405.g16206 ⟨a16205, a16201, trivial, trivial, trivial⟩

theorem a16207 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0405.g16207 ⟨a16206, a16192, trivial⟩

theorem a16208 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0405.g16208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16209 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0405.g16209 ⟨a16208, trivial, trivial, trivial⟩

theorem a16210 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0405.g16210 ⟨a16209, trivial⟩

theorem a16211 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0405.g16211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16212 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0405.g16212 ⟨a16211, trivial, trivial⟩

theorem a16213 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0405.g16213 ⟨a16212, a16210, trivial⟩

theorem a16214 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0405.g16214 ⟨trivial, trivial, trivial⟩

theorem a16215 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16215 ⟨trivial, a16214, trivial⟩

theorem a16216 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0405.g16216 ⟨trivial, trivial, trivial⟩

theorem a16217 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16217 ⟨trivial, a16216, trivial⟩

theorem a16218 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16218 ⟨trivial, a16217, trivial⟩

theorem a16219 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0405.g16219 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16220 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0405.g16220 ⟨a16219, trivial, trivial⟩

theorem a16221 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16221 ⟨trivial, a16220, trivial⟩

theorem a16222 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16222 ⟨trivial, a16221, trivial⟩

theorem a16223 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0405.g16223 ⟨trivial, trivial, trivial, trivial⟩

theorem a16224 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16224 ⟨trivial, a16223, trivial⟩

theorem a16225 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0405.g16225 ⟨trivial, a16224, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16226 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0405.g16226 ⟨a16225, a16222, a16218, trivial, a16215, trivial⟩

theorem a16227 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0405.g16227 ⟨a16226, a16213, trivial⟩

theorem a16228 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16228 ⟨trivial, a16227, trivial⟩

theorem a16229 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0405.g16229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16230 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0405.g16230 ⟨a16229, trivial, trivial⟩

theorem a16231 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0405.g16231 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16232 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0405.g16232 ⟨trivial, trivial, trivial, trivial⟩

theorem a16233 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0405.g16233 ⟨trivial, trivial, trivial⟩

theorem a16234 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16234 ⟨trivial, a16233, trivial⟩

theorem a16235 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16235 ⟨trivial, a16234, trivial⟩

theorem a16236 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16236 ⟨trivial, a16235, trivial⟩

theorem a16237 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0405.g16237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16238 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0405.g16238 ⟨a16237, a16236, trivial, trivial⟩

theorem a16239 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0405.g16239 ⟨trivial, a16238, trivial⟩

theorem a16240 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0406.g16240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16241 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16241 ⟨trivial, a16240, trivial⟩

theorem a16242 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0406.g16242 ⟨trivial, a16241, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16243 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0406.g16243 ⟨a16242, a16239, a16232, a16231, trivial, a16230, trivial⟩

theorem a16244 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0406.g16244 ⟨a16243, a16228, a16207, trivial⟩

theorem a16245 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16245 ⟨trivial, trivial, trivial, trivial⟩

theorem a16246 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16246 ⟨trivial, a16245, trivial⟩

theorem a16247 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0406.g16247 ⟨a16246, trivial⟩

theorem a16248 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16248 ⟨trivial, trivial, trivial, trivial⟩

theorem a16249 : GoodAt (mkPar 11 4) tab11 [1, 1, 4, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0406.g16249 ⟨trivial, trivial, trivial⟩

theorem a16250 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0406.g16250 ⟨trivial, a16249, a16248, trivial⟩

theorem a16251 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0406.g16251 ⟨a16250, a16247, trivial⟩

theorem a16252 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16252 ⟨trivial, trivial, trivial, trivial⟩

theorem a16253 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0406.g16253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16254 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0406.g16254 ⟨a16253, a16252, trivial⟩

theorem a16255 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16255 ⟨trivial, a16254, trivial⟩

theorem a16256 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16256 ⟨trivial, trivial, trivial, trivial⟩

theorem a16257 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16257 ⟨trivial, a16256, trivial⟩

theorem a16258 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0406.g16258 ⟨trivial, a16257, trivial, trivial, trivial, trivial, trivial⟩

theorem a16259 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0406.g16259 ⟨a16258, a16255, trivial, trivial⟩

theorem a16260 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0406.g16260 ⟨a16259, trivial⟩

theorem a16261 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16261 ⟨trivial, trivial, trivial, trivial⟩

theorem a16262 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16262 ⟨trivial, trivial, trivial, trivial⟩

theorem a16263 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0406.g16263 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16264 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0406.g16264 ⟨a16263, a16262, trivial⟩

theorem a16265 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16265 ⟨trivial, trivial, trivial, trivial⟩

theorem a16266 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0406.g16266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16267 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0406.g16267 ⟨a16266, a16265, trivial⟩

theorem a16268 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16268 ⟨trivial, a16267, trivial⟩

theorem a16269 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0406.g16269 ⟨trivial, trivial, trivial⟩

theorem a16270 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16270 ⟨trivial, trivial, trivial, trivial⟩

theorem a16271 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16271 ⟨trivial, a16270, trivial⟩

theorem a16272 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0406.g16272 ⟨trivial, a16271, trivial, trivial, trivial, a16269, trivial⟩

theorem a16273 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0406.g16273 ⟨a16272, a16268, a16264, trivial⟩

theorem a16274 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16274 ⟨trivial, a16273, trivial⟩

theorem a16275 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0406.g16275 ⟨trivial, trivial, trivial, trivial⟩

theorem a16276 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0406.g16276 ⟨trivial, trivial, trivial⟩

theorem a16277 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16277 ⟨trivial, a16276, trivial⟩

theorem a16278 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0406.g16278 ⟨trivial, a16277, trivial, trivial, trivial⟩

theorem a16279 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0406.g16279 ⟨trivial, a16278, trivial⟩

theorem a16280 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0407.g16280 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16281 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0407.g16281 ⟨a16280, a16279, trivial, trivial, trivial, trivial, a16275, trivial⟩

theorem a16282 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0407.g16282 ⟨a16281, a16274, a16261, trivial, trivial⟩

theorem a16283 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0407.g16283 ⟨a16282, a16260, trivial⟩

theorem a16284 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0407.g16284 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16285 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0407.g16285 ⟨a16284, trivial, trivial⟩

theorem a16286 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0407.g16286 ⟨trivial, trivial, a16285, trivial⟩

theorem a16287 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0407.g16287 ⟨trivial, trivial, trivial⟩

theorem a16288 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16288 ⟨trivial, a16287, trivial⟩

theorem a16289 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16289 ⟨trivial, a16288, trivial⟩

theorem a16290 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0407.g16290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16291 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0407.g16291 ⟨a16290, a16289, trivial, trivial, trivial⟩

theorem a16292 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0407.g16292 ⟨a16291, trivial⟩

theorem a16293 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0407.g16293 ⟨trivial, trivial, trivial, trivial⟩

theorem a16294 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16294 ⟨trivial, a16293, trivial⟩

theorem a16295 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0407.g16295 ⟨trivial, a16294, trivial, trivial⟩

theorem a16296 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0407.g16296 ⟨trivial, trivial, trivial⟩

theorem a16297 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16297 ⟨trivial, a16296, trivial⟩

theorem a16298 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16298 ⟨trivial, a16297, trivial⟩

theorem a16299 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0407.g16299 ⟨trivial, trivial, trivial, trivial⟩

theorem a16300 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0407.g16300 ⟨trivial, trivial, a16299, trivial, trivial, trivial, trivial, trivial⟩

theorem a16301 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0407.g16301 ⟨a16300, a16298, a16295, trivial, trivial⟩

theorem a16302 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0407.g16302 ⟨a16301, a16292, trivial⟩

theorem a16303 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0407.g16303 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16304 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0407.g16304 ⟨a16303, trivial, trivial⟩

theorem a16305 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0407.g16305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16306 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0407.g16306 ⟨a16305, a16304, trivial⟩

theorem a16307 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0407.g16307 ⟨trivial, trivial, trivial⟩

theorem a16308 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16308 ⟨trivial, a16307, trivial⟩

theorem a16309 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0407.g16309 ⟨trivial, a16308, trivial, trivial⟩

theorem a16310 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16310 ⟨trivial, a16309, trivial⟩

theorem a16311 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0407.g16311 ⟨trivial, a16310, trivial, trivial⟩

theorem a16312 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0407.g16312 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16313 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0407.g16313 ⟨a16312, trivial, trivial⟩

theorem a16314 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0407.g16314 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16315 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0407.g16315 ⟨a16314, trivial, trivial⟩

theorem a16316 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16316 ⟨trivial, a16315, trivial⟩

theorem a16317 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0407.g16317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16318 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0407.g16318 ⟨a16317, a16316, a16313, trivial⟩

theorem a16319 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 5, 4, 2, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0407.g16319 ⟨trivial, a16318, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
