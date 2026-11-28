module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1404
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1405
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1406
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1407
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0252
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0277
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0297
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0298
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0317
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0327
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0328
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0338
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0341
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0342
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0347
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0348
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0350

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a56160 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1404.g56160 ⟨trivial, a56159, trivial, trivial⟩

theorem a56161 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1404.g56161 ⟨trivial, trivial, trivial, trivial⟩

theorem a56162 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1404.g56162 ⟨trivial, trivial, a56161, trivial⟩

theorem a56163 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1404.g56163 ⟨trivial, trivial, a56162, trivial, trivial⟩

theorem a56164 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1404.g56164 ⟨trivial, trivial, trivial, trivial⟩

theorem a56165 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1404.g56165 ⟨trivial, trivial, trivial, trivial⟩

theorem a56166 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1404.g56166 ⟨trivial, a56165, a56164, trivial⟩

theorem a56167 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1404.g56167 ⟨trivial, trivial, trivial, trivial⟩

theorem a56168 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1404.g56168 ⟨trivial, trivial, trivial, trivial⟩

theorem a56169 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1404.g56169 ⟨trivial, a56168, trivial⟩

theorem a56170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1404.g56170 ⟨trivial, a56169, trivial, trivial⟩

theorem a56171 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1404.g56171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56172 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1404.g56172 ⟨a56171, a56170, a56167, trivial⟩

theorem a56173 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1404.g56173 ⟨trivial, a56172, trivial⟩

theorem a56174 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1404.g56174 ⟨trivial, a56173, a56166, trivial⟩

theorem a56175 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1404.g56175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56176 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1404.g56176 ⟨a56175, a56174, a56163, a56160, trivial⟩

theorem a56177 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1404.g56177 ⟨trivial, a56176, trivial⟩

theorem a56178 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1404.g56178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56179 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1404.g56179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56180 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1404.g56180 ⟨a56179, trivial⟩

theorem a56181 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1404.g56181 ⟨a56180, trivial, trivial⟩

theorem a56182 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1404.g56182 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56183 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1404.g56183 ⟨a56182, trivial⟩

theorem a56184 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1404.g56184 ⟨a56183, a56181, trivial, trivial, trivial, trivial, trivial, a56178, trivial⟩

theorem a56185 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block1404.g56185 ⟨a56184, a56177, a56158, a56132, trivial, a56129, trivial⟩

theorem a56186 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1404.g56186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56187 : GoodAt (mkPar 12 5) tab12 [1, 5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1404.g56187 ⟨a56186, trivial⟩

theorem a56188 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1404.g56188 ⟨a56187, a56185, trivial⟩

theorem a56189 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1404.g56189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56190 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1404.g56190 ⟨trivial, trivial, trivial, trivial⟩

theorem a56191 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1404.g56191 ⟨trivial, trivial, trivial, trivial⟩

theorem a56192 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1404.g56192 ⟨a56191, trivial⟩

theorem a56193 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block1404.g56193 ⟨a56192, a56190, a56189, trivial, trivial, trivial, trivial⟩

theorem a56194 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1404.g56194 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56195 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1404.g56195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56196 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1404.g56196 ⟨a56195, trivial⟩

theorem a56197 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1404.g56197 ⟨a56196, trivial, trivial, trivial, trivial, a56194, trivial⟩

theorem a56198 : GoodAt (mkPar 12 5) tab12 [8, 6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1404.g56198 ⟨a56197, trivial⟩

theorem a56199 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 254 Block1404.g56199 ⟨a56198, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a56193, trivial⟩

theorem a56200 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1405.g56200 ⟨a56199, a56188, a56112, a56110, trivial, trivial, a56109, trivial⟩

theorem a56201 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1405.g56201 ⟨a56200, trivial⟩

theorem a56202 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1405.g56202 ⟨trivial, trivial, trivial⟩

theorem a56203 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1405.g56203 ⟨a56202, trivial, trivial, trivial, trivial⟩

theorem a56204 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1405.g56204 ⟨a56203, trivial⟩

theorem a56205 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1405.g56205 ⟨a56204, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56206 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1405.g56206 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56207 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1405.g56207 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56208 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1405.g56208 ⟨a56207, trivial⟩

theorem a56209 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1405.g56209 ⟨a56208, trivial, trivial⟩

theorem a56210 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1405.g56210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56211 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1405.g56211 ⟨a56210, trivial⟩

theorem a56212 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1405.g56212 ⟨a56211, a56209, trivial, trivial, trivial, a56206, trivial⟩

theorem a56213 : GoodAt (mkPar 12 5) tab12 [6, 0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1405.g56213 ⟨a56212, trivial⟩

theorem a56214 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 62 Block1405.g56214 ⟨a56213, trivial, trivial, trivial, trivial, trivial, a56205, trivial⟩

theorem a56215 : GoodAt (mkPar 12 5) tab12 [8, 8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1405.g56215 ⟨a56214, trivial⟩

theorem a56216 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block1405.g56216 ⟨a56215, a56201, trivial, trivial, trivial, trivial, trivial, trivial, a56072, trivial⟩

theorem a56217 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block1405.g56217 ⟨a56216, a56035, trivial, a55759, trivial, trivial, trivial, trivial, a55675, trivial⟩

theorem a56218 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 14 Block1405.g56218 ⟨a56217, a55527, a54846, a54837, a54742, trivial, trivial, trivial, a54572, trivial⟩

theorem a56219 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 8 Block1405.g56219 ⟨a56218, a54165, a52493, a52479, trivial, a52332, a52329, a52327, trivial⟩

theorem a56220 : GoodAt (mkPar 12 5) tab12 [2, 0, 1] :=
  good_split _ _ 300 _ 6 0 Block1405.g56220 ⟨a56219, a50840, a47699, a47649, a47643, a47638, trivial⟩

theorem a56221 : GoodAt (mkPar 12 5) tab12 [0, 1] :=
  good_split _ _ 300 _ 3 0 Block1405.g56221 ⟨a56220, a44409, a40367, trivial⟩

theorem a56222 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 1] :=
  good_split _ _ 300 _ 3 7 Block1405.g56222 ⟨trivial, trivial, trivial, trivial⟩

theorem a56223 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 1] :=
  good_split _ _ 300 _ 2 1 Block1405.g56223 ⟨a56222, trivial, trivial⟩

theorem a56224 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1] :=
  good_split _ _ 300 _ 3 6 Block1405.g56224 ⟨trivial, trivial, a56223, trivial⟩

theorem a56225 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1] :=
  good_split _ _ 300 _ 2 1 Block1405.g56225 ⟨a56224, trivial, trivial⟩

theorem a56226 : GoodAt (mkPar 12 5) tab12 [0, 1, 1] :=
  good_split _ _ 300 _ 2 1 Block1405.g56226 ⟨a56225, trivial, trivial⟩

theorem a56227 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 2 3 Block1405.g56227 ⟨trivial, trivial, trivial⟩

theorem a56228 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 2 3 Block1405.g56228 ⟨trivial, trivial, trivial⟩

theorem a56229 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 2 0 Block1405.g56229 ⟨a56228, a56227, trivial⟩

theorem a56230 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 1 0 Block1405.g56230 ⟨a56229, trivial⟩

theorem a56231 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 3 7 Block1405.g56231 ⟨trivial, trivial, trivial, trivial⟩

theorem a56232 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 3 3 Block1405.g56232 ⟨a56231, trivial, trivial, trivial⟩

theorem a56233 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 4 15 Block1405.g56233 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56234 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 3 7 Block1405.g56234 ⟨trivial, trivial, trivial, trivial⟩

theorem a56235 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 3 2 Block1405.g56235 ⟨a56234, trivial, a56233, trivial⟩

theorem a56236 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1] :=
  good_split _ _ 300 _ 3 2 Block1405.g56236 ⟨a56235, trivial, a56232, trivial⟩

theorem a56237 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1] :=
  good_split _ _ 300 _ 2 0 Block1405.g56237 ⟨a56236, a56230, trivial⟩

theorem a56238 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 1] :=
  good_split _ _ 300 _ 2 3 Block1405.g56238 ⟨trivial, trivial, trivial⟩

theorem a56239 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 1] :=
  good_split _ _ 300 _ 2 3 Block1405.g56239 ⟨trivial, trivial, trivial⟩

theorem a56240 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 1] :=
  good_split _ _ 300 _ 2 2 Block1406.g56240 ⟨trivial, a56239, trivial⟩

theorem a56241 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 1] :=
  good_split _ _ 300 _ 5 22 Block1406.g56241 ⟨trivial, a56240, trivial, trivial, a56238, trivial⟩

theorem a56242 : GoodAt (mkPar 12 5) tab12 [1, 1, 1] :=
  good_split _ _ 300 _ 4 6 Block1406.g56242 ⟨a56241, trivial, trivial, a56237, trivial⟩

theorem a56243 : GoodAt (mkPar 12 5) tab12 [1, 1] :=
  good_split _ _ 300 _ 2 0 Block1406.g56243 ⟨a56242, a56226, trivial⟩

theorem a56244 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block1406.g56244 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block1406.g56245 ⟨a56244, trivial, trivial, trivial⟩

theorem a56246 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block1406.g56246 ⟨a56245, trivial⟩

theorem a56247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block1406.g56247 ⟨a56246, trivial, trivial⟩

theorem a56248 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block1406.g56248 ⟨a56247, trivial⟩

theorem a56249 : GoodAt (mkPar 12 5) tab12 [0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block1406.g56249 ⟨a56248, trivial⟩

theorem a56250 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block1406.g56250 ⟨trivial, trivial, trivial⟩

theorem a56251 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block1406.g56251 ⟨trivial, trivial, trivial⟩

theorem a56252 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block1406.g56252 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56253 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block1406.g56253 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56254 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block1406.g56254 ⟨a56253, trivial, a56252, trivial⟩

theorem a56255 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block1406.g56255 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56256 : GoodAt (mkPar 12 5) tab12 [3, 3, 2, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block1406.g56256 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56257 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block1406.g56257 ⟨a56256, trivial, trivial, a56255, trivial⟩

theorem a56258 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block1406.g56258 ⟨a56257, trivial, trivial, a56254, trivial⟩

theorem a56259 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block1406.g56259 ⟨a56258, a56251, a56250, trivial⟩

theorem a56260 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block1406.g56260 ⟨trivial, trivial, trivial, trivial⟩

theorem a56261 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block1406.g56261 ⟨trivial, trivial, trivial, trivial⟩

theorem a56262 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block1406.g56262 ⟨a56261, trivial⟩

theorem a56263 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block1406.g56263 ⟨trivial, a56262, trivial, trivial, a56260, trivial⟩

theorem a56264 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block1406.g56264 ⟨a56263, trivial, a56259, trivial⟩

theorem a56265 : GoodAt (mkPar 12 5) tab12 [1, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block1406.g56265 ⟨a56264, trivial, trivial⟩

theorem a56266 : GoodAt (mkPar 12 5) tab12 [2, 1] :=
  good_split _ _ 300 _ 2 0 Block1406.g56266 ⟨a56265, a56249, trivial⟩

theorem a56267 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1406.g56267 ⟨trivial, trivial, trivial, trivial⟩

theorem a56268 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1406.g56268 ⟨a56267, trivial, trivial⟩

theorem a56269 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1406.g56269 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56270 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1406.g56270 ⟨a56269, trivial, trivial, trivial⟩

theorem a56271 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1406.g56271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56272 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1406.g56272 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56273 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1406.g56273 ⟨a56272, trivial, trivial, a56271, trivial⟩

theorem a56274 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1406.g56274 ⟨a56273, trivial, trivial, a56270, trivial⟩

theorem a56275 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1406.g56275 ⟨a56274, a56268, trivial⟩

theorem a56276 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1406.g56276 ⟨trivial, trivial, trivial⟩

theorem a56277 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1406.g56277 ⟨trivial, a56276, trivial⟩

theorem a56278 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1406.g56278 ⟨a56277, a56275, trivial⟩

theorem a56279 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1406.g56279 ⟨trivial, trivial, trivial⟩

theorem a56280 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1407.g56280 ⟨trivial, trivial, trivial⟩

theorem a56281 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1407.g56281 ⟨trivial, trivial, trivial, trivial⟩

theorem a56282 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1407.g56282 ⟨a56281, a56280, a56279, trivial⟩

theorem a56283 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1407.g56283 ⟨a56282, a56278, trivial⟩

theorem a56284 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1407.g56284 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56285 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1407.g56285 ⟨a56284, trivial, trivial, trivial⟩

theorem a56286 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1407.g56286 ⟨trivial, trivial, trivial⟩

theorem a56287 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1407.g56287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56288 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1407.g56288 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56289 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1407.g56289 ⟨a56288, trivial, trivial, trivial, a56287, trivial⟩

theorem a56290 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1407.g56290 ⟨a56289, a56286, trivial, a56285, trivial⟩

theorem a56291 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1407.g56291 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56292 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1407.g56292 ⟨trivial, a56291, trivial⟩

theorem a56293 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1407.g56293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56294 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1407.g56294 ⟨a56293, a56292, trivial, trivial, trivial, trivial⟩

theorem a56295 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1407.g56295 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56296 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1407.g56296 ⟨trivial, a56295, trivial⟩

theorem a56297 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1407.g56297 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56298 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1407.g56298 ⟨trivial, trivial, trivial, trivial, trivial, a56297, trivial⟩

theorem a56299 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1407.g56299 ⟨a56298, a56296, trivial, trivial, a56294, trivial⟩

theorem a56300 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1407.g56300 ⟨a56299, a56290, trivial⟩

theorem a56301 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1407.g56301 ⟨trivial, trivial, trivial, trivial⟩

theorem a56302 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1407.g56302 ⟨trivial, a56301, trivial⟩

theorem a56303 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1407.g56303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56304 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1407.g56304 ⟨a56303, a56302, trivial, trivial, trivial, trivial⟩

theorem a56305 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1407.g56305 ⟨trivial, trivial, trivial, trivial⟩

theorem a56306 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1407.g56306 ⟨trivial, a56305, trivial⟩

theorem a56307 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1407.g56307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56308 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1407.g56308 ⟨a56307, a56306, trivial, trivial, trivial, trivial⟩

theorem a56309 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1407.g56309 ⟨trivial, a56308, trivial⟩

theorem a56310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1407.g56310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56311 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1407.g56311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56312 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1407.g56312 ⟨trivial, a56311, trivial⟩

theorem a56313 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1407.g56313 ⟨trivial, a56312, trivial, trivial, trivial, trivial, a56310, trivial⟩

theorem a56314 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1407.g56314 ⟨a56313, a56309, a56304, trivial⟩

theorem a56315 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1407.g56315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56316 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1407.g56316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56317 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1407.g56317 ⟨trivial, a56316, trivial⟩

theorem a56318 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1407.g56318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56319 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1407.g56319 ⟨a56318, a56317, a56315, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
