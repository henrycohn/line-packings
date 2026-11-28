module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1380
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1381
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1382
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1383
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0344

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a55200 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1380.g55200 ⟨a55199, a55198, a55196, a55190, trivial, trivial, a55189, trivial⟩

theorem a55201 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1380.g55201 ⟨a55200, a55186, a55179, trivial, trivial, a55164, trivial⟩

theorem a55202 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1380.g55202 ⟨a55201, a55152, trivial⟩

theorem a55203 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1380.g55203 ⟨trivial, trivial, trivial⟩

theorem a55204 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1380.g55204 ⟨trivial, a55203, trivial⟩

theorem a55205 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1380.g55205 ⟨trivial, a55204, trivial⟩

theorem a55206 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1380.g55206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55207 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1380.g55207 ⟨a55206, a55205, trivial, trivial⟩

theorem a55208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1380.g55208 ⟨a55207, trivial, trivial⟩

theorem a55209 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1380.g55209 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55210 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1380.g55210 ⟨a55209, a55208, trivial⟩

theorem a55211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1380.g55211 ⟨trivial, trivial, trivial, trivial⟩

theorem a55212 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1380.g55212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55213 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1380.g55213 ⟨a55212, trivial, trivial, trivial, a55211, trivial⟩

theorem a55214 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1380.g55214 ⟨a55213, a55210, trivial⟩

theorem a55215 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1380.g55215 ⟨trivial, trivial, trivial⟩

theorem a55216 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1380.g55216 ⟨a55215, trivial⟩

theorem a55217 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1380.g55217 ⟨trivial, a55216, trivial⟩

theorem a55218 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1380.g55218 ⟨trivial, a55217, trivial, trivial⟩

theorem a55219 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1380.g55219 ⟨a55218, trivial⟩

theorem a55220 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1380.g55220 ⟨trivial, trivial, trivial, trivial⟩

theorem a55221 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1380.g55221 ⟨trivial, a55220, trivial⟩

theorem a55222 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1380.g55222 ⟨trivial, a55221, trivial⟩

theorem a55223 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1380.g55223 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55224 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1380.g55224 ⟨a55223, a55222, trivial, trivial⟩

theorem a55225 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1380.g55225 ⟨a55224, a55219, trivial⟩

theorem a55226 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1380.g55226 ⟨trivial, trivial, trivial⟩

theorem a55227 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1380.g55227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55228 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1380.g55228 ⟨a55227, trivial, trivial, trivial, a55226, trivial⟩

theorem a55229 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1380.g55229 ⟨a55228, a55225, trivial⟩

theorem a55230 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1380.g55230 ⟨trivial, trivial, trivial⟩

theorem a55231 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1380.g55231 ⟨trivial, a55230, trivial⟩

theorem a55232 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1380.g55232 ⟨trivial, a55231, trivial, trivial⟩

theorem a55233 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1380.g55233 ⟨trivial, trivial, trivial⟩

theorem a55234 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1380.g55234 ⟨trivial, a55233, trivial⟩

theorem a55235 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1380.g55235 ⟨trivial, a55234, trivial, trivial⟩

theorem a55236 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1380.g55236 ⟨trivial, a55235, trivial⟩

theorem a55237 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1380.g55237 ⟨trivial, trivial, trivial⟩

theorem a55238 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1380.g55238 ⟨trivial, trivial, a55237, trivial, trivial, trivial, trivial, trivial⟩

theorem a55239 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1380.g55239 ⟨a55238, a55236, trivial, trivial, a55232, trivial⟩

theorem a55240 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1381.g55240 ⟨a55239, a55229, trivial⟩

theorem a55241 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55241 ⟨trivial, a55240, trivial⟩

theorem a55242 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1381.g55242 ⟨trivial, trivial, trivial, trivial⟩

theorem a55243 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1381.g55243 ⟨a55242, a55241, a55214, trivial⟩

theorem a55244 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1381.g55244 ⟨trivial, trivial, trivial⟩

theorem a55245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1381.g55245 ⟨a55244, trivial⟩

theorem a55246 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55246 ⟨trivial, a55245, trivial⟩

theorem a55247 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1381.g55247 ⟨trivial, a55246, trivial, trivial⟩

theorem a55248 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1381.g55248 ⟨a55247, trivial⟩

theorem a55249 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1381.g55249 ⟨trivial, trivial, trivial, trivial⟩

theorem a55250 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1381.g55250 ⟨trivial, trivial, a55249, trivial⟩

theorem a55251 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55251 ⟨trivial, a55250, trivial⟩

theorem a55252 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1381.g55252 ⟨trivial, trivial, trivial, trivial⟩

theorem a55253 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1381.g55253 ⟨trivial, a55252, trivial, trivial, trivial, trivial, trivial⟩

theorem a55254 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1381.g55254 ⟨a55253, a55251, trivial, trivial⟩

theorem a55255 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1381.g55255 ⟨a55254, a55248, trivial⟩

theorem a55256 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1381.g55256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55257 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1381.g55257 ⟨a55256, trivial, trivial⟩

theorem a55258 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1381.g55258 ⟨trivial, trivial, trivial⟩

theorem a55259 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55259 ⟨trivial, a55258, trivial⟩

theorem a55260 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1381.g55260 ⟨trivial, a55259, trivial, trivial⟩

theorem a55261 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1381.g55261 ⟨trivial, trivial, trivial, trivial⟩

theorem a55262 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55262 ⟨trivial, a55261, trivial⟩

theorem a55263 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1381.g55263 ⟨trivial, a55262, trivial, trivial⟩

theorem a55264 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1381.g55264 ⟨trivial, trivial, a55263, trivial, trivial, trivial, trivial, trivial⟩

theorem a55265 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1381.g55265 ⟨a55264, a55260, trivial, trivial, a55257, trivial⟩

theorem a55266 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1381.g55266 ⟨a55265, a55255, trivial⟩

theorem a55267 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1381.g55267 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1381.g55268 ⟨a55267, trivial, trivial⟩

theorem a55269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1381.g55269 ⟨trivial, trivial, trivial⟩

theorem a55270 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55270 ⟨trivial, a55269, trivial⟩

theorem a55271 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1381.g55271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1381.g55272 ⟨a55271, a55270, a55268, trivial⟩

theorem a55273 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1381.g55273 ⟨trivial, trivial, trivial⟩

theorem a55274 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55274 ⟨trivial, a55273, trivial⟩

theorem a55275 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1381.g55275 ⟨trivial, a55274, trivial, trivial⟩

theorem a55276 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1381.g55276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55277 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1381.g55277 ⟨a55276, trivial, trivial⟩

theorem a55278 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55278 ⟨trivial, a55277, trivial⟩

theorem a55279 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1381.g55279 ⟨trivial, a55278, trivial⟩

theorem a55280 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1382.g55280 ⟨trivial, a55279, trivial, trivial⟩

theorem a55281 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1382.g55281 ⟨trivial, a55280, trivial⟩

theorem a55282 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1382.g55282 ⟨trivial, a55281, a55275, trivial⟩

theorem a55283 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1382.g55283 ⟨trivial, trivial, trivial⟩

theorem a55284 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1382.g55284 ⟨a55283, trivial⟩

theorem a55285 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1382.g55285 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55286 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1382.g55286 ⟨trivial, trivial, trivial, trivial⟩

theorem a55287 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1382.g55287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55288 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1382.g55288 ⟨trivial, a55287, trivial⟩

theorem a55289 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1382.g55289 ⟨trivial, a55288, trivial, trivial⟩

theorem a55290 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 206 Block1382.g55290 ⟨trivial, trivial, a55289, a55286, trivial, trivial, trivial, a55285, trivial⟩

theorem a55291 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1382.g55291 ⟨a55290, a55284, a55282, trivial, trivial, a55272, trivial⟩

theorem a55292 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1382.g55292 ⟨a55291, a55266, trivial⟩

theorem a55293 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1382.g55293 ⟨trivial, trivial, trivial⟩

theorem a55294 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1382.g55294 ⟨trivial, a55293, trivial⟩

theorem a55295 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1382.g55295 ⟨a55294, a55292, trivial⟩

theorem a55296 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1382.g55296 ⟨trivial, trivial, trivial, trivial⟩

theorem a55297 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1382.g55297 ⟨a55296, trivial, trivial⟩

theorem a55298 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1382.g55298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55299 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1382.g55299 ⟨a55298, a55297, trivial⟩

theorem a55300 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1382.g55300 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55301 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1382.g55301 ⟨a55300, trivial, trivial⟩

theorem a55302 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1382.g55302 ⟨trivial, trivial, trivial, trivial⟩

theorem a55303 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1382.g55303 ⟨trivial, trivial, trivial, trivial, trivial, a55302, trivial⟩

theorem a55304 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1382.g55304 ⟨a55303, a55301, trivial⟩

theorem a55305 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1382.g55305 ⟨trivial, a55304, trivial⟩

theorem a55306 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1382.g55306 ⟨trivial, trivial, trivial, trivial⟩

theorem a55307 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1382.g55307 ⟨trivial, a55306, trivial⟩

theorem a55308 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1382.g55308 ⟨trivial, a55307, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55309 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1382.g55309 ⟨a55308, a55305, a55299, trivial⟩

theorem a55310 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1382.g55310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55311 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1382.g55311 ⟨trivial, trivial, trivial⟩

theorem a55312 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1382.g55312 ⟨trivial, a55311, trivial, trivial⟩

theorem a55313 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1382.g55313 ⟨trivial, trivial, trivial, trivial⟩

theorem a55314 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1382.g55314 ⟨trivial, a55313, trivial⟩

theorem a55315 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1382.g55315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55316 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1382.g55316 ⟨a55315, a55314, a55312, trivial⟩

theorem a55317 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1382.g55317 ⟨trivial, trivial, trivial⟩

theorem a55318 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1382.g55318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55319 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1382.g55319 ⟨a55318, trivial, trivial⟩

theorem a55320 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55320 ⟨trivial, a55319, trivial⟩

theorem a55321 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1383.g55321 ⟨trivial, a55320, a55317, trivial⟩

theorem a55322 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1383.g55322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55323 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1383.g55323 ⟨a55322, trivial, trivial⟩

theorem a55324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1383.g55324 ⟨trivial, trivial, trivial⟩

theorem a55325 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55325 ⟨trivial, a55324, trivial⟩

theorem a55326 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1383.g55326 ⟨trivial, a55325, a55323, trivial⟩

theorem a55327 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55327 ⟨trivial, a55326, trivial⟩

theorem a55328 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1383.g55328 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55329 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55329 ⟨trivial, a55328, trivial⟩

theorem a55330 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1383.g55330 ⟨trivial, a55329, trivial, trivial, trivial, trivial, trivial⟩

theorem a55331 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1383.g55331 ⟨a55330, a55327, a55321, trivial⟩

theorem a55332 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55332 ⟨trivial, a55331, trivial⟩

theorem a55333 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1383.g55333 ⟨trivial, a55332, a55316, trivial⟩

theorem a55334 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1383.g55334 ⟨trivial, trivial, trivial⟩

theorem a55335 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1383.g55335 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55336 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1383.g55336 ⟨a55335, a55334, trivial⟩

theorem a55337 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1383.g55337 ⟨trivial, trivial, trivial⟩

theorem a55338 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1383.g55338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55339 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1383.g55339 ⟨a55338, a55337, trivial⟩

theorem a55340 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55340 ⟨trivial, a55339, trivial⟩

theorem a55341 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1383.g55341 ⟨trivial, trivial, trivial⟩

theorem a55342 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1383.g55342 ⟨trivial, a55341, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55343 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1383.g55343 ⟨a55342, a55340, a55336, trivial⟩

theorem a55344 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55344 ⟨trivial, a55343, trivial⟩

theorem a55345 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1383.g55345 ⟨trivial, trivial, trivial, trivial⟩

theorem a55346 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55346 ⟨trivial, a55345, trivial⟩

theorem a55347 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1383.g55347 ⟨trivial, a55346, trivial, trivial, trivial⟩

theorem a55348 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1383.g55348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55349 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1383.g55349 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55350 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1383.g55350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55351 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55351 ⟨trivial, a55350, trivial⟩

theorem a55352 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1383.g55352 ⟨trivial, a55351, trivial, trivial, trivial⟩

theorem a55353 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55353 ⟨trivial, a55352, trivial⟩

theorem a55354 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1383.g55354 ⟨trivial, a55353, a55349, trivial⟩

theorem a55355 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1383.g55355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55356 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1383.g55356 ⟨trivial, a55355, trivial⟩

theorem a55357 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1383.g55357 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55358 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 30 Block1383.g55358 ⟨a55357, a55356, a55354, a55348, trivial, trivial, trivial, trivial, a55347, trivial⟩

theorem a55359 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1383.g55359 ⟨a55358, a55344, a55333, a55310, trivial, trivial, a55309, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
