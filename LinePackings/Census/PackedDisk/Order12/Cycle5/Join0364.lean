module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1456
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1457
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1458
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1459
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0363

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a58240 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1456.g58240 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58241 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1456.g58241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a58240, trivial⟩

theorem a58242 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1456.g58242 ⟨a58241, a58239, trivial, trivial, trivial, a58236, trivial⟩

theorem a58243 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1456.g58243 ⟨a58242, a58230, trivial⟩

theorem a58244 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1456.g58244 ⟨trivial, trivial, trivial⟩

theorem a58245 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1456.g58245 ⟨trivial, a58244, trivial⟩

theorem a58246 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1456.g58246 ⟨a58245, trivial⟩

theorem a58247 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1456.g58247 ⟨trivial, trivial, trivial, trivial⟩

theorem a58248 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1456.g58248 ⟨trivial, a58247, trivial⟩

theorem a58249 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1456.g58249 ⟨trivial, trivial, trivial⟩

theorem a58250 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1456.g58250 ⟨trivial, a58249, trivial⟩

theorem a58251 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1456.g58251 ⟨trivial, a58250, a58248, trivial⟩

theorem a58252 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1456.g58252 ⟨a58251, a58246, trivial⟩

theorem a58253 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1456.g58253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58254 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1456.g58254 ⟨trivial, a58253, trivial⟩

theorem a58255 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1456.g58255 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58256 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1456.g58256 ⟨a58255, a58254, trivial⟩

theorem a58257 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1456.g58257 ⟨trivial, trivial, trivial, trivial⟩

theorem a58258 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1456.g58258 ⟨trivial, trivial, trivial, trivial, a58257, trivial⟩

theorem a58259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1456.g58259 ⟨a58258, a58256, trivial⟩

theorem a58260 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1456.g58260 ⟨trivial, trivial, trivial, trivial⟩

theorem a58261 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1456.g58261 ⟨trivial, trivial, a58260, trivial⟩

theorem a58262 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1456.g58262 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58263 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1456.g58263 ⟨a58262, trivial, trivial⟩

theorem a58264 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1456.g58264 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58265 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1456.g58265 ⟨a58264, a58263, trivial⟩

theorem a58266 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1456.g58266 ⟨trivial, a58265, trivial⟩

theorem a58267 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1456.g58267 ⟨trivial, trivial, trivial, trivial⟩

theorem a58268 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1456.g58268 ⟨trivial, trivial, trivial, trivial⟩

theorem a58269 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1456.g58269 ⟨trivial, trivial, trivial, trivial⟩

theorem a58270 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1456.g58270 ⟨trivial, trivial, a58269, trivial⟩

theorem a58271 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1456.g58271 ⟨trivial, a58270, trivial⟩

theorem a58272 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1456.g58272 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58273 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1456.g58273 ⟨a58272, a58271, trivial, a58268, trivial, trivial, trivial, a58267, trivial⟩

theorem a58274 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1456.g58274 ⟨a58273, a58266, a58261, trivial, trivial, a58259, trivial⟩

theorem a58275 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1456.g58275 ⟨a58274, trivial, trivial⟩

theorem a58276 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1456.g58276 ⟨trivial, trivial, trivial⟩

theorem a58277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1456.g58277 ⟨trivial, trivial, a58276, trivial⟩

theorem a58278 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1456.g58278 ⟨trivial, trivial, trivial⟩

theorem a58279 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1456.g58279 ⟨trivial, a58278, trivial⟩

theorem a58280 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1457.g58280 ⟨trivial, trivial, trivial⟩

theorem a58281 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58281 ⟨trivial, a58280, trivial⟩

theorem a58282 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58282 ⟨trivial, a58281, trivial⟩

theorem a58283 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1457.g58283 ⟨trivial, trivial, trivial, trivial⟩

theorem a58284 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58284 ⟨trivial, a58283, trivial⟩

theorem a58285 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1457.g58285 ⟨trivial, a58284, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58286 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1457.g58286 ⟨a58285, a58282, a58279, trivial, trivial, a58277, trivial⟩

theorem a58287 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1457.g58287 ⟨a58286, trivial, trivial⟩

theorem a58288 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58288 ⟨trivial, a58287, trivial⟩

theorem a58289 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1457.g58289 ⟨trivial, trivial, trivial⟩

theorem a58290 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58290 ⟨trivial, a58289, trivial⟩

theorem a58291 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1457.g58291 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58292 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1457.g58292 ⟨a58291, a58290, trivial⟩

theorem a58293 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58293 ⟨trivial, a58292, trivial⟩

theorem a58294 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1457.g58294 ⟨trivial, trivial, trivial, trivial⟩

theorem a58295 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58295 ⟨trivial, a58294, trivial⟩

theorem a58296 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1457.g58296 ⟨trivial, a58295, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58297 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1457.g58297 ⟨a58296, a58293, trivial, trivial⟩

theorem a58298 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1457.g58298 ⟨trivial, trivial, trivial⟩

theorem a58299 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58299 ⟨trivial, a58298, trivial⟩

theorem a58300 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58300 ⟨trivial, a58299, trivial⟩

theorem a58301 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1457.g58301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58302 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1457.g58302 ⟨a58301, a58300, trivial, trivial⟩

theorem a58303 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58303 ⟨trivial, a58302, trivial⟩

theorem a58304 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1457.g58304 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58305 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1457.g58305 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58306 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58306 ⟨trivial, a58305, trivial⟩

theorem a58307 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1457.g58307 ⟨trivial, a58306, trivial, trivial, trivial, trivial, trivial, a58304, trivial⟩

theorem a58308 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1457.g58308 ⟨a58307, a58303, trivial, trivial, trivial, a58297, trivial⟩

theorem a58309 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1457.g58309 ⟨a58308, a58288, a58275, trivial⟩

theorem a58310 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1457.g58310 ⟨trivial, trivial, trivial, trivial⟩

theorem a58311 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58311 ⟨trivial, a58310, trivial⟩

theorem a58312 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1457.g58312 ⟨a58311, a58309, trivial⟩

theorem a58313 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1457.g58313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58314 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1457.g58314 ⟨a58313, trivial, trivial⟩

theorem a58315 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1457.g58315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58316 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1457.g58316 ⟨a58315, trivial, trivial⟩

theorem a58317 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1457.g58317 ⟨trivial, a58316, trivial⟩

theorem a58318 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1457.g58318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58319 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1457.g58319 ⟨a58318, a58317, a58314, trivial⟩

theorem a58320 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1458.g58320 ⟨trivial, trivial, trivial, trivial⟩

theorem a58321 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1458.g58321 ⟨a58320, trivial, trivial⟩

theorem a58322 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1458.g58322 ⟨trivial, trivial, trivial, trivial⟩

theorem a58323 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58323 ⟨trivial, a58322, trivial⟩

theorem a58324 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1458.g58324 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1458.g58325 ⟨a58324, a58323, trivial⟩

theorem a58326 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58326 ⟨trivial, a58325, trivial⟩

theorem a58327 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1458.g58327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58328 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1458.g58328 ⟨a58327, a58326, trivial, trivial⟩

theorem a58329 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1458.g58329 ⟨trivial, trivial, trivial⟩

theorem a58330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58330 ⟨trivial, a58329, trivial⟩

theorem a58331 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58331 ⟨trivial, a58330, trivial⟩

theorem a58332 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1458.g58332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58333 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1458.g58333 ⟨a58332, a58331, trivial, trivial⟩

theorem a58334 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58334 ⟨trivial, a58333, trivial⟩

theorem a58335 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1458.g58335 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58336 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1458.g58336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a58335, trivial⟩

theorem a58337 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1458.g58337 ⟨a58336, a58334, trivial, a58328, trivial⟩

theorem a58338 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58338 ⟨trivial, a58337, trivial⟩

theorem a58339 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1458.g58339 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58340 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1458.g58340 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58341 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1458.g58341 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58342 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58342 ⟨trivial, a58341, trivial⟩

theorem a58343 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1458.g58343 ⟨trivial, a58342, trivial, trivial, a58340, trivial⟩

theorem a58344 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58344 ⟨trivial, a58343, trivial⟩

theorem a58345 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1458.g58345 ⟨trivial, a58344, trivial, trivial, trivial, trivial, a58339, trivial⟩

theorem a58346 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1458.g58346 ⟨a58345, a58338, a58321, trivial, trivial, trivial, a58319, trivial⟩

theorem a58347 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1458.g58347 ⟨a58346, a58312, a58252, trivial, trivial, a58243, trivial⟩

theorem a58348 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1458.g58348 ⟨a58347, a58213, trivial, trivial⟩

theorem a58349 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1458.g58349 ⟨trivial, trivial, trivial⟩

theorem a58350 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1458.g58350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58351 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1458.g58351 ⟨a58350, trivial, trivial, trivial, a58349, trivial⟩

theorem a58352 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1458.g58352 ⟨a58351, trivial, trivial⟩

theorem a58353 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1458.g58353 ⟨trivial, trivial, trivial, trivial⟩

theorem a58354 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1458.g58354 ⟨trivial, trivial, trivial, trivial, a58353, trivial⟩

theorem a58355 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1458.g58355 ⟨a58354, a58352, trivial⟩

theorem a58356 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58356 ⟨trivial, a58355, trivial⟩

theorem a58357 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1458.g58357 ⟨trivial, a58356, trivial, trivial⟩

theorem a58358 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1458.g58358 ⟨trivial, trivial, trivial, trivial⟩

theorem a58359 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1458.g58359 ⟨trivial, a58358, trivial⟩

theorem a58360 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58360 ⟨trivial, a58359, trivial⟩

theorem a58361 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58361 ⟨trivial, a58360, trivial⟩

theorem a58362 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1459.g58362 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58363 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58363 ⟨trivial, a58362, trivial⟩

theorem a58364 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1459.g58364 ⟨trivial, trivial, trivial, trivial⟩

theorem a58365 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1459.g58365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a58364, trivial⟩

theorem a58366 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1459.g58366 ⟨a58365, a58363, trivial, trivial, a58361, trivial⟩

theorem a58367 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1459.g58367 ⟨a58366, trivial, trivial⟩

theorem a58368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1459.g58368 ⟨trivial, trivial, trivial⟩

theorem a58369 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58369 ⟨trivial, a58368, trivial⟩

theorem a58370 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1459.g58370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58371 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1459.g58371 ⟨a58370, a58369, trivial, trivial⟩

theorem a58372 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1459.g58372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58373 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1459.g58373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a58372, trivial⟩

theorem a58374 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1459.g58374 ⟨a58373, trivial, trivial, trivial, trivial, a58371, trivial⟩

theorem a58375 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1459.g58375 ⟨a58374, a58367, trivial⟩

theorem a58376 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58376 ⟨trivial, a58375, trivial⟩

theorem a58377 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1459.g58377 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58378 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1459.g58378 ⟨a58377, trivial, trivial⟩

theorem a58379 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1459.g58379 ⟨trivial, trivial, a58378, trivial⟩

theorem a58380 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1459.g58380 ⟨trivial, trivial, trivial⟩

theorem a58381 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58381 ⟨trivial, a58380, trivial⟩

theorem a58382 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1459.g58382 ⟨trivial, a58381, trivial, trivial⟩

theorem a58383 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58383 ⟨trivial, a58382, trivial⟩

theorem a58384 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1459.g58384 ⟨trivial, trivial, trivial, trivial⟩

theorem a58385 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58385 ⟨trivial, a58384, trivial⟩

theorem a58386 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1459.g58386 ⟨trivial, a58385, trivial, trivial⟩

theorem a58387 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1459.g58387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58388 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1459.g58388 ⟨a58387, trivial, trivial⟩

theorem a58389 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1459.g58389 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58390 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1459.g58390 ⟨a58389, trivial, a58388, trivial⟩

theorem a58391 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58391 ⟨trivial, a58390, trivial⟩

theorem a58392 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1459.g58392 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58393 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58393 ⟨trivial, a58392, trivial⟩

theorem a58394 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 10 767 Block1459.g58394 ⟨trivial, a58393, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58395 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 38 Block1459.g58395 ⟨a58394, a58391, trivial, a58386, a58383, trivial, trivial, a58379, trivial⟩

theorem a58396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1459.g58396 ⟨a58395, a58376, a58357, trivial, trivial⟩

theorem a58397 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1459.g58397 ⟨trivial, trivial, trivial, trivial⟩

theorem a58398 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58398 ⟨trivial, a58397, trivial⟩

theorem a58399 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1459.g58399 ⟨trivial, a58398, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
