module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1284
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1285
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1286
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1287
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0318
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0320

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a51360 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51360 ⟨trivial, a51359, trivial⟩

theorem a51361 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1284.g51361 ⟨trivial, a51360, trivial, trivial, trivial, trivial, trivial⟩

theorem a51362 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1284.g51362 ⟨a51361, a51358, a51356, trivial⟩

theorem a51363 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51363 ⟨trivial, a51362, trivial⟩

theorem a51364 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1284.g51364 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51365 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1284.g51365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51366 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51366 ⟨trivial, a51365, trivial⟩

theorem a51367 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1284.g51367 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51368 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1284.g51368 ⟨a51367, a51366, trivial, trivial, trivial, trivial, trivial, a51364, trivial⟩

theorem a51369 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1284.g51369 ⟨a51368, a51363, trivial, trivial, trivial, a51352, trivial⟩

theorem a51370 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1284.g51370 ⟨a51369, a51348, a51317, trivial⟩

theorem a51371 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1284.g51371 ⟨trivial, trivial, trivial⟩

theorem a51372 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1284.g51372 ⟨trivial, a51371, trivial, trivial⟩

theorem a51373 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51373 ⟨trivial, a51372, trivial⟩

theorem a51374 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1284.g51374 ⟨a51373, a51370, trivial⟩

theorem a51375 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1284.g51375 ⟨trivial, trivial, trivial, trivial⟩

theorem a51376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1284.g51376 ⟨a51375, trivial⟩

theorem a51377 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51377 ⟨trivial, a51376, trivial⟩

theorem a51378 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51378 ⟨trivial, a51377, trivial⟩

theorem a51379 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1284.g51379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1284.g51380 ⟨a51379, trivial, trivial⟩

theorem a51381 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51381 ⟨trivial, a51380, trivial⟩

theorem a51382 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51382 ⟨trivial, a51381, trivial⟩

theorem a51383 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51383 ⟨trivial, a51382, trivial⟩

theorem a51384 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1284.g51384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51385 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1284.g51385 ⟨a51384, a51383, a51378, trivial⟩

theorem a51386 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1284.g51386 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51387 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1284.g51387 ⟨trivial, trivial, trivial⟩

theorem a51388 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1284.g51388 ⟨trivial, a51387, trivial, trivial⟩

theorem a51389 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1284.g51389 ⟨trivial, trivial, a51388, trivial⟩

theorem a51390 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1284.g51390 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51391 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1284.g51391 ⟨a51390, trivial⟩

theorem a51392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51392 ⟨trivial, a51391, trivial⟩

theorem a51393 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1284.g51393 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51394 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1284.g51394 ⟨a51393, trivial, trivial⟩

theorem a51395 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51395 ⟨trivial, a51394, trivial⟩

theorem a51396 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1284.g51396 ⟨trivial, a51395, trivial⟩

theorem a51397 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1284.g51397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51398 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1284.g51398 ⟨a51397, a51396, a51392, trivial⟩

theorem a51399 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1284.g51399 ⟨trivial, trivial, trivial, trivial⟩

theorem a51400 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1285.g51400 ⟨trivial, trivial, trivial, trivial⟩

theorem a51401 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1285.g51401 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51402 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51402 ⟨trivial, a51401, trivial⟩

theorem a51403 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1285.g51403 ⟨trivial, a51402, trivial, trivial⟩

theorem a51404 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1285.g51404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51405 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block1285.g51405 ⟨a51404, a51403, a51400, trivial, trivial, trivial⟩

theorem a51406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1285.g51406 ⟨a51405, trivial, trivial⟩

theorem a51407 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51407 ⟨trivial, a51406, trivial⟩

theorem a51408 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1285.g51408 ⟨trivial, trivial, trivial⟩

theorem a51409 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1285.g51409 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51410 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1285.g51410 ⟨a51409, a51408, a51407, trivial⟩

theorem a51411 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51411 ⟨trivial, a51410, trivial⟩

theorem a51412 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1285.g51412 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51413 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1285.g51413 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51414 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51414 ⟨trivial, a51413, trivial⟩

theorem a51415 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1285.g51415 ⟨trivial, a51414, trivial, trivial, trivial, trivial, a51412, trivial⟩

theorem a51416 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1285.g51416 ⟨a51415, a51411, a51399, a51398, trivial⟩

theorem a51417 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51417 ⟨trivial, a51416, trivial⟩

theorem a51418 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1285.g51418 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51419 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1285.g51419 ⟨trivial, trivial, trivial, trivial⟩

theorem a51420 : GoodAt (mkPar 12 5) tab12 [2, 4, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1285.g51420 ⟨a51419, trivial⟩

theorem a51421 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1285.g51421 ⟨trivial, trivial, trivial, trivial⟩

theorem a51422 : GoodAt (mkPar 12 5) tab12 [3, 4, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1285.g51422 ⟨a51421, trivial⟩

theorem a51423 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1285.g51423 ⟨trivial, a51422, a51420, trivial, trivial, trivial⟩

theorem a51424 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1285.g51424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51425 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51425 ⟨trivial, a51424, trivial⟩

theorem a51426 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1285.g51426 ⟨trivial, a51425, trivial, trivial, trivial, trivial⟩

theorem a51427 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51427 ⟨trivial, a51426, trivial⟩

theorem a51428 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1285.g51428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51429 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 110 Block1285.g51429 ⟨a51428, a51427, trivial, trivial, a51423, trivial, trivial, trivial, a51418, trivial⟩

theorem a51430 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block1285.g51430 ⟨a51429, a51417, a51389, trivial, a51386, trivial, trivial, a51385, trivial⟩

theorem a51431 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1285.g51431 ⟨a51430, a51374, a51287, trivial, trivial, a51279, trivial⟩

theorem a51432 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1285.g51432 ⟨a51431, a51231, a50965, trivial⟩

theorem a51433 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1285.g51433 ⟨trivial, trivial, trivial, trivial⟩

theorem a51434 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51434 ⟨trivial, a51433, trivial⟩

theorem a51435 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1285.g51435 ⟨trivial, a51434, trivial, trivial, trivial⟩

theorem a51436 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1285.g51436 ⟨trivial, a51435, trivial⟩

theorem a51437 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1285.g51437 ⟨a51436, trivial⟩

theorem a51438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1285.g51438 ⟨a51437, trivial, trivial⟩

theorem a51439 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1285.g51439 ⟨a51438, trivial⟩

theorem a51440 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1286.g51440 ⟨a51439, trivial⟩

theorem a51441 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1286.g51441 ⟨trivial, trivial, trivial, trivial⟩

theorem a51442 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1286.g51442 ⟨a51441, trivial, trivial⟩

theorem a51443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1286.g51443 ⟨a51442, a51440, trivial⟩

theorem a51444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1286.g51444 ⟨trivial, trivial, trivial⟩

theorem a51445 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1286.g51445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51446 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1286.g51446 ⟨a51445, trivial, trivial, trivial, trivial, trivial⟩

theorem a51447 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1286.g51447 ⟨a51446, trivial, trivial, a51444, trivial⟩

theorem a51448 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1286.g51448 ⟨a51447, a51443, trivial⟩

theorem a51449 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1286.g51449 ⟨trivial, trivial, trivial⟩

theorem a51450 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1286.g51450 ⟨trivial, trivial, trivial⟩

theorem a51451 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1286.g51451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51452 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1286.g51452 ⟨a51451, a51450, a51449, trivial⟩

theorem a51453 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1286.g51453 ⟨trivial, trivial, trivial⟩

theorem a51454 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1286.g51454 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51455 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1286.g51455 ⟨a51454, a51453, trivial⟩

theorem a51456 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1286.g51456 ⟨a51455, trivial⟩

theorem a51457 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1286.g51457 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51458 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1286.g51458 ⟨trivial, trivial, trivial, trivial⟩

theorem a51459 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1286.g51459 ⟨trivial, trivial, trivial, trivial⟩

theorem a51460 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1286.g51460 ⟨a51459, trivial⟩

theorem a51461 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1286.g51461 ⟨trivial, trivial, trivial, trivial⟩

theorem a51462 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1286.g51462 ⟨a51461, trivial⟩

theorem a51463 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1286.g51463 ⟨trivial, a51462, trivial⟩

theorem a51464 : GoodAt (mkPar 12 5) tab12 [5, 7, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1286.g51464 ⟨trivial, trivial, a51463, trivial⟩

theorem a51465 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 479 Block1286.g51465 ⟨trivial, trivial, trivial, a51464, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51466 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1286.g51466 ⟨a51465, a51460, trivial, a51458, trivial, trivial, trivial, a51457, trivial⟩

theorem a51467 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1286.g51467 ⟨a51466, a51456, trivial, trivial, a51452, trivial⟩

theorem a51468 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1286.g51468 ⟨a51467, a51448, trivial⟩

theorem a51469 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1286.g51469 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51470 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1286.g51470 ⟨a51469, trivial, trivial⟩

theorem a51471 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1286.g51471 ⟨trivial, a51470, trivial⟩

theorem a51472 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1286.g51472 ⟨a51471, trivial⟩

theorem a51473 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1286.g51473 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51474 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1286.g51474 ⟨a51473, trivial, trivial⟩

theorem a51475 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1286.g51475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51476 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1286.g51476 ⟨a51475, trivial, trivial⟩

theorem a51477 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1286.g51477 ⟨trivial, a51476, trivial⟩

theorem a51478 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1286.g51478 ⟨trivial, a51477, a51474, trivial⟩

theorem a51479 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1286.g51479 ⟨a51478, a51472, a51468, trivial⟩

theorem a51480 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1287.g51480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51481 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1287.g51481 ⟨a51480, trivial, trivial, trivial⟩

theorem a51482 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1287.g51482 ⟨trivial, a51481, trivial⟩

theorem a51483 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1287.g51483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51484 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1287.g51484 ⟨a51483, a51482, trivial, trivial, trivial⟩

theorem a51485 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1287.g51485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1287.g51486 ⟨a51485, a51484, trivial⟩

theorem a51487 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1287.g51487 ⟨a51486, trivial⟩

theorem a51488 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1287.g51488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51489 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1287.g51489 ⟨trivial, a51488, trivial⟩

theorem a51490 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1287.g51490 ⟨trivial, a51489, trivial, trivial, trivial⟩

theorem a51491 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1287.g51491 ⟨trivial, a51490, trivial⟩

theorem a51492 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1287.g51492 ⟨a51491, trivial⟩

theorem a51493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1287.g51493 ⟨a51492, a51487, trivial, trivial⟩

theorem a51494 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1287.g51494 ⟨a51493, trivial⟩

theorem a51495 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1287.g51495 ⟨a51494, trivial⟩

theorem a51496 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1287.g51496 ⟨trivial, trivial, trivial⟩

theorem a51497 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1287.g51497 ⟨trivial, a51496, trivial⟩

theorem a51498 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1287.g51498 ⟨trivial, trivial, trivial, trivial⟩

theorem a51499 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1287.g51499 ⟨trivial, a51498, trivial⟩

theorem a51500 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1287.g51500 ⟨trivial, a51499, trivial, trivial⟩

theorem a51501 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1287.g51501 ⟨a51500, trivial⟩

theorem a51502 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1287.g51502 ⟨trivial, a51501, trivial, trivial, trivial, trivial, trivial⟩

theorem a51503 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1287.g51503 ⟨a51502, a51497, trivial, trivial, trivial⟩

theorem a51504 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1287.g51504 ⟨a51503, trivial, trivial⟩

theorem a51505 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1287.g51505 ⟨a51504, a51495, trivial⟩

theorem a51506 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1287.g51506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51507 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1287.g51507 ⟨trivial, trivial, trivial, trivial, trivial, a51506, trivial⟩

theorem a51508 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1287.g51508 ⟨trivial, trivial, a51507, trivial⟩

theorem a51509 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1287.g51509 ⟨a51508, trivial⟩

theorem a51510 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1287.g51510 ⟨trivial, a51509, trivial, trivial, trivial, trivial⟩

theorem a51511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1287.g51511 ⟨a51510, trivial, trivial, trivial⟩

theorem a51512 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1287.g51512 ⟨a51511, trivial, trivial⟩

theorem a51513 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1287.g51513 ⟨trivial, a51512, trivial⟩

theorem a51514 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1287.g51514 ⟨trivial, trivial, trivial⟩

theorem a51515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1287.g51515 ⟨trivial, trivial, trivial, trivial⟩

theorem a51516 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1287.g51516 ⟨a51515, trivial⟩

theorem a51517 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1287.g51517 ⟨trivial, a51516, trivial, trivial⟩

theorem a51518 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1287.g51518 ⟨trivial, trivial, a51517, trivial⟩

theorem a51519 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1287.g51519 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
