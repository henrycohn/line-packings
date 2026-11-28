module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2560
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2561
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2562
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2563
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0638
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0639

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a102400 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2560.g102400 ⟨trivial, a102399, trivial⟩

theorem a102401 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2560.g102401 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102402 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2560.g102402 ⟨a102401, a102400, a102394, trivial⟩

theorem a102403 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2560.g102403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102404 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2560.g102404 ⟨a102403, trivial, trivial, trivial⟩

theorem a102405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2560.g102405 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102406 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2560.g102406 ⟨trivial, trivial, trivial, trivial⟩

theorem a102407 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2560.g102407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102408 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block2560.g102408 ⟨a102407, trivial, a102406, trivial, trivial, trivial, a102405, trivial⟩

theorem a102409 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2560.g102409 ⟨a102408, a102404, trivial⟩

theorem a102410 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2560.g102410 ⟨trivial, a102409, trivial⟩

theorem a102411 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2560.g102411 ⟨trivial, trivial, trivial⟩

theorem a102412 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2560.g102412 ⟨trivial, trivial, trivial, trivial⟩

theorem a102413 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2560.g102413 ⟨trivial, a102412, trivial⟩

theorem a102414 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2560.g102414 ⟨trivial, a102413, trivial, trivial, trivial, trivial, a102411, trivial⟩

theorem a102415 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2560.g102415 ⟨a102414, a102410, trivial, trivial⟩

theorem a102416 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2560.g102416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102417 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2560.g102417 ⟨a102416, trivial, trivial, trivial⟩

theorem a102418 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2560.g102418 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102419 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2560.g102419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a102418, trivial⟩

theorem a102420 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2560.g102420 ⟨a102419, a102417, trivial⟩

theorem a102421 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2560.g102421 ⟨trivial, a102420, trivial⟩

theorem a102422 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2560.g102422 ⟨trivial, trivial, trivial, trivial⟩

theorem a102423 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2560.g102423 ⟨trivial, a102422, trivial⟩

theorem a102424 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2560.g102424 ⟨trivial, a102423, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102425 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2560.g102425 ⟨a102424, a102421, trivial, trivial⟩

theorem a102426 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2560.g102426 ⟨trivial, a102425, trivial⟩

theorem a102427 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2560.g102427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102428 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2560.g102428 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102429 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2560.g102429 ⟨trivial, a102428, trivial⟩

theorem a102430 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2560.g102430 ⟨trivial, a102429, trivial, trivial, trivial, a102427, trivial⟩

theorem a102431 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2560.g102431 ⟨a102430, a102426, a102415, trivial⟩

theorem a102432 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2560.g102432 ⟨trivial, a102431, trivial⟩

theorem a102433 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2560.g102433 ⟨trivial, trivial, trivial, trivial⟩

theorem a102434 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2560.g102434 ⟨a102433, a102432, a102402, trivial⟩

theorem a102435 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2560.g102435 ⟨trivial, trivial, trivial⟩

theorem a102436 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2560.g102436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102437 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2560.g102437 ⟨trivial, trivial, trivial, a102436, trivial⟩

theorem a102438 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2560.g102438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102439 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2560.g102439 ⟨trivial, trivial, trivial, trivial⟩

theorem a102440 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102440 ⟨trivial, a102439, trivial⟩

theorem a102441 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102441 ⟨trivial, a102440, trivial⟩

theorem a102442 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2561.g102442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2561.g102443 ⟨a102442, a102441, a102438, a102437, trivial, trivial, a102435, trivial⟩

theorem a102444 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2561.g102444 ⟨a102443, trivial, trivial⟩

theorem a102445 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2561.g102445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2561.g102446 ⟨a102445, trivial, trivial⟩

theorem a102447 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102447 ⟨trivial, a102446, trivial⟩

theorem a102448 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2561.g102448 ⟨trivial, trivial, trivial, trivial⟩

theorem a102449 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2561.g102449 ⟨trivial, trivial, trivial, trivial⟩

theorem a102450 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102450 ⟨trivial, a102449, trivial⟩

theorem a102451 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2561.g102451 ⟨trivial, a102450, trivial, trivial, trivial, trivial, a102448, trivial⟩

theorem a102452 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2561.g102452 ⟨a102451, a102447, a102444, trivial⟩

theorem a102453 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102453 ⟨trivial, a102452, trivial⟩

theorem a102454 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2561.g102454 ⟨trivial, trivial, trivial, trivial⟩

theorem a102455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102455 ⟨trivial, a102454, trivial⟩

theorem a102456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102456 ⟨trivial, a102455, trivial⟩

theorem a102457 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2561.g102457 ⟨trivial, a102456, trivial, trivial⟩

theorem a102458 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2561.g102458 ⟨trivial, trivial, trivial, trivial⟩

theorem a102459 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102459 ⟨trivial, a102458, trivial⟩

theorem a102460 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2561.g102460 ⟨trivial, a102459, trivial, a102457, trivial⟩

theorem a102461 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2561.g102461 ⟨trivial, trivial, trivial, trivial⟩

theorem a102462 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2561.g102462 ⟨trivial, trivial, a102461, trivial⟩

theorem a102463 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2561.g102463 ⟨trivial, trivial, a102462, trivial, trivial⟩

theorem a102464 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2561.g102464 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102465 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2561.g102465 ⟨trivial, trivial, trivial⟩

theorem a102466 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102466 ⟨trivial, a102465, trivial⟩

theorem a102467 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2561.g102467 ⟨trivial, a102466, trivial, trivial, trivial⟩

theorem a102468 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2561.g102468 ⟨trivial, trivial, trivial, trivial⟩

theorem a102469 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2561.g102469 ⟨trivial, trivial, trivial⟩

theorem a102470 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102470 ⟨trivial, a102469, trivial⟩

theorem a102471 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2561.g102471 ⟨trivial, a102470, a102468, trivial, trivial⟩

theorem a102472 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102472 ⟨trivial, a102471, trivial⟩

theorem a102473 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2561.g102473 ⟨trivial, a102472, trivial, a102467, trivial⟩

theorem a102474 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102474 ⟨trivial, a102473, trivial⟩

theorem a102475 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2561.g102475 ⟨trivial, a102474, a102464, trivial⟩

theorem a102476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2561.g102476 ⟨trivial, trivial, trivial⟩

theorem a102477 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2561.g102477 ⟨trivial, a102476, trivial⟩

theorem a102478 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2561.g102478 ⟨trivial, a102477, trivial, trivial⟩

theorem a102479 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2561.g102479 ⟨trivial, trivial, trivial, trivial⟩

theorem a102480 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2562.g102480 ⟨trivial, a102479, trivial⟩

theorem a102481 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2562.g102481 ⟨trivial, a102480, trivial, a102478, trivial⟩

theorem a102482 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2562.g102482 ⟨trivial, a102481, trivial⟩

theorem a102483 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2562.g102483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102484 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2562.g102484 ⟨a102483, a102482, a102475, a102463, trivial, trivial, trivial, trivial, a102460, trivial⟩

theorem a102485 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2562.g102485 ⟨a102484, a102453, a102434, a102389, trivial, trivial, a102381, trivial⟩

theorem a102486 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2562.g102486 ⟨a102485, a102357, a102236, a102162, trivial⟩

theorem a102487 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2562.g102487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2562.g102488 ⟨a102487, trivial, trivial⟩

theorem a102489 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2562.g102489 ⟨trivial, a102488, trivial⟩

theorem a102490 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2562.g102490 ⟨trivial, trivial, trivial⟩

theorem a102491 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2562.g102491 ⟨trivial, a102490, trivial⟩

theorem a102492 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2562.g102492 ⟨trivial, a102491, trivial, trivial⟩

theorem a102493 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2562.g102493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102494 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2562.g102494 ⟨a102493, trivial, trivial⟩

theorem a102495 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2562.g102495 ⟨trivial, a102494, trivial⟩

theorem a102496 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2562.g102496 ⟨a102495, trivial⟩

theorem a102497 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2562.g102497 ⟨trivial, trivial, trivial, trivial⟩

theorem a102498 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2562.g102498 ⟨trivial, trivial, a102497, trivial, trivial, trivial, trivial, trivial⟩

theorem a102499 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2562.g102499 ⟨a102498, a102496, a102492, a102489, trivial⟩

theorem a102500 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2562.g102500 ⟨trivial, a102499, trivial⟩

theorem a102501 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2562.g102501 ⟨a102500, a102486, trivial⟩

theorem a102502 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2562.g102502 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102503 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2562.g102503 ⟨trivial, trivial, trivial⟩

theorem a102504 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2562.g102504 ⟨a102503, trivial⟩

theorem a102505 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2562.g102505 ⟨trivial, a102504, trivial, trivial, trivial⟩

theorem a102506 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2562.g102506 ⟨trivial, trivial, a102505, trivial, trivial⟩

theorem a102507 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2562.g102507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2562.g102508 ⟨a102507, a102506, a102502, trivial, trivial⟩

theorem a102509 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2562.g102509 ⟨a102508, trivial, trivial⟩

theorem a102510 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2562.g102510 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 119 Block2562.g102511 ⟨trivial, trivial, trivial, a102510, trivial, trivial, trivial, trivial⟩

theorem a102512 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2562.g102512 ⟨a102511, a102509, trivial⟩

theorem a102513 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2562.g102513 ⟨trivial, trivial, trivial⟩

theorem a102514 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2562.g102514 ⟨trivial, trivial, trivial⟩

theorem a102515 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2562.g102515 ⟨trivial, a102514, trivial⟩

theorem a102516 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2562.g102516 ⟨trivial, a102515, trivial, a102513, trivial⟩

theorem a102517 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2562.g102517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102518 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2562.g102518 ⟨a102517, trivial, trivial⟩

theorem a102519 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2562.g102519 ⟨trivial, a102518, trivial⟩

theorem a102520 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2563.g102520 ⟨trivial, a102519, trivial⟩

theorem a102521 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2563.g102521 ⟨trivial, a102520, trivial, a102516, trivial, trivial⟩

theorem a102522 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2563.g102522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102523 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2563.g102523 ⟨a102522, trivial, trivial⟩

theorem a102524 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2563.g102524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102525 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2563.g102525 ⟨a102524, a102523, trivial⟩

theorem a102526 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2563.g102526 ⟨trivial, trivial, trivial⟩

theorem a102527 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2563.g102527 ⟨trivial, a102526, trivial⟩

theorem a102528 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2563.g102528 ⟨trivial, a102527, trivial, trivial⟩

theorem a102529 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2563.g102529 ⟨trivial, a102528, trivial, trivial, trivial, trivial, trivial⟩

theorem a102530 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2563.g102530 ⟨a102529, trivial, trivial⟩

theorem a102531 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2563.g102531 ⟨trivial, trivial, trivial, trivial⟩

theorem a102532 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2563.g102532 ⟨trivial, trivial, trivial, trivial, trivial, a102531, trivial⟩

theorem a102533 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2563.g102533 ⟨a102532, a102530, trivial⟩

theorem a102534 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2563.g102534 ⟨trivial, a102533, trivial⟩

theorem a102535 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2563.g102535 ⟨trivial, a102534, trivial, a102525, trivial⟩

theorem a102536 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2563.g102536 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102537 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2563.g102537 ⟨trivial, a102536, trivial⟩

theorem a102538 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2563.g102538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102539 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2563.g102539 ⟨trivial, trivial, trivial, a102538, trivial⟩

theorem a102540 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2563.g102540 ⟨trivial, trivial, trivial⟩

theorem a102541 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2563.g102541 ⟨trivial, trivial, trivial⟩

theorem a102542 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2563.g102542 ⟨trivial, a102541, trivial⟩

theorem a102543 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2563.g102543 ⟨trivial, a102542, trivial, a102540, trivial⟩

theorem a102544 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2563.g102544 ⟨trivial, trivial, a102543, trivial, trivial⟩

theorem a102545 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2563.g102545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2563.g102546 ⟨a102545, a102544, a102539, trivial, trivial, a102537, trivial⟩

theorem a102547 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2563.g102547 ⟨a102546, trivial, trivial⟩

theorem a102548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2563.g102548 ⟨trivial, trivial, trivial⟩

theorem a102549 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2563.g102549 ⟨trivial, a102548, trivial⟩

theorem a102550 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2563.g102550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102551 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2563.g102551 ⟨a102550, a102549, trivial, trivial⟩

theorem a102552 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2563.g102552 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102553 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2563.g102553 ⟨trivial, trivial, trivial, a102552, trivial, trivial⟩

theorem a102554 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 118 Block2563.g102554 ⟨trivial, trivial, trivial, a102553, trivial, trivial, a102551, trivial⟩

theorem a102555 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2563.g102555 ⟨a102554, a102547, trivial⟩

theorem a102556 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2563.g102556 ⟨trivial, a102555, trivial⟩

theorem a102557 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2563.g102557 ⟨trivial, trivial, trivial, trivial⟩

theorem a102558 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2563.g102558 ⟨trivial, trivial, trivial, trivial⟩

theorem a102559 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2563.g102559 ⟨trivial, a102558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
