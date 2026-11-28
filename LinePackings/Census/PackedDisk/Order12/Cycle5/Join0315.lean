module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1260
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1261
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1262
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1263
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0314

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a50400 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1260.g50400 ⟨a50399, a50398, trivial, trivial, trivial⟩

theorem a50401 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1260.g50401 ⟨a50400, trivial, trivial⟩

theorem a50402 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1260.g50402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50403 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1260.g50403 ⟨a50402, trivial, trivial, trivial⟩

theorem a50404 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1260.g50404 ⟨a50403, a50401, trivial⟩

theorem a50405 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1260.g50405 ⟨trivial, trivial, trivial, trivial⟩

theorem a50406 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50406 ⟨trivial, a50405, trivial⟩

theorem a50407 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50407 ⟨trivial, a50406, trivial⟩

theorem a50408 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1260.g50408 ⟨trivial, trivial, a50407, trivial, trivial, trivial, trivial, trivial⟩

theorem a50409 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1260.g50409 ⟨a50408, trivial, trivial, trivial⟩

theorem a50410 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1260.g50410 ⟨a50409, a50404, trivial⟩

theorem a50411 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1260.g50411 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50412 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1260.g50412 ⟨a50411, trivial, trivial, trivial⟩

theorem a50413 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50413 ⟨trivial, a50412, trivial⟩

theorem a50414 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1260.g50414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50415 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1260.g50415 ⟨a50414, trivial, a50413, trivial⟩

theorem a50416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1260.g50416 ⟨trivial, trivial, trivial⟩

theorem a50417 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50417 ⟨trivial, a50416, trivial⟩

theorem a50418 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50418 ⟨trivial, a50417, trivial⟩

theorem a50419 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50419 ⟨trivial, a50418, trivial⟩

theorem a50420 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1260.g50420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50421 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1260.g50421 ⟨a50420, trivial, trivial, trivial⟩

theorem a50422 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50422 ⟨trivial, a50421, trivial⟩

theorem a50423 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1260.g50423 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50424 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1260.g50424 ⟨a50423, a50422, trivial⟩

theorem a50425 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50425 ⟨trivial, a50424, trivial⟩

theorem a50426 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1260.g50426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50427 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1260.g50427 ⟨trivial, trivial, trivial, trivial⟩

theorem a50428 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50428 ⟨trivial, a50427, trivial⟩

theorem a50429 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50429 ⟨trivial, a50428, trivial⟩

theorem a50430 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 222 Block1260.g50430 ⟨trivial, trivial, a50429, trivial, trivial, trivial, trivial, a50426, trivial⟩

theorem a50431 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1260.g50431 ⟨a50430, a50425, a50419, trivial, trivial, a50415, trivial⟩

theorem a50432 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1260.g50432 ⟨a50431, a50410, trivial⟩

theorem a50433 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1260.g50433 ⟨trivial, a50432, trivial⟩

theorem a50434 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1260.g50434 ⟨trivial, trivial, trivial⟩

theorem a50435 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1260.g50435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50436 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1260.g50436 ⟨a50435, a50434, trivial⟩

theorem a50437 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1260.g50437 ⟨trivial, trivial, trivial, trivial⟩

theorem a50438 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1260.g50438 ⟨trivial, trivial, a50437, trivial⟩

theorem a50439 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1260.g50439 ⟨trivial, trivial, trivial⟩

theorem a50440 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1261.g50440 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50441 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1261.g50441 ⟨a50440, trivial, trivial, trivial⟩

theorem a50442 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1261.g50442 ⟨trivial, a50441, trivial⟩

theorem a50443 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1261.g50443 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1261.g50444 ⟨a50443, a50442, trivial⟩

theorem a50445 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1261.g50445 ⟨trivial, a50444, trivial⟩

theorem a50446 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1261.g50446 ⟨trivial, trivial, trivial⟩

theorem a50447 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1261.g50447 ⟨trivial, a50446, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50448 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1261.g50448 ⟨a50447, a50445, a50439, trivial⟩

theorem a50449 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1261.g50449 ⟨trivial, a50448, trivial⟩

theorem a50450 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1261.g50450 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50451 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1261.g50451 ⟨trivial, a50450, trivial⟩

theorem a50452 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1261.g50452 ⟨trivial, a50451, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50453 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1261.g50453 ⟨a50452, a50449, a50438, trivial, trivial, a50436, trivial⟩

theorem a50454 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1261.g50454 ⟨a50453, a50433, a50394, trivial⟩

theorem a50455 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1261.g50455 ⟨trivial, trivial, trivial⟩

theorem a50456 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1261.g50456 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50457 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1261.g50457 ⟨a50456, a50455, trivial⟩

theorem a50458 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1261.g50458 ⟨trivial, trivial, a50457, trivial⟩

theorem a50459 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1261.g50459 ⟨trivial, trivial, trivial, trivial⟩

theorem a50460 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1261.g50460 ⟨a50459, trivial⟩

theorem a50461 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1261.g50461 ⟨trivial, a50460, trivial, trivial⟩

theorem a50462 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1261.g50462 ⟨trivial, trivial, a50461, trivial, trivial, trivial, trivial⟩

theorem a50463 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1261.g50463 ⟨a50462, trivial, trivial⟩

theorem a50464 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1261.g50464 ⟨a50463, trivial, trivial⟩

theorem a50465 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1261.g50465 ⟨trivial, trivial, trivial⟩

theorem a50466 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1261.g50466 ⟨trivial, a50465, trivial⟩

theorem a50467 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1261.g50467 ⟨trivial, trivial, trivial⟩

theorem a50468 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1261.g50468 ⟨trivial, a50467, trivial⟩

theorem a50469 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1261.g50469 ⟨trivial, a50468, trivial, trivial⟩

theorem a50470 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1261.g50470 ⟨trivial, trivial, trivial⟩

theorem a50471 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1261.g50471 ⟨trivial, a50470, trivial⟩

theorem a50472 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1261.g50472 ⟨trivial, a50471, trivial⟩

theorem a50473 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1261.g50473 ⟨trivial, trivial, trivial, trivial⟩

theorem a50474 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1261.g50474 ⟨trivial, trivial, a50473, trivial, trivial, trivial, trivial, trivial⟩

theorem a50475 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1261.g50475 ⟨a50474, a50472, a50469, trivial, trivial, a50466, trivial⟩

theorem a50476 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1261.g50476 ⟨a50475, a50464, trivial⟩

theorem a50477 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1261.g50477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50478 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1261.g50478 ⟨a50477, trivial, trivial, trivial⟩

theorem a50479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1261.g50479 ⟨a50478, trivial, trivial⟩

theorem a50480 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1262.g50480 ⟨trivial, trivial, trivial⟩

theorem a50481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1262.g50481 ⟨trivial, trivial, a50480, trivial⟩

theorem a50482 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1262.g50482 ⟨trivial, trivial, trivial⟩

theorem a50483 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50483 ⟨trivial, a50482, trivial⟩

theorem a50484 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50484 ⟨trivial, a50483, trivial⟩

theorem a50485 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1262.g50485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50486 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block1262.g50486 ⟨a50485, trivial, a50484, trivial, trivial, a50481, trivial⟩

theorem a50487 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1262.g50487 ⟨a50486, a50479, trivial⟩

theorem a50488 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50488 ⟨trivial, a50487, trivial⟩

theorem a50489 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1262.g50489 ⟨trivial, trivial, trivial⟩

theorem a50490 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50490 ⟨trivial, a50489, trivial⟩

theorem a50491 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1262.g50491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50492 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1262.g50492 ⟨a50491, a50490, trivial, trivial⟩

theorem a50493 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1262.g50493 ⟨trivial, trivial, trivial, trivial⟩

theorem a50494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1262.g50494 ⟨trivial, trivial, trivial⟩

theorem a50495 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50495 ⟨trivial, a50494, trivial⟩

theorem a50496 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1262.g50496 ⟨trivial, a50495, trivial, trivial⟩

theorem a50497 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50497 ⟨trivial, a50496, trivial⟩

theorem a50498 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1262.g50498 ⟨trivial, a50497, a50493, trivial⟩

theorem a50499 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1262.g50499 ⟨trivial, trivial, trivial⟩

theorem a50500 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50500 ⟨trivial, a50499, trivial⟩

theorem a50501 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1262.g50501 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50502 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1262.g50502 ⟨a50501, a50500, trivial, trivial⟩

theorem a50503 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50503 ⟨trivial, a50502, trivial⟩

theorem a50504 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1262.g50504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50505 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1262.g50505 ⟨a50504, a50503, a50498, trivial, trivial, a50492, trivial⟩

theorem a50506 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1262.g50506 ⟨a50505, a50488, a50476, trivial⟩

theorem a50507 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1262.g50507 ⟨trivial, trivial, trivial, trivial⟩

theorem a50508 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50508 ⟨trivial, a50507, trivial⟩

theorem a50509 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1262.g50509 ⟨a50508, a50506, trivial⟩

theorem a50510 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1262.g50510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50511 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1262.g50511 ⟨a50510, trivial, trivial⟩

theorem a50512 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1262.g50512 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50513 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1262.g50513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50514 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1262.g50514 ⟨a50513, trivial, trivial⟩

theorem a50515 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1262.g50515 ⟨trivial, a50514, trivial⟩

theorem a50516 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1262.g50516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50517 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1262.g50517 ⟨a50516, a50515, a50512, a50511, trivial⟩

theorem a50518 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1262.g50518 ⟨trivial, trivial, trivial, trivial⟩

theorem a50519 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1262.g50519 ⟨trivial, trivial, trivial⟩

theorem a50520 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1263.g50520 ⟨trivial, a50519, a50518, trivial⟩

theorem a50521 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1263.g50521 ⟨trivial, trivial, a50520, trivial⟩

theorem a50522 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1263.g50522 ⟨trivial, trivial, trivial⟩

theorem a50523 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1263.g50523 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50524 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1263.g50524 ⟨a50523, a50522, trivial⟩

theorem a50525 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50525 ⟨trivial, a50524, trivial⟩

theorem a50526 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1263.g50526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50527 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1263.g50527 ⟨a50526, a50525, trivial, trivial⟩

theorem a50528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1263.g50528 ⟨trivial, trivial, trivial⟩

theorem a50529 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50529 ⟨trivial, a50528, trivial⟩

theorem a50530 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1263.g50530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50531 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1263.g50531 ⟨a50530, a50529, trivial, trivial⟩

theorem a50532 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50532 ⟨trivial, a50531, trivial⟩

theorem a50533 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1263.g50533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50534 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50534 ⟨trivial, a50533, trivial⟩

theorem a50535 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1263.g50535 ⟨trivial, a50534, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50536 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1263.g50536 ⟨a50535, a50532, trivial, a50527, trivial⟩

theorem a50537 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50537 ⟨trivial, a50536, trivial⟩

theorem a50538 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1263.g50538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50539 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1263.g50539 ⟨trivial, trivial, trivial, trivial⟩

theorem a50540 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1263.g50540 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50541 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1263.g50541 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50542 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50542 ⟨trivial, a50541, trivial⟩

theorem a50543 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1263.g50543 ⟨trivial, a50542, trivial, trivial, a50540, trivial⟩

theorem a50544 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50544 ⟨trivial, a50543, trivial⟩

theorem a50545 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1263.g50545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50546 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 62 Block1263.g50546 ⟨a50545, a50544, a50539, trivial, trivial, trivial, trivial, trivial, a50538, trivial⟩

theorem a50547 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1263.g50547 ⟨a50546, a50537, a50521, trivial, trivial, trivial, a50517, trivial⟩

theorem a50548 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1263.g50548 ⟨a50547, a50509, a50458, a50454, trivial⟩

theorem a50549 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1263.g50549 ⟨trivial, trivial, trivial, trivial⟩

theorem a50550 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1263.g50550 ⟨trivial, trivial, trivial, trivial⟩

theorem a50551 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50551 ⟨trivial, a50550, trivial⟩

theorem a50552 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1263.g50552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50553 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1263.g50553 ⟨a50552, a50551, trivial, a50549, trivial⟩

theorem a50554 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50554 ⟨trivial, a50553, trivial⟩

theorem a50555 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1263.g50555 ⟨a50554, a50548, trivial⟩

theorem a50556 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1263.g50556 ⟨trivial, trivial, trivial⟩

theorem a50557 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1263.g50557 ⟨trivial, trivial, trivial, trivial⟩

theorem a50558 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1263.g50558 ⟨a50557, trivial⟩

theorem a50559 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1263.g50559 ⟨trivial, a50558, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
