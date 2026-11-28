module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1160
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1161
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1162
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1163
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0289

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a46400 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1160.g46400 ⟨a46399, trivial, trivial, trivial, trivial, trivial⟩

theorem a46401 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1160.g46401 ⟨a46400, trivial, trivial⟩

theorem a46402 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1160.g46402 ⟨a46401, trivial, trivial⟩

theorem a46403 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1160.g46403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46404 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1160.g46404 ⟨a46403, trivial, trivial, trivial, trivial, trivial⟩

theorem a46405 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1160.g46405 ⟨a46404, a46402, trivial⟩

theorem a46406 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1160.g46406 ⟨trivial, trivial, trivial⟩

theorem a46407 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1160.g46407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46408 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1160.g46408 ⟨a46407, trivial, trivial, trivial, trivial⟩

theorem a46409 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1160.g46409 ⟨a46408, a46406, trivial⟩

theorem a46410 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1160.g46410 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46411 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1160.g46411 ⟨a46410, trivial, trivial, trivial, trivial, trivial⟩

theorem a46412 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1160.g46412 ⟨a46411, a46409, trivial⟩

theorem a46413 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1160.g46413 ⟨trivial, a46412, trivial⟩

theorem a46414 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1160.g46414 ⟨trivial, trivial, trivial, trivial⟩

theorem a46415 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1160.g46415 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46416 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1160.g46416 ⟨trivial, trivial, trivial⟩

theorem a46417 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1160.g46417 ⟨trivial, trivial, a46416, trivial⟩

theorem a46418 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1160.g46418 ⟨trivial, a46417, trivial⟩

theorem a46419 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1160.g46419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46420 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1160.g46420 ⟨a46419, a46418, trivial, a46415, trivial, trivial, a46414, trivial⟩

theorem a46421 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1160.g46421 ⟨a46420, a46413, a46405, trivial⟩

theorem a46422 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1160.g46422 ⟨trivial, trivial, trivial⟩

theorem a46423 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1160.g46423 ⟨trivial, a46422, trivial⟩

theorem a46424 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1160.g46424 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46425 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1160.g46425 ⟨a46424, a46423, trivial⟩

theorem a46426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1160.g46426 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46427 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1160.g46427 ⟨a46426, trivial, trivial⟩

theorem a46428 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1160.g46428 ⟨a46427, trivial⟩

theorem a46429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1160.g46429 ⟨trivial, a46428, trivial⟩

theorem a46430 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1160.g46430 ⟨trivial, a46429, trivial⟩

theorem a46431 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1160.g46431 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46432 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1160.g46432 ⟨a46431, a46430, trivial⟩

theorem a46433 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1160.g46433 ⟨trivial, a46432, trivial⟩

theorem a46434 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1160.g46434 ⟨trivial, a46433, trivial, a46425, trivial⟩

theorem a46435 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1160.g46435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46436 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1160.g46436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46437 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1160.g46437 ⟨trivial, a46436, trivial⟩

theorem a46438 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1160.g46438 ⟨trivial, a46437, trivial, a46435, trivial⟩

theorem a46439 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1160.g46439 ⟨trivial, trivial, a46438, trivial⟩

theorem a46440 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1161.g46440 ⟨a46439, trivial⟩

theorem a46441 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1161.g46441 ⟨trivial, a46440, trivial, trivial, trivial⟩

theorem a46442 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1161.g46442 ⟨a46441, trivial, trivial⟩

theorem a46443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1161.g46443 ⟨a46442, trivial⟩

theorem a46444 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1161.g46444 ⟨trivial, trivial, trivial, trivial⟩

theorem a46445 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1161.g46445 ⟨trivial, a46444, trivial⟩

theorem a46446 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1161.g46446 ⟨trivial, a46445, trivial, trivial, trivial, trivial⟩

theorem a46447 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1161.g46447 ⟨a46446, trivial, trivial⟩

theorem a46448 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1161.g46448 ⟨a46447, a46443, trivial⟩

theorem a46449 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1161.g46449 ⟨trivial, trivial, trivial⟩

theorem a46450 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1161.g46450 ⟨trivial, a46449, trivial⟩

theorem a46451 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1161.g46451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46452 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1161.g46452 ⟨a46451, a46450, trivial, trivial, trivial, trivial⟩

theorem a46453 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1161.g46453 ⟨a46452, a46448, trivial⟩

theorem a46454 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1161.g46454 ⟨trivial, trivial, trivial, trivial⟩

theorem a46455 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1161.g46455 ⟨trivial, a46454, trivial⟩

theorem a46456 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1161.g46456 ⟨trivial, a46455, trivial, trivial, trivial, trivial, trivial⟩

theorem a46457 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1161.g46457 ⟨a46456, trivial, trivial, trivial⟩

theorem a46458 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1161.g46458 ⟨a46457, trivial, trivial⟩

theorem a46459 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1161.g46459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46460 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1161.g46460 ⟨a46459, trivial, trivial, trivial, trivial⟩

theorem a46461 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1161.g46461 ⟨a46460, a46458, trivial⟩

theorem a46462 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1161.g46462 ⟨trivial, trivial, trivial, trivial⟩

theorem a46463 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1161.g46463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46464 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1161.g46464 ⟨a46463, trivial, trivial, trivial, a46462, trivial⟩

theorem a46465 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1161.g46465 ⟨a46464, a46461, trivial⟩

theorem a46466 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1161.g46466 ⟨trivial, a46465, trivial⟩

theorem a46467 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1161.g46467 ⟨trivial, trivial, trivial, trivial⟩

theorem a46468 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1161.g46468 ⟨trivial, trivial, trivial⟩

theorem a46469 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1161.g46469 ⟨trivial, a46468, trivial⟩

theorem a46470 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1161.g46470 ⟨trivial, trivial, trivial⟩

theorem a46471 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1161.g46471 ⟨trivial, a46470, trivial, trivial, trivial, trivial, trivial⟩

theorem a46472 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1161.g46472 ⟨a46471, trivial, a46469, trivial⟩

theorem a46473 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1161.g46473 ⟨trivial, a46472, trivial⟩

theorem a46474 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1161.g46474 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46475 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1161.g46475 ⟨trivial, a46474, trivial⟩

theorem a46476 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1161.g46476 ⟨trivial, a46475, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46477 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1161.g46477 ⟨a46476, a46473, trivial, trivial, trivial, a46467, trivial⟩

theorem a46478 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1161.g46478 ⟨a46477, a46466, a46453, trivial⟩

theorem a46479 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1161.g46479 ⟨trivial, trivial, trivial, trivial⟩

theorem a46480 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46480 ⟨trivial, a46479, trivial⟩

theorem a46481 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1162.g46481 ⟨a46480, a46478, trivial⟩

theorem a46482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1162.g46482 ⟨trivial, trivial, trivial⟩

theorem a46483 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1162.g46483 ⟨trivial, trivial, trivial⟩

theorem a46484 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46484 ⟨trivial, a46483, trivial⟩

theorem a46485 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46485 ⟨trivial, a46484, trivial⟩

theorem a46486 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1162.g46486 ⟨trivial, a46485, a46482, trivial⟩

theorem a46487 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1162.g46487 ⟨trivial, trivial, trivial, trivial⟩

theorem a46488 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46488 ⟨trivial, a46487, trivial⟩

theorem a46489 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1162.g46489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46490 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46490 ⟨trivial, a46489, trivial⟩

theorem a46491 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1162.g46491 ⟨trivial, a46490, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46492 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1162.g46492 ⟨a46491, a46488, trivial, a46486, trivial⟩

theorem a46493 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1162.g46493 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46494 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1162.g46494 ⟨trivial, trivial, a46493, trivial⟩

theorem a46495 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1162.g46495 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46496 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 28 Block1162.g46496 ⟨trivial, trivial, trivial, a46495, a46494, trivial⟩

theorem a46497 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1162.g46497 ⟨trivial, trivial, trivial, trivial⟩

theorem a46498 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 6, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1162.g46498 ⟨trivial, trivial, trivial⟩

theorem a46499 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 6, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46499 ⟨trivial, a46498, trivial⟩

theorem a46500 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 6, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1162.g46500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46501 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1162.g46501 ⟨a46500, a46499, trivial, trivial⟩

theorem a46502 : GoodAt (mkPar 12 5) tab12 [2, 6, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46502 ⟨trivial, a46501, trivial⟩

theorem a46503 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1162.g46503 ⟨trivial, a46502, trivial, a46497, trivial⟩

theorem a46504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1162.g46504 ⟨trivial, trivial, trivial⟩

theorem a46505 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1162.g46505 ⟨trivial, trivial, trivial⟩

theorem a46506 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46506 ⟨trivial, a46505, trivial⟩

theorem a46507 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1162.g46507 ⟨trivial, a46506, a46504, trivial⟩

theorem a46508 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1162.g46508 ⟨trivial, trivial, trivial⟩

theorem a46509 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1162.g46509 ⟨trivial, trivial, a46508, trivial⟩

theorem a46510 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46510 ⟨trivial, a46509, trivial⟩

theorem a46511 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1162.g46511 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46512 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46512 ⟨trivial, a46511, trivial⟩

theorem a46513 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1162.g46513 ⟨trivial, a46512, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46514 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1162.g46514 ⟨a46513, a46510, trivial, a46507, trivial⟩

theorem a46515 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1162.g46515 ⟨trivial, a46514, trivial⟩

theorem a46516 : GoodAt (mkPar 12 5) tab12 [0, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1162.g46516 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46517 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1162.g46517 ⟨trivial, trivial, trivial, trivial⟩

theorem a46518 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1162.g46518 ⟨a46517, trivial⟩

theorem a46519 : GoodAt (mkPar 12 5) tab12 [0, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1162.g46519 ⟨trivial, trivial, a46518, trivial⟩

theorem a46520 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1163.g46520 ⟨trivial, trivial, trivial, trivial⟩

theorem a46521 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1163.g46521 ⟨a46520, trivial⟩

theorem a46522 : GoodAt (mkPar 12 5) tab12 [1, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1163.g46522 ⟨trivial, a46521, trivial, trivial, trivial⟩

theorem a46523 : GoodAt (mkPar 12 5) tab12 [5, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 28 Block1163.g46523 ⟨trivial, trivial, trivial, a46522, a46519, trivial⟩

theorem a46524 : GoodAt (mkPar 12 5) tab12 [7, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1163.g46524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46525 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 9, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1163.g46525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46526 : GoodAt (mkPar 12 5) tab12 [3, 0, 9, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1163.g46526 ⟨trivial, a46525, trivial⟩

theorem a46527 : GoodAt (mkPar 12 5) tab12 [0, 9, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1163.g46527 ⟨trivial, a46526, trivial, trivial, trivial, trivial⟩

theorem a46528 : GoodAt (mkPar 12 5) tab12 [9, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1163.g46528 ⟨trivial, a46527, trivial⟩

theorem a46529 : GoodAt (mkPar 12 5) tab12 [10, 9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1163.g46529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46530 : GoodAt (mkPar 12 5) tab12 [9, 6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 11 350 Block1163.g46530 ⟨a46529, a46528, trivial, a46524, trivial, a46523, trivial, trivial, trivial, trivial, a46516, trivial⟩

theorem a46531 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 174 Block1163.g46531 ⟨a46530, a46515, trivial, a46503, trivial, a46496, trivial, trivial, trivial, a46492, trivial⟩

theorem a46532 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1163.g46532 ⟨a46531, a46481, trivial, a46434, trivial, trivial, a46421, trivial⟩

theorem a46533 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1163.g46533 ⟨a46532, a46398, a46305, trivial⟩

theorem a46534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1163.g46534 ⟨trivial, trivial, trivial, trivial⟩

theorem a46535 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1163.g46535 ⟨trivial, a46534, trivial⟩

theorem a46536 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1163.g46536 ⟨a46535, trivial⟩

theorem a46537 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1163.g46537 ⟨trivial, a46536, trivial⟩

theorem a46538 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1163.g46538 ⟨a46537, trivial⟩

theorem a46539 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1163.g46539 ⟨a46538, trivial⟩

theorem a46540 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1163.g46540 ⟨trivial, trivial, trivial, trivial⟩

theorem a46541 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1163.g46541 ⟨trivial, a46540, trivial⟩

theorem a46542 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1163.g46542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46543 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1163.g46543 ⟨a46542, a46541, trivial, trivial, trivial⟩

theorem a46544 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1163.g46544 ⟨a46543, trivial, trivial⟩

theorem a46545 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1163.g46545 ⟨a46544, a46539, trivial⟩

theorem a46546 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1163.g46546 ⟨trivial, trivial, trivial, trivial⟩

theorem a46547 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1163.g46547 ⟨trivial, a46546, trivial⟩

theorem a46548 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1163.g46548 ⟨trivial, a46547, trivial, trivial, trivial, trivial⟩

theorem a46549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1163.g46549 ⟨a46548, trivial, trivial, trivial, trivial⟩

theorem a46550 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1163.g46550 ⟨a46549, a46545, trivial⟩

theorem a46551 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1163.g46551 ⟨trivial, trivial, trivial⟩

theorem a46552 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1163.g46552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1163.g46553 ⟨a46552, trivial, a46551, trivial⟩

theorem a46554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1163.g46554 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46555 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1163.g46555 ⟨a46554, trivial, trivial⟩

theorem a46556 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1163.g46556 ⟨trivial, trivial, trivial, trivial⟩

theorem a46557 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1163.g46557 ⟨trivial, a46556, trivial⟩

theorem a46558 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1163.g46558 ⟨trivial, a46557, trivial, trivial, trivial, trivial⟩

theorem a46559 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1163.g46559 ⟨a46558, a46555, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
