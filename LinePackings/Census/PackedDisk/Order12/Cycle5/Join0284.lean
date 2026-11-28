module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1136
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1137
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1138
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1139
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0279
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0280
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0281
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0282
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0283

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a45440 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1136.g45440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45441 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1136.g45441 ⟨a45440, a45439, a45437, a45434, trivial⟩

theorem a45442 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45442 ⟨trivial, a45441, trivial⟩

theorem a45443 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1136.g45443 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45444 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1136.g45444 ⟨a45443, a45442, trivial, trivial, a45428, trivial⟩

theorem a45445 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1136.g45445 ⟨a45444, trivial⟩

theorem a45446 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1136.g45446 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45447 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1136.g45447 ⟨a45446, trivial⟩

theorem a45448 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1136.g45448 ⟨a45447, a45445, trivial, a45422, trivial, trivial, trivial, a45418, trivial⟩

theorem a45449 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block1136.g45449 ⟨a45448, a45415, trivial, a45371, a45329, trivial, trivial, a45318, trivial⟩

theorem a45450 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1136.g45450 ⟨a45449, a45295, trivial, a45177, trivial, trivial, a45149, trivial⟩

theorem a45451 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1136.g45451 ⟨a45450, a45084, trivial, trivial, a44888, trivial⟩

theorem a45452 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1136.g45452 ⟨a45451, a44683, trivial⟩

theorem a45453 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1136.g45453 ⟨trivial, trivial, trivial, trivial⟩

theorem a45454 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45454 ⟨trivial, a45453, trivial⟩

theorem a45455 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45455 ⟨trivial, a45454, trivial⟩

theorem a45456 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1136.g45456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45457 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1136.g45457 ⟨a45456, a45455, trivial, trivial, trivial, trivial⟩

theorem a45458 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1136.g45458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45459 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1136.g45459 ⟨a45458, trivial, trivial, trivial, trivial, trivial⟩

theorem a45460 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45460 ⟨trivial, a45459, trivial⟩

theorem a45461 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45461 ⟨trivial, a45460, trivial⟩

theorem a45462 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1136.g45462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45463 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1136.g45463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45464 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45464 ⟨trivial, a45463, trivial⟩

theorem a45465 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1136.g45465 ⟨trivial, a45464, trivial, trivial, trivial, trivial, trivial, a45462, trivial⟩

theorem a45466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1136.g45466 ⟨a45465, a45461, a45457, trivial⟩

theorem a45467 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45467 ⟨trivial, a45466, trivial⟩

theorem a45468 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1136.g45468 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45469 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1136.g45469 ⟨trivial, trivial, a45468, trivial⟩

theorem a45470 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1136.g45470 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45471 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1136.g45471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45472 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45472 ⟨trivial, a45471, trivial⟩

theorem a45473 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1136.g45473 ⟨trivial, a45472, trivial, a45470, trivial⟩

theorem a45474 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45474 ⟨trivial, a45473, trivial⟩

theorem a45475 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1136.g45475 ⟨trivial, a45474, trivial, trivial, trivial, trivial, a45469, trivial⟩

theorem a45476 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1136.g45476 ⟨a45475, a45467, trivial, trivial, trivial⟩

theorem a45477 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1136.g45477 ⟨trivial, trivial, trivial, trivial⟩

theorem a45478 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1136.g45478 ⟨trivial, a45477, trivial⟩

theorem a45479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1136.g45479 ⟨trivial, a45478, trivial, trivial, trivial, trivial⟩

theorem a45480 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1137.g45480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45481 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45481 ⟨trivial, a45480, trivial⟩

theorem a45482 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1137.g45482 ⟨trivial, a45481, trivial, trivial, trivial, trivial⟩

theorem a45483 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45483 ⟨trivial, a45482, trivial⟩

theorem a45484 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1137.g45484 ⟨trivial, a45483, trivial, trivial, trivial, a45479, trivial⟩

theorem a45485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1137.g45485 ⟨a45484, a45476, trivial⟩

theorem a45486 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1137.g45486 ⟨a45485, trivial⟩

theorem a45487 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1137.g45487 ⟨a45486, trivial, trivial⟩

theorem a45488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1137.g45488 ⟨a45487, trivial⟩

theorem a45489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1137.g45489 ⟨a45488, trivial⟩

theorem a45490 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1137.g45490 ⟨trivial, trivial, trivial⟩

theorem a45491 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45491 ⟨trivial, a45490, trivial⟩

theorem a45492 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1137.g45492 ⟨trivial, a45491, trivial, trivial, trivial⟩

theorem a45493 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45493 ⟨trivial, a45492, trivial⟩

theorem a45494 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45494 ⟨trivial, a45493, trivial⟩

theorem a45495 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1137.g45495 ⟨trivial, a45494, trivial, trivial, trivial⟩

theorem a45496 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1137.g45496 ⟨a45495, trivial, trivial⟩

theorem a45497 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1137.g45497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45498 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1137.g45498 ⟨a45497, trivial, trivial, trivial⟩

theorem a45499 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45499 ⟨trivial, a45498, trivial⟩

theorem a45500 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45500 ⟨trivial, a45499, trivial⟩

theorem a45501 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1137.g45501 ⟨trivial, a45500, trivial, trivial⟩

theorem a45502 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1137.g45502 ⟨trivial, trivial, trivial, trivial⟩

theorem a45503 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45503 ⟨trivial, a45502, trivial⟩

theorem a45504 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45504 ⟨trivial, a45503, trivial⟩

theorem a45505 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1137.g45505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45506 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1137.g45506 ⟨a45505, a45504, trivial, trivial, trivial⟩

theorem a45507 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1137.g45507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45508 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1137.g45508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a45507, trivial⟩

theorem a45509 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1137.g45509 ⟨a45508, trivial, a45506, trivial⟩

theorem a45510 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45510 ⟨trivial, a45509, trivial⟩

theorem a45511 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1137.g45511 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45512 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1137.g45512 ⟨trivial, trivial, trivial, a45511, trivial⟩

theorem a45513 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1137.g45513 ⟨trivial, a45512, trivial⟩

theorem a45514 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1137.g45514 ⟨trivial, a45513, trivial, trivial, trivial, trivial⟩

theorem a45515 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1137.g45515 ⟨a45514, a45510, trivial, trivial⟩

theorem a45516 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1137.g45516 ⟨a45515, trivial⟩

theorem a45517 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1137.g45517 ⟨trivial, trivial, trivial, trivial⟩

theorem a45518 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1137.g45518 ⟨trivial, a45517, trivial, trivial, trivial⟩

theorem a45519 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1137.g45519 ⟨trivial, trivial, a45518, trivial⟩

theorem a45520 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45520 ⟨trivial, a45519, trivial⟩

theorem a45521 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1138.g45521 ⟨trivial, a45520, trivial, trivial, trivial⟩

theorem a45522 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1138.g45522 ⟨a45521, trivial⟩

theorem a45523 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1138.g45523 ⟨a45522, a45516, trivial, trivial, a45501, trivial⟩

theorem a45524 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1138.g45524 ⟨a45523, trivial, a45496, trivial⟩

theorem a45525 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1138.g45525 ⟨a45524, trivial, trivial⟩

theorem a45526 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1138.g45526 ⟨a45525, a45489, trivial⟩

theorem a45527 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1138.g45527 ⟨trivial, trivial, trivial, trivial⟩

theorem a45528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45528 ⟨trivial, a45527, trivial⟩

theorem a45529 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1138.g45529 ⟨trivial, trivial, trivial, trivial⟩

theorem a45530 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1138.g45530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45531 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45531 ⟨trivial, a45530, trivial⟩

theorem a45532 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45532 ⟨trivial, a45531, trivial⟩

theorem a45533 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1138.g45533 ⟨trivial, a45532, trivial, trivial, trivial⟩

theorem a45534 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45534 ⟨trivial, a45533, trivial⟩

theorem a45535 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45535 ⟨trivial, a45534, trivial⟩

theorem a45536 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1138.g45536 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45537 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45537 ⟨trivial, a45536, trivial⟩

theorem a45538 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45538 ⟨trivial, a45537, trivial⟩

theorem a45539 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1138.g45539 ⟨trivial, a45538, trivial, trivial, trivial, trivial⟩

theorem a45540 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1138.g45540 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45541 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45541 ⟨trivial, a45540, trivial⟩

theorem a45542 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1138.g45542 ⟨trivial, a45541, a45539, trivial⟩

theorem a45543 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45543 ⟨trivial, a45542, trivial⟩

theorem a45544 : GoodAt (mkPar 12 5) tab12 [7, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1138.g45544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45545 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 63 Block1138.g45545 ⟨a45544, a45543, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45546 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1138.g45546 ⟨a45545, a45535, trivial, trivial, trivial, a45529, trivial⟩

theorem a45547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1138.g45547 ⟨a45546, trivial, trivial, a45528, trivial⟩

theorem a45548 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1138.g45548 ⟨a45547, trivial, trivial⟩

theorem a45549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1138.g45549 ⟨trivial, trivial, trivial⟩

theorem a45550 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45550 ⟨trivial, a45549, trivial⟩

theorem a45551 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1138.g45551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45552 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1138.g45552 ⟨a45551, a45550, trivial, trivial⟩

theorem a45553 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1138.g45553 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45554 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45554 ⟨trivial, a45553, trivial⟩

theorem a45555 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45555 ⟨trivial, a45554, trivial⟩

theorem a45556 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1138.g45556 ⟨trivial, a45555, trivial, trivial, trivial⟩

theorem a45557 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1138.g45557 ⟨a45556, trivial, trivial⟩

theorem a45558 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1138.g45558 ⟨trivial, a45557, trivial⟩

theorem a45559 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1138.g45559 ⟨trivial, trivial, trivial, trivial⟩

theorem a45560 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45560 ⟨trivial, a45559, trivial⟩

theorem a45561 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1139.g45561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45562 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1139.g45562 ⟨a45561, a45560, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45563 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1139.g45563 ⟨a45562, a45558, trivial, trivial, a45552, trivial⟩

theorem a45564 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1139.g45564 ⟨a45563, a45548, trivial⟩

theorem a45565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1139.g45565 ⟨trivial, trivial, trivial⟩

theorem a45566 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1139.g45566 ⟨trivial, trivial, trivial, trivial⟩

theorem a45567 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45567 ⟨trivial, a45566, trivial⟩

theorem a45568 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45568 ⟨trivial, a45567, trivial⟩

theorem a45569 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1139.g45569 ⟨trivial, trivial, trivial, trivial⟩

theorem a45570 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45570 ⟨trivial, a45569, trivial⟩

theorem a45571 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1139.g45571 ⟨trivial, a45570, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45572 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1139.g45572 ⟨a45571, a45568, trivial, trivial, a45565, trivial⟩

theorem a45573 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1139.g45573 ⟨a45572, trivial, trivial⟩

theorem a45574 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1139.g45574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45575 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1139.g45575 ⟨a45574, trivial, trivial, trivial, trivial⟩

theorem a45576 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1139.g45576 ⟨a45575, trivial, trivial⟩

theorem a45577 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45577 ⟨trivial, a45576, trivial⟩

theorem a45578 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1139.g45578 ⟨trivial, trivial, trivial, trivial⟩

theorem a45579 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1139.g45579 ⟨trivial, trivial, trivial⟩

theorem a45580 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45580 ⟨trivial, a45579, trivial⟩

theorem a45581 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1139.g45581 ⟨trivial, a45580, trivial, trivial⟩

theorem a45582 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45582 ⟨trivial, a45581, trivial⟩

theorem a45583 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1139.g45583 ⟨trivial, a45582, trivial, trivial, trivial, a45578, trivial⟩

theorem a45584 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1139.g45584 ⟨a45583, a45577, a45573, trivial⟩

theorem a45585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1139.g45585 ⟨trivial, trivial, trivial⟩

theorem a45586 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1139.g45586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45587 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1139.g45587 ⟨a45586, trivial, trivial, trivial⟩

theorem a45588 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45588 ⟨trivial, a45587, trivial⟩

theorem a45589 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1139.g45589 ⟨trivial, a45588, trivial, trivial⟩

theorem a45590 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45590 ⟨trivial, a45589, trivial⟩

theorem a45591 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1139.g45591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45592 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45592 ⟨trivial, a45591, trivial⟩

theorem a45593 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1139.g45593 ⟨trivial, a45592, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45594 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1139.g45594 ⟨a45593, a45590, trivial, trivial, a45585, trivial⟩

theorem a45595 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1139.g45595 ⟨a45594, trivial, trivial⟩

theorem a45596 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1139.g45596 ⟨trivial, trivial, trivial, trivial⟩

theorem a45597 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1139.g45597 ⟨trivial, trivial, trivial, trivial⟩

theorem a45598 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1139.g45598 ⟨trivial, a45597, trivial⟩

theorem a45599 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1139.g45599 ⟨trivial, a45598, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
