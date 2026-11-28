module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1012
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1013
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1014
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1015
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0252

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a40480 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1012.g40480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40481 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40481 ⟨trivial, a40480, trivial⟩

theorem a40482 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1012.g40482 ⟨trivial, a40481, trivial, trivial, trivial, trivial⟩

theorem a40483 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1012.g40483 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40484 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40484 ⟨trivial, a40483, trivial⟩

theorem a40485 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1012.g40485 ⟨trivial, a40484, trivial, trivial, trivial, trivial⟩

theorem a40486 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40486 ⟨trivial, a40485, trivial⟩

theorem a40487 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1012.g40487 ⟨trivial, a40486, trivial, trivial, trivial, trivial, a40482, trivial⟩

theorem a40488 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1012.g40488 ⟨a40487, a40479, trivial, trivial, a40469, trivial⟩

theorem a40489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1012.g40489 ⟨a40488, a40455, trivial⟩

theorem a40490 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1012.g40490 ⟨a40489, trivial⟩

theorem a40491 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1012.g40491 ⟨a40490, trivial⟩

theorem a40492 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1012.g40492 ⟨a40491, trivial⟩

theorem a40493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1012.g40493 ⟨a40492, trivial⟩

theorem a40494 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1012.g40494 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40495 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1012.g40495 ⟨a40494, trivial, trivial⟩

theorem a40496 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1012.g40496 ⟨trivial, trivial, a40495, trivial⟩

theorem a40497 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1012.g40497 ⟨trivial, trivial, trivial, trivial⟩

theorem a40498 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1012.g40498 ⟨trivial, trivial, trivial⟩

theorem a40499 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40499 ⟨trivial, a40498, trivial⟩

theorem a40500 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1012.g40500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40501 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1012.g40501 ⟨a40500, a40499, trivial, trivial, trivial, a40497, trivial⟩

theorem a40502 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1012.g40502 ⟨a40501, trivial, trivial⟩

theorem a40503 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40503 ⟨trivial, a40502, trivial⟩

theorem a40504 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1012.g40504 ⟨trivial, trivial, trivial, trivial⟩

theorem a40505 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40505 ⟨trivial, a40504, trivial⟩

theorem a40506 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1012.g40506 ⟨trivial, a40505, trivial, trivial, trivial, trivial, trivial⟩

theorem a40507 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1012.g40507 ⟨a40506, a40503, trivial, trivial⟩

theorem a40508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1012.g40508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40509 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1012.g40509 ⟨trivial, trivial, trivial, trivial, a40508, trivial⟩

theorem a40510 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1012.g40510 ⟨a40509, a40507, trivial⟩

theorem a40511 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40511 ⟨trivial, a40510, trivial⟩

theorem a40512 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1012.g40512 ⟨trivial, trivial, trivial, trivial⟩

theorem a40513 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1012.g40513 ⟨trivial, trivial, trivial, a40512, trivial⟩

theorem a40514 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1012.g40514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40515 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1012.g40515 ⟨a40514, trivial, trivial⟩

theorem a40516 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40516 ⟨trivial, a40515, trivial⟩

theorem a40517 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1012.g40517 ⟨trivial, a40516, trivial, trivial, trivial⟩

theorem a40518 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1012.g40518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40519 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1012.g40519 ⟨trivial, a40518, trivial⟩

theorem a40520 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1013.g40520 ⟨trivial, a40519, a40517, trivial⟩

theorem a40521 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40521 ⟨trivial, a40520, trivial⟩

theorem a40522 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1013.g40522 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40523 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40523 ⟨trivial, a40522, trivial⟩

theorem a40524 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1013.g40524 ⟨trivial, a40523, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40525 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1013.g40525 ⟨a40524, a40521, trivial, trivial, trivial, trivial, a40513, trivial⟩

theorem a40526 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1013.g40526 ⟨a40525, a40511, trivial, trivial, a40496, trivial⟩

theorem a40527 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1013.g40527 ⟨a40526, trivial, trivial⟩

theorem a40528 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1013.g40528 ⟨trivial, trivial, trivial, trivial⟩

theorem a40529 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1013.g40529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a40528, trivial⟩

theorem a40530 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1013.g40530 ⟨a40529, trivial, trivial⟩

theorem a40531 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1013.g40531 ⟨trivial, trivial, trivial⟩

theorem a40532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40532 ⟨trivial, a40531, trivial⟩

theorem a40533 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1013.g40533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40534 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1013.g40534 ⟨a40533, a40532, trivial, trivial⟩

theorem a40535 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40535 ⟨trivial, a40534, trivial⟩

theorem a40536 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40536 ⟨trivial, a40535, trivial⟩

theorem a40537 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1013.g40537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40538 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1013.g40538 ⟨a40537, trivial, trivial⟩

theorem a40539 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40539 ⟨trivial, a40538, trivial⟩

theorem a40540 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1013.g40540 ⟨trivial, trivial, trivial, trivial⟩

theorem a40541 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1013.g40541 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40542 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40542 ⟨trivial, a40541, trivial⟩

theorem a40543 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40543 ⟨trivial, a40542, trivial⟩

theorem a40544 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 222 Block1013.g40544 ⟨trivial, trivial, a40543, trivial, trivial, trivial, trivial, a40540, trivial⟩

theorem a40545 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1013.g40545 ⟨a40544, a40539, a40536, trivial, trivial, a40530, trivial⟩

theorem a40546 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1013.g40546 ⟨a40545, trivial, trivial⟩

theorem a40547 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1013.g40547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1013.g40548 ⟨a40547, trivial, trivial⟩

theorem a40549 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40549 ⟨trivial, a40548, trivial⟩

theorem a40550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1013.g40550 ⟨trivial, a40549, trivial, trivial⟩

theorem a40551 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1013.g40551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40552 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1013.g40552 ⟨a40551, trivial, trivial, trivial, a40550, trivial⟩

theorem a40553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1013.g40553 ⟨a40552, a40546, trivial⟩

theorem a40554 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1013.g40554 ⟨trivial, a40553, trivial⟩

theorem a40555 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1013.g40555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40556 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1013.g40556 ⟨a40555, trivial, trivial⟩

theorem a40557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1013.g40557 ⟨trivial, trivial, a40556, trivial⟩

theorem a40558 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1013.g40558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40559 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1013.g40559 ⟨a40558, trivial, trivial⟩

theorem a40560 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40560 ⟨trivial, a40559, trivial⟩

theorem a40561 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1014.g40561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40562 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1014.g40562 ⟨a40561, a40560, trivial, trivial⟩

theorem a40563 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1014.g40563 ⟨trivial, trivial, a40562, trivial⟩

theorem a40564 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40564 ⟨trivial, a40563, trivial⟩

theorem a40565 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1014.g40565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40566 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40566 ⟨trivial, a40565, trivial⟩

theorem a40567 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1014.g40567 ⟨trivial, a40566, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40568 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1014.g40568 ⟨a40567, a40564, trivial, trivial, trivial, a40557, trivial⟩

theorem a40569 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1014.g40569 ⟨a40568, a40554, trivial, trivial⟩

theorem a40570 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1014.g40570 ⟨trivial, trivial, trivial⟩

theorem a40571 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1014.g40571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40572 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1014.g40572 ⟨a40571, trivial, a40570, trivial⟩

theorem a40573 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1014.g40573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40574 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1014.g40574 ⟨trivial, trivial, trivial, trivial, trivial, a40573, trivial⟩

theorem a40575 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1014.g40575 ⟨a40574, trivial, trivial, trivial, trivial, a40572, trivial⟩

theorem a40576 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1014.g40576 ⟨a40575, trivial, trivial, trivial⟩

theorem a40577 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40577 ⟨trivial, a40576, trivial⟩

theorem a40578 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1014.g40578 ⟨trivial, trivial, trivial, trivial⟩

theorem a40579 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1014.g40579 ⟨a40578, a40577, trivial⟩

theorem a40580 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1014.g40580 ⟨trivial, trivial, trivial⟩

theorem a40581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1014.g40581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40582 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40582 ⟨trivial, a40581, trivial⟩

theorem a40583 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1014.g40583 ⟨trivial, trivial, a40582, trivial⟩

theorem a40584 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1014.g40584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40585 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 62 Block1014.g40585 ⟨a40584, trivial, trivial, trivial, trivial, trivial, a40583, trivial⟩

theorem a40586 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1014.g40586 ⟨a40585, a40580, trivial, trivial⟩

theorem a40587 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1014.g40587 ⟨trivial, trivial, trivial⟩

theorem a40588 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40588 ⟨trivial, a40587, trivial⟩

theorem a40589 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1014.g40589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40590 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1014.g40590 ⟨a40589, a40588, trivial, trivial, trivial⟩

theorem a40591 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40591 ⟨trivial, a40590, trivial⟩

theorem a40592 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40592 ⟨trivial, a40591, trivial⟩

theorem a40593 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1014.g40593 ⟨trivial, trivial, trivial, trivial⟩

theorem a40594 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1014.g40594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a40593, trivial⟩

theorem a40595 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1014.g40595 ⟨a40594, trivial, trivial, trivial⟩

theorem a40596 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1014.g40596 ⟨trivial, a40595, trivial⟩

theorem a40597 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1014.g40597 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40598 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1014.g40598 ⟨trivial, trivial, trivial⟩

theorem a40599 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1014.g40599 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40600 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40600 ⟨trivial, a40599, trivial⟩

theorem a40601 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1015.g40601 ⟨trivial, a40600, a40598, trivial, trivial, trivial, trivial, a40597, trivial⟩

theorem a40602 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1015.g40602 ⟨a40601, a40596, a40592, trivial, trivial, trivial, a40586, trivial⟩

theorem a40603 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1015.g40603 ⟨a40602, a40579, trivial, trivial⟩

theorem a40604 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1015.g40604 ⟨trivial, trivial, trivial, trivial⟩

theorem a40605 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40605 ⟨trivial, a40604, trivial⟩

theorem a40606 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1015.g40606 ⟨a40605, trivial⟩

theorem a40607 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1015.g40607 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40608 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1015.g40608 ⟨trivial, trivial, a40607, trivial⟩

theorem a40609 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1015.g40609 ⟨trivial, trivial, trivial, trivial⟩

theorem a40610 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1015.g40610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a40609, trivial⟩

theorem a40611 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1015.g40611 ⟨a40610, trivial, trivial, trivial⟩

theorem a40612 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40612 ⟨trivial, a40611, trivial⟩

theorem a40613 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1015.g40613 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40614 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1015.g40614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a40615 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40615 ⟨trivial, a40614, trivial⟩

theorem a40616 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1015.g40616 ⟨trivial, a40615, trivial, trivial, trivial, trivial, trivial, a40613, trivial⟩

theorem a40617 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1015.g40617 ⟨a40616, a40612, a40608, trivial, trivial⟩

theorem a40618 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1015.g40618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40619 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1015.g40619 ⟨a40618, trivial, trivial, trivial, trivial⟩

theorem a40620 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40620 ⟨trivial, a40619, trivial⟩

theorem a40621 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1015.g40621 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40622 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1015.g40622 ⟨a40621, a40620, trivial, trivial, trivial⟩

theorem a40623 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40623 ⟨trivial, a40622, trivial⟩

theorem a40624 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40624 ⟨trivial, a40623, trivial⟩

theorem a40625 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1015.g40625 ⟨trivial, trivial, trivial⟩

theorem a40626 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1015.g40626 ⟨trivial, a40625, trivial, trivial, trivial, trivial⟩

theorem a40627 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1015.g40627 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40628 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40628 ⟨trivial, a40627, trivial⟩

theorem a40629 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40629 ⟨trivial, a40628, trivial⟩

theorem a40630 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1015.g40630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40631 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40631 ⟨trivial, a40630, trivial⟩

theorem a40632 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1015.g40632 ⟨trivial, a40631, a40629, trivial, trivial, trivial, trivial, a40626, trivial⟩

theorem a40633 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block1015.g40633 ⟨a40632, trivial, a40624, trivial, trivial, a40617, trivial⟩

theorem a40634 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1015.g40634 ⟨a40633, a40606, a40603, trivial⟩

theorem a40635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1015.g40635 ⟨trivial, trivial, trivial, trivial⟩

theorem a40636 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1015.g40636 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a40637 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1015.g40637 ⟨a40636, trivial, a40635, trivial⟩

theorem a40638 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1015.g40638 ⟨trivial, a40637, trivial⟩

theorem a40639 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1015.g40639 ⟨a40638, a40634, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
