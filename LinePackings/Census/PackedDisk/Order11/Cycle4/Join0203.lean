module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0812
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0813
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0814
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0815
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0202

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a32480 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0812.g32480 ⟨a32479, a32475, trivial⟩

theorem a32481 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0812.g32481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32482 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0812.g32482 ⟨trivial, trivial, trivial, a32481, trivial⟩

theorem a32483 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0812.g32483 ⟨trivial, a32482, trivial⟩

theorem a32484 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0812.g32484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32485 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0812.g32485 ⟨trivial, trivial, trivial, a32484, trivial⟩

theorem a32486 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0812.g32486 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32487 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0812.g32487 ⟨trivial, a32486, trivial⟩

theorem a32488 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0812.g32488 ⟨trivial, a32487, trivial, trivial, trivial, trivial, a32485, trivial⟩

theorem a32489 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0812.g32489 ⟨a32488, a32483, trivial, trivial, trivial, trivial⟩

theorem a32490 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0812.g32490 ⟨a32489, a32480, a32474, trivial⟩

theorem a32491 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0812.g32491 ⟨trivial, trivial, trivial⟩

theorem a32492 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0812.g32492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32493 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0812.g32493 ⟨a32492, a32491, trivial, trivial, trivial, trivial⟩

theorem a32494 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0812.g32494 ⟨trivial, trivial, a32493, trivial⟩

theorem a32495 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0812.g32495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32496 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0812.g32496 ⟨a32495, trivial, trivial, trivial⟩

theorem a32497 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0812.g32497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32498 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0812.g32498 ⟨trivial, trivial, a32497, trivial⟩

theorem a32499 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0812.g32499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32500 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0812.g32500 ⟨trivial, a32499, trivial⟩

theorem a32501 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0812.g32501 ⟨trivial, a32500, trivial, trivial, trivial, trivial, a32498, trivial⟩

theorem a32502 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0812.g32502 ⟨a32501, a32496, a32494, trivial⟩

theorem a32503 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0812.g32503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32504 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0812.g32504 ⟨trivial, trivial, trivial, trivial⟩

theorem a32505 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0812.g32505 ⟨trivial, a32504, trivial⟩

theorem a32506 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0812.g32506 ⟨trivial, a32505, trivial, trivial⟩

theorem a32507 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0812.g32507 ⟨trivial, trivial, trivial, trivial⟩

theorem a32508 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0812.g32508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32509 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0812.g32509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32510 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0812.g32510 ⟨trivial, trivial, a32509, trivial⟩

theorem a32511 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0812.g32511 ⟨trivial, a32510, trivial⟩

theorem a32512 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0812.g32512 ⟨trivial, a32511, a32508, a32507, trivial⟩

theorem a32513 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0812.g32513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32514 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0812.g32514 ⟨trivial, a32513, trivial⟩

theorem a32515 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0812.g32515 ⟨trivial, a32514, trivial, trivial, trivial, trivial⟩

theorem a32516 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0812.g32516 ⟨trivial, a32515, trivial⟩

theorem a32517 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0812.g32517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32518 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0812.g32518 ⟨a32517, a32516, trivial, trivial, trivial, trivial, trivial, a32512, trivial⟩

theorem a32519 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0812.g32519 ⟨a32518, a32506, a32503, trivial, a32502, trivial⟩

theorem a32520 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0813.g32520 ⟨a32519, a32490, trivial⟩

theorem a32521 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0813.g32521 ⟨trivial, trivial, trivial, trivial⟩

theorem a32522 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0813.g32522 ⟨trivial, a32521, trivial⟩

theorem a32523 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0813.g32523 ⟨trivial, a32522, trivial⟩

theorem a32524 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0813.g32524 ⟨a32523, a32520, trivial⟩

theorem a32525 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0813.g32525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32526 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0813.g32526 ⟨a32525, trivial, trivial, trivial, trivial, trivial⟩

theorem a32527 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0813.g32527 ⟨trivial, a32526, trivial⟩

theorem a32528 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0813.g32528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32529 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0813.g32529 ⟨trivial, trivial, trivial, trivial, trivial, a32528, trivial⟩

theorem a32530 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0813.g32530 ⟨a32529, a32527, trivial, trivial, trivial, trivial⟩

theorem a32531 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0813.g32531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32532 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0813.g32532 ⟨a32531, trivial, a32530, trivial⟩

theorem a32533 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0813.g32533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32534 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0813.g32534 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32535 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0813.g32535 ⟨a32534, trivial, a32533, trivial⟩

theorem a32536 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0813.g32536 ⟨trivial, trivial, trivial⟩

theorem a32537 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0813.g32537 ⟨trivial, a32536, trivial, trivial, trivial, trivial⟩

theorem a32538 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0813.g32538 ⟨a32537, a32535, a32532, trivial⟩

theorem a32539 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0813.g32539 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32540 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0813.g32540 ⟨trivial, a32539, trivial⟩

theorem a32541 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0813.g32541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32542 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0813.g32542 ⟨a32541, a32540, trivial, trivial, trivial, trivial⟩

theorem a32543 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0813.g32543 ⟨trivial, trivial, a32542, trivial⟩

theorem a32544 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0813.g32544 ⟨trivial, trivial, a32543, trivial⟩

theorem a32545 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0813.g32545 ⟨trivial, a32544, trivial⟩

theorem a32546 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0813.g32546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32547 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0813.g32547 ⟨trivial, a32546, trivial⟩

theorem a32548 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0813.g32548 ⟨trivial, a32547, trivial, trivial, trivial, trivial, trivial⟩

theorem a32549 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0813.g32549 ⟨trivial, trivial, a32548, trivial⟩

theorem a32550 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0813.g32550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32551 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0813.g32551 ⟨trivial, a32550, a32549, trivial⟩

theorem a32552 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0813.g32552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32553 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0813.g32553 ⟨trivial, trivial, a32552, trivial⟩

theorem a32554 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0813.g32554 ⟨trivial, trivial, trivial, a32553, trivial⟩

theorem a32555 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0813.g32555 ⟨trivial, a32554, trivial⟩

theorem a32556 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0813.g32556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32557 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0813.g32557 ⟨a32556, a32555, trivial, trivial, trivial, trivial, a32551, trivial⟩

theorem a32558 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0813.g32558 ⟨a32557, a32545, a32538, trivial⟩

theorem a32559 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0813.g32559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32560 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0814.g32560 ⟨trivial, trivial, a32559, trivial⟩

theorem a32561 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0814.g32561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32562 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0814.g32562 ⟨trivial, a32561, trivial⟩

theorem a32563 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0814.g32563 ⟨trivial, a32562, a32560, trivial⟩

theorem a32564 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0814.g32564 ⟨trivial, trivial, trivial⟩

theorem a32565 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0814.g32565 ⟨trivial, trivial, trivial⟩

theorem a32566 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0814.g32566 ⟨trivial, a32565, trivial⟩

theorem a32567 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0814.g32567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32568 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0814.g32568 ⟨a32567, a32566, a32564, trivial⟩

theorem a32569 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0814.g32569 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32570 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0814.g32570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32571 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0814.g32571 ⟨a32570, trivial, trivial, a32569, trivial⟩

theorem a32572 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0814.g32572 ⟨trivial, trivial, trivial, trivial⟩

theorem a32573 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0814.g32573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32574 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0814.g32574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32575 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0814.g32575 ⟨a32574, trivial, trivial, a32573, trivial⟩

theorem a32576 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0814.g32576 ⟨trivial, a32575, trivial⟩

theorem a32577 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0814.g32577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32578 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0814.g32578 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32579 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0814.g32579 ⟨trivial, a32578, trivial⟩

theorem a32580 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0814.g32580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32581 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0814.g32581 ⟨a32580, a32579, trivial, trivial, trivial, trivial, a32577, trivial⟩

theorem a32582 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0814.g32582 ⟨a32581, a32576, a32572, a32571, trivial⟩

theorem a32583 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0814.g32583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32584 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0814.g32584 ⟨a32583, trivial⟩

theorem a32585 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0814.g32585 ⟨a32584, a32582, trivial⟩

theorem a32586 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0814.g32586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32587 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0814.g32587 ⟨a32586, trivial⟩

theorem a32588 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0814.g32588 ⟨trivial, a32587, trivial, trivial⟩

theorem a32589 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0814.g32589 ⟨a32588, a32585, a32568, trivial⟩

theorem a32590 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0814.g32590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32591 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0814.g32591 ⟨trivial, trivial, trivial, a32590, trivial⟩

theorem a32592 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0814.g32592 ⟨trivial, trivial, trivial, trivial⟩

theorem a32593 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0814.g32593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32594 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0814.g32594 ⟨trivial, a32593, trivial⟩

theorem a32595 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0814.g32595 ⟨trivial, a32594, trivial, trivial, trivial, trivial, trivial⟩

theorem a32596 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0814.g32596 ⟨a32595, a32592, a32591, trivial⟩

theorem a32597 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0814.g32597 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32598 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0814.g32598 ⟨trivial, trivial, trivial, a32597, trivial⟩

theorem a32599 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0814.g32599 ⟨trivial, trivial, trivial, trivial⟩

theorem a32600 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0815.g32600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32601 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0815.g32601 ⟨a32600, a32599, a32598, trivial⟩

theorem a32602 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0815.g32602 ⟨trivial, a32601, trivial⟩

theorem a32603 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0815.g32603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32604 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0815.g32604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32605 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0815.g32605 ⟨trivial, a32604, a32603, trivial⟩

theorem a32606 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0815.g32606 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32607 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0815.g32607 ⟨trivial, a32606, trivial⟩

theorem a32608 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0815.g32608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32609 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0815.g32609 ⟨a32608, a32607, trivial, trivial, trivial, trivial, a32605, trivial⟩

theorem a32610 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0815.g32610 ⟨a32609, a32602, a32596, trivial⟩

theorem a32611 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0815.g32611 ⟨trivial, a32610, trivial⟩

theorem a32612 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0815.g32612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32613 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0815.g32613 ⟨trivial, trivial, trivial, a32612, trivial⟩

theorem a32614 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0815.g32614 ⟨trivial, trivial, a32613, trivial⟩

theorem a32615 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0815.g32615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32616 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0815.g32616 ⟨trivial, trivial, trivial, a32615, trivial⟩

theorem a32617 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0815.g32617 ⟨trivial, trivial, a32616, trivial⟩

theorem a32618 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0815.g32618 ⟨trivial, a32617, trivial⟩

theorem a32619 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0815.g32619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32620 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0815.g32620 ⟨a32619, a32618, trivial, a32614, trivial⟩

theorem a32621 : GoodAt (mkPar 11 4) tab11 [2, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0815.g32621 ⟨trivial, trivial, trivial, trivial⟩

theorem a32622 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0815.g32622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32623 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0815.g32623 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32624 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0815.g32624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32625 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0815.g32625 ⟨trivial, a32624, trivial⟩

theorem a32626 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0815.g32626 ⟨trivial, a32625, trivial, trivial, a32623, trivial⟩

theorem a32627 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0815.g32627 ⟨a32626, trivial⟩

theorem a32628 : GoodAt (mkPar 11 4) tab11 [3, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0815.g32628 ⟨trivial, a32627, a32622, trivial⟩

theorem a32629 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0815.g32629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32630 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0815.g32630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32631 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0815.g32631 ⟨trivial, a32630, trivial⟩

theorem a32632 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0815.g32632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32633 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0815.g32633 ⟨a32632, a32631, trivial, a32629, trivial⟩

theorem a32634 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0815.g32634 ⟨trivial, a32633, trivial⟩

theorem a32635 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0815.g32635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32636 : GoodAt (mkPar 11 4) tab11 [5, 5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0815.g32636 ⟨trivial, trivial, trivial, trivial, a32635, trivial⟩

theorem a32637 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0815.g32637 ⟨a32636, a32634, a32628, a32621, trivial, a32620, trivial⟩

theorem a32638 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0815.g32638 ⟨a32637, a32611, a32589, a32563, trivial, a32558, trivial⟩

theorem a32639 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0815.g32639 ⟨a32638, a32524, a32465, a32393, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
