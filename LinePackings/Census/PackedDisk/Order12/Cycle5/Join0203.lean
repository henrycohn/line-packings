module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0812
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0813
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0814
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0815
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0202

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a32480 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0812.g32480 ⟨a32479, a32476, a32469, a32462, trivial, trivial, a32459, trivial⟩

theorem a32481 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0812.g32481 ⟨a32480, a32455, trivial, trivial⟩

theorem a32482 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0812.g32482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32483 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0812.g32483 ⟨a32482, trivial, trivial, trivial, trivial⟩

theorem a32484 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0812.g32484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32485 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32485 ⟨trivial, a32484, trivial⟩

theorem a32486 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32486 ⟨trivial, a32485, trivial⟩

theorem a32487 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0812.g32487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32488 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0812.g32488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32487, trivial⟩

theorem a32489 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0812.g32489 ⟨a32488, a32486, a32483, trivial⟩

theorem a32490 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32490 ⟨trivial, a32489, trivial⟩

theorem a32491 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32491 ⟨trivial, a32490, trivial⟩

theorem a32492 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0812.g32492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32493 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0812.g32493 ⟨a32492, trivial, trivial, trivial, trivial⟩

theorem a32494 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0812.g32494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32495 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32495 ⟨trivial, a32494, trivial⟩

theorem a32496 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32496 ⟨trivial, a32495, trivial⟩

theorem a32497 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0812.g32497 ⟨trivial, trivial, trivial, trivial⟩

theorem a32498 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0812.g32498 ⟨a32497, trivial⟩

theorem a32499 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0812.g32499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32500 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0812.g32500 ⟨a32499, a32498, a32496, trivial, trivial, trivial, a32493, trivial⟩

theorem a32501 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0812.g32501 ⟨a32500, a32491, trivial, trivial⟩

theorem a32502 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0812.g32502 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32503 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32503 ⟨trivial, a32502, trivial⟩

theorem a32504 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0812.g32504 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32505 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0812.g32505 ⟨a32504, a32503, trivial, trivial, trivial, trivial⟩

theorem a32506 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0812.g32506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32507 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32507 ⟨trivial, a32506, trivial⟩

theorem a32508 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32508 ⟨trivial, a32507, trivial⟩

theorem a32509 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0812.g32509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32510 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0812.g32510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32511 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32511 ⟨trivial, a32510, trivial⟩

theorem a32512 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0812.g32512 ⟨trivial, a32511, trivial, trivial, trivial, trivial, a32509, trivial⟩

theorem a32513 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0812.g32513 ⟨a32512, a32508, a32505, trivial⟩

theorem a32514 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0812.g32514 ⟨trivial, a32513, trivial⟩

theorem a32515 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0812.g32515 ⟨trivial, trivial, trivial, trivial⟩

theorem a32516 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0812.g32516 ⟨a32515, a32514, trivial⟩

theorem a32517 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0812.g32517 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32518 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0812.g32518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32519 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0812.g32519 ⟨a32518, trivial, trivial, a32517, trivial⟩

theorem a32520 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0813.g32520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32521 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0813.g32521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32522 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32522 ⟨trivial, a32521, trivial⟩

theorem a32523 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0813.g32523 ⟨trivial, a32522, trivial, a32520, trivial⟩

theorem a32524 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32524 ⟨trivial, a32523, trivial⟩

theorem a32525 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32525 ⟨trivial, a32524, trivial⟩

theorem a32526 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0813.g32526 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32527 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0813.g32527 ⟨trivial, trivial, a32526, trivial⟩

theorem a32528 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32528 ⟨trivial, a32527, trivial⟩

theorem a32529 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0813.g32529 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32530 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0813.g32530 ⟨a32529, a32528, a32525, trivial, trivial, trivial, a32519, trivial⟩

theorem a32531 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0813.g32531 ⟨a32530, a32516, trivial, trivial⟩

theorem a32532 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0813.g32532 ⟨trivial, trivial, trivial, trivial⟩

theorem a32533 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32533 ⟨trivial, a32532, trivial⟩

theorem a32534 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0813.g32534 ⟨a32533, a32531, trivial⟩

theorem a32535 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0813.g32535 ⟨trivial, trivial, trivial, trivial⟩

theorem a32536 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0813.g32536 ⟨trivial, trivial, trivial, trivial⟩

theorem a32537 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32537 ⟨trivial, a32536, trivial⟩

theorem a32538 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0813.g32538 ⟨trivial, a32537, a32535, trivial⟩

theorem a32539 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0813.g32539 ⟨a32538, a32534, a32501, trivial⟩

theorem a32540 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0813.g32540 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32541 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0813.g32541 ⟨trivial, trivial, trivial, a32540, trivial⟩

theorem a32542 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0813.g32542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32543 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0813.g32543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32544 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0813.g32544 ⟨a32543, trivial, a32542, trivial⟩

theorem a32545 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32545 ⟨trivial, a32544, trivial⟩

theorem a32546 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0813.g32546 ⟨trivial, trivial, trivial, trivial⟩

theorem a32547 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0813.g32547 ⟨a32546, trivial⟩

theorem a32548 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 127 Block0813.g32548 ⟨a32547, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32549 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0813.g32549 ⟨a32548, a32545, a32541, trivial, trivial⟩

theorem a32550 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0813.g32550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32551 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32551 ⟨trivial, a32550, trivial⟩

theorem a32552 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0813.g32552 ⟨trivial, a32551, trivial, trivial, trivial⟩

theorem a32553 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0813.g32553 ⟨trivial, trivial, a32552, trivial⟩

theorem a32554 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0813.g32554 ⟨trivial, trivial, a32553, trivial, trivial⟩

theorem a32555 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0813.g32555 ⟨trivial, trivial, trivial, trivial⟩

theorem a32556 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0813.g32556 ⟨trivial, a32555, trivial⟩

theorem a32557 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0813.g32557 ⟨trivial, a32556, trivial, trivial, trivial⟩

theorem a32558 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0813.g32558 ⟨trivial, trivial, trivial, trivial⟩

theorem a32559 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0813.g32559 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32560 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0814.g32560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32561 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0814.g32561 ⟨a32560, trivial, a32559, trivial⟩

theorem a32562 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0814.g32562 ⟨trivial, a32561, trivial⟩

theorem a32563 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0814.g32563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32564 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0814.g32564 ⟨a32563, a32562, a32558, trivial, trivial⟩

theorem a32565 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0814.g32565 ⟨trivial, a32564, trivial⟩

theorem a32566 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0814.g32566 ⟨trivial, a32565, a32557, trivial⟩

theorem a32567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0814.g32567 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32568 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0814.g32568 ⟨trivial, trivial, a32567, trivial⟩

theorem a32569 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0814.g32569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32570 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0814.g32570 ⟨a32569, a32568, trivial, trivial⟩

theorem a32571 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0814.g32571 ⟨trivial, a32570, trivial⟩

theorem a32572 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0814.g32572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32573 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0814.g32573 ⟨trivial, trivial, trivial⟩

theorem a32574 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0814.g32574 ⟨trivial, a32573, trivial, trivial, trivial, trivial, trivial, a32572, trivial⟩

theorem a32575 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0814.g32575 ⟨a32574, a32571, a32566, a32554, trivial, trivial, a32549, trivial⟩

theorem a32576 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0814.g32576 ⟨a32575, a32539, a32481, trivial⟩

theorem a32577 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0814.g32577 ⟨trivial, trivial, trivial, trivial⟩

theorem a32578 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0814.g32578 ⟨trivial, trivial, trivial, trivial⟩

theorem a32579 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0814.g32579 ⟨trivial, a32578, trivial⟩

theorem a32580 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0814.g32580 ⟨trivial, a32579, trivial, trivial⟩

theorem a32581 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0814.g32581 ⟨trivial, a32580, a32577, trivial⟩

theorem a32582 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0814.g32582 ⟨trivial, a32581, trivial⟩

theorem a32583 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0814.g32583 ⟨a32582, a32576, trivial⟩

theorem a32584 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0814.g32584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32585 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0814.g32585 ⟨trivial, a32584, trivial, trivial⟩

theorem a32586 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0814.g32586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32587 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0814.g32587 ⟨a32586, a32585, trivial, trivial⟩

theorem a32588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0814.g32588 ⟨trivial, trivial, trivial, trivial⟩

theorem a32589 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0814.g32589 ⟨trivial, trivial, trivial, trivial⟩

theorem a32590 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0814.g32590 ⟨trivial, trivial, trivial, trivial⟩

theorem a32591 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0814.g32591 ⟨trivial, a32590, trivial⟩

theorem a32592 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0814.g32592 ⟨trivial, a32591, trivial, a32589, trivial⟩

theorem a32593 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0814.g32593 ⟨trivial, trivial, trivial, trivial⟩

theorem a32594 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0814.g32594 ⟨trivial, a32593, trivial⟩

theorem a32595 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0814.g32595 ⟨trivial, a32594, a32592, a32588, trivial⟩

theorem a32596 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0814.g32596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32597 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0814.g32597 ⟨a32596, a32595, a32587, trivial⟩

theorem a32598 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0814.g32598 ⟨trivial, trivial, trivial, trivial⟩

theorem a32599 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0814.g32599 ⟨trivial, trivial, a32598, trivial⟩

theorem a32600 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0815.g32600 ⟨trivial, trivial, trivial, trivial⟩

theorem a32601 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0815.g32601 ⟨trivial, a32600, trivial⟩

theorem a32602 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0815.g32602 ⟨trivial, a32601, a32599, trivial, trivial⟩

theorem a32603 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0815.g32603 ⟨trivial, trivial, trivial, trivial⟩

theorem a32604 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0815.g32604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32605 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0815.g32605 ⟨trivial, trivial, a32604, trivial, trivial⟩

theorem a32606 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0815.g32606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32607 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0815.g32607 ⟨a32606, a32605, trivial, trivial⟩

theorem a32608 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0815.g32608 ⟨trivial, trivial, trivial, trivial⟩

theorem a32609 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0815.g32609 ⟨trivial, trivial, trivial, trivial⟩

theorem a32610 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0815.g32610 ⟨trivial, trivial, a32609, trivial⟩

theorem a32611 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0815.g32611 ⟨trivial, trivial, trivial, trivial⟩

theorem a32612 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0815.g32612 ⟨trivial, a32611, trivial⟩

theorem a32613 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0815.g32613 ⟨trivial, a32612, a32610, a32608, trivial⟩

theorem a32614 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0815.g32614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32615 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0815.g32615 ⟨trivial, trivial, a32614, trivial⟩

theorem a32616 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0815.g32616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32617 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0815.g32617 ⟨a32616, a32615, trivial, trivial⟩

theorem a32618 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0815.g32618 ⟨trivial, a32617, trivial⟩

theorem a32619 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0815.g32619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32620 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0815.g32620 ⟨a32619, a32618, a32613, a32607, trivial⟩

theorem a32621 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0815.g32621 ⟨trivial, a32620, trivial⟩

theorem a32622 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0815.g32622 ⟨trivial, trivial, trivial, trivial⟩

theorem a32623 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0815.g32623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32624 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0815.g32624 ⟨a32623, trivial⟩

theorem a32625 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 126 Block0815.g32625 ⟨a32624, trivial, trivial, trivial, trivial, trivial, trivial, a32622, trivial⟩

theorem a32626 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0815.g32626 ⟨a32625, a32621, a32603, a32602, trivial, trivial, trivial, a32597, trivial⟩

theorem a32627 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0815.g32627 ⟨a32626, a32583, a32440, a32421, a32416, trivial⟩

theorem a32628 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0815.g32628 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32629 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0815.g32629 ⟨trivial, trivial, trivial, trivial⟩

theorem a32630 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0815.g32630 ⟨trivial, trivial, a32629, trivial⟩

theorem a32631 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0815.g32631 ⟨trivial, trivial, trivial, trivial⟩

theorem a32632 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0815.g32632 ⟨trivial, a32631, trivial⟩

theorem a32633 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0815.g32633 ⟨trivial, a32632, a32630, trivial, trivial⟩

theorem a32634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0815.g32634 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32635 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0815.g32635 ⟨a32634, trivial, trivial⟩

theorem a32636 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0815.g32636 ⟨trivial, a32635, trivial⟩

theorem a32637 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0815.g32637 ⟨trivial, trivial, trivial⟩

theorem a32638 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0815.g32638 ⟨trivial, a32637, trivial⟩

theorem a32639 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0815.g32639 ⟨trivial, a32638, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
