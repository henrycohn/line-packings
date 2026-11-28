module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2312
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2313
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2314
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2315
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0577

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a92480 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2312.g92480 ⟨trivial, trivial, trivial⟩

theorem a92481 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2312.g92481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92482 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2312.g92482 ⟨trivial, trivial, trivial, trivial, trivial, a92481, trivial⟩

theorem a92483 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2312.g92483 ⟨a92482, a92480, trivial, trivial, trivial, a92479, trivial⟩

theorem a92484 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2312.g92484 ⟨a92483, a92476, trivial, trivial⟩

theorem a92485 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92485 ⟨trivial, a92484, trivial⟩

theorem a92486 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2312.g92486 ⟨trivial, trivial, trivial, trivial⟩

theorem a92487 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2312.g92487 ⟨trivial, trivial, trivial, a92486, trivial⟩

theorem a92488 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2312.g92488 ⟨a92487, a92485, trivial, a92475, trivial⟩

theorem a92489 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2312.g92489 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92490 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92490 ⟨trivial, a92489, trivial⟩

theorem a92491 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92491 ⟨trivial, a92490, trivial⟩

theorem a92492 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92492 ⟨trivial, a92491, trivial⟩

theorem a92493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92493 ⟨trivial, a92492, trivial⟩

theorem a92494 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92494 ⟨trivial, a92493, trivial⟩

theorem a92495 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2312.g92495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92496 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2312.g92496 ⟨a92495, a92494, trivial, trivial⟩

theorem a92497 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2312.g92497 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92498 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2312.g92498 ⟨trivial, trivial, trivial, trivial⟩

theorem a92499 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92499 ⟨trivial, a92498, trivial⟩

theorem a92500 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2312.g92500 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92501 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 4 Block2312.g92501 ⟨a92500, a92499, trivial, a92497, a92496, trivial⟩

theorem a92502 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2312.g92502 ⟨a92501, a92488, trivial⟩

theorem a92503 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2312.g92503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2312.g92504 ⟨a92503, trivial, trivial, trivial, trivial, trivial⟩

theorem a92505 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92505 ⟨trivial, a92504, trivial⟩

theorem a92506 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92506 ⟨trivial, a92505, trivial⟩

theorem a92507 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92507 ⟨trivial, a92506, trivial⟩

theorem a92508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2312.g92508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92509 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92509 ⟨trivial, a92508, trivial⟩

theorem a92510 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92510 ⟨trivial, a92509, trivial⟩

theorem a92511 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92511 ⟨trivial, a92510, trivial⟩

theorem a92512 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92512 ⟨trivial, a92511, trivial⟩

theorem a92513 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2312.g92513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92514 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2312.g92514 ⟨a92513, a92512, trivial, a92507, trivial⟩

theorem a92515 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2312.g92515 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92516 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92516 ⟨trivial, a92515, trivial⟩

theorem a92517 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92517 ⟨trivial, a92516, trivial⟩

theorem a92518 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2312.g92518 ⟨trivial, a92517, trivial⟩

theorem a92519 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2312.g92519 ⟨trivial, trivial, trivial, trivial, a92518, trivial⟩

theorem a92520 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2313.g92520 ⟨a92519, a92514, trivial⟩

theorem a92521 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2313.g92521 ⟨trivial, trivial, trivial, trivial⟩

theorem a92522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2313.g92522 ⟨trivial, a92521, trivial, trivial, trivial, trivial⟩

theorem a92523 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2313.g92523 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92524 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2313.g92524 ⟨trivial, a92523, trivial⟩

theorem a92525 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2313.g92525 ⟨trivial, a92524, trivial, a92522, trivial⟩

theorem a92526 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2313.g92526 ⟨trivial, a92525, trivial⟩

theorem a92527 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2313.g92527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92528 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2313.g92528 ⟨a92527, trivial, a92526, trivial⟩

theorem a92529 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2313.g92529 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92530 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2313.g92530 ⟨trivial, a92529, trivial⟩

theorem a92531 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2313.g92531 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2313.g92532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2313.g92533 ⟨trivial, trivial, trivial, a92532, trivial⟩

theorem a92534 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2313.g92534 ⟨trivial, a92533, trivial⟩

theorem a92535 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2313.g92535 ⟨trivial, trivial, a92534, trivial⟩

theorem a92536 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2313.g92536 ⟨trivial, a92535, trivial⟩

theorem a92537 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2313.g92537 ⟨trivial, trivial, trivial⟩

theorem a92538 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2313.g92538 ⟨trivial, trivial, a92537, trivial⟩

theorem a92539 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2313.g92539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92538, trivial⟩

theorem a92540 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block2313.g92540 ⟨a92539, a92536, trivial, a92531, a92530, trivial, trivial, a92528, trivial⟩

theorem a92541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2313.g92541 ⟨a92540, trivial, a92520, trivial, trivial⟩

theorem a92542 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2313.g92542 ⟨trivial, trivial, trivial⟩

theorem a92543 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2313.g92543 ⟨trivial, trivial, trivial⟩

theorem a92544 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2313.g92544 ⟨trivial, a92543, trivial⟩

theorem a92545 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2313.g92545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92546 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2313.g92546 ⟨a92545, a92544, trivial, trivial, trivial⟩

theorem a92547 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2313.g92547 ⟨trivial, trivial, trivial⟩

theorem a92548 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2313.g92548 ⟨trivial, a92547, trivial⟩

theorem a92549 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2313.g92549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92550 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2313.g92550 ⟨a92549, a92548, trivial, trivial, trivial⟩

theorem a92551 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2313.g92551 ⟨trivial, a92550, trivial⟩

theorem a92552 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2313.g92552 ⟨trivial, a92551, trivial, a92546, trivial⟩

theorem a92553 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2313.g92553 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92554 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2313.g92554 ⟨a92553, a92552, trivial⟩

theorem a92555 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2313.g92555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92556 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2313.g92556 ⟨a92555, trivial, trivial, trivial⟩

theorem a92557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2313.g92557 ⟨trivial, trivial, trivial, trivial⟩

theorem a92558 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2313.g92558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a92557, trivial⟩

theorem a92559 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2313.g92559 ⟨a92558, trivial, trivial, trivial⟩

theorem a92560 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92560 ⟨trivial, a92559, trivial⟩

theorem a92561 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2314.g92561 ⟨trivial, a92560, trivial, a92556, trivial⟩

theorem a92562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2314.g92562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92563 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92563 ⟨trivial, a92562, trivial⟩

theorem a92564 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92564 ⟨trivial, a92563, trivial⟩

theorem a92565 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92565 ⟨trivial, a92564, trivial⟩

theorem a92566 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2314.g92566 ⟨trivial, trivial, trivial, a92565, trivial⟩

theorem a92567 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2314.g92567 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92568 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2314.g92568 ⟨a92567, a92566, trivial⟩

theorem a92569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2314.g92569 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92570 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2314.g92570 ⟨trivial, trivial, trivial, a92569, trivial⟩

theorem a92571 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92571 ⟨trivial, a92570, trivial⟩

theorem a92572 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2314.g92572 ⟨trivial, trivial, a92571, trivial⟩

theorem a92573 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2314.g92573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92574 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92574 ⟨trivial, a92573, trivial⟩

theorem a92575 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92575 ⟨trivial, a92574, trivial⟩

theorem a92576 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92576 ⟨trivial, a92575, trivial⟩

theorem a92577 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2314.g92577 ⟨trivial, trivial, trivial, trivial⟩

theorem a92578 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2314.g92578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92577, trivial⟩

theorem a92579 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2314.g92579 ⟨a92578, a92576, trivial, trivial, trivial, trivial, a92572, trivial⟩

theorem a92580 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2314.g92580 ⟨a92579, a92568, trivial, trivial⟩

theorem a92581 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92581 ⟨trivial, a92580, trivial⟩

theorem a92582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2314.g92582 ⟨trivial, trivial, trivial⟩

theorem a92583 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92583 ⟨trivial, a92582, trivial⟩

theorem a92584 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2314.g92584 ⟨trivial, trivial, trivial, trivial, a92583, trivial⟩

theorem a92585 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2314.g92585 ⟨trivial, trivial, a92584, trivial⟩

theorem a92586 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2314.g92586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92587 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2314.g92587 ⟨trivial, trivial, trivial, a92586, trivial⟩

theorem a92588 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92588 ⟨trivial, a92587, trivial⟩

theorem a92589 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2314.g92589 ⟨trivial, trivial, a92588, trivial⟩

theorem a92590 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92590 ⟨trivial, a92589, trivial⟩

theorem a92591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2314.g92591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92592 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2314.g92592 ⟨a92591, trivial⟩

theorem a92593 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2314.g92593 ⟨trivial, trivial, a92592, trivial⟩

theorem a92594 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2314.g92594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92593, trivial⟩

theorem a92595 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2314.g92595 ⟨a92594, a92590, trivial, a92585, trivial, trivial⟩

theorem a92596 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2314.g92596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92597 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2314.g92597 ⟨trivial, a92596, trivial⟩

theorem a92598 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2314.g92598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92599 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2314.g92599 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92600 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92600 ⟨trivial, a92599, trivial⟩

theorem a92601 : GoodAt (mkPar 12 5) tab12 [6, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2315.g92601 ⟨trivial, a92600, trivial, a92598, trivial⟩

theorem a92602 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2315.g92602 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92603 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2315.g92603 ⟨trivial, trivial, a92602, trivial⟩

theorem a92604 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2315.g92604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92605 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92605 ⟨trivial, a92604, trivial⟩

theorem a92606 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92606 ⟨trivial, a92605, trivial⟩

theorem a92607 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92607 ⟨trivial, a92606, trivial⟩

theorem a92608 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2315.g92608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92609 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2315.g92609 ⟨a92608, a92607, a92603, trivial, trivial⟩

theorem a92610 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92610 ⟨trivial, a92609, trivial⟩

theorem a92611 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2315.g92611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92612 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2315.g92612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92611, trivial⟩

theorem a92613 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block2315.g92613 ⟨a92612, a92610, trivial, a92601, a92597, trivial, trivial, trivial, trivial, a92595, trivial⟩

theorem a92614 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2315.g92614 ⟨a92613, a92581, a92561, a92554, a92542, trivial, trivial, a92541, trivial⟩

theorem a92615 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2315.g92615 ⟨a92614, a92502, trivial, trivial⟩

theorem a92616 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2315.g92616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92617 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92617 ⟨trivial, a92616, trivial⟩

theorem a92618 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2315.g92618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92619 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2315.g92619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a92618, trivial⟩

theorem a92620 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2315.g92620 ⟨a92619, a92617, trivial, trivial⟩

theorem a92621 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92621 ⟨trivial, a92620, trivial⟩

theorem a92622 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2315.g92622 ⟨a92621, a92615, trivial⟩

theorem a92623 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2315.g92623 ⟨trivial, trivial, trivial, trivial⟩

theorem a92624 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2315.g92624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a92625 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 26 Block2315.g92625 ⟨trivial, trivial, a92624, trivial, a92623, trivial⟩

theorem a92626 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2315.g92626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92627 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2315.g92627 ⟨a92626, a92625, trivial⟩

theorem a92628 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2315.g92628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a92629 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92629 ⟨trivial, a92628, trivial⟩

theorem a92630 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2315.g92630 ⟨a92629, trivial⟩

theorem a92631 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92631 ⟨trivial, a92630, trivial⟩

theorem a92632 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2315.g92632 ⟨trivial, trivial, trivial, a92631, trivial⟩

theorem a92633 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92633 ⟨trivial, a92632, trivial⟩

theorem a92634 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2315.g92634 ⟨trivial, trivial, trivial, trivial⟩

theorem a92635 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2315.g92635 ⟨a92634, trivial⟩

theorem a92636 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2315.g92636 ⟨trivial, a92635, trivial⟩

theorem a92637 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2315.g92637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a92636, trivial⟩

theorem a92638 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2315.g92638 ⟨a92637, trivial, a92633, trivial, trivial⟩

theorem a92639 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 1, 0, 0, 0, 4, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2315.g92639 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
