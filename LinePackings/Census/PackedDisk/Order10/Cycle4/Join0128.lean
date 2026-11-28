module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0512
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0513
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0514
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0515
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0126
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0127

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a20480 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20480 ⟨trivial, a20479, trivial⟩

theorem a20481 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0512.g20481 ⟨trivial, trivial, a20480, trivial⟩

theorem a20482 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0512.g20482 ⟨trivial, trivial, trivial, trivial⟩

theorem a20483 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0512.g20483 ⟨trivial, trivial, trivial, trivial⟩

theorem a20484 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20484 ⟨trivial, a20483, trivial⟩

theorem a20485 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0512.g20485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20486 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block0512.g20486 ⟨a20485, a20484, a20482, trivial, trivial, trivial, trivial, a20481, trivial⟩

theorem a20487 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 9 Block0512.g20487 ⟨a20486, trivial, a20478, a20475, trivial, trivial⟩

theorem a20488 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20488 ⟨trivial, a20487, trivial⟩

theorem a20489 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0512.g20489 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20490 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0512.g20490 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20491 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20491 ⟨trivial, a20490, trivial⟩

theorem a20492 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block0512.g20492 ⟨trivial, a20491, trivial, trivial, trivial, trivial, trivial, a20489, trivial⟩

theorem a20493 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block0512.g20493 ⟨a20492, a20488, a20474, trivial, trivial, trivial⟩

theorem a20494 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0512.g20494 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20495 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20495 ⟨trivial, a20494, trivial⟩

theorem a20496 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0512.g20496 ⟨a20495, a20493, trivial⟩

theorem a20497 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0512.g20497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20498 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0512.g20498 ⟨a20497, trivial, trivial, trivial, trivial, trivial⟩

theorem a20499 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20499 ⟨trivial, a20498, trivial⟩

theorem a20500 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0512.g20500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20501 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block0512.g20501 ⟨a20500, a20499, trivial, trivial, trivial, trivial, trivial⟩

theorem a20502 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0512.g20502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20503 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20503 ⟨trivial, a20502, trivial⟩

theorem a20504 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0512.g20504 ⟨trivial, a20503, trivial, trivial, trivial, trivial, trivial⟩

theorem a20505 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20505 ⟨trivial, a20504, trivial⟩

theorem a20506 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0512.g20506 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20507 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0512.g20507 ⟨a20506, a20505, trivial, trivial, trivial, a20501, trivial⟩

theorem a20508 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0512.g20508 ⟨a20507, a20496, a20472, trivial, trivial, a20471, trivial⟩

theorem a20509 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0512.g20509 ⟨a20508, a20444, trivial, trivial, a20378, trivial⟩

theorem a20510 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0512.g20510 ⟨a20509, a20264, trivial⟩

theorem a20511 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0512.g20511 ⟨trivial, trivial, trivial⟩

theorem a20512 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20512 ⟨trivial, a20511, trivial⟩

theorem a20513 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0512.g20513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20514 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0512.g20514 ⟨a20513, a20512, trivial, trivial⟩

theorem a20515 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0512.g20515 ⟨a20514, trivial, trivial⟩

theorem a20516 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0512.g20516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20517 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0512.g20517 ⟨a20516, trivial, trivial⟩

theorem a20518 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0512.g20518 ⟨trivial, trivial, trivial⟩

theorem a20519 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0512.g20519 ⟨trivial, a20518, trivial⟩

theorem a20520 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0513.g20520 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20521 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0513.g20521 ⟨a20520, trivial, trivial, trivial⟩

theorem a20522 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0513.g20522 ⟨trivial, trivial, trivial⟩

theorem a20523 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20523 ⟨trivial, a20522, trivial⟩

theorem a20524 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0513.g20524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20525 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0513.g20525 ⟨a20524, a20523, trivial, trivial, trivial, a20521, trivial⟩

theorem a20526 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0513.g20526 ⟨a20525, a20519, a20517, trivial⟩

theorem a20527 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20527 ⟨trivial, a20526, trivial⟩

theorem a20528 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0513.g20528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20529 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0513.g20529 ⟨a20528, trivial, trivial, trivial⟩

theorem a20530 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0513.g20530 ⟨trivial, trivial, trivial⟩

theorem a20531 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20531 ⟨trivial, a20530, trivial⟩

theorem a20532 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0513.g20532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20533 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0513.g20533 ⟨a20532, a20531, trivial, trivial, trivial⟩

theorem a20534 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20534 ⟨trivial, a20533, trivial⟩

theorem a20535 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0513.g20535 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20536 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0513.g20536 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20537 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20537 ⟨trivial, a20536, trivial⟩

theorem a20538 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0513.g20538 ⟨trivial, a20537, trivial, trivial, a20535, trivial⟩

theorem a20539 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0513.g20539 ⟨a20538, a20534, trivial, trivial, a20529, trivial⟩

theorem a20540 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0513.g20540 ⟨a20539, a20527, a20515, trivial⟩

theorem a20541 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0513.g20541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20542 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0513.g20542 ⟨a20541, trivial, trivial, trivial⟩

theorem a20543 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0513.g20543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20544 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0513.g20544 ⟨a20543, trivial, trivial, trivial⟩

theorem a20545 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20545 ⟨trivial, a20544, trivial⟩

theorem a20546 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0513.g20546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20547 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20547 ⟨trivial, a20546, trivial⟩

theorem a20548 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block0513.g20548 ⟨trivial, a20547, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20549 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0513.g20549 ⟨a20548, a20545, trivial, a20542, trivial⟩

theorem a20550 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0513.g20550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20551 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0513.g20551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20552 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0513.g20552 ⟨a20551, trivial, trivial, trivial, trivial⟩

theorem a20553 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20553 ⟨trivial, a20552, trivial⟩

theorem a20554 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0513.g20554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20555 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0513.g20555 ⟨a20554, a20553, trivial, a20550, trivial⟩

theorem a20556 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20556 ⟨trivial, a20555, trivial⟩

theorem a20557 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0513.g20557 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20558 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0513.g20558 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20559 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0513.g20559 ⟨trivial, a20558, trivial⟩

theorem a20560 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0514.g20560 ⟨trivial, a20559, trivial, trivial, trivial, a20557, trivial⟩

theorem a20561 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0514.g20561 ⟨a20560, a20556, trivial, trivial, a20549, trivial⟩

theorem a20562 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0514.g20562 ⟨a20561, a20540, trivial⟩

theorem a20563 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0514.g20563 ⟨trivial, trivial, trivial⟩

theorem a20564 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0514.g20564 ⟨trivial, a20563, trivial, trivial⟩

theorem a20565 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0514.g20565 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20566 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0514.g20566 ⟨a20565, a20564, trivial⟩

theorem a20567 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0514.g20567 ⟨a20566, trivial⟩

theorem a20568 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0514.g20568 ⟨a20567, a20562, trivial⟩

theorem a20569 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0514.g20569 ⟨a20568, a20510, trivial⟩

theorem a20570 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0514.g20570 ⟨trivial, trivial, trivial⟩

theorem a20571 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0514.g20571 ⟨trivial, a20570, trivial⟩

theorem a20572 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0514.g20572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20573 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0514.g20573 ⟨a20572, a20571, trivial, trivial⟩

theorem a20574 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0514.g20574 ⟨a20573, trivial, trivial⟩

theorem a20575 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0514.g20575 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20576 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0514.g20576 ⟨a20575, trivial, trivial⟩

theorem a20577 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0514.g20577 ⟨trivial, trivial, trivial⟩

theorem a20578 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0514.g20578 ⟨trivial, a20577, trivial⟩

theorem a20579 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0514.g20579 ⟨trivial, a20578, trivial⟩

theorem a20580 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0514.g20580 ⟨trivial, trivial, trivial⟩

theorem a20581 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0514.g20581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20582 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0514.g20582 ⟨a20581, trivial, a20580, trivial⟩

theorem a20583 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0514.g20583 ⟨trivial, trivial, trivial⟩

theorem a20584 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0514.g20584 ⟨trivial, a20583, trivial⟩

theorem a20585 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0514.g20585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20586 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0514.g20586 ⟨trivial, trivial, trivial, trivial, trivial, a20585, trivial⟩

theorem a20587 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0514.g20587 ⟨a20586, a20584, trivial, trivial, trivial, a20582, trivial⟩

theorem a20588 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0514.g20588 ⟨a20587, a20579, a20576, trivial⟩

theorem a20589 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0514.g20589 ⟨trivial, a20588, trivial⟩

theorem a20590 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0514.g20590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20591 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0514.g20591 ⟨a20590, trivial, trivial, trivial⟩

theorem a20592 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0514.g20592 ⟨trivial, trivial, trivial⟩

theorem a20593 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0514.g20593 ⟨trivial, trivial, trivial⟩

theorem a20594 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0514.g20594 ⟨trivial, a20593, trivial⟩

theorem a20595 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0514.g20595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20596 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0514.g20596 ⟨a20595, a20594, trivial, a20592, trivial⟩

theorem a20597 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0514.g20597 ⟨trivial, a20596, trivial⟩

theorem a20598 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0514.g20598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20599 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0514.g20599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20600 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20600 ⟨trivial, a20599, trivial⟩

theorem a20601 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0515.g20601 ⟨trivial, a20600, trivial, trivial, a20598, trivial⟩

theorem a20602 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0515.g20602 ⟨a20601, a20597, trivial, trivial, a20591, trivial⟩

theorem a20603 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0515.g20603 ⟨a20602, a20589, a20574, trivial⟩

theorem a20604 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0515.g20604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20605 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0515.g20605 ⟨a20604, trivial, trivial, trivial⟩

theorem a20606 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20606 ⟨trivial, a20605, trivial⟩

theorem a20607 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0515.g20607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20608 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0515.g20608 ⟨a20607, a20606, trivial, trivial, trivial⟩

theorem a20609 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0515.g20609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20610 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20610 ⟨trivial, a20609, trivial⟩

theorem a20611 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0515.g20611 ⟨trivial, a20610, trivial, trivial, trivial⟩

theorem a20612 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20612 ⟨trivial, a20611, trivial⟩

theorem a20613 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0515.g20613 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20614 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0515.g20614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20615 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20615 ⟨trivial, a20614, trivial⟩

theorem a20616 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0515.g20616 ⟨trivial, a20615, trivial, trivial, trivial, a20613, trivial⟩

theorem a20617 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0515.g20617 ⟨a20616, a20612, trivial, trivial, a20608, trivial⟩

theorem a20618 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0515.g20618 ⟨a20617, a20603, trivial⟩

theorem a20619 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0515.g20619 ⟨trivial, trivial, trivial⟩

theorem a20620 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20620 ⟨trivial, a20619, trivial⟩

theorem a20621 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0515.g20621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20622 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0515.g20622 ⟨a20621, a20620, trivial, trivial⟩

theorem a20623 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0515.g20623 ⟨a20622, trivial, trivial⟩

theorem a20624 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0515.g20624 ⟨trivial, trivial, trivial⟩

theorem a20625 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20625 ⟨trivial, a20624, trivial⟩

theorem a20626 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0515.g20626 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20627 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0515.g20627 ⟨a20626, trivial, trivial, trivial⟩

theorem a20628 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0515.g20628 ⟨trivial, trivial, trivial⟩

theorem a20629 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20629 ⟨trivial, a20628, trivial⟩

theorem a20630 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0515.g20630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20631 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0515.g20631 ⟨a20630, a20629, trivial, trivial, trivial, a20627, trivial⟩

theorem a20632 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0515.g20632 ⟨a20631, a20625, trivial, trivial⟩

theorem a20633 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20633 ⟨trivial, a20632, trivial⟩

theorem a20634 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0515.g20634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20635 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0515.g20635 ⟨a20634, trivial, trivial, trivial⟩

theorem a20636 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0515.g20636 ⟨trivial, trivial, trivial⟩

theorem a20637 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0515.g20637 ⟨trivial, a20636, trivial⟩

theorem a20638 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0515.g20638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20639 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0515.g20639 ⟨a20638, a20637, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
