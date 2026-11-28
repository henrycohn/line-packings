module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0512
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0513
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0514
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0515
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0127

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a20480 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0512.g20480 ⟨a20479, trivial⟩

theorem a20481 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0512.g20481 ⟨a20480, a20478, trivial, trivial, trivial⟩

theorem a20482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0512.g20482 ⟨a20481, trivial, trivial⟩

theorem a20483 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20483 ⟨trivial, a20482, trivial⟩

theorem a20484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20484 ⟨trivial, a20483, trivial⟩

theorem a20485 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0512.g20485 ⟨trivial, trivial, trivial⟩

theorem a20486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20486 ⟨trivial, a20485, trivial⟩

theorem a20487 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0512.g20487 ⟨trivial, trivial, trivial⟩

theorem a20488 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0512.g20488 ⟨trivial, trivial, trivial, trivial⟩

theorem a20489 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20489 ⟨trivial, a20488, trivial⟩

theorem a20490 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20490 ⟨trivial, a20489, trivial⟩

theorem a20491 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0512.g20491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20492 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0512.g20492 ⟨a20491, a20490, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20493 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0512.g20493 ⟨a20492, a20487, trivial, trivial, a20486, trivial⟩

theorem a20494 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0512.g20494 ⟨a20493, a20484, trivial⟩

theorem a20495 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0512.g20495 ⟨trivial, trivial, trivial⟩

theorem a20496 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20496 ⟨trivial, a20495, trivial⟩

theorem a20497 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0512.g20497 ⟨trivial, trivial, trivial⟩

theorem a20498 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20498 ⟨trivial, a20497, trivial⟩

theorem a20499 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0512.g20499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20500 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0512.g20500 ⟨a20499, a20498, a20496, trivial⟩

theorem a20501 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0512.g20501 ⟨trivial, trivial, trivial⟩

theorem a20502 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20502 ⟨trivial, a20501, trivial⟩

theorem a20503 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0512.g20503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20504 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0512.g20504 ⟨a20503, a20502, trivial, trivial, a20500, trivial⟩

theorem a20505 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0512.g20505 ⟨a20504, a20494, trivial⟩

theorem a20506 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0512.g20506 ⟨trivial, trivial, trivial⟩

theorem a20507 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0512.g20507 ⟨trivial, trivial, trivial, trivial⟩

theorem a20508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0512.g20508 ⟨a20507, a20506, trivial⟩

theorem a20509 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0512.g20509 ⟨trivial, trivial, trivial, trivial⟩

theorem a20510 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20510 ⟨trivial, a20509, trivial⟩

theorem a20511 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0512.g20511 ⟨trivial, a20510, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20512 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0512.g20512 ⟨a20511, trivial, trivial, trivial, trivial, trivial⟩

theorem a20513 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0512.g20513 ⟨a20512, a20508, trivial⟩

theorem a20514 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0512.g20514 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0512.g20515 ⟨a20514, trivial, trivial, trivial⟩

theorem a20516 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0512.g20516 ⟨trivial, trivial, trivial⟩

theorem a20517 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0512.g20517 ⟨trivial, a20516, trivial⟩

theorem a20518 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0512.g20518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20519 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0512.g20519 ⟨a20518, a20517, trivial, trivial, a20515, trivial⟩

theorem a20520 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0513.g20520 ⟨a20519, a20513, trivial⟩

theorem a20521 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20521 ⟨trivial, a20520, trivial⟩

theorem a20522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0513.g20522 ⟨trivial, trivial, trivial⟩

theorem a20523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0513.g20523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20524 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0513.g20524 ⟨a20523, a20522, trivial⟩

theorem a20525 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0513.g20525 ⟨trivial, trivial, trivial⟩

theorem a20526 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20526 ⟨trivial, a20525, trivial⟩

theorem a20527 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0513.g20527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20528 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0513.g20528 ⟨a20527, a20526, a20524, trivial⟩

theorem a20529 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0513.g20529 ⟨trivial, trivial, trivial, trivial⟩

theorem a20530 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20530 ⟨trivial, a20529, trivial⟩

theorem a20531 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0513.g20531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0513.g20532 ⟨a20531, a20530, trivial, trivial, trivial⟩

theorem a20533 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0513.g20533 ⟨trivial, trivial, trivial, trivial⟩

theorem a20534 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20534 ⟨trivial, a20533, trivial⟩

theorem a20535 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0513.g20535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0513.g20536 ⟨a20535, a20534, trivial, trivial, trivial⟩

theorem a20537 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20537 ⟨trivial, a20536, trivial⟩

theorem a20538 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0513.g20538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20539 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0513.g20539 ⟨trivial, trivial, trivial, trivial, trivial, a20538, trivial⟩

theorem a20540 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0513.g20540 ⟨a20539, a20537, a20532, trivial⟩

theorem a20541 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0513.g20541 ⟨a20540, trivial⟩

theorem a20542 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20542 ⟨trivial, a20541, trivial⟩

theorem a20543 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20543 ⟨trivial, a20542, trivial⟩

theorem a20544 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0513.g20544 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20545 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0513.g20545 ⟨a20544, trivial, trivial⟩

theorem a20546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20546 ⟨trivial, a20545, trivial⟩

theorem a20547 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0513.g20547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20548 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0513.g20548 ⟨a20547, a20546, trivial, trivial⟩

theorem a20549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0513.g20549 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20550 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0513.g20550 ⟨a20549, a20548, trivial⟩

theorem a20551 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20551 ⟨trivial, a20550, trivial⟩

theorem a20552 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20552 ⟨trivial, a20551, trivial⟩

theorem a20553 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0513.g20553 ⟨trivial, trivial, trivial⟩

theorem a20554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0513.g20554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20555 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0513.g20555 ⟨a20554, a20553, trivial⟩

theorem a20556 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0513.g20556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20557 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0513.g20557 ⟨a20556, trivial, trivial⟩

theorem a20558 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0513.g20558 ⟨trivial, a20557, trivial⟩

theorem a20559 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0513.g20559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20560 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0514.g20560 ⟨a20559, a20558, a20555, trivial⟩

theorem a20561 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0514.g20561 ⟨trivial, a20560, trivial⟩

theorem a20562 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0514.g20562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20563 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0514.g20563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20564 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0514.g20564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20565 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0514.g20565 ⟨trivial, a20564, trivial⟩

theorem a20566 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0514.g20566 ⟨trivial, a20565, a20563, trivial⟩

theorem a20567 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0514.g20567 ⟨a20566, trivial⟩

theorem a20568 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0514.g20568 ⟨trivial, a20567, trivial⟩

theorem a20569 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0514.g20569 ⟨trivial, trivial, trivial, trivial⟩

theorem a20570 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0514.g20570 ⟨trivial, trivial, trivial, trivial⟩

theorem a20571 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0514.g20571 ⟨trivial, a20570, trivial⟩

theorem a20572 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0514.g20572 ⟨trivial, a20571, trivial, a20569, trivial⟩

theorem a20573 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0514.g20573 ⟨trivial, a20572, trivial⟩

theorem a20574 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 78 Block0514.g20574 ⟨trivial, a20573, a20568, trivial, trivial, trivial, a20562, trivial⟩

theorem a20575 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0514.g20575 ⟨a20574, a20561, a20552, a20543, trivial, trivial, a20528, trivial⟩

theorem a20576 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0514.g20576 ⟨a20575, a20521, trivial, trivial, a20505, trivial⟩

theorem a20577 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0514.g20577 ⟨a20576, trivial, trivial⟩

theorem a20578 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0514.g20578 ⟨trivial, trivial, trivial⟩

theorem a20579 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0514.g20579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20580 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0514.g20580 ⟨a20579, trivial, trivial, trivial, trivial, trivial⟩

theorem a20581 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0514.g20581 ⟨a20580, a20578, trivial⟩

theorem a20582 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0514.g20582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20583 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0514.g20583 ⟨a20582, trivial, trivial, trivial⟩

theorem a20584 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0514.g20584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20585 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0514.g20585 ⟨a20584, trivial, trivial, trivial, a20583, trivial⟩

theorem a20586 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0514.g20586 ⟨a20585, a20581, trivial⟩

theorem a20587 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0514.g20587 ⟨trivial, a20586, trivial⟩

theorem a20588 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0514.g20588 ⟨trivial, trivial, trivial, trivial⟩

theorem a20589 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0514.g20589 ⟨trivial, trivial, trivial⟩

theorem a20590 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0514.g20590 ⟨trivial, trivial, a20589, trivial⟩

theorem a20591 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0514.g20591 ⟨trivial, a20590, trivial⟩

theorem a20592 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0514.g20592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20593 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0514.g20593 ⟨a20592, a20591, trivial, trivial, trivial, trivial, a20588, trivial⟩

theorem a20594 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0514.g20594 ⟨a20593, a20587, trivial, trivial⟩

theorem a20595 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0514.g20595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20596 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0514.g20596 ⟨a20595, trivial, trivial, trivial, trivial, trivial⟩

theorem a20597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0514.g20597 ⟨a20596, trivial, trivial⟩

theorem a20598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0514.g20598 ⟨trivial, trivial, trivial, trivial⟩

theorem a20599 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0514.g20599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20600 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0515.g20600 ⟨a20599, trivial, trivial, trivial, a20598, trivial⟩

theorem a20601 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0515.g20601 ⟨a20600, a20597, trivial⟩

theorem a20602 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20602 ⟨trivial, a20601, trivial⟩

theorem a20603 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0515.g20603 ⟨trivial, trivial, trivial, trivial⟩

theorem a20604 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20604 ⟨trivial, a20603, trivial⟩

theorem a20605 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0515.g20605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20606 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0515.g20606 ⟨a20605, a20604, trivial, trivial, trivial, trivial, trivial⟩

theorem a20607 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0515.g20607 ⟨a20606, a20602, trivial, trivial⟩

theorem a20608 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20608 ⟨trivial, a20607, trivial⟩

theorem a20609 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0515.g20609 ⟨trivial, trivial, trivial⟩

theorem a20610 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0515.g20610 ⟨trivial, trivial, a20609, trivial⟩

theorem a20611 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20611 ⟨trivial, a20610, trivial⟩

theorem a20612 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0515.g20612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20613 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0515.g20613 ⟨a20612, a20611, trivial, trivial, trivial⟩

theorem a20614 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0515.g20614 ⟨trivial, trivial, trivial⟩

theorem a20615 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0515.g20615 ⟨trivial, a20614, trivial, trivial⟩

theorem a20616 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20616 ⟨trivial, a20615, trivial⟩

theorem a20617 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20617 ⟨trivial, a20616, trivial⟩

theorem a20618 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0515.g20618 ⟨trivial, trivial, trivial⟩

theorem a20619 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0515.g20619 ⟨trivial, trivial, a20618, trivial⟩

theorem a20620 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20620 ⟨trivial, a20619, trivial⟩

theorem a20621 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0515.g20621 ⟨trivial, a20620, trivial, trivial, trivial⟩

theorem a20622 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20622 ⟨trivial, a20621, trivial⟩

theorem a20623 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0515.g20623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20624 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20624 ⟨trivial, a20623, trivial⟩

theorem a20625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0515.g20625 ⟨trivial, a20624, trivial, trivial, trivial⟩

theorem a20626 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0515.g20626 ⟨a20625, trivial⟩

theorem a20627 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20627 ⟨trivial, a20626, trivial⟩

theorem a20628 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20628 ⟨trivial, a20627, trivial⟩

theorem a20629 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 239 Block0515.g20629 ⟨trivial, trivial, trivial, a20628, trivial, trivial, trivial, trivial, trivial⟩

theorem a20630 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0515.g20630 ⟨a20629, a20622, a20617, trivial, trivial, trivial, a20613, trivial⟩

theorem a20631 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0515.g20631 ⟨a20630, a20608, trivial, trivial, a20594, trivial⟩

theorem a20632 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0515.g20632 ⟨a20631, a20577, trivial⟩

theorem a20633 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0515.g20633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20634 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0515.g20634 ⟨a20633, trivial, trivial, trivial, trivial, trivial⟩

theorem a20635 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0515.g20635 ⟨a20634, trivial, trivial⟩

theorem a20636 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0515.g20636 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20637 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0515.g20637 ⟨a20636, a20635, trivial⟩

theorem a20638 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0515.g20638 ⟨trivial, a20637, trivial⟩

theorem a20639 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0515.g20639 ⟨a20638, a20632, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
