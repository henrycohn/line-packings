module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2388
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2389
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2390
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2391
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0595
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0596

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a95520 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2388.g95520 ⟨trivial, a95519, trivial, trivial, trivial, trivial⟩

theorem a95521 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2388.g95521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95522 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95522 ⟨trivial, a95521, trivial⟩

theorem a95523 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2388.g95523 ⟨trivial, a95522, a95520, trivial⟩

theorem a95524 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95524 ⟨trivial, a95523, trivial⟩

theorem a95525 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2388.g95525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95526 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2388.g95526 ⟨trivial, trivial, trivial, trivial, trivial, a95525, trivial⟩

theorem a95527 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2388.g95527 ⟨a95526, a95524, a95517, trivial, trivial, trivial, a95510, trivial⟩

theorem a95528 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2388.g95528 ⟨a95527, a95498, a95480, a95444, trivial, trivial, a95443, trivial⟩

theorem a95529 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2388.g95529 ⟨a95528, a95410, trivial, trivial, a95342, trivial⟩

theorem a95530 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2388.g95530 ⟨a95529, trivial, trivial⟩

theorem a95531 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2388.g95531 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95532 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2388.g95532 ⟨a95531, trivial, trivial⟩

theorem a95533 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95533 ⟨trivial, a95532, trivial⟩

theorem a95534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2388.g95534 ⟨trivial, trivial, trivial, trivial⟩

theorem a95535 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2388.g95535 ⟨trivial, trivial, a95534, trivial⟩

theorem a95536 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95536 ⟨trivial, a95535, trivial⟩

theorem a95537 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95537 ⟨trivial, a95536, trivial⟩

theorem a95538 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2388.g95538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95539 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95539 ⟨trivial, a95538, trivial⟩

theorem a95540 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2388.g95540 ⟨trivial, trivial, a95539, trivial⟩

theorem a95541 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2388.g95541 ⟨trivial, trivial, trivial⟩

theorem a95542 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95542 ⟨trivial, a95541, trivial⟩

theorem a95543 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2388.g95543 ⟨trivial, a95542, trivial, trivial, trivial, trivial, trivial, a95540, trivial⟩

theorem a95544 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2388.g95544 ⟨a95543, trivial, trivial, trivial, trivial, a95537, trivial⟩

theorem a95545 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2388.g95545 ⟨a95544, a95533, trivial, trivial⟩

theorem a95546 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2388.g95546 ⟨trivial, trivial, trivial⟩

theorem a95547 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95547 ⟨trivial, a95546, trivial⟩

theorem a95548 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2388.g95548 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2388.g95549 ⟨a95548, a95547, trivial, trivial, trivial⟩

theorem a95550 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2388.g95550 ⟨trivial, trivial, trivial, trivial⟩

theorem a95551 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95551 ⟨trivial, a95550, trivial⟩

theorem a95552 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2388.g95552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95553 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2388.g95553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a95552, trivial⟩

theorem a95554 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2388.g95554 ⟨a95553, a95551, trivial, trivial, trivial, a95549, trivial⟩

theorem a95555 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2388.g95555 ⟨a95554, a95545, trivial⟩

theorem a95556 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95556 ⟨trivial, a95555, trivial⟩

theorem a95557 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2388.g95557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95558 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2388.g95558 ⟨a95557, trivial, trivial⟩

theorem a95559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2388.g95559 ⟨trivial, a95558, trivial⟩

theorem a95560 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2389.g95560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95561 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2389.g95561 ⟨a95560, a95559, trivial, trivial⟩

theorem a95562 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2389.g95562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95563 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2389.g95563 ⟨a95562, trivial, a95561, trivial⟩

theorem a95564 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2389.g95564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95565 ⟨trivial, a95564, trivial⟩

theorem a95566 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95566 ⟨trivial, a95565, trivial⟩

theorem a95567 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2389.g95567 ⟨trivial, a95566, trivial, trivial⟩

theorem a95568 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95568 ⟨trivial, a95567, trivial⟩

theorem a95569 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2389.g95569 ⟨trivial, trivial, trivial, trivial⟩

theorem a95570 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95570 ⟨trivial, a95569, trivial⟩

theorem a95571 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2389.g95571 ⟨trivial, trivial, trivial⟩

theorem a95572 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95572 ⟨trivial, a95571, trivial⟩

theorem a95573 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2389.g95573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95574 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95574 ⟨trivial, a95573, trivial⟩

theorem a95575 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95575 ⟨trivial, a95574, trivial⟩

theorem a95576 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95576 ⟨trivial, a95575, trivial⟩

theorem a95577 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2389.g95577 ⟨trivial, a95576, trivial, trivial, trivial, trivial, a95572, trivial⟩

theorem a95578 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2389.g95578 ⟨a95577, a95570, trivial, trivial⟩

theorem a95579 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2389.g95579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95580 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2389.g95580 ⟨a95579, trivial, trivial, trivial⟩

theorem a95581 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95581 ⟨trivial, a95580, trivial⟩

theorem a95582 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2389.g95582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95583 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2389.g95583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95584 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95584 ⟨trivial, a95583, trivial⟩

theorem a95585 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2389.g95585 ⟨trivial, a95584, trivial, trivial, trivial, trivial, a95582, trivial⟩

theorem a95586 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2389.g95586 ⟨a95585, a95581, a95578, trivial⟩

theorem a95587 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95587 ⟨trivial, a95586, trivial⟩

theorem a95588 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2389.g95588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95589 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2389.g95589 ⟨trivial, trivial, trivial, a95588, trivial⟩

theorem a95590 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2389.g95590 ⟨trivial, trivial, trivial, trivial⟩

theorem a95591 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95591 ⟨trivial, a95590, trivial⟩

theorem a95592 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2389.g95592 ⟨trivial, a95591, trivial, trivial⟩

theorem a95593 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95593 ⟨trivial, a95592, trivial⟩

theorem a95594 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2389.g95594 ⟨trivial, trivial, trivial⟩

theorem a95595 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95595 ⟨trivial, a95594, trivial⟩

theorem a95596 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2389.g95596 ⟨trivial, a95595, trivial, trivial, trivial⟩

theorem a95597 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2389.g95597 ⟨trivial, trivial, trivial, a95596, trivial⟩

theorem a95598 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2389.g95598 ⟨trivial, a95597, trivial⟩

theorem a95599 : GoodAt (mkPar 12 5) tab12 [9, 6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2389.g95599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95600 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 222 Block2390.g95600 ⟨a95599, a95598, trivial, trivial, a95593, trivial, trivial, trivial, trivial, a95589, trivial⟩

theorem a95601 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2390.g95601 ⟨a95600, a95587, trivial, a95568, trivial, trivial, a95563, trivial⟩

theorem a95602 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2390.g95602 ⟨a95601, a95556, trivial, trivial⟩

theorem a95603 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2390.g95603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95604 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2390.g95604 ⟨a95603, trivial, trivial, trivial⟩

theorem a95605 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2390.g95605 ⟨trivial, trivial, a95604, trivial⟩

theorem a95606 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2390.g95606 ⟨trivial, trivial, trivial, trivial⟩

theorem a95607 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95607 ⟨trivial, a95606, trivial⟩

theorem a95608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95608 ⟨trivial, a95607, trivial⟩

theorem a95609 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95609 ⟨trivial, a95608, trivial⟩

theorem a95610 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2390.g95610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95611 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2390.g95611 ⟨a95610, a95609, trivial, trivial, trivial⟩

theorem a95612 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2390.g95612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95613 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2390.g95613 ⟨a95612, a95611, trivial⟩

theorem a95614 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95614 ⟨trivial, a95613, trivial⟩

theorem a95615 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2390.g95615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95616 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2390.g95616 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95617 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2390.g95617 ⟨trivial, trivial, a95616, trivial⟩

theorem a95618 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95618 ⟨trivial, a95617, trivial⟩

theorem a95619 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2390.g95619 ⟨trivial, a95618, trivial, trivial, trivial, trivial, trivial, trivial, a95615, trivial⟩

theorem a95620 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2390.g95620 ⟨a95619, a95614, trivial, trivial, trivial, a95605, trivial⟩

theorem a95621 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2390.g95621 ⟨a95620, trivial, trivial⟩

theorem a95622 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95622 ⟨trivial, a95621, trivial⟩

theorem a95623 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2390.g95623 ⟨trivial, trivial, trivial, trivial⟩

theorem a95624 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2390.g95624 ⟨trivial, trivial, trivial, trivial⟩

theorem a95625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95625 ⟨trivial, a95624, trivial⟩

theorem a95626 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2390.g95626 ⟨trivial, trivial, trivial⟩

theorem a95627 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95627 ⟨trivial, a95626, trivial⟩

theorem a95628 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2390.g95628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a95627, trivial⟩

theorem a95629 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2390.g95629 ⟨a95628, a95625, trivial, trivial⟩

theorem a95630 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2390.g95630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95631 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2390.g95631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a95630, trivial⟩

theorem a95632 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2390.g95632 ⟨a95631, trivial, a95629, trivial⟩

theorem a95633 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95633 ⟨trivial, a95632, trivial⟩

theorem a95634 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2390.g95634 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95635 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2390.g95635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95636 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2390.g95636 ⟨trivial, trivial, trivial, a95635, trivial⟩

theorem a95637 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2390.g95637 ⟨trivial, a95636, trivial⟩

theorem a95638 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2390.g95638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95639 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2390.g95639 ⟨a95638, a95637, trivial, trivial, trivial, trivial, trivial, a95634, trivial⟩

theorem a95640 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2391.g95640 ⟨a95639, a95633, a95623, trivial, trivial⟩

theorem a95641 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2391.g95641 ⟨trivial, trivial, trivial, trivial⟩

theorem a95642 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2391.g95642 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95643 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2391.g95643 ⟨a95642, a95641, trivial, trivial, trivial⟩

theorem a95644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2391.g95644 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95645 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2391.g95645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a95644, trivial⟩

theorem a95646 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2391.g95646 ⟨a95645, trivial, a95643, trivial⟩

theorem a95647 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95647 ⟨trivial, a95646, trivial⟩

theorem a95648 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2391.g95648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95649 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2391.g95649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95650 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95650 ⟨trivial, a95649, trivial⟩

theorem a95651 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2391.g95651 ⟨trivial, a95650, trivial, trivial, trivial, trivial, a95648, trivial⟩

theorem a95652 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2391.g95652 ⟨a95651, a95647, trivial, trivial, trivial⟩

theorem a95653 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95653 ⟨trivial, a95652, trivial⟩

theorem a95654 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2391.g95654 ⟨trivial, trivial, trivial, trivial⟩

theorem a95655 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2391.g95655 ⟨a95654, a95653, trivial⟩

theorem a95656 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2391.g95656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95657 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2391.g95657 ⟨a95656, trivial, trivial, trivial⟩

theorem a95658 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2391.g95658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2391.g95659 ⟨a95658, a95657, trivial⟩

theorem a95660 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95660 ⟨trivial, a95659, trivial⟩

theorem a95661 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2391.g95661 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95662 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2391.g95662 ⟨trivial, trivial, a95661, trivial⟩

theorem a95663 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95663 ⟨trivial, a95662, trivial⟩

theorem a95664 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2391.g95664 ⟨trivial, a95663, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95665 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2391.g95665 ⟨a95664, a95660, trivial, trivial⟩

theorem a95666 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95666 ⟨trivial, a95665, trivial⟩

theorem a95667 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2391.g95667 ⟨trivial, trivial, trivial, trivial⟩

theorem a95668 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2391.g95668 ⟨trivial, trivial, trivial, a95667, trivial⟩

theorem a95669 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95669 ⟨trivial, a95668, trivial⟩

theorem a95670 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2391.g95670 ⟨trivial, a95669, trivial, trivial, trivial, trivial⟩

theorem a95671 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2391.g95671 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a95672 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2391.g95672 ⟨trivial, trivial, trivial, trivial⟩

theorem a95673 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2391.g95673 ⟨trivial, trivial, a95672, a95671, trivial⟩

theorem a95674 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95674 ⟨trivial, a95673, trivial⟩

theorem a95675 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2391.g95675 ⟨trivial, a95674, trivial, trivial, trivial, trivial⟩

theorem a95676 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95676 ⟨trivial, a95675, trivial⟩

theorem a95677 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2391.g95677 ⟨trivial, a95676, trivial⟩

theorem a95678 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2391.g95678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a95679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2391.g95679 ⟨trivial, trivial, a95678, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
