module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1988
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1989
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1990
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1991
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0496

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a79520 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79520 ⟨trivial, a79519, trivial⟩

theorem a79521 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1988.g79521 ⟨trivial, trivial, trivial⟩

theorem a79522 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79522 ⟨trivial, a79521, trivial⟩

theorem a79523 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1988.g79523 ⟨trivial, a79522, trivial, trivial, trivial, trivial⟩

theorem a79524 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1988.g79524 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79525 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79525 ⟨trivial, a79524, trivial⟩

theorem a79526 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1988.g79526 ⟨trivial, a79525, trivial, trivial, trivial, a79523, trivial⟩

theorem a79527 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1988.g79527 ⟨a79526, a79520, a79513, trivial⟩

theorem a79528 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1988.g79528 ⟨trivial, trivial, trivial⟩

theorem a79529 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1988.g79529 ⟨a79528, a79527, trivial⟩

theorem a79530 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1988.g79530 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79531 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79531 ⟨trivial, a79530, trivial⟩

theorem a79532 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79532 ⟨trivial, a79531, trivial⟩

theorem a79533 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1988.g79533 ⟨trivial, a79532, trivial, trivial, trivial⟩

theorem a79534 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1988.g79534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79535 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79535 ⟨trivial, a79534, trivial⟩

theorem a79536 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1988.g79536 ⟨trivial, a79535, trivial, trivial, a79533, trivial⟩

theorem a79537 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1988.g79537 ⟨trivial, trivial, trivial, trivial⟩

theorem a79538 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79538 ⟨trivial, a79537, trivial⟩

theorem a79539 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1988.g79539 ⟨trivial, a79538, trivial, trivial, trivial, trivial⟩

theorem a79540 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1988.g79540 ⟨trivial, trivial, trivial, trivial⟩

theorem a79541 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79541 ⟨trivial, a79540, trivial⟩

theorem a79542 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1988.g79542 ⟨trivial, a79541, trivial, trivial, trivial, trivial⟩

theorem a79543 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79543 ⟨trivial, a79542, trivial⟩

theorem a79544 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1988.g79544 ⟨trivial, a79543, trivial, a79539, trivial⟩

theorem a79545 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79545 ⟨trivial, a79544, trivial⟩

theorem a79546 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1988.g79546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79547 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1988.g79547 ⟨a79546, trivial⟩

theorem a79548 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1988.g79548 ⟨a79547, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79549 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1988.g79549 ⟨a79548, a79545, trivial, trivial, trivial, trivial, trivial, a79536, trivial⟩

theorem a79550 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1988.g79550 ⟨a79549, a79529, trivial, a79501, trivial, trivial, trivial, a79498, trivial⟩

theorem a79551 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1988.g79551 ⟨a79550, a79475, a79412, trivial, trivial, a79408, trivial⟩

theorem a79552 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1988.g79552 ⟨a79551, trivial, trivial⟩

theorem a79553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1988.g79553 ⟨trivial, trivial, trivial, trivial⟩

theorem a79554 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1988.g79554 ⟨trivial, trivial, trivial, trivial⟩

theorem a79555 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79555 ⟨trivial, a79554, trivial⟩

theorem a79556 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1988.g79556 ⟨trivial, a79555, trivial⟩

theorem a79557 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1988.g79557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79558 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1988.g79558 ⟨a79557, a79556, trivial, trivial, trivial, a79553, trivial⟩

theorem a79559 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1988.g79559 ⟨a79558, trivial, trivial⟩

theorem a79560 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79560 ⟨trivial, a79559, trivial⟩

theorem a79561 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1989.g79561 ⟨a79560, a79552, trivial⟩

theorem a79562 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1989.g79562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79563 ⟨trivial, a79562, trivial⟩

theorem a79564 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1989.g79564 ⟨trivial, trivial, trivial, trivial, trivial, a79563, trivial⟩

theorem a79565 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1989.g79565 ⟨a79564, trivial, trivial⟩

theorem a79566 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1989.g79566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1989.g79567 ⟨a79566, trivial, a79565, trivial⟩

theorem a79568 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1989.g79568 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79569 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1989.g79569 ⟨trivial, trivial, a79568, trivial⟩

theorem a79570 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1989.g79570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79571 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79571 ⟨trivial, a79570, trivial⟩

theorem a79572 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1989.g79572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79573 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1989.g79573 ⟨a79572, a79571, trivial, trivial, trivial⟩

theorem a79574 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1989.g79574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79575 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1989.g79575 ⟨a79574, a79573, trivial⟩

theorem a79576 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79576 ⟨trivial, a79575, trivial⟩

theorem a79577 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1989.g79577 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79578 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79578 ⟨trivial, a79577, trivial⟩

theorem a79579 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1989.g79579 ⟨trivial, trivial, trivial, trivial⟩

theorem a79580 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79580 ⟨trivial, a79579, trivial⟩

theorem a79581 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1989.g79581 ⟨trivial, a79580, trivial, trivial, trivial, a79578, trivial⟩

theorem a79582 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1989.g79582 ⟨a79581, a79576, trivial, trivial⟩

theorem a79583 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1989.g79583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79584 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1989.g79584 ⟨trivial, trivial, trivial, trivial, a79583, trivial⟩

theorem a79585 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1989.g79585 ⟨a79584, a79582, trivial⟩

theorem a79586 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79586 ⟨trivial, a79585, trivial⟩

theorem a79587 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1989.g79587 ⟨trivial, trivial, trivial⟩

theorem a79588 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79588 ⟨trivial, a79587, trivial⟩

theorem a79589 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1989.g79589 ⟨trivial, a79588, trivial, trivial⟩

theorem a79590 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1989.g79590 ⟨trivial, trivial, trivial, a79589, trivial⟩

theorem a79591 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1989.g79591 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79592 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79592 ⟨trivial, a79591, trivial⟩

theorem a79593 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79593 ⟨trivial, a79592, trivial⟩

theorem a79594 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1989.g79594 ⟨trivial, a79593, trivial, trivial, trivial⟩

theorem a79595 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1989.g79595 ⟨trivial, trivial, a79594, trivial⟩

theorem a79596 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1989.g79596 ⟨trivial, a79595, trivial⟩

theorem a79597 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1989.g79597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79598 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1989.g79598 ⟨a79597, a79596, trivial, trivial, trivial, trivial, trivial, trivial, a79590, trivial⟩

theorem a79599 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1989.g79599 ⟨a79598, a79586, a79569, trivial, trivial, a79567, trivial⟩

theorem a79600 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1990.g79600 ⟨a79599, trivial, trivial⟩

theorem a79601 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 2, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1990.g79601 ⟨trivial, trivial, trivial, trivial⟩

theorem a79602 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1990.g79602 ⟨trivial, trivial, a79601, trivial⟩

theorem a79603 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1990.g79603 ⟨trivial, a79602, trivial⟩

theorem a79604 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1990.g79604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79605 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1990.g79605 ⟨a79604, a79603, trivial, trivial, trivial⟩

theorem a79606 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1990.g79606 ⟨a79605, trivial⟩

theorem a79607 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1990.g79607 ⟨a79606, trivial, trivial⟩

theorem a79608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1990.g79608 ⟨trivial, trivial, trivial⟩

theorem a79609 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1990.g79609 ⟨trivial, a79608, trivial⟩

theorem a79610 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1990.g79610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79611 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1990.g79611 ⟨trivial, a79610, trivial⟩

theorem a79612 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1990.g79612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a79611, trivial⟩

theorem a79613 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1990.g79613 ⟨a79612, a79609, trivial, trivial, trivial⟩

theorem a79614 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1990.g79614 ⟨trivial, trivial, trivial⟩

theorem a79615 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1990.g79615 ⟨trivial, a79614, trivial, trivial, trivial, trivial⟩

theorem a79616 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1990.g79616 ⟨trivial, trivial, trivial, trivial, trivial, a79615, trivial⟩

theorem a79617 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1990.g79617 ⟨a79616, a79613, trivial⟩

theorem a79618 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1990.g79618 ⟨trivial, trivial, trivial, trivial⟩

theorem a79619 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1990.g79619 ⟨trivial, a79618, trivial⟩

theorem a79620 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1990.g79620 ⟨trivial, a79619, trivial⟩

theorem a79621 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1990.g79621 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79622 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1990.g79622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79623 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1990.g79623 ⟨a79622, a79621, trivial⟩

theorem a79624 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1990.g79624 ⟨trivial, a79623, trivial⟩

theorem a79625 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1990.g79625 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79626 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1990.g79626 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79627 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1990.g79627 ⟨trivial, a79626, trivial⟩

theorem a79628 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1990.g79628 ⟨trivial, a79627, a79625, trivial⟩

theorem a79629 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1990.g79629 ⟨trivial, trivial, trivial, trivial⟩

theorem a79630 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1990.g79630 ⟨trivial, a79629, trivial⟩

theorem a79631 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1990.g79631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79632 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1990.g79632 ⟨a79631, a79630, trivial, trivial, trivial, trivial, a79628, trivial⟩

theorem a79633 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1990.g79633 ⟨a79632, a79624, a79620, trivial, trivial, a79617, trivial⟩

theorem a79634 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1990.g79634 ⟨a79633, trivial, trivial⟩

theorem a79635 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1990.g79635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79636 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1990.g79636 ⟨a79635, trivial, trivial, trivial⟩

theorem a79637 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1990.g79637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79638 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1990.g79638 ⟨trivial, trivial, trivial, trivial, trivial, a79637, trivial⟩

theorem a79639 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1990.g79639 ⟨a79638, a79636, trivial⟩

theorem a79640 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79640 ⟨trivial, a79639, trivial⟩

theorem a79641 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1991.g79641 ⟨trivial, trivial, trivial, trivial⟩

theorem a79642 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1991.g79642 ⟨trivial, trivial, trivial, trivial⟩

theorem a79643 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79643 ⟨trivial, a79642, trivial⟩

theorem a79644 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1991.g79644 ⟨trivial, a79643, trivial, trivial, trivial, trivial, trivial, a79641, trivial⟩

theorem a79645 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1991.g79645 ⟨a79644, a79640, trivial, trivial⟩

theorem a79646 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1991.g79646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79647 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1991.g79647 ⟨a79646, trivial, trivial⟩

theorem a79648 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79648 ⟨trivial, a79647, trivial⟩

theorem a79649 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1991.g79649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79650 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1991.g79650 ⟨a79649, a79648, trivial, trivial⟩

theorem a79651 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79651 ⟨trivial, a79650, trivial⟩

theorem a79652 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1991.g79652 ⟨trivial, trivial, trivial, trivial⟩

theorem a79653 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79653 ⟨trivial, a79652, trivial⟩

theorem a79654 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1991.g79654 ⟨trivial, a79653, trivial, trivial, trivial⟩

theorem a79655 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1991.g79655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79656 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79656 ⟨trivial, a79655, trivial⟩

theorem a79657 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1991.g79657 ⟨trivial, a79656, trivial, trivial, trivial, trivial, a79654, trivial⟩

theorem a79658 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1991.g79658 ⟨a79657, a79651, trivial, trivial, a79645, trivial⟩

theorem a79659 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1991.g79659 ⟨a79658, a79634, trivial⟩

theorem a79660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1991.g79660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79661 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1991.g79661 ⟨a79660, trivial, trivial⟩

theorem a79662 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79662 ⟨trivial, a79661, trivial⟩

theorem a79663 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79663 ⟨trivial, a79662, trivial⟩

theorem a79664 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1991.g79664 ⟨a79663, a79659, trivial⟩

theorem a79665 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1991.g79665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79666 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79666 ⟨trivial, a79665, trivial⟩

theorem a79667 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1991.g79667 ⟨trivial, trivial, trivial⟩

theorem a79668 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79668 ⟨trivial, a79667, trivial⟩

theorem a79669 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1991.g79669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1991.g79670 ⟨a79669, a79668, trivial, trivial, trivial, trivial, a79666, trivial⟩

theorem a79671 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1991.g79671 ⟨a79670, trivial, trivial⟩

theorem a79672 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1991.g79672 ⟨trivial, trivial, trivial, trivial⟩

theorem a79673 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1991.g79673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a79672, trivial⟩

theorem a79674 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1991.g79674 ⟨a79673, trivial, a79671, trivial⟩

theorem a79675 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1991.g79675 ⟨trivial, trivial, trivial, trivial⟩

theorem a79676 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1991.g79676 ⟨trivial, trivial, a79675, trivial⟩

theorem a79677 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1991.g79677 ⟨trivial, trivial, trivial, trivial⟩

theorem a79678 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1991.g79678 ⟨trivial, a79677, trivial⟩

theorem a79679 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1991.g79679 ⟨trivial, trivial, a79678, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
