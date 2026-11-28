module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1888
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1889
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1890
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1891
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0471

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a75520 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1888.g75520 ⟨trivial, a75519, trivial⟩

theorem a75521 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1888.g75521 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1888.g75522 ⟨a75521, a75520, trivial, trivial⟩

theorem a75523 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1888.g75523 ⟨trivial, a75522, trivial⟩

theorem a75524 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1888.g75524 ⟨a75523, trivial⟩

theorem a75525 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1888.g75525 ⟨trivial, trivial, trivial, trivial⟩

theorem a75526 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1888.g75526 ⟨trivial, a75525, trivial⟩

theorem a75527 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1888.g75527 ⟨a75526, trivial⟩

theorem a75528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1888.g75528 ⟨a75527, a75524, trivial⟩

theorem a75529 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1888.g75529 ⟨a75528, trivial⟩

theorem a75530 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1888.g75530 ⟨a75529, trivial⟩

theorem a75531 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1888.g75531 ⟨trivial, trivial, trivial, trivial⟩

theorem a75532 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1888.g75532 ⟨trivial, a75531, trivial⟩

theorem a75533 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1888.g75533 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75534 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1888.g75534 ⟨a75533, trivial⟩

theorem a75535 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1888.g75535 ⟨trivial, a75534, trivial, trivial, trivial, trivial⟩

theorem a75536 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1888.g75536 ⟨a75535, a75532, trivial, trivial, trivial⟩

theorem a75537 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1888.g75537 ⟨a75536, trivial, trivial⟩

theorem a75538 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1888.g75538 ⟨a75537, a75530, trivial⟩

theorem a75539 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1888.g75539 ⟨trivial, trivial, trivial⟩

theorem a75540 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1888.g75540 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75541 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1888.g75541 ⟨a75540, a75539, trivial⟩

theorem a75542 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1888.g75542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75543 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1888.g75543 ⟨a75542, a75541, trivial⟩

theorem a75544 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1888.g75544 ⟨trivial, trivial, trivial⟩

theorem a75545 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1888.g75545 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75546 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1888.g75546 ⟨a75545, a75544, trivial⟩

theorem a75547 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1888.g75547 ⟨trivial, a75546, trivial⟩

theorem a75548 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1888.g75548 ⟨trivial, trivial, trivial, trivial⟩

theorem a75549 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1888.g75549 ⟨trivial, trivial, trivial, trivial⟩

theorem a75550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1888.g75550 ⟨trivial, trivial, trivial, trivial⟩

theorem a75551 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1888.g75551 ⟨trivial, a75550, trivial⟩

theorem a75552 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1888.g75552 ⟨trivial, a75551, a75549, trivial⟩

theorem a75553 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1888.g75553 ⟨trivial, a75552, trivial⟩

theorem a75554 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1888.g75554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75555 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1888.g75555 ⟨a75554, a75553, trivial, trivial, trivial, a75548, trivial⟩

theorem a75556 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1888.g75556 ⟨a75555, a75547, trivial, trivial, a75543, trivial⟩

theorem a75557 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1888.g75557 ⟨a75556, a75538, trivial⟩

theorem a75558 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1888.g75558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1888.g75559 ⟨a75558, trivial, trivial⟩

theorem a75560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1889.g75560 ⟨a75559, trivial, trivial⟩

theorem a75561 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1889.g75561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75562 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1889.g75562 ⟨a75561, trivial, trivial, trivial, trivial, trivial⟩

theorem a75563 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1889.g75563 ⟨a75562, trivial, trivial, trivial, trivial⟩

theorem a75564 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1889.g75564 ⟨a75563, a75560, trivial⟩

theorem a75565 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1889.g75565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75566 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1889.g75566 ⟨a75565, trivial, trivial, trivial⟩

theorem a75567 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1889.g75567 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75568 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1889.g75568 ⟨a75567, trivial, trivial⟩

theorem a75569 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1889.g75569 ⟨trivial, a75568, trivial⟩

theorem a75570 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1889.g75570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75571 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1889.g75571 ⟨trivial, trivial, trivial, trivial⟩

theorem a75572 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1889.g75572 ⟨trivial, a75571, trivial⟩

theorem a75573 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1889.g75573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75574 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1889.g75574 ⟨a75573, a75572, trivial, trivial, trivial, trivial, a75570, trivial⟩

theorem a75575 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1889.g75575 ⟨a75574, a75569, trivial, trivial, a75566, trivial⟩

theorem a75576 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1889.g75576 ⟨a75575, a75564, trivial⟩

theorem a75577 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1889.g75577 ⟨trivial, trivial, trivial⟩

theorem a75578 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1889.g75578 ⟨trivial, a75577, trivial⟩

theorem a75579 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1889.g75579 ⟨a75578, a75576, trivial⟩

theorem a75580 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1889.g75580 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75581 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1889.g75581 ⟨a75580, trivial, trivial⟩

theorem a75582 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1889.g75582 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75583 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1889.g75583 ⟨a75582, trivial, trivial⟩

theorem a75584 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1889.g75584 ⟨trivial, a75583, trivial⟩

theorem a75585 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1889.g75585 ⟨trivial, trivial, trivial, trivial⟩

theorem a75586 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1889.g75586 ⟨trivial, a75585, trivial⟩

theorem a75587 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1889.g75587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75588 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1889.g75588 ⟨a75587, a75586, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75589 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1889.g75589 ⟨a75588, a75584, a75581, trivial⟩

theorem a75590 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1889.g75590 ⟨trivial, trivial, trivial, trivial⟩

theorem a75591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1889.g75591 ⟨a75590, trivial, trivial⟩

theorem a75592 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1889.g75592 ⟨trivial, trivial, trivial⟩

theorem a75593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1889.g75593 ⟨trivial, a75592, trivial, trivial, trivial, trivial⟩

theorem a75594 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1889.g75594 ⟨a75593, a75591, trivial⟩

theorem a75595 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1889.g75595 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75596 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1889.g75596 ⟨a75595, trivial, trivial⟩

theorem a75597 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1889.g75597 ⟨trivial, a75596, trivial⟩

theorem a75598 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1889.g75598 ⟨trivial, trivial, trivial, trivial⟩

theorem a75599 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1889.g75599 ⟨trivial, trivial, trivial, trivial⟩

theorem a75600 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1890.g75600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75601 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1890.g75601 ⟨a75600, trivial, a75599, trivial⟩

theorem a75602 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75602 ⟨trivial, a75601, trivial⟩

theorem a75603 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1890.g75603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75604 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1890.g75604 ⟨a75603, a75602, trivial, trivial, trivial, a75598, trivial⟩

theorem a75605 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1890.g75605 ⟨a75604, a75597, a75594, trivial⟩

theorem a75606 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75606 ⟨trivial, a75605, trivial⟩

theorem a75607 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1890.g75607 ⟨trivial, trivial, trivial, trivial⟩

theorem a75608 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1890.g75608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75609 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1890.g75609 ⟨a75608, trivial, trivial, a75607, trivial⟩

theorem a75610 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1890.g75610 ⟨trivial, trivial, trivial, trivial⟩

theorem a75611 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1890.g75611 ⟨trivial, trivial, trivial, trivial⟩

theorem a75612 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75612 ⟨trivial, a75611, trivial⟩

theorem a75613 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1890.g75613 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75614 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1890.g75614 ⟨a75613, a75612, trivial, a75610, trivial⟩

theorem a75615 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75615 ⟨trivial, a75614, trivial⟩

theorem a75616 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1890.g75616 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75617 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75617 ⟨trivial, a75616, trivial⟩

theorem a75618 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1890.g75618 ⟨trivial, a75617, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75619 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1890.g75619 ⟨a75618, a75615, trivial, trivial, trivial, trivial, trivial, a75609, trivial⟩

theorem a75620 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1890.g75620 ⟨a75619, a75606, trivial, trivial, trivial, a75589, trivial⟩

theorem a75621 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1890.g75621 ⟨a75620, a75579, a75557, trivial⟩

theorem a75622 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1890.g75622 ⟨trivial, trivial, trivial⟩

theorem a75623 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1890.g75623 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75624 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1890.g75624 ⟨a75623, trivial, trivial⟩

theorem a75625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75625 ⟨trivial, a75624, trivial⟩

theorem a75626 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1890.g75626 ⟨trivial, trivial, trivial, trivial⟩

theorem a75627 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75627 ⟨trivial, a75626, trivial⟩

theorem a75628 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1890.g75628 ⟨trivial, a75627, trivial, trivial, trivial, trivial, trivial⟩

theorem a75629 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1890.g75629 ⟨a75628, a75625, a75622, trivial⟩

theorem a75630 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75630 ⟨trivial, a75629, trivial⟩

theorem a75631 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1890.g75631 ⟨a75630, trivial⟩

theorem a75632 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1890.g75632 ⟨trivial, trivial, trivial⟩

theorem a75633 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1890.g75633 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75634 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1890.g75634 ⟨a75633, trivial, trivial⟩

theorem a75635 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75635 ⟨trivial, a75634, trivial⟩

theorem a75636 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1890.g75636 ⟨trivial, trivial, trivial, trivial⟩

theorem a75637 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1890.g75637 ⟨trivial, a75636, trivial⟩

theorem a75638 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1890.g75638 ⟨trivial, a75637, trivial, trivial, trivial, trivial, trivial⟩

theorem a75639 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1890.g75639 ⟨a75638, a75635, a75632, trivial⟩

theorem a75640 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1891.g75640 ⟨trivial, trivial, trivial⟩

theorem a75641 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1891.g75641 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1891.g75642 ⟨a75641, trivial, trivial⟩

theorem a75643 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75643 ⟨trivial, a75642, trivial⟩

theorem a75644 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1891.g75644 ⟨trivial, trivial, trivial, trivial⟩

theorem a75645 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75645 ⟨trivial, a75644, trivial⟩

theorem a75646 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1891.g75646 ⟨trivial, a75645, trivial, trivial, trivial, trivial, trivial⟩

theorem a75647 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1891.g75647 ⟨a75646, a75643, a75640, trivial⟩

theorem a75648 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75648 ⟨trivial, a75647, trivial⟩

theorem a75649 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1891.g75649 ⟨trivial, a75648, a75639, trivial⟩

theorem a75650 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1891.g75650 ⟨a75649, a75631, a75621, trivial⟩

theorem a75651 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1891.g75651 ⟨trivial, trivial, trivial, trivial⟩

theorem a75652 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75652 ⟨trivial, a75651, trivial⟩

theorem a75653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1891.g75653 ⟨a75652, trivial⟩

theorem a75654 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1891.g75654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75655 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1891.g75655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75656 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75656 ⟨trivial, a75655, trivial⟩

theorem a75657 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75657 ⟨trivial, a75656, trivial⟩

theorem a75658 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1891.g75658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75659 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1891.g75659 ⟨trivial, trivial, trivial, trivial, a75658, trivial⟩

theorem a75660 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block1891.g75660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a75659, trivial⟩

theorem a75661 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block1891.g75661 ⟨a75660, a75657, trivial, a75654, trivial, trivial⟩

theorem a75662 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75662 ⟨trivial, a75661, trivial⟩

theorem a75663 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1891.g75663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75664 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1891.g75664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75665 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75665 ⟨trivial, a75664, trivial⟩

theorem a75666 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1891.g75666 ⟨trivial, a75665, trivial, trivial, trivial, trivial, trivial, a75663, trivial⟩

theorem a75667 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1891.g75667 ⟨a75666, a75662, trivial, trivial, trivial⟩

theorem a75668 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1891.g75668 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75669 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75669 ⟨trivial, a75668, trivial⟩

theorem a75670 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1891.g75670 ⟨trivial, a75669, trivial, trivial, trivial, trivial⟩

theorem a75671 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1891.g75671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75672 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75672 ⟨trivial, a75671, trivial⟩

theorem a75673 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1891.g75673 ⟨trivial, a75672, trivial, trivial, trivial, trivial⟩

theorem a75674 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1891.g75674 ⟨trivial, a75673, trivial⟩

theorem a75675 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1891.g75675 ⟨trivial, a75674, trivial, trivial, trivial, a75670, trivial⟩

theorem a75676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1891.g75676 ⟨a75675, a75667, trivial⟩

theorem a75677 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1891.g75677 ⟨a75676, trivial⟩

theorem a75678 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1891.g75678 ⟨trivial, trivial, trivial⟩

theorem a75679 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1891.g75679 ⟨trivial, a75678, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
