module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2488
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2489
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2490
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2491
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0619
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0620
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0621

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a99520 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2488.g99520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99521 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2488.g99521 ⟨trivial, a99520, trivial, trivial⟩

theorem a99522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2488.g99522 ⟨a99521, a99519, trivial⟩

theorem a99523 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2488.g99523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99524 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2488.g99524 ⟨a99523, a99522, trivial⟩

theorem a99525 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2488.g99525 ⟨trivial, trivial, trivial⟩

theorem a99526 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2488.g99526 ⟨trivial, trivial, a99525, trivial⟩

theorem a99527 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2488.g99527 ⟨trivial, trivial, trivial⟩

theorem a99528 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2488.g99528 ⟨trivial, a99527, trivial⟩

theorem a99529 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2488.g99529 ⟨trivial, a99528, trivial⟩

theorem a99530 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2488.g99530 ⟨trivial, a99529, a99526, trivial, trivial⟩

theorem a99531 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2488.g99531 ⟨trivial, trivial, trivial, trivial⟩

theorem a99532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2488.g99532 ⟨trivial, a99531, trivial, trivial, trivial⟩

theorem a99533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2488.g99533 ⟨a99532, trivial, trivial⟩

theorem a99534 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2488.g99534 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99535 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2488.g99535 ⟨a99534, a99533, trivial⟩

theorem a99536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2488.g99536 ⟨trivial, trivial, trivial, trivial⟩

theorem a99537 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2488.g99537 ⟨trivial, trivial, trivial, trivial, trivial, a99536, trivial⟩

theorem a99538 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2488.g99538 ⟨a99537, a99535, trivial⟩

theorem a99539 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2488.g99539 ⟨trivial, a99538, trivial⟩

theorem a99540 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2488.g99540 ⟨trivial, trivial, trivial, trivial⟩

theorem a99541 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2488.g99541 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99542 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2488.g99542 ⟨trivial, trivial, trivial⟩

theorem a99543 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2488.g99543 ⟨trivial, trivial, a99542, trivial⟩

theorem a99544 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2488.g99544 ⟨trivial, a99543, trivial⟩

theorem a99545 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 174 Block2488.g99545 ⟨trivial, a99544, trivial, a99541, trivial, trivial, trivial, a99540, trivial⟩

theorem a99546 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2488.g99546 ⟨a99545, a99539, a99530, a99524, trivial⟩

theorem a99547 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2488.g99547 ⟨trivial, a99546, trivial⟩

theorem a99548 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2488.g99548 ⟨trivial, trivial, trivial, trivial⟩

theorem a99549 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2488.g99549 ⟨trivial, trivial, trivial⟩

theorem a99550 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2488.g99550 ⟨trivial, trivial, a99549, trivial⟩

theorem a99551 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2488.g99551 ⟨trivial, a99550, trivial⟩

theorem a99552 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2488.g99552 ⟨trivial, a99551, trivial, trivial, a99548, trivial⟩

theorem a99553 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2488.g99553 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99554 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2488.g99554 ⟨trivial, trivial, a99553, trivial⟩

theorem a99555 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2488.g99555 ⟨trivial, trivial, a99554, trivial, trivial⟩

theorem a99556 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2488.g99556 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99557 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2488.g99557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99558 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 7, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2488.g99558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99559 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 7, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2488.g99559 ⟨trivial, a99558, trivial⟩

theorem a99560 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2489.g99560 ⟨trivial, a99559, trivial, trivial, a99557, trivial⟩

theorem a99561 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2489.g99561 ⟨trivial, a99560, trivial⟩

theorem a99562 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2489.g99562 ⟨trivial, a99561, a99556, trivial⟩

theorem a99563 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2489.g99563 ⟨trivial, trivial, trivial, trivial⟩

theorem a99564 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2489.g99564 ⟨trivial, trivial, trivial, trivial⟩

theorem a99565 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2489.g99565 ⟨trivial, a99564, trivial⟩

theorem a99566 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2489.g99566 ⟨trivial, a99565, trivial, trivial, a99563, trivial⟩

theorem a99567 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2489.g99567 ⟨trivial, a99566, trivial⟩

theorem a99568 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2489.g99568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99569 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 62 Block2489.g99569 ⟨a99568, a99567, a99562, a99555, trivial, trivial, trivial, trivial, trivial, a99552, trivial⟩

theorem a99570 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2489.g99570 ⟨a99569, a99547, a99517, a99473, a99467, trivial, trivial, a99466, trivial⟩

theorem a99571 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2489.g99571 ⟨a99570, a99427, a99241, a99116, a99098, trivial⟩

theorem a99572 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2489.g99572 ⟨trivial, trivial, trivial⟩

theorem a99573 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2489.g99573 ⟨trivial, a99572, trivial⟩

theorem a99574 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2489.g99574 ⟨trivial, a99573, trivial⟩

theorem a99575 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2489.g99575 ⟨trivial, a99574, trivial, trivial⟩

theorem a99576 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2489.g99576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99577 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2489.g99577 ⟨a99576, a99575, trivial, trivial⟩

theorem a99578 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2489.g99578 ⟨trivial, trivial, trivial, trivial⟩

theorem a99579 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2489.g99579 ⟨trivial, a99578, trivial⟩

theorem a99580 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2489.g99580 ⟨trivial, a99579, trivial, trivial⟩

theorem a99581 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2489.g99581 ⟨trivial, trivial, trivial⟩

theorem a99582 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2489.g99582 ⟨trivial, trivial, trivial⟩

theorem a99583 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2489.g99583 ⟨a99582, trivial⟩

theorem a99584 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2489.g99584 ⟨trivial, a99583, trivial, trivial⟩

theorem a99585 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2489.g99585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99586 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2489.g99586 ⟨a99585, a99584, a99581, trivial⟩

theorem a99587 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2489.g99587 ⟨a99586, trivial⟩

theorem a99588 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2489.g99588 ⟨trivial, trivial, trivial, trivial⟩

theorem a99589 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2489.g99589 ⟨trivial, trivial, a99588, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99590 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2489.g99590 ⟨a99589, a99587, a99580, trivial, a99577, trivial⟩

theorem a99591 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2489.g99591 ⟨trivial, a99590, trivial⟩

theorem a99592 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2489.g99592 ⟨a99591, a99571, trivial⟩

theorem a99593 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2489.g99593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99594 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2489.g99594 ⟨trivial, trivial, a99593, trivial, trivial⟩

theorem a99595 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2489.g99595 ⟨trivial, a99594, trivial, trivial⟩

theorem a99596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2489.g99596 ⟨a99595, trivial, trivial⟩

theorem a99597 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2489.g99597 ⟨trivial, trivial, trivial⟩

theorem a99598 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2489.g99598 ⟨trivial, trivial, trivial⟩

theorem a99599 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2489.g99599 ⟨trivial, a99598, trivial⟩

theorem a99600 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2490.g99600 ⟨trivial, trivial, trivial, trivial⟩

theorem a99601 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99601 ⟨trivial, a99600, trivial⟩

theorem a99602 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99602 ⟨trivial, a99601, trivial⟩

theorem a99603 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99603 ⟨trivial, a99602, trivial⟩

theorem a99604 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2490.g99604 ⟨trivial, a99603, trivial, a99599, trivial⟩

theorem a99605 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2490.g99605 ⟨trivial, trivial, trivial⟩

theorem a99606 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99606 ⟨trivial, a99605, trivial⟩

theorem a99607 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99607 ⟨trivial, a99606, trivial⟩

theorem a99608 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2490.g99608 ⟨trivial, a99607, a99604, a99597, trivial⟩

theorem a99609 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2490.g99609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99610 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2490.g99610 ⟨trivial, trivial, a99609, trivial⟩

theorem a99611 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99611 ⟨trivial, a99610, trivial⟩

theorem a99612 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99612 ⟨trivial, a99611, trivial⟩

theorem a99613 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2490.g99613 ⟨trivial, trivial, trivial, trivial⟩

theorem a99614 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99614 ⟨trivial, a99613, trivial⟩

theorem a99615 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2490.g99615 ⟨trivial, a99614, trivial, trivial, trivial⟩

theorem a99616 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2490.g99616 ⟨trivial, trivial, trivial, a99615, trivial, trivial⟩

theorem a99617 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 5, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2490.g99617 ⟨trivial, trivial, trivial, trivial⟩

theorem a99618 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99618 ⟨trivial, a99617, trivial⟩

theorem a99619 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99619 ⟨trivial, a99618, trivial⟩

theorem a99620 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99620 ⟨trivial, a99619, trivial⟩

theorem a99621 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2490.g99621 ⟨trivial, a99620, trivial, trivial, trivial⟩

theorem a99622 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2490.g99622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 6, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2490.g99623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99624 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99624 ⟨trivial, a99623, trivial⟩

theorem a99625 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2490.g99625 ⟨trivial, a99624, a99622, trivial⟩

theorem a99626 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99626 ⟨trivial, a99625, trivial⟩

theorem a99627 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99627 ⟨trivial, a99626, trivial⟩

theorem a99628 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99628 ⟨trivial, a99627, trivial⟩

theorem a99629 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2490.g99629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99630 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2490.g99630 ⟨a99629, a99628, a99621, a99616, trivial, trivial, trivial, a99612, trivial⟩

theorem a99631 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2490.g99631 ⟨a99630, a99608, a99596, trivial⟩

theorem a99632 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2490.g99632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99633 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2490.g99633 ⟨trivial, trivial, trivial, trivial⟩

theorem a99634 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2490.g99634 ⟨trivial, trivial, trivial, trivial⟩

theorem a99635 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2490.g99635 ⟨trivial, trivial, trivial, trivial⟩

theorem a99636 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2490.g99636 ⟨trivial, a99635, trivial⟩

theorem a99637 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2490.g99637 ⟨trivial, a99636, trivial, a99634, trivial⟩

theorem a99638 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2490.g99638 ⟨trivial, trivial, trivial⟩

theorem a99639 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2490.g99639 ⟨trivial, trivial, a99638, trivial⟩

theorem a99640 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99640 ⟨trivial, a99639, trivial⟩

theorem a99641 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 20 Block2491.g99641 ⟨trivial, a99640, trivial, a99637, a99633, trivial⟩

theorem a99642 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2491.g99642 ⟨trivial, trivial, trivial⟩

theorem a99643 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2491.g99643 ⟨trivial, trivial, trivial⟩

theorem a99644 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99644 ⟨trivial, a99643, trivial⟩

theorem a99645 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99645 ⟨trivial, a99644, trivial⟩

theorem a99646 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2491.g99646 ⟨trivial, a99645, trivial, trivial⟩

theorem a99647 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2491.g99647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99648 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2491.g99648 ⟨a99647, a99646, a99642, trivial⟩

theorem a99649 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2491.g99649 ⟨trivial, trivial, trivial⟩

theorem a99650 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2491.g99650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99651 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2491.g99651 ⟨a99650, trivial, trivial⟩

theorem a99652 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99652 ⟨trivial, a99651, trivial⟩

theorem a99653 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2491.g99653 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99654 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2491.g99654 ⟨a99653, a99652, trivial⟩

theorem a99655 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2491.g99655 ⟨trivial, trivial, trivial⟩

theorem a99656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2491.g99656 ⟨trivial, a99655, trivial, trivial⟩

theorem a99657 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99657 ⟨trivial, a99656, trivial⟩

theorem a99658 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99658 ⟨trivial, a99657, trivial⟩

theorem a99659 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99659 ⟨trivial, a99658, trivial⟩

theorem a99660 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2491.g99660 ⟨trivial, a99659, trivial, trivial⟩

theorem a99661 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2491.g99661 ⟨trivial, trivial, trivial, trivial⟩

theorem a99662 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2491.g99662 ⟨trivial, trivial, trivial, trivial⟩

theorem a99663 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99663 ⟨trivial, a99662, trivial⟩

theorem a99664 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2491.g99664 ⟨trivial, a99663, trivial, trivial⟩

theorem a99665 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2491.g99665 ⟨trivial, trivial, a99664, trivial, trivial, trivial, a99661, trivial⟩

theorem a99666 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2491.g99666 ⟨a99665, a99660, a99654, trivial⟩

theorem a99667 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2491.g99667 ⟨trivial, a99666, trivial⟩

theorem a99668 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2491.g99668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99669 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2491.g99669 ⟨a99668, a99667, a99649, a99648, trivial⟩

theorem a99670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2491.g99670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99671 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2491.g99671 ⟨a99670, trivial, trivial⟩

theorem a99672 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2491.g99672 ⟨trivial, trivial, trivial, trivial⟩

theorem a99673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2491.g99673 ⟨a99672, a99671, trivial⟩

theorem a99674 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2491.g99674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a99675 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2491.g99675 ⟨trivial, trivial, a99674, trivial, trivial⟩

theorem a99676 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2491.g99676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99677 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2491.g99677 ⟨a99676, a99675, trivial, trivial, trivial, trivial⟩

theorem a99678 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2491.g99678 ⟨a99677, a99673, trivial⟩

theorem a99679 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2491.g99679 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
