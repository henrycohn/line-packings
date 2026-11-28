module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0488
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0489
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0490
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0491
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0117
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0118
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0119
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0120
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0121

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a19520 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0488.g19520 ⟨a19519, a19517, trivial, a19507, trivial⟩

theorem a19521 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19521 ⟨trivial, a19520, trivial⟩

theorem a19522 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0488.g19522 ⟨trivial, trivial, trivial⟩

theorem a19523 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19523 ⟨trivial, a19522, trivial⟩

theorem a19524 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0488.g19524 ⟨trivial, trivial, a19523, trivial⟩

theorem a19525 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19525 ⟨trivial, a19524, trivial⟩

theorem a19526 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0488.g19526 ⟨trivial, a19525, trivial, trivial, trivial, trivial⟩

theorem a19527 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0488.g19527 ⟨trivial, trivial, trivial, trivial⟩

theorem a19528 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0488.g19528 ⟨trivial, trivial, trivial, trivial⟩

theorem a19529 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19529 ⟨trivial, a19528, trivial⟩

theorem a19530 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0488.g19530 ⟨trivial, a19529, a19527, trivial, trivial, trivial⟩

theorem a19531 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19531 ⟨trivial, a19530, trivial⟩

theorem a19532 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0488.g19532 ⟨trivial, a19531, trivial, trivial, trivial, a19526, trivial⟩

theorem a19533 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0488.g19533 ⟨trivial, trivial, trivial, trivial⟩

theorem a19534 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0488.g19534 ⟨trivial, a19533, trivial, trivial, trivial⟩

theorem a19535 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19535 ⟨trivial, a19534, trivial⟩

theorem a19536 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0488.g19536 ⟨trivial, a19535, trivial, trivial, trivial, trivial⟩

theorem a19537 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0488.g19537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19538 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19538 ⟨trivial, a19537, trivial⟩

theorem a19539 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0488.g19539 ⟨trivial, a19538, trivial, trivial⟩

theorem a19540 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0488.g19540 ⟨trivial, trivial, trivial, trivial⟩

theorem a19541 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0488.g19541 ⟨trivial, a19540, trivial, trivial, trivial⟩

theorem a19542 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19542 ⟨trivial, a19541, trivial⟩

theorem a19543 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0488.g19543 ⟨trivial, a19542, a19539, trivial, trivial, trivial⟩

theorem a19544 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19544 ⟨trivial, a19543, trivial⟩

theorem a19545 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0488.g19545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19546 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0488.g19546 ⟨a19545, a19544, trivial, a19536, trivial⟩

theorem a19547 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0488.g19547 ⟨a19546, trivial⟩

theorem a19548 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19548 ⟨trivial, a19547, trivial⟩

theorem a19549 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0488.g19549 ⟨trivial, trivial, trivial, trivial⟩

theorem a19550 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19550 ⟨trivial, a19549, trivial⟩

theorem a19551 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0488.g19551 ⟨trivial, a19550, trivial, trivial, trivial, trivial⟩

theorem a19552 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0488.g19552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19553 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19553 ⟨trivial, a19552, trivial⟩

theorem a19554 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0488.g19554 ⟨trivial, a19553, trivial, trivial, a19551, trivial⟩

theorem a19555 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0488.g19555 ⟨trivial, a19554, trivial⟩

theorem a19556 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0488.g19556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19557 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0488.g19557 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19558 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0488.g19558 ⟨a19557, trivial⟩

theorem a19559 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0488.g19559 ⟨a19558, trivial, trivial, trivial, trivial, trivial, a19556, trivial⟩

theorem a19560 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0489.g19560 ⟨a19559, a19555, a19548, trivial, trivial, trivial, trivial, a19532, trivial⟩

theorem a19561 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0489.g19561 ⟨a19560, a19521, a19496, trivial, trivial, trivial, trivial, a19455, trivial⟩

theorem a19562 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0489.g19562 ⟨a19561, a19420, a19343, trivial, trivial, trivial, a19280, trivial⟩

theorem a19563 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0489.g19563 ⟨a19562, a19141, trivial, trivial, a19037, trivial⟩

theorem a19564 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0489.g19564 ⟨a19563, a18827, trivial⟩

theorem a19565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0489.g19565 ⟨trivial, trivial, trivial, trivial⟩

theorem a19566 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0489.g19566 ⟨trivial, trivial, trivial, trivial⟩

theorem a19567 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0489.g19567 ⟨trivial, a19566, trivial⟩

theorem a19568 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0489.g19568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0489.g19569 ⟨a19568, a19567, a19565, trivial⟩

theorem a19570 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0489.g19570 ⟨a19569, trivial⟩

theorem a19571 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0489.g19571 ⟨trivial, a19570, trivial⟩

theorem a19572 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0489.g19572 ⟨trivial, trivial, trivial⟩

theorem a19573 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0489.g19573 ⟨a19572, trivial⟩

theorem a19574 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0489.g19574 ⟨trivial, trivial, trivial, trivial⟩

theorem a19575 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0489.g19575 ⟨a19574, trivial⟩

theorem a19576 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0489.g19576 ⟨trivial, a19575, trivial, trivial, trivial, trivial⟩

theorem a19577 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0489.g19577 ⟨a19576, a19573, a19571, trivial, trivial, trivial⟩

theorem a19578 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0489.g19578 ⟨a19577, trivial, trivial⟩

theorem a19579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0489.g19579 ⟨a19578, trivial, trivial⟩

theorem a19580 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0489.g19580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19581 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0489.g19581 ⟨a19580, trivial, trivial, trivial, trivial, trivial⟩

theorem a19582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0489.g19582 ⟨a19581, trivial, trivial, trivial, trivial⟩

theorem a19583 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0489.g19583 ⟨a19582, a19579, trivial⟩

theorem a19584 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0489.g19584 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19585 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0489.g19585 ⟨a19584, trivial, trivial⟩

theorem a19586 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0489.g19586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19587 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0489.g19587 ⟨a19586, trivial, a19585, trivial⟩

theorem a19588 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0489.g19588 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19589 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0489.g19589 ⟨a19588, trivial, trivial⟩

theorem a19590 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0489.g19590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19591 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0489.g19591 ⟨a19590, a19589, trivial⟩

theorem a19592 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0489.g19592 ⟨a19591, trivial⟩

theorem a19593 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0489.g19593 ⟨trivial, trivial, trivial⟩

theorem a19594 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0489.g19594 ⟨trivial, a19593, trivial⟩

theorem a19595 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0489.g19595 ⟨trivial, a19594, trivial, trivial⟩

theorem a19596 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0489.g19596 ⟨trivial, trivial, trivial, a19595, trivial⟩

theorem a19597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0489.g19597 ⟨trivial, trivial, trivial, trivial⟩

theorem a19598 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0489.g19598 ⟨trivial, a19597, trivial⟩

theorem a19599 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0489.g19599 ⟨trivial, a19598, trivial⟩

theorem a19600 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0490.g19600 ⟨trivial, a19599, trivial⟩

theorem a19601 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0490.g19601 ⟨trivial, trivial, trivial, trivial⟩

theorem a19602 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0490.g19602 ⟨trivial, trivial, a19601, trivial⟩

theorem a19603 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0490.g19603 ⟨a19602, trivial⟩

theorem a19604 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0490.g19604 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19605 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0490.g19605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a19604, trivial⟩

theorem a19606 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0490.g19606 ⟨a19605, a19603, a19600, trivial, trivial, trivial, a19596, trivial⟩

theorem a19607 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0490.g19607 ⟨a19606, a19592, trivial, trivial, a19587, trivial⟩

theorem a19608 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0490.g19608 ⟨a19607, a19583, trivial⟩

theorem a19609 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0490.g19609 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19610 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0490.g19610 ⟨a19609, trivial, trivial⟩

theorem a19611 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0490.g19611 ⟨trivial, a19610, trivial⟩

theorem a19612 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0490.g19612 ⟨a19611, a19608, trivial⟩

theorem a19613 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0490.g19613 ⟨a19612, a19564, trivial⟩

theorem a19614 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0490.g19614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19615 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0490.g19615 ⟨a19614, trivial, trivial⟩

theorem a19616 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0490.g19616 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19617 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0490.g19617 ⟨trivial, trivial, a19616, trivial⟩

theorem a19618 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0490.g19618 ⟨trivial, a19617, trivial⟩

theorem a19619 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0490.g19619 ⟨trivial, a19618, trivial, trivial, trivial, trivial⟩

theorem a19620 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0490.g19620 ⟨a19619, a19615, trivial, trivial⟩

theorem a19621 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0490.g19621 ⟨trivial, a19620, trivial⟩

theorem a19622 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0490.g19622 ⟨trivial, trivial, trivial⟩

theorem a19623 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0490.g19623 ⟨trivial, a19622, trivial⟩

theorem a19624 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0490.g19624 ⟨trivial, a19623, trivial, trivial, trivial, trivial⟩

theorem a19625 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0490.g19625 ⟨a19624, a19621, trivial⟩

theorem a19626 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0490.g19626 ⟨trivial, trivial, trivial, trivial⟩

theorem a19627 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0490.g19627 ⟨trivial, trivial, trivial, trivial⟩

theorem a19628 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0490.g19628 ⟨trivial, a19627, trivial⟩

theorem a19629 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0490.g19629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19630 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0490.g19630 ⟨a19629, a19628, a19626, trivial⟩

theorem a19631 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0490.g19631 ⟨a19630, trivial⟩

theorem a19632 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0490.g19632 ⟨trivial, trivial, trivial, trivial⟩

theorem a19633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0490.g19633 ⟨trivial, trivial, trivial, trivial⟩

theorem a19634 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0490.g19634 ⟨trivial, a19633, trivial⟩

theorem a19635 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0490.g19635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19636 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0490.g19636 ⟨a19635, a19634, a19632, trivial⟩

theorem a19637 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0490.g19637 ⟨a19636, trivial⟩

theorem a19638 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0490.g19638 ⟨trivial, a19637, trivial, a19631, trivial⟩

theorem a19639 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0490.g19639 ⟨trivial, trivial, trivial⟩

theorem a19640 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0491.g19640 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19641 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0491.g19641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19642 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0491.g19642 ⟨a19641, trivial, trivial, trivial, trivial⟩

theorem a19643 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19643 ⟨trivial, a19642, trivial⟩

theorem a19644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0491.g19644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19645 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0491.g19645 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19646 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19646 ⟨trivial, a19645, trivial⟩

theorem a19647 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0491.g19647 ⟨trivial, a19646, trivial, trivial, trivial, trivial, a19644, trivial⟩

theorem a19648 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0491.g19648 ⟨a19647, a19643, a19640, trivial⟩

theorem a19649 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0491.g19649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19650 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0491.g19650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19651 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19651 ⟨trivial, a19650, trivial⟩

theorem a19652 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0491.g19652 ⟨trivial, a19651, trivial, trivial, a19649, trivial⟩

theorem a19653 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0491.g19653 ⟨a19652, a19648, trivial⟩

theorem a19654 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0491.g19654 ⟨a19653, trivial⟩

theorem a19655 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0491.g19655 ⟨trivial, a19654, trivial, a19639, trivial⟩

theorem a19656 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0491.g19656 ⟨trivial, trivial, trivial, trivial⟩

theorem a19657 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0491.g19657 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19658 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0491.g19658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a19657, trivial⟩

theorem a19659 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0491.g19659 ⟨trivial, trivial, a19658, trivial⟩

theorem a19660 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19660 ⟨trivial, a19659, trivial⟩

theorem a19661 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0491.g19661 ⟨trivial, a19660, trivial, trivial, trivial, trivial, trivial⟩

theorem a19662 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0491.g19662 ⟨a19661, a19656, trivial, trivial⟩

theorem a19663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0491.g19663 ⟨trivial, trivial, trivial, trivial⟩

theorem a19664 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0491.g19664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19665 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0491.g19665 ⟨trivial, trivial, a19664, trivial⟩

theorem a19666 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19666 ⟨trivial, a19665, trivial⟩

theorem a19667 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0491.g19667 ⟨trivial, a19666, trivial, trivial, trivial⟩

theorem a19668 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19668 ⟨trivial, a19667, trivial⟩

theorem a19669 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0491.g19669 ⟨trivial, a19668, trivial, trivial, trivial, a19663, trivial⟩

theorem a19670 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0491.g19670 ⟨a19669, a19662, trivial⟩

theorem a19671 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0491.g19671 ⟨trivial, trivial, trivial, trivial⟩

theorem a19672 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19672 ⟨trivial, a19671, trivial⟩

theorem a19673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0491.g19673 ⟨trivial, a19672, trivial, trivial⟩

theorem a19674 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0491.g19674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19675 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0491.g19675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19676 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19676 ⟨trivial, a19675, trivial⟩

theorem a19677 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0491.g19677 ⟨trivial, a19676, a19674, trivial⟩

theorem a19678 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0491.g19678 ⟨trivial, a19677, trivial⟩

theorem a19679 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0491.g19679 ⟨trivial, a19678, trivial, trivial, a19673, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
