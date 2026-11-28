module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0488
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0489
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0490
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0491
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0121

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a19520 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0488.g19520 ⟨a19519, trivial, trivial, trivial⟩

theorem a19521 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19521 ⟨trivial, a19520, trivial⟩

theorem a19522 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0488.g19522 ⟨trivial, trivial, trivial, trivial⟩

theorem a19523 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0488.g19523 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19524 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19524 ⟨trivial, a19523, trivial⟩

theorem a19525 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0488.g19525 ⟨trivial, trivial, trivial, trivial, trivial, a19524, trivial⟩

theorem a19526 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0488.g19526 ⟨a19525, a19522, a19521, trivial⟩

theorem a19527 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19527 ⟨trivial, a19526, trivial⟩

theorem a19528 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0488.g19528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19529 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0488.g19529 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19530 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19530 ⟨trivial, a19529, trivial⟩

theorem a19531 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0488.g19531 ⟨trivial, a19530, trivial, trivial, trivial, trivial, a19528, trivial⟩

theorem a19532 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0488.g19532 ⟨a19531, a19527, trivial, trivial, trivial, trivial, trivial⟩

theorem a19533 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0488.g19533 ⟨a19532, trivial, trivial⟩

theorem a19534 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0488.g19534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19535 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0488.g19535 ⟨a19534, trivial, trivial⟩

theorem a19536 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19536 ⟨trivial, a19535, trivial⟩

theorem a19537 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0488.g19537 ⟨trivial, trivial, trivial⟩

theorem a19538 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0488.g19538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19539 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0488.g19539 ⟨a19538, a19537, a19536, trivial⟩

theorem a19540 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0488.g19540 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19541 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19541 ⟨trivial, a19540, trivial⟩

theorem a19542 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19542 ⟨trivial, a19541, trivial⟩

theorem a19543 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19543 ⟨trivial, a19542, trivial⟩

theorem a19544 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0488.g19544 ⟨trivial, trivial, trivial, trivial⟩

theorem a19545 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19545 ⟨trivial, a19544, trivial⟩

theorem a19546 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19546 ⟨trivial, a19545, trivial⟩

theorem a19547 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0488.g19547 ⟨trivial, trivial, trivial, trivial⟩

theorem a19548 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19548 ⟨trivial, a19547, trivial⟩

theorem a19549 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0488.g19549 ⟨trivial, trivial, trivial, trivial⟩

theorem a19550 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0488.g19550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19551 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0488.g19551 ⟨a19550, a19549, a19548, trivial⟩

theorem a19552 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19552 ⟨trivial, a19551, trivial⟩

theorem a19553 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0488.g19553 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19554 : GoodAt (mkPar 11 4) tab11 [5, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0488.g19554 ⟨trivial, trivial, trivial⟩

theorem a19555 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0488.g19555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19556 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0488.g19556 ⟨trivial, a19555, trivial⟩

theorem a19557 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 158 Block0488.g19557 ⟨trivial, a19556, a19554, trivial, trivial, trivial, trivial, a19553, trivial⟩

theorem a19558 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0488.g19558 ⟨a19557, a19552, a19546, a19543, trivial, trivial, a19539, trivial⟩

theorem a19559 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0488.g19559 ⟨a19558, trivial, trivial⟩

theorem a19560 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19560 ⟨trivial, a19559, trivial⟩

theorem a19561 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0489.g19561 ⟨trivial, trivial, trivial⟩

theorem a19562 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0489.g19562 ⟨trivial, a19561, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19563 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0489.g19563 ⟨a19562, trivial, trivial⟩

theorem a19564 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0489.g19564 ⟨trivial, trivial, trivial⟩

theorem a19565 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0489.g19565 ⟨trivial, trivial, trivial⟩

theorem a19566 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0489.g19566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19567 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0489.g19567 ⟨a19566, a19565, a19564, trivial⟩

theorem a19568 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19568 ⟨trivial, a19567, trivial⟩

theorem a19569 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0489.g19569 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19570 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19570 ⟨trivial, a19569, trivial⟩

theorem a19571 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0489.g19571 ⟨trivial, a19570, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19572 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0489.g19572 ⟨a19571, a19568, trivial, trivial⟩

theorem a19573 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19573 ⟨trivial, a19572, trivial⟩

theorem a19574 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0489.g19574 ⟨trivial, trivial, trivial, trivial⟩

theorem a19575 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19575 ⟨trivial, a19574, trivial⟩

theorem a19576 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0489.g19576 ⟨trivial, a19575, trivial, trivial, trivial⟩

theorem a19577 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19577 ⟨trivial, a19576, trivial⟩

theorem a19578 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0489.g19578 ⟨trivial, a19577, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19579 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0489.g19579 ⟨a19578, a19573, trivial, trivial, a19563, trivial⟩

theorem a19580 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0489.g19580 ⟨a19579, a19560, a19533, trivial⟩

theorem a19581 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0489.g19581 ⟨trivial, trivial, trivial, trivial⟩

theorem a19582 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19582 ⟨trivial, a19581, trivial⟩

theorem a19583 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0489.g19583 ⟨a19582, a19580, trivial⟩

theorem a19584 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0489.g19584 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19585 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0489.g19585 ⟨trivial, trivial, a19584, trivial⟩

theorem a19586 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0489.g19586 ⟨trivial, trivial, a19585, trivial⟩

theorem a19587 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19587 ⟨trivial, a19586, trivial⟩

theorem a19588 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0489.g19588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19589 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0489.g19589 ⟨a19588, a19587, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19590 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0489.g19590 ⟨a19589, trivial, trivial⟩

theorem a19591 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0489.g19591 ⟨trivial, trivial, trivial, trivial⟩

theorem a19592 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0489.g19592 ⟨trivial, trivial, trivial, trivial⟩

theorem a19593 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19593 ⟨trivial, a19592, trivial⟩

theorem a19594 : GoodAt (mkPar 11 4) tab11 [7, 1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0489.g19594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19595 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0489.g19595 ⟨a19594, a19593, trivial, trivial, trivial, trivial, trivial, a19591, trivial⟩

theorem a19596 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0489.g19596 ⟨a19595, trivial, trivial⟩

theorem a19597 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19597 ⟨trivial, a19596, trivial⟩

theorem a19598 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0489.g19598 ⟨trivial, trivial, trivial, trivial⟩

theorem a19599 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0489.g19599 ⟨trivial, a19598, trivial⟩

theorem a19600 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0490.g19600 ⟨trivial, a19599, trivial, trivial, trivial, trivial, trivial⟩

theorem a19601 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0490.g19601 ⟨a19600, a19597, a19590, trivial⟩

theorem a19602 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0490.g19602 ⟨trivial, trivial, trivial, trivial⟩

theorem a19603 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19603 ⟨trivial, a19602, trivial⟩

theorem a19604 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0490.g19604 ⟨trivial, a19603, trivial, trivial⟩

theorem a19605 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0490.g19605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19606 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19606 ⟨trivial, a19605, trivial⟩

theorem a19607 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0490.g19607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19608 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0490.g19608 ⟨a19607, a19606, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19609 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0490.g19609 ⟨a19608, trivial, trivial, trivial⟩

theorem a19610 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0490.g19610 ⟨trivial, trivial, trivial, trivial⟩

theorem a19611 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0490.g19611 ⟨trivial, trivial, trivial, trivial⟩

theorem a19612 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19612 ⟨trivial, a19611, trivial⟩

theorem a19613 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0490.g19613 ⟨trivial, a19612, trivial, trivial⟩

theorem a19614 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0490.g19614 ⟨trivial, trivial, trivial, trivial⟩

theorem a19615 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0490.g19615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19616 : GoodAt (mkPar 11 4) tab11 [1, 5, 2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19616 ⟨trivial, a19615, trivial⟩

theorem a19617 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0490.g19617 ⟨trivial, a19616, trivial, trivial⟩

theorem a19618 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0490.g19618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19619 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19619 ⟨trivial, a19618, trivial⟩

theorem a19620 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0490.g19620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19621 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 30 Block0490.g19621 ⟨a19620, a19619, a19617, trivial, trivial, trivial, trivial, a19614, trivial⟩

theorem a19622 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0490.g19622 ⟨a19621, a19613, trivial, trivial⟩

theorem a19623 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19623 ⟨trivial, a19622, trivial⟩

theorem a19624 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0490.g19624 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19625 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0490.g19625 ⟨a19624, trivial, trivial, trivial⟩

theorem a19626 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0490.g19626 ⟨trivial, trivial, trivial, trivial⟩

theorem a19627 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19627 ⟨trivial, a19626, trivial⟩

theorem a19628 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0490.g19628 ⟨trivial, a19627, trivial, trivial, trivial⟩

theorem a19629 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19629 ⟨trivial, a19628, trivial⟩

theorem a19630 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0490.g19630 ⟨trivial, a19629, trivial, trivial, trivial, a19625, trivial⟩

theorem a19631 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0490.g19631 ⟨a19630, a19623, a19610, a19609, trivial⟩

theorem a19632 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19632 ⟨trivial, a19631, trivial⟩

theorem a19633 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0490.g19633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19634 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0490.g19634 ⟨a19633, trivial, trivial, trivial⟩

theorem a19635 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19635 ⟨trivial, a19634, trivial⟩

theorem a19636 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0490.g19636 ⟨trivial, a19635, trivial, trivial, trivial⟩

theorem a19637 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0490.g19637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19638 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0490.g19638 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19639 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0490.g19639 ⟨trivial, a19638, trivial⟩

theorem a19640 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0491.g19640 ⟨trivial, a19639, trivial, trivial⟩

theorem a19641 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0491.g19641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19642 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0491.g19642 ⟨a19641, a19640, trivial, trivial, trivial⟩

theorem a19643 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0491.g19643 ⟨trivial, a19642, trivial⟩

theorem a19644 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0491.g19644 ⟨trivial, a19643, trivial, trivial, a19637, trivial⟩

theorem a19645 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0491.g19645 ⟨trivial, a19644, trivial⟩

theorem a19646 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0491.g19646 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19647 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0491.g19647 ⟨a19646, trivial⟩

theorem a19648 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0491.g19648 ⟨a19647, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19649 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0491.g19649 ⟨a19648, a19645, trivial, trivial, trivial, trivial, a19636, trivial⟩

theorem a19650 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0491.g19650 ⟨a19649, a19632, trivial, a19604, trivial, trivial, a19601, trivial⟩

theorem a19651 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0491.g19651 ⟨a19650, a19583, trivial, a19518, trivial⟩

theorem a19652 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0491.g19652 ⟨a19651, a19464, trivial⟩

theorem a19653 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0491.g19653 ⟨trivial, trivial, trivial, trivial⟩

theorem a19654 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0491.g19654 ⟨trivial, a19653, trivial⟩

theorem a19655 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0491.g19655 ⟨trivial, trivial, trivial⟩

theorem a19656 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0491.g19656 ⟨trivial, a19655, trivial, trivial, trivial, trivial⟩

theorem a19657 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0491.g19657 ⟨a19656, a19654, trivial, trivial, trivial⟩

theorem a19658 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0491.g19658 ⟨a19657, trivial⟩

theorem a19659 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0491.g19659 ⟨trivial, trivial, trivial, trivial⟩

theorem a19660 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0491.g19660 ⟨trivial, a19659, trivial⟩

theorem a19661 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0491.g19661 ⟨trivial, a19660, trivial, trivial⟩

theorem a19662 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0491.g19662 ⟨trivial, a19661, trivial⟩

theorem a19663 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0491.g19663 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19664 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0491.g19664 ⟨a19663, a19662, trivial, trivial⟩

theorem a19665 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0491.g19665 ⟨a19664, a19658, trivial⟩

theorem a19666 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0491.g19666 ⟨trivial, trivial, trivial⟩

theorem a19667 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0491.g19667 ⟨trivial, trivial, trivial, trivial⟩

theorem a19668 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0491.g19668 ⟨trivial, a19667, trivial⟩

theorem a19669 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0491.g19669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19670 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0491.g19670 ⟨a19669, a19668, trivial, a19666, trivial⟩

theorem a19671 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0491.g19671 ⟨a19670, a19665, trivial⟩

theorem a19672 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0491.g19672 ⟨trivial, a19671, trivial⟩

theorem a19673 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0491.g19673 ⟨a19672, a19652, trivial⟩

theorem a19674 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0491.g19674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19675 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0491.g19675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19676 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0491.g19676 ⟨trivial, a19675, trivial⟩

theorem a19677 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0491.g19677 ⟨trivial, a19676, trivial, trivial⟩

theorem a19678 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0491.g19678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19679 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0491.g19679 ⟨a19678, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
