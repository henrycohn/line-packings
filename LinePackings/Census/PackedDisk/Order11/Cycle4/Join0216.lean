module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0864
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0865
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0866
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0867
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0215

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a34560 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0864.g34560 ⟨a34559, trivial, trivial, trivial, trivial⟩

theorem a34561 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34561 ⟨trivial, a34560, trivial⟩

theorem a34562 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0864.g34562 ⟨a34561, trivial⟩

theorem a34563 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0864.g34563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34564 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0864.g34564 ⟨a34563, trivial, trivial, trivial⟩

theorem a34565 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34565 ⟨trivial, trivial, trivial, trivial⟩

theorem a34566 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0864.g34566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34567 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0864.g34567 ⟨a34566, trivial, a34565, trivial, trivial⟩

theorem a34568 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34568 ⟨trivial, a34567, trivial⟩

theorem a34569 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0864.g34569 ⟨trivial, a34568, a34564, trivial⟩

theorem a34570 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0864.g34570 ⟨a34569, a34562, trivial⟩

theorem a34571 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0864.g34571 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34572 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0864.g34572 ⟨trivial, trivial, trivial, a34571, trivial⟩

theorem a34573 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34573 ⟨trivial, trivial, trivial, trivial⟩

theorem a34574 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34574 ⟨trivial, a34573, trivial⟩

theorem a34575 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0864.g34575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34576 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0864.g34576 ⟨a34575, a34574, trivial, trivial, trivial⟩

theorem a34577 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0864.g34577 ⟨trivial, trivial, a34576, trivial⟩

theorem a34578 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34578 ⟨trivial, trivial, trivial, trivial⟩

theorem a34579 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34579 ⟨trivial, a34578, trivial⟩

theorem a34580 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0864.g34580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34581 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0864.g34581 ⟨a34580, a34579, trivial, trivial, trivial⟩

theorem a34582 : GoodAt (mkPar 11 4) tab11 [2, 2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34582 ⟨trivial, a34581, trivial⟩

theorem a34583 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0864.g34583 ⟨trivial, a34582, a34577, trivial, trivial⟩

theorem a34584 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34584 ⟨trivial, trivial, trivial, trivial⟩

theorem a34585 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34585 ⟨trivial, a34584, trivial⟩

theorem a34586 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34586 ⟨trivial, trivial, trivial, trivial⟩

theorem a34587 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0864.g34587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a34586, trivial⟩

theorem a34588 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0864.g34588 ⟨a34587, a34585, trivial, trivial, trivial⟩

theorem a34589 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34589 ⟨trivial, trivial, trivial, trivial⟩

theorem a34590 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0864.g34590 ⟨a34589, trivial, a34588, trivial⟩

theorem a34591 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0864.g34591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34592 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0864.g34592 ⟨trivial, trivial, trivial, a34591, trivial, trivial⟩

theorem a34593 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34593 ⟨trivial, trivial, trivial, trivial⟩

theorem a34594 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34594 ⟨trivial, trivial, trivial, trivial⟩

theorem a34595 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34595 ⟨trivial, a34594, trivial⟩

theorem a34596 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0864.g34596 ⟨trivial, a34595, trivial, a34593, trivial⟩

theorem a34597 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0864.g34597 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34598 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0864.g34598 ⟨trivial, trivial, trivial, a34597, trivial⟩

theorem a34599 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34599 ⟨trivial, trivial, trivial, trivial⟩

theorem a34600 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34601 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0865.g34601 ⟨trivial, trivial, trivial, trivial, trivial, a34600, trivial⟩

theorem a34602 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0865.g34602 ⟨a34601, trivial, a34599, a34598, trivial⟩

theorem a34603 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34603 ⟨trivial, a34602, trivial⟩

theorem a34604 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34604 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34605 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0865.g34605 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34606 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0865.g34606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34607 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0865.g34607 ⟨a34606, trivial, a34605, a34604, trivial⟩

theorem a34608 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0865.g34608 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34609 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34610 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0865.g34610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34611 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34611 ⟨trivial, a34610, trivial⟩

theorem a34612 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0865.g34612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34613 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 38 Block0865.g34613 ⟨a34612, a34611, trivial, a34609, a34608, trivial, trivial, a34607, trivial⟩

theorem a34614 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0865.g34614 ⟨a34613, a34603, a34596, a34592, trivial, trivial⟩

theorem a34615 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0865.g34615 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34616 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34616 ⟨trivial, a34615, trivial⟩

theorem a34617 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0865.g34617 ⟨a34616, a34614, trivial⟩

theorem a34618 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34619 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34619 ⟨trivial, a34618, trivial⟩

theorem a34620 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0865.g34620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34621 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0865.g34621 ⟨a34620, a34619, trivial, trivial, trivial, trivial⟩

theorem a34622 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34623 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34624 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0865.g34624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34625 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0865.g34625 ⟨trivial, trivial, a34624, trivial⟩

theorem a34626 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34627 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34627 ⟨trivial, a34626, trivial⟩

theorem a34628 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0865.g34628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34629 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0865.g34629 ⟨a34628, a34627, trivial, trivial, trivial, trivial, trivial⟩

theorem a34630 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34630 ⟨trivial, a34629, trivial⟩

theorem a34631 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0865.g34631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34632 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0865.g34632 ⟨a34631, a34630, a34625, a34623, a34622, trivial, a34621, trivial⟩

theorem a34633 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 1 Block0865.g34633 ⟨a34632, a34617, a34590, a34583, a34572, trivial, trivial⟩

theorem a34634 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0865.g34634 ⟨a34633, a34570, a34558, trivial, trivial⟩

theorem a34635 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34635 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34636 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34636 ⟨trivial, a34635, trivial⟩

theorem a34637 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34637 ⟨trivial, a34636, trivial⟩

theorem a34638 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34638 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34639 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0865.g34639 ⟨a34638, trivial⟩

theorem a34640 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0866.g34640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34641 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0866.g34641 ⟨a34640, a34639, a34637, trivial, trivial, trivial, trivial⟩

theorem a34642 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0866.g34642 ⟨a34641, trivial, trivial⟩

theorem a34643 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34643 ⟨trivial, trivial, trivial, trivial⟩

theorem a34644 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34644 ⟨trivial, a34643, trivial⟩

theorem a34645 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0866.g34645 ⟨trivial, a34644, trivial, trivial⟩

theorem a34646 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34646 ⟨trivial, a34645, trivial⟩

theorem a34647 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0866.g34647 ⟨a34646, trivial⟩

theorem a34648 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34648 ⟨trivial, trivial, trivial, trivial⟩

theorem a34649 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34649 ⟨trivial, trivial, trivial, trivial⟩

theorem a34650 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34650 ⟨trivial, a34649, trivial⟩

theorem a34651 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0866.g34651 ⟨trivial, a34650, a34648, trivial⟩

theorem a34652 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0866.g34652 ⟨a34651, a34647, a34642, trivial⟩

theorem a34653 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34653 ⟨trivial, trivial, trivial, trivial⟩

theorem a34654 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0866.g34654 ⟨a34653, trivial, trivial⟩

theorem a34655 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34655 ⟨trivial, trivial, trivial, trivial⟩

theorem a34656 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0866.g34656 ⟨a34655, a34654, trivial⟩

theorem a34657 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0866.g34657 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34658 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0866.g34658 ⟨a34657, trivial, trivial, trivial⟩

theorem a34659 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34659 ⟨trivial, a34658, trivial⟩

theorem a34660 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34660 ⟨trivial, a34659, trivial⟩

theorem a34661 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34661 ⟨trivial, trivial, trivial, trivial⟩

theorem a34662 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0866.g34662 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34663 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0866.g34663 ⟨a34662, trivial⟩

theorem a34664 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0866.g34664 ⟨trivial, trivial, trivial, trivial, a34663, trivial⟩

theorem a34665 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0866.g34665 ⟨a34664, a34661, trivial, trivial⟩

theorem a34666 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0866.g34666 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34667 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34667 ⟨trivial, a34666, trivial⟩

theorem a34668 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34668 ⟨trivial, a34667, trivial⟩

theorem a34669 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34669 ⟨trivial, trivial, trivial, trivial⟩

theorem a34670 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0866.g34670 ⟨a34669, trivial⟩

theorem a34671 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0866.g34671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34672 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0866.g34672 ⟨trivial, trivial, trivial, trivial, trivial, a34671, trivial⟩

theorem a34673 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0866.g34673 ⟨a34672, a34670, a34668, trivial, trivial, a34665, trivial⟩

theorem a34674 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0866.g34674 ⟨a34673, a34660, trivial, trivial⟩

theorem a34675 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0866.g34675 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34676 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0866.g34676 ⟨a34675, trivial, trivial, trivial⟩

theorem a34677 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 1, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0866.g34677 ⟨trivial, trivial, trivial⟩

theorem a34678 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0866.g34678 ⟨trivial, trivial, trivial, trivial, a34677, trivial⟩

theorem a34679 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0866.g34679 ⟨a34678, trivial, trivial, trivial, trivial⟩

theorem a34680 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34680 ⟨trivial, a34679, trivial⟩

theorem a34681 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0867.g34681 ⟨trivial, trivial, trivial, trivial⟩

theorem a34682 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0867.g34682 ⟨a34681, a34680, a34676, trivial⟩

theorem a34683 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0867.g34683 ⟨trivial, trivial, trivial⟩

theorem a34684 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0867.g34684 ⟨trivial, trivial, trivial⟩

theorem a34685 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0867.g34685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34686 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34686 ⟨trivial, a34685, trivial⟩

theorem a34687 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0867.g34687 ⟨trivial, trivial, trivial, trivial⟩

theorem a34688 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0867.g34688 ⟨trivial, trivial, trivial, trivial, trivial, a34687, trivial⟩

theorem a34689 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0867.g34689 ⟨a34688, trivial, trivial, trivial, a34686, trivial⟩

theorem a34690 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0867.g34690 ⟨a34689, a34684, a34683, trivial⟩

theorem a34691 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34691 ⟨trivial, a34690, trivial⟩

theorem a34692 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0867.g34692 ⟨trivial, trivial, trivial, trivial⟩

theorem a34693 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34693 ⟨trivial, a34692, trivial⟩

theorem a34694 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0867.g34694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34695 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0867.g34695 ⟨trivial, trivial, a34694, trivial⟩

theorem a34696 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0867.g34696 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34697 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34697 ⟨trivial, a34696, trivial⟩

theorem a34698 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0867.g34698 ⟨trivial, trivial, trivial, trivial⟩

theorem a34699 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34699 ⟨trivial, a34698, trivial⟩

theorem a34700 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0867.g34700 ⟨trivial, a34699, trivial, trivial, trivial, trivial, a34697, trivial⟩

theorem a34701 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0867.g34701 ⟨a34700, trivial, a34695, a34693, trivial⟩

theorem a34702 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0867.g34702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34703 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0867.g34703 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34704 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34704 ⟨trivial, a34703, trivial⟩

theorem a34705 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0867.g34705 ⟨trivial, a34704, a34702, trivial⟩

theorem a34706 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0867.g34706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34707 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0867.g34707 ⟨a34706, trivial, trivial, trivial, trivial, trivial⟩

theorem a34708 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34708 ⟨trivial, a34707, trivial⟩

theorem a34709 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0867.g34709 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34710 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0867.g34710 ⟨trivial, trivial, trivial, trivial⟩

theorem a34711 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0867.g34711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34712 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34712 ⟨trivial, a34711, trivial⟩

theorem a34713 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0867.g34713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34714 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0867.g34714 ⟨a34713, a34712, a34710, trivial, trivial, trivial, a34709, trivial⟩

theorem a34715 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0867.g34715 ⟨a34714, a34708, a34705, trivial, trivial, a34701, trivial⟩

theorem a34716 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0867.g34716 ⟨a34715, a34691, a34682, trivial, trivial⟩

theorem a34717 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0867.g34717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34718 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0867.g34718 ⟨a34717, trivial, trivial, trivial, trivial⟩

theorem a34719 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 2, 0, 0, 3, 5, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34719 ⟨trivial, a34718, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
