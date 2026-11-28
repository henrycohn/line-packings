module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0864
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0865
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0866
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0867
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0215

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a34560 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0864.g34560 ⟨a34559, a34558, a34554, trivial, trivial, trivial, trivial, a34549, trivial⟩

theorem a34561 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0864.g34561 ⟨a34560, a34544, a34533, a34518, trivial, trivial, a34517, trivial⟩

theorem a34562 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0864.g34562 ⟨a34561, a34501, trivial, trivial⟩

theorem a34563 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0864.g34563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34564 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0864.g34564 ⟨a34563, trivial, trivial, trivial⟩

theorem a34565 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34565 ⟨trivial, a34564, trivial⟩

theorem a34566 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34566 ⟨trivial, a34565, trivial⟩

theorem a34567 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0864.g34567 ⟨trivial, trivial, trivial⟩

theorem a34568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0864.g34568 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34569 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0864.g34569 ⟨a34568, a34567, trivial⟩

theorem a34570 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34570 ⟨trivial, trivial, trivial, trivial⟩

theorem a34571 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0864.g34571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a34570, trivial⟩

theorem a34572 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0864.g34572 ⟨a34571, trivial, trivial, a34569, trivial⟩

theorem a34573 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0864.g34573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34574 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34574 ⟨trivial, a34573, trivial⟩

theorem a34575 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34575 ⟨trivial, a34574, trivial⟩

theorem a34576 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0864.g34576 ⟨trivial, trivial, trivial⟩

theorem a34577 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0864.g34577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34578 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0864.g34578 ⟨a34577, trivial, a34576, trivial⟩

theorem a34579 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34579 ⟨trivial, a34578, trivial⟩

theorem a34580 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34580 ⟨trivial, trivial, trivial, trivial⟩

theorem a34581 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0864.g34581 ⟨trivial, trivial, trivial, trivial, a34580, trivial⟩

theorem a34582 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0864.g34582 ⟨trivial, trivial, trivial⟩

theorem a34583 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0864.g34583 ⟨trivial, a34582, trivial, trivial, trivial, trivial, a34581, trivial⟩

theorem a34584 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0864.g34584 ⟨a34583, a34579, a34575, trivial, trivial, trivial, a34572, trivial⟩

theorem a34585 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0864.g34585 ⟨a34584, a34566, trivial, trivial⟩

theorem a34586 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34586 ⟨trivial, trivial, trivial, trivial⟩

theorem a34587 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34587 ⟨trivial, a34586, trivial⟩

theorem a34588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0864.g34588 ⟨a34587, a34585, trivial⟩

theorem a34589 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34589 ⟨trivial, trivial, trivial, trivial⟩

theorem a34590 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0864.g34590 ⟨trivial, trivial, trivial, trivial⟩

theorem a34591 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0864.g34591 ⟨a34590, trivial⟩

theorem a34592 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0864.g34592 ⟨trivial, a34591, a34589, trivial⟩

theorem a34593 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0864.g34593 ⟨a34592, a34588, trivial⟩

theorem a34594 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0864.g34594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34595 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34595 ⟨trivial, a34594, trivial⟩

theorem a34596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0864.g34596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34597 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34597 ⟨trivial, a34596, trivial⟩

theorem a34598 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0864.g34598 ⟨trivial, a34597, trivial⟩

theorem a34599 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0864.g34599 ⟨trivial, trivial, trivial, a34598, trivial⟩

theorem a34600 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34601 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34601 ⟨trivial, a34600, trivial⟩

theorem a34602 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0865.g34602 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34603 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0865.g34603 ⟨a34602, a34601, trivial, trivial, trivial, trivial, trivial, a34599, trivial⟩

theorem a34604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block0865.g34604 ⟨a34603, trivial, a34595, trivial, trivial⟩

theorem a34605 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0865.g34605 ⟨trivial, trivial, trivial⟩

theorem a34606 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0865.g34606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34607 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0865.g34607 ⟨a34606, trivial, a34605, trivial⟩

theorem a34608 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34608 ⟨trivial, a34607, trivial⟩

theorem a34609 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34610 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34611 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34611 ⟨trivial, a34610, trivial⟩

theorem a34612 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0865.g34612 ⟨trivial, a34611, trivial, trivial, trivial, trivial, trivial, a34609, trivial⟩

theorem a34613 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0865.g34613 ⟨a34612, a34608, trivial, trivial, trivial⟩

theorem a34614 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34614 ⟨trivial, a34613, trivial⟩

theorem a34615 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34615 ⟨trivial, a34614, trivial⟩

theorem a34616 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0865.g34616 ⟨trivial, trivial, trivial, trivial⟩

theorem a34617 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34617 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34618 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0865.g34618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a34617, trivial⟩

theorem a34619 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0865.g34619 ⟨a34618, a34616, trivial, trivial⟩

theorem a34620 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0865.g34620 ⟨a34619, trivial⟩

theorem a34621 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0865.g34621 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34622 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0865.g34622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34623 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34623 ⟨trivial, a34622, trivial⟩

theorem a34624 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34624 ⟨trivial, a34623, trivial⟩

theorem a34625 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0865.g34625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34626 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0865.g34626 ⟨a34625, trivial⟩

theorem a34627 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 318 Block0865.g34627 ⟨trivial, a34626, a34624, trivial, trivial, trivial, trivial, trivial, a34621, trivial⟩

theorem a34628 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0865.g34628 ⟨a34627, a34620, a34615, trivial, trivial, trivial, a34604, trivial⟩

theorem a34629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0865.g34629 ⟨a34628, a34593, trivial, trivial⟩

theorem a34630 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0865.g34630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34631 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0865.g34631 ⟨a34630, trivial, trivial, trivial⟩

theorem a34632 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0865.g34632 ⟨a34631, trivial⟩

theorem a34633 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34633 ⟨trivial, a34632, trivial⟩

theorem a34634 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0865.g34634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34635 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0865.g34635 ⟨a34634, a34633, trivial, trivial⟩

theorem a34636 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0865.g34636 ⟨trivial, a34635, trivial⟩

theorem a34637 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0865.g34637 ⟨a34636, a34629, trivial⟩

theorem a34638 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0865.g34638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34639 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0865.g34639 ⟨a34638, trivial, trivial, trivial⟩

theorem a34640 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0866.g34640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34641 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0866.g34641 ⟨a34640, trivial, trivial, trivial⟩

theorem a34642 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34642 ⟨trivial, a34641, trivial⟩

theorem a34643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0866.g34643 ⟨trivial, a34642, trivial, a34639, trivial⟩

theorem a34644 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0866.g34644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34645 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0866.g34645 ⟨a34644, trivial, trivial, trivial⟩

theorem a34646 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34646 ⟨trivial, a34645, trivial⟩

theorem a34647 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0866.g34647 ⟨trivial, a34646, a34643, trivial⟩

theorem a34648 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0866.g34648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34649 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34649 ⟨trivial, a34648, trivial⟩

theorem a34650 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0866.g34650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34651 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34651 ⟨trivial, a34650, trivial⟩

theorem a34652 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0866.g34652 ⟨a34651, trivial⟩

theorem a34653 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0866.g34653 ⟨trivial, trivial, trivial, a34652, trivial⟩

theorem a34654 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34654 ⟨trivial, trivial, trivial, trivial⟩

theorem a34655 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34655 ⟨trivial, a34654, trivial⟩

theorem a34656 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0866.g34656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34657 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0866.g34657 ⟨a34656, a34655, trivial, trivial, trivial, trivial, a34653, trivial⟩

theorem a34658 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0866.g34658 ⟨a34657, a34649, trivial, trivial⟩

theorem a34659 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34659 ⟨trivial, a34658, trivial⟩

theorem a34660 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0866.g34660 ⟨trivial, trivial, trivial⟩

theorem a34661 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0866.g34661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34662 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block0866.g34662 ⟨a34661, trivial, a34660, trivial, trivial⟩

theorem a34663 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0866.g34663 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34664 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0866.g34664 ⟨trivial, trivial, a34663, trivial⟩

theorem a34665 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34665 ⟨trivial, trivial, trivial, trivial⟩

theorem a34666 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34666 ⟨trivial, a34665, trivial⟩

theorem a34667 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0866.g34667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34668 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0866.g34668 ⟨a34667, a34666, trivial, trivial, trivial⟩

theorem a34669 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34669 ⟨trivial, a34668, trivial⟩

theorem a34670 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0866.g34670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34671 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0866.g34671 ⟨a34670, a34669, trivial, a34664, trivial, trivial, trivial, a34662, trivial⟩

theorem a34672 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0866.g34672 ⟨a34671, a34659, a34647, trivial, trivial⟩

theorem a34673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0866.g34673 ⟨trivial, trivial, trivial, trivial⟩

theorem a34674 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34674 ⟨trivial, a34673, trivial⟩

theorem a34675 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0866.g34675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34676 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0866.g34676 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a34675, trivial⟩

theorem a34677 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block0866.g34677 ⟨a34676, trivial, a34674, trivial, trivial⟩

theorem a34678 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0866.g34678 ⟨trivial, a34677, trivial⟩

theorem a34679 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0866.g34679 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34680 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0867.g34680 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34681 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34681 ⟨trivial, a34680, trivial⟩

theorem a34682 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0867.g34682 ⟨trivial, a34681, trivial, trivial, trivial, trivial, a34679, trivial⟩

theorem a34683 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0867.g34683 ⟨a34682, a34678, trivial, trivial, trivial⟩

theorem a34684 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34684 ⟨trivial, a34683, trivial⟩

theorem a34685 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34685 ⟨trivial, a34684, trivial⟩

theorem a34686 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0867.g34686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34687 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0867.g34687 ⟨a34686, trivial, trivial, trivial⟩

theorem a34688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0867.g34688 ⟨trivial, trivial, a34687, trivial⟩

theorem a34689 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0867.g34689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34690 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0867.g34690 ⟨a34689, trivial, trivial, trivial⟩

theorem a34691 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34691 ⟨trivial, a34690, trivial⟩

theorem a34692 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0867.g34692 ⟨trivial, a34691, a34688, trivial⟩

theorem a34693 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0867.g34693 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34694 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34694 ⟨trivial, a34693, trivial⟩

theorem a34695 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0867.g34695 ⟨trivial, trivial, trivial⟩

theorem a34696 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0867.g34696 ⟨trivial, trivial, trivial, a34695, trivial⟩

theorem a34697 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0867.g34697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34698 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0867.g34698 ⟨a34697, trivial, trivial, trivial, trivial, trivial, trivial, a34696, trivial⟩

theorem a34699 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0867.g34699 ⟨a34698, a34694, trivial, trivial⟩

theorem a34700 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34700 ⟨trivial, a34699, trivial⟩

theorem a34701 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0867.g34701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34702 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0867.g34702 ⟨trivial, trivial, trivial, trivial⟩

theorem a34703 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0867.g34703 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34704 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34704 ⟨trivial, a34703, trivial⟩

theorem a34705 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 174 Block0867.g34705 ⟨trivial, a34704, trivial, a34702, trivial, trivial, trivial, a34701, trivial⟩

theorem a34706 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0867.g34706 ⟨a34705, a34700, a34692, trivial, trivial⟩

theorem a34707 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34707 ⟨trivial, a34706, trivial⟩

theorem a34708 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0867.g34708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34709 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0867.g34709 ⟨a34708, trivial, trivial, trivial, trivial⟩

theorem a34710 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34710 ⟨trivial, a34709, trivial⟩

theorem a34711 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0867.g34711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34712 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0867.g34712 ⟨a34711, a34710, trivial, trivial, trivial, trivial⟩

theorem a34713 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0867.g34713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34714 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34714 ⟨trivial, a34713, trivial⟩

theorem a34715 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0867.g34715 ⟨trivial, a34714, trivial, trivial, trivial, trivial⟩

theorem a34716 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34716 ⟨trivial, a34715, trivial⟩

theorem a34717 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34717 ⟨trivial, a34716, trivial⟩

theorem a34718 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0867.g34718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34719 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0867.g34719 ⟨trivial, a34718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
