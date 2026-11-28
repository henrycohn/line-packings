module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0564
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0565
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0566
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0567
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0140

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a22560 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0564.g22560 ⟨a22559, a22534, trivial, trivial, trivial, a22500, trivial⟩

theorem a22561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0564.g22561 ⟨a22560, a22460, a22424, trivial⟩

theorem a22562 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0564.g22562 ⟨trivial, trivial, trivial, trivial⟩

theorem a22563 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0564.g22563 ⟨trivial, a22562, trivial⟩

theorem a22564 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0564.g22564 ⟨trivial, a22563, trivial, trivial⟩

theorem a22565 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0564.g22565 ⟨a22564, trivial, trivial⟩

theorem a22566 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0564.g22566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22567 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0564.g22567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22568 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0564.g22568 ⟨a22567, a22566, trivial⟩

theorem a22569 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0564.g22569 ⟨trivial, trivial, trivial, trivial⟩

theorem a22570 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0564.g22570 ⟨trivial, a22569, trivial⟩

theorem a22571 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0564.g22571 ⟨trivial, trivial, trivial, trivial⟩

theorem a22572 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0564.g22572 ⟨trivial, trivial, trivial, trivial, trivial, a22571, trivial⟩

theorem a22573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0564.g22573 ⟨a22572, a22570, trivial, trivial, a22568, trivial⟩

theorem a22574 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0564.g22574 ⟨a22573, trivial, trivial⟩

theorem a22575 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0564.g22575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22576 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0564.g22576 ⟨a22575, trivial, trivial, trivial⟩

theorem a22577 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0564.g22577 ⟨a22576, a22574, trivial⟩

theorem a22578 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0564.g22578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22579 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0564.g22579 ⟨a22578, trivial, trivial⟩

theorem a22580 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0564.g22580 ⟨trivial, a22579, trivial⟩

theorem a22581 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0564.g22581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22582 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0564.g22582 ⟨a22581, a22580, trivial, trivial⟩

theorem a22583 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0564.g22583 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22584 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0564.g22584 ⟨a22583, a22582, trivial⟩

theorem a22585 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0564.g22585 ⟨trivial, trivial, trivial, trivial⟩

theorem a22586 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0564.g22586 ⟨trivial, a22585, trivial⟩

theorem a22587 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0564.g22587 ⟨trivial, a22586, trivial⟩

theorem a22588 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0564.g22588 ⟨trivial, trivial, trivial, trivial⟩

theorem a22589 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0564.g22589 ⟨trivial, trivial, trivial, trivial⟩

theorem a22590 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0564.g22590 ⟨trivial, a22589, trivial⟩

theorem a22591 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0564.g22591 ⟨trivial, a22590, trivial, trivial, trivial, trivial, a22588, trivial⟩

theorem a22592 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0564.g22592 ⟨a22591, a22587, trivial, trivial, a22584, trivial⟩

theorem a22593 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0564.g22593 ⟨a22592, a22577, trivial⟩

theorem a22594 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0564.g22594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22595 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0564.g22595 ⟨a22594, trivial, trivial⟩

theorem a22596 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0564.g22596 ⟨trivial, a22595, trivial⟩

theorem a22597 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0564.g22597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22598 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0564.g22598 ⟨a22597, trivial, trivial⟩

theorem a22599 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0564.g22599 ⟨trivial, a22598, trivial⟩

theorem a22600 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0565.g22600 ⟨trivial, a22599, trivial⟩

theorem a22601 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0565.g22601 ⟨trivial, trivial, trivial, trivial⟩

theorem a22602 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0565.g22602 ⟨trivial, a22601, trivial⟩

theorem a22603 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0565.g22603 ⟨trivial, a22602, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0565.g22604 ⟨a22603, a22600, a22596, trivial⟩

theorem a22605 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0565.g22605 ⟨trivial, trivial, trivial⟩

theorem a22606 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0565.g22606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22607 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0565.g22607 ⟨a22606, trivial, a22605, trivial⟩

theorem a22608 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0565.g22608 ⟨trivial, a22607, trivial⟩

theorem a22609 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0565.g22609 ⟨trivial, trivial, trivial, trivial⟩

theorem a22610 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0565.g22610 ⟨trivial, a22609, trivial⟩

theorem a22611 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0565.g22611 ⟨trivial, a22610, trivial, trivial, trivial⟩

theorem a22612 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0565.g22612 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22613 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0565.g22613 ⟨trivial, a22612, trivial⟩

theorem a22614 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0565.g22614 ⟨trivial, a22613, trivial, trivial, trivial, trivial, trivial, a22611, trivial⟩

theorem a22615 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0565.g22615 ⟨a22614, a22608, trivial, trivial, trivial, a22604, trivial⟩

theorem a22616 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0565.g22616 ⟨a22615, trivial, a22593, trivial⟩

theorem a22617 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0565.g22617 ⟨trivial, trivial, trivial⟩

theorem a22618 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0565.g22618 ⟨trivial, trivial, trivial, trivial, a22617, trivial⟩

theorem a22619 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0565.g22619 ⟨a22618, trivial, trivial, trivial⟩

theorem a22620 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0565.g22620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0565.g22621 ⟨a22620, trivial, trivial, trivial, trivial⟩

theorem a22622 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0565.g22622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22623 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0565.g22623 ⟨trivial, a22622, trivial⟩

theorem a22624 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0565.g22624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22625 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0565.g22625 ⟨trivial, trivial, trivial, trivial, trivial, a22624, trivial⟩

theorem a22626 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0565.g22626 ⟨a22625, a22623, trivial, trivial, a22621, trivial⟩

theorem a22627 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0565.g22627 ⟨a22626, a22619, trivial⟩

theorem a22628 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0565.g22628 ⟨trivial, a22627, trivial⟩

theorem a22629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0565.g22629 ⟨trivial, trivial, trivial⟩

theorem a22630 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0565.g22630 ⟨trivial, trivial, a22629, trivial⟩

theorem a22631 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0565.g22631 ⟨a22630, a22628, trivial⟩

theorem a22632 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0565.g22632 ⟨trivial, trivial, trivial⟩

theorem a22633 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0565.g22633 ⟨trivial, a22632, trivial⟩

theorem a22634 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0565.g22634 ⟨trivial, a22633, trivial, trivial⟩

theorem a22635 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0565.g22635 ⟨a22634, a22631, trivial⟩

theorem a22636 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0565.g22636 ⟨trivial, trivial, trivial⟩

theorem a22637 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0565.g22637 ⟨trivial, trivial, trivial, trivial, a22636, trivial⟩

theorem a22638 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0565.g22638 ⟨a22637, trivial, trivial, trivial⟩

theorem a22639 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0565.g22639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22640 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22640 ⟨trivial, a22639, trivial⟩

theorem a22641 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0566.g22641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22642 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0566.g22642 ⟨a22641, a22640, trivial, trivial, trivial⟩

theorem a22643 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0566.g22643 ⟨a22642, a22638, trivial⟩

theorem a22644 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0566.g22644 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22645 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22645 ⟨trivial, a22644, trivial⟩

theorem a22646 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0566.g22646 ⟨trivial, trivial, trivial, trivial⟩

theorem a22647 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0566.g22647 ⟨trivial, trivial, trivial, trivial, trivial, a22646, trivial⟩

theorem a22648 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0566.g22648 ⟨a22647, trivial, trivial, a22645, trivial⟩

theorem a22649 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0566.g22649 ⟨a22648, a22643, trivial⟩

theorem a22650 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0566.g22650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22651 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0566.g22651 ⟨a22650, trivial, trivial⟩

theorem a22652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0566.g22652 ⟨trivial, trivial, trivial⟩

theorem a22653 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22653 ⟨trivial, a22652, trivial⟩

theorem a22654 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0566.g22654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0566.g22655 ⟨a22654, a22653, a22651, trivial⟩

theorem a22656 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0566.g22656 ⟨trivial, trivial, trivial, trivial⟩

theorem a22657 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22657 ⟨trivial, a22656, trivial⟩

theorem a22658 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22658 ⟨trivial, a22657, trivial⟩

theorem a22659 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0566.g22659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22660 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0566.g22660 ⟨trivial, trivial, trivial, trivial⟩

theorem a22661 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22661 ⟨trivial, a22660, trivial⟩

theorem a22662 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0566.g22662 ⟨trivial, a22661, trivial, trivial, trivial, trivial, a22659, trivial⟩

theorem a22663 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0566.g22663 ⟨a22662, a22658, trivial, trivial, a22655, trivial⟩

theorem a22664 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0566.g22664 ⟨a22663, a22649, trivial⟩

theorem a22665 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0566.g22665 ⟨trivial, trivial, trivial⟩

theorem a22666 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0566.g22666 ⟨a22665, a22664, trivial⟩

theorem a22667 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0566.g22667 ⟨trivial, trivial, trivial, trivial⟩

theorem a22668 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22668 ⟨trivial, a22667, trivial⟩

theorem a22669 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0566.g22669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22670 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0566.g22670 ⟨a22669, a22668, trivial, trivial⟩

theorem a22671 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22671 ⟨trivial, a22670, trivial⟩

theorem a22672 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0566.g22672 ⟨trivial, trivial, trivial, trivial⟩

theorem a22673 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22673 ⟨trivial, a22672, trivial⟩

theorem a22674 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22674 ⟨trivial, a22673, trivial⟩

theorem a22675 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0566.g22675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22676 ⟨trivial, a22675, trivial⟩

theorem a22677 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0566.g22677 ⟨trivial, trivial, trivial, trivial⟩

theorem a22678 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0566.g22678 ⟨trivial, a22677, trivial⟩

theorem a22679 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0566.g22679 ⟨trivial, a22678, trivial, trivial, trivial, a22676, trivial⟩

theorem a22680 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0567.g22680 ⟨a22679, a22674, a22671, trivial⟩

theorem a22681 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0567.g22681 ⟨trivial, trivial, trivial⟩

theorem a22682 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0567.g22682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22683 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0567.g22683 ⟨a22682, trivial, a22681, trivial⟩

theorem a22684 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22684 ⟨trivial, a22683, trivial⟩

theorem a22685 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0567.g22685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22686 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0567.g22686 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22687 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22687 ⟨trivial, a22686, trivial⟩

theorem a22688 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0567.g22688 ⟨trivial, a22687, trivial, trivial, trivial, trivial, a22685, trivial⟩

theorem a22689 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0567.g22689 ⟨a22688, a22684, trivial, a22680, trivial⟩

theorem a22690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0567.g22690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0567.g22691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22692 ⟨trivial, a22691, trivial⟩

theorem a22693 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0567.g22693 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22694 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0567.g22694 ⟨trivial, trivial, trivial, trivial, trivial, a22693, trivial⟩

theorem a22695 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0567.g22695 ⟨a22694, a22692, a22690, trivial⟩

theorem a22696 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22696 ⟨trivial, a22695, trivial⟩

theorem a22697 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0567.g22697 ⟨trivial, trivial, trivial, trivial⟩

theorem a22698 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0567.g22698 ⟨a22697, a22696, trivial⟩

theorem a22699 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0567.g22699 ⟨trivial, trivial, trivial, trivial⟩

theorem a22700 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0567.g22700 ⟨a22699, a22698, trivial⟩

theorem a22701 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0567.g22701 ⟨trivial, trivial, trivial, trivial⟩

theorem a22702 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22702 ⟨trivial, a22701, trivial⟩

theorem a22703 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0567.g22703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22704 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0567.g22704 ⟨a22703, a22702, trivial, trivial⟩

theorem a22705 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0567.g22705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22706 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0567.g22706 ⟨a22705, a22704, trivial⟩

theorem a22707 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22707 ⟨trivial, a22706, trivial⟩

theorem a22708 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22708 ⟨trivial, a22707, trivial⟩

theorem a22709 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0567.g22709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22710 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22710 ⟨trivial, a22709, trivial⟩

theorem a22711 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0567.g22711 ⟨trivial, trivial, trivial⟩

theorem a22712 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0567.g22712 ⟨trivial, trivial, trivial, trivial, a22711, trivial⟩

theorem a22713 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0567.g22713 ⟨a22712, a22710, trivial⟩

theorem a22714 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0567.g22714 ⟨trivial, trivial, trivial⟩

theorem a22715 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22715 ⟨trivial, a22714, trivial⟩

theorem a22716 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22716 ⟨trivial, a22715, trivial⟩

theorem a22717 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0567.g22717 ⟨trivial, trivial, trivial, trivial⟩

theorem a22718 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0567.g22718 ⟨trivial, trivial, trivial, trivial⟩

theorem a22719 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0567.g22719 ⟨trivial, a22718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
