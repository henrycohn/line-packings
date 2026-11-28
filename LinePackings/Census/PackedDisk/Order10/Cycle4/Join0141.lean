module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0564
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0565
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0566
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0567
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0139
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0140

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a22560 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0564.g22560 ⟨a22559, trivial, trivial⟩

theorem a22561 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0564.g22561 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22562 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0564.g22562 ⟨a22561, a22560, trivial⟩

theorem a22563 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0564.g22563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22564 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0564.g22564 ⟨a22563, trivial, trivial, trivial⟩

theorem a22565 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0564.g22565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22566 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0564.g22566 ⟨a22565, a22564, trivial⟩

theorem a22567 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0564.g22567 ⟨trivial, a22566, trivial⟩

theorem a22568 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0564.g22568 ⟨trivial, trivial, trivial, trivial⟩

theorem a22569 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0564.g22569 ⟨trivial, trivial, trivial, trivial⟩

theorem a22570 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0564.g22570 ⟨trivial, a22569, trivial⟩

theorem a22571 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0564.g22571 ⟨trivial, a22570, trivial, trivial, trivial, a22568, trivial⟩

theorem a22572 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0564.g22572 ⟨a22571, a22567, a22562, trivial⟩

theorem a22573 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0564.g22573 ⟨trivial, trivial, trivial, trivial⟩

theorem a22574 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0564.g22574 ⟨trivial, a22573, trivial⟩

theorem a22575 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0564.g22575 ⟨a22574, trivial⟩

theorem a22576 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0564.g22576 ⟨trivial, trivial, trivial, trivial⟩

theorem a22577 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0564.g22577 ⟨trivial, trivial, trivial, trivial⟩

theorem a22578 : GoodAt (mkPar 10 4) tab10 [1, 2, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0564.g22578 ⟨trivial, a22577, trivial⟩

theorem a22579 : GoodAt (mkPar 10 4) tab10 [2, 3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0564.g22579 ⟨trivial, a22578, a22576, trivial⟩

theorem a22580 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0564.g22580 ⟨a22579, a22575, a22572, trivial⟩

theorem a22581 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0564.g22581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22582 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0564.g22582 ⟨trivial, trivial, trivial, trivial⟩

theorem a22583 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0564.g22583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22584 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0564.g22584 ⟨trivial, a22583, trivial⟩

theorem a22585 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0564.g22585 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22586 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0564.g22586 ⟨a22585, a22584, trivial, trivial, trivial, trivial⟩

theorem a22587 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0564.g22587 ⟨a22586, a22582, a22581, trivial⟩

theorem a22588 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0564.g22588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22589 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0564.g22589 ⟨a22588, trivial, trivial, trivial, trivial⟩

theorem a22590 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0564.g22590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22591 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0564.g22591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22592 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0564.g22592 ⟨trivial, a22591, trivial⟩

theorem a22593 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0564.g22593 ⟨trivial, a22592, trivial, trivial, trivial, trivial⟩

theorem a22594 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0564.g22594 ⟨trivial, a22593, trivial⟩

theorem a22595 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0564.g22595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22596 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0564.g22596 ⟨a22595, a22594, a22590, trivial, trivial, a22589, trivial⟩

theorem a22597 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0564.g22597 ⟨a22596, a22587, trivial⟩

theorem a22598 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0564.g22598 ⟨trivial, trivial, trivial, trivial⟩

theorem a22599 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0564.g22599 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22600 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0565.g22600 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22601 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22601 ⟨trivial, a22600, trivial⟩

theorem a22602 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0565.g22602 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22603 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0565.g22603 ⟨a22602, a22601, trivial, trivial, trivial, trivial, a22599, trivial⟩

theorem a22604 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0565.g22604 ⟨a22603, a22598, trivial, trivial, trivial⟩

theorem a22605 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0565.g22605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22606 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22606 ⟨trivial, a22605, trivial⟩

theorem a22607 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0565.g22607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22608 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0565.g22608 ⟨a22607, a22606, trivial, trivial, trivial, trivial⟩

theorem a22609 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0565.g22609 ⟨trivial, trivial, trivial, trivial⟩

theorem a22610 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0565.g22610 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22611 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22611 ⟨trivial, a22610, trivial⟩

theorem a22612 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0565.g22612 ⟨trivial, a22611, trivial, trivial, trivial, trivial⟩

theorem a22613 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22613 ⟨trivial, a22612, trivial⟩

theorem a22614 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0565.g22614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22615 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block0565.g22615 ⟨a22614, a22613, a22609, trivial, trivial, trivial, a22608, trivial⟩

theorem a22616 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0565.g22616 ⟨a22615, a22604, trivial⟩

theorem a22617 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22617 ⟨trivial, a22616, trivial⟩

theorem a22618 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0565.g22618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22619 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0565.g22619 ⟨a22618, trivial, trivial, trivial, trivial⟩

theorem a22620 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0565.g22620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22621 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0565.g22621 ⟨a22620, trivial, trivial, trivial, trivial⟩

theorem a22622 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22622 ⟨trivial, a22621, trivial⟩

theorem a22623 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0565.g22623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22624 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0565.g22624 ⟨a22623, a22622, a22619, trivial⟩

theorem a22625 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0565.g22625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22626 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0565.g22626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22627 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22627 ⟨trivial, a22626, trivial⟩

theorem a22628 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0565.g22628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22629 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0565.g22629 ⟨a22628, a22627, trivial, trivial, trivial, trivial⟩

theorem a22630 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0565.g22630 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22631 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22631 ⟨trivial, a22630, trivial⟩

theorem a22632 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0565.g22632 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22633 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0565.g22633 ⟨a22632, a22631, a22629, trivial⟩

theorem a22634 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0565.g22634 ⟨trivial, a22633, trivial⟩

theorem a22635 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0565.g22635 ⟨trivial, trivial, trivial, trivial⟩

theorem a22636 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0565.g22636 ⟨trivial, trivial, trivial, trivial⟩

theorem a22637 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0565.g22637 ⟨a22636, trivial⟩

theorem a22638 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block0565.g22638 ⟨a22637, trivial, trivial, trivial, trivial, trivial, a22635, trivial⟩

theorem a22639 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block0565.g22639 ⟨a22638, a22634, trivial, a22625, trivial, trivial, a22624, trivial⟩

theorem a22640 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0566.g22640 ⟨a22639, a22617, a22597, trivial⟩

theorem a22641 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0566.g22641 ⟨trivial, trivial, trivial, trivial⟩

theorem a22642 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0566.g22642 ⟨trivial, a22641, trivial⟩

theorem a22643 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0566.g22643 ⟨a22642, a22640, trivial⟩

theorem a22644 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0566.g22644 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22645 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0566.g22645 ⟨a22644, trivial, trivial, trivial⟩

theorem a22646 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0566.g22646 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22647 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0566.g22647 ⟨a22646, a22645, trivial⟩

theorem a22648 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0566.g22648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22649 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0566.g22649 ⟨a22648, trivial, trivial, trivial, trivial⟩

theorem a22650 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0566.g22650 ⟨trivial, a22649, trivial⟩

theorem a22651 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0566.g22651 ⟨trivial, a22650, trivial⟩

theorem a22652 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0566.g22652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22653 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0566.g22653 ⟨a22652, a22651, a22647, trivial⟩

theorem a22654 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0566.g22654 ⟨trivial, trivial, trivial, trivial⟩

theorem a22655 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0566.g22655 ⟨trivial, trivial, a22654, trivial⟩

theorem a22656 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0566.g22656 ⟨trivial, trivial, trivial, trivial⟩

theorem a22657 : GoodAt (mkPar 10 4) tab10 [2, 3, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0566.g22657 ⟨trivial, a22656, trivial⟩

theorem a22658 : GoodAt (mkPar 10 4) tab10 [3, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0566.g22658 ⟨trivial, a22657, a22655, trivial, trivial⟩

theorem a22659 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0566.g22659 ⟨trivial, trivial, trivial, trivial⟩

theorem a22660 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0566.g22660 ⟨trivial, trivial, trivial, trivial⟩

theorem a22661 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0566.g22661 ⟨trivial, a22660, trivial⟩

theorem a22662 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0566.g22662 ⟨trivial, a22661, trivial, a22659, trivial⟩

theorem a22663 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0566.g22663 ⟨trivial, trivial, a22662, trivial⟩

theorem a22664 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0566.g22664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22665 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0566.g22665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22666 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0566.g22666 ⟨trivial, a22665, trivial⟩

theorem a22667 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0566.g22667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22668 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0566.g22668 ⟨a22667, a22666, a22664, trivial⟩

theorem a22669 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0566.g22669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22670 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0566.g22670 ⟨a22669, trivial, trivial, trivial, trivial, trivial⟩

theorem a22671 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0566.g22671 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22672 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0566.g22672 ⟨trivial, a22671, trivial⟩

theorem a22673 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0566.g22673 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22674 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0566.g22674 ⟨a22673, a22672, a22670, trivial⟩

theorem a22675 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0566.g22675 ⟨trivial, a22674, trivial⟩

theorem a22676 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0566.g22676 ⟨trivial, trivial, trivial, trivial⟩

theorem a22677 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0566.g22677 ⟨a22676, trivial⟩

theorem a22678 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block0566.g22678 ⟨a22677, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22679 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0566.g22679 ⟨a22678, a22675, trivial, a22668, trivial⟩

theorem a22680 : GoodAt (mkPar 10 4) tab10 [5, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0567.g22680 ⟨trivial, a22679, trivial⟩

theorem a22681 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0567.g22681 ⟨trivial, trivial, trivial, trivial⟩

theorem a22682 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0567.g22682 ⟨trivial, trivial, trivial, trivial⟩

theorem a22683 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0567.g22683 ⟨trivial, trivial, trivial, trivial⟩

theorem a22684 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0567.g22684 ⟨a22683, trivial⟩

theorem a22685 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0567.g22685 ⟨a22684, trivial, trivial, a22682, trivial⟩

theorem a22686 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0567.g22686 ⟨a22685, trivial⟩

theorem a22687 : GoodAt (mkPar 10 4) tab10 [6, 5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block0567.g22687 ⟨a22686, trivial, trivial, trivial, trivial, a22681, trivial⟩

theorem a22688 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0567.g22688 ⟨a22687, a22680, a22663, a22658, trivial, trivial, a22653, trivial⟩

theorem a22689 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0567.g22689 ⟨a22688, a22643, a22580, a22558, trivial, a22551, trivial⟩

theorem a22690 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0567.g22690 ⟨a22689, a22508, a22300, a22267, trivial⟩

theorem a22691 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0567.g22691 ⟨trivial, trivial, trivial⟩

theorem a22692 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0567.g22692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22693 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0567.g22693 ⟨a22692, a22691, trivial⟩

theorem a22694 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0567.g22694 ⟨trivial, trivial, trivial⟩

theorem a22695 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0567.g22695 ⟨a22694, trivial⟩

theorem a22696 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0567.g22696 ⟨trivial, a22695, trivial⟩

theorem a22697 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0567.g22697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22698 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0567.g22698 ⟨a22697, trivial, trivial, trivial, trivial, trivial⟩

theorem a22699 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0567.g22699 ⟨a22698, a22696, trivial⟩

theorem a22700 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0567.g22700 ⟨trivial, trivial, a22699, trivial⟩

theorem a22701 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0567.g22701 ⟨trivial, trivial, trivial⟩

theorem a22702 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0567.g22702 ⟨a22701, trivial⟩

theorem a22703 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0567.g22703 ⟨trivial, a22702, trivial⟩

theorem a22704 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0567.g22704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22705 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0567.g22705 ⟨a22704, trivial, trivial, trivial, trivial, trivial⟩

theorem a22706 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0567.g22706 ⟨a22705, a22703, trivial⟩

theorem a22707 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0567.g22707 ⟨trivial, a22706, trivial⟩

theorem a22708 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block0567.g22708 ⟨trivial, a22707, a22700, a22693, trivial⟩

theorem a22709 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0567.g22709 ⟨trivial, trivial, trivial, trivial⟩

theorem a22710 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0567.g22710 ⟨trivial, a22709, trivial⟩

theorem a22711 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0567.g22711 ⟨trivial, a22710, trivial, trivial⟩

theorem a22712 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0567.g22712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22713 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0567.g22713 ⟨a22712, a22711, trivial⟩

theorem a22714 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0567.g22714 ⟨a22713, trivial⟩

theorem a22715 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0567.g22715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22716 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0567.g22716 ⟨a22715, trivial, trivial⟩

theorem a22717 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0567.g22717 ⟨trivial, trivial, trivial⟩

theorem a22718 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0567.g22718 ⟨a22717, trivial⟩

theorem a22719 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0567.g22719 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
