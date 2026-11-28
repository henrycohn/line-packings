module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0840
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0841
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0842
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0843
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0209

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a33600 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0840.g33600 ⟨trivial, a33599, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33601 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0840.g33601 ⟨a33600, a33597, trivial, trivial, trivial, a33588, trivial⟩

theorem a33602 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0840.g33602 ⟨a33601, a33586, trivial, trivial⟩

theorem a33603 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0840.g33603 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33604 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0840.g33604 ⟨a33603, trivial, trivial⟩

theorem a33605 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33605 ⟨trivial, a33604, trivial⟩

theorem a33606 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0840.g33606 ⟨trivial, a33605, trivial, trivial, trivial⟩

theorem a33607 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0840.g33607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33608 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0840.g33608 ⟨a33607, trivial, trivial, trivial⟩

theorem a33609 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33609 ⟨trivial, a33608, trivial⟩

theorem a33610 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0840.g33610 ⟨trivial, a33609, trivial, trivial, trivial⟩

theorem a33611 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33611 ⟨trivial, a33610, trivial⟩

theorem a33612 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0840.g33612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33613 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0840.g33613 ⟨a33612, a33611, trivial, trivial, a33606, trivial⟩

theorem a33614 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0840.g33614 ⟨a33613, a33602, trivial⟩

theorem a33615 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0840.g33615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33616 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0840.g33616 ⟨a33615, trivial, trivial⟩

theorem a33617 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33617 ⟨trivial, a33616, trivial⟩

theorem a33618 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0840.g33618 ⟨trivial, a33617, trivial, trivial⟩

theorem a33619 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33619 ⟨trivial, a33618, trivial⟩

theorem a33620 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33620 ⟨trivial, a33619, trivial⟩

theorem a33621 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0840.g33621 ⟨a33620, a33614, trivial⟩

theorem a33622 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0840.g33622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33623 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0840.g33623 ⟨a33622, trivial, trivial⟩

theorem a33624 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33624 ⟨trivial, a33623, trivial⟩

theorem a33625 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0840.g33625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33626 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0840.g33626 ⟨a33625, a33624, trivial, trivial⟩

theorem a33627 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0840.g33627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33628 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0840.g33628 ⟨a33627, trivial, trivial⟩

theorem a33629 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33629 ⟨trivial, a33628, trivial⟩

theorem a33630 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0840.g33630 ⟨trivial, a33629, trivial, trivial⟩

theorem a33631 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33631 ⟨trivial, a33630, trivial⟩

theorem a33632 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0840.g33632 ⟨trivial, a33631, trivial, a33626, trivial⟩

theorem a33633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0840.g33633 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33634 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0840.g33634 ⟨trivial, trivial, trivial, trivial⟩

theorem a33635 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0840.g33635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33636 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 94 Block0840.g33636 ⟨a33635, trivial, a33634, trivial, trivial, trivial, trivial, a33633, trivial⟩

theorem a33637 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0840.g33637 ⟨a33636, trivial, trivial⟩

theorem a33638 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0840.g33638 ⟨trivial, a33637, trivial⟩

theorem a33639 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0840.g33639 ⟨trivial, trivial, trivial, trivial⟩

theorem a33640 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33640 ⟨trivial, a33639, trivial⟩

theorem a33641 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0841.g33641 ⟨trivial, a33640, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33642 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0841.g33642 ⟨a33641, a33638, trivial, trivial, trivial⟩

theorem a33643 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0841.g33643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33644 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0841.g33644 ⟨a33643, trivial, trivial⟩

theorem a33645 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33645 ⟨trivial, a33644, trivial⟩

theorem a33646 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33646 ⟨trivial, a33645, trivial⟩

theorem a33647 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0841.g33647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0841.g33648 ⟨a33647, trivial, trivial⟩

theorem a33649 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33649 ⟨trivial, a33648, trivial⟩

theorem a33650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block0841.g33650 ⟨trivial, a33649, a33646, trivial, trivial⟩

theorem a33651 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33651 ⟨trivial, a33650, trivial⟩

theorem a33652 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0841.g33652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33653 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0841.g33653 ⟨a33652, a33651, a33642, trivial⟩

theorem a33654 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33654 ⟨trivial, a33653, trivial⟩

theorem a33655 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0841.g33655 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33656 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0841.g33656 ⟨trivial, trivial, trivial, trivial⟩

theorem a33657 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0841.g33657 ⟨trivial, a33656, trivial, trivial⟩

theorem a33658 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33658 ⟨trivial, a33657, trivial⟩

theorem a33659 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0841.g33659 ⟨trivial, a33658, trivial, trivial, trivial, trivial⟩

theorem a33660 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0841.g33660 ⟨trivial, trivial, trivial, trivial⟩

theorem a33661 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33661 ⟨trivial, a33660, trivial⟩

theorem a33662 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0841.g33662 ⟨trivial, a33661, trivial, trivial, trivial, trivial⟩

theorem a33663 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33663 ⟨trivial, a33662, trivial⟩

theorem a33664 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0841.g33664 ⟨trivial, a33663, trivial, a33659, trivial⟩

theorem a33665 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33665 ⟨trivial, a33664, trivial⟩

theorem a33666 : GoodAt (mkPar 12 5) tab12 [8, 6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0841.g33666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33667 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block0841.g33667 ⟨a33666, a33665, trivial, trivial, trivial, trivial, trivial, trivial, a33655, trivial⟩

theorem a33668 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0841.g33668 ⟨a33667, a33654, trivial, trivial, trivial, trivial, a33632, trivial⟩

theorem a33669 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0841.g33669 ⟨a33668, a33621, trivial, trivial, a33548, trivial⟩

theorem a33670 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0841.g33670 ⟨a33669, a33513, trivial⟩

theorem a33671 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0841.g33671 ⟨trivial, trivial, trivial⟩

theorem a33672 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33672 ⟨trivial, a33671, trivial⟩

theorem a33673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0841.g33673 ⟨trivial, a33672, trivial, trivial⟩

theorem a33674 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0841.g33674 ⟨a33673, trivial⟩

theorem a33675 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0841.g33675 ⟨a33674, trivial⟩

theorem a33676 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0841.g33676 ⟨trivial, trivial, trivial⟩

theorem a33677 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0841.g33677 ⟨trivial, a33676, trivial⟩

theorem a33678 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0841.g33678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33679 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0841.g33679 ⟨a33678, a33677, trivial, trivial⟩

theorem a33680 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0842.g33680 ⟨trivial, trivial, trivial⟩

theorem a33681 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0842.g33681 ⟨trivial, a33680, trivial⟩

theorem a33682 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0842.g33682 ⟨trivial, a33681, trivial, trivial⟩

theorem a33683 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0842.g33683 ⟨a33682, trivial⟩

theorem a33684 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0842.g33684 ⟨trivial, a33683, a33679, trivial⟩

theorem a33685 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0842.g33685 ⟨a33684, a33675, trivial⟩

theorem a33686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0842.g33686 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33687 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0842.g33687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33688 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0842.g33688 ⟨a33687, a33686, trivial⟩

theorem a33689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33689 ⟨trivial, trivial, trivial, trivial⟩

theorem a33690 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33690 ⟨trivial, trivial, trivial, trivial⟩

theorem a33691 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0842.g33691 ⟨trivial, a33690, trivial⟩

theorem a33692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0842.g33692 ⟨trivial, a33691, trivial, trivial, trivial, a33689, trivial⟩

theorem a33693 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0842.g33693 ⟨a33692, a33688, trivial⟩

theorem a33694 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33694 ⟨trivial, trivial, trivial, trivial⟩

theorem a33695 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33695 ⟨trivial, trivial, trivial, trivial⟩

theorem a33696 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0842.g33696 ⟨trivial, a33695, trivial⟩

theorem a33697 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0842.g33697 ⟨trivial, a33696, a33694, trivial⟩

theorem a33698 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33698 ⟨trivial, trivial, trivial, trivial⟩

theorem a33699 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0842.g33699 ⟨trivial, a33698, trivial⟩

theorem a33700 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0842.g33700 ⟨trivial, a33699, trivial, trivial, trivial, a33697, trivial⟩

theorem a33701 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0842.g33701 ⟨a33700, trivial, a33693, trivial⟩

theorem a33702 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33702 ⟨trivial, trivial, trivial, trivial⟩

theorem a33703 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0842.g33703 ⟨trivial, a33702, trivial⟩

theorem a33704 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0842.g33704 ⟨trivial, trivial, trivial⟩

theorem a33705 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0842.g33705 ⟨trivial, a33704, trivial⟩

theorem a33706 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0842.g33706 ⟨trivial, a33705, trivial, trivial⟩

theorem a33707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33707 ⟨trivial, trivial, trivial, trivial⟩

theorem a33708 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33708 ⟨trivial, trivial, trivial, trivial⟩

theorem a33709 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0842.g33709 ⟨trivial, a33708, trivial⟩

theorem a33710 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0842.g33710 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33711 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0842.g33711 ⟨trivial, trivial, trivial, trivial, trivial, a33710, trivial⟩

theorem a33712 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0842.g33712 ⟨a33711, a33709, a33707, trivial⟩

theorem a33713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0842.g33713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33714 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0842.g33714 ⟨trivial, trivial, trivial⟩

theorem a33715 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0842.g33715 ⟨trivial, a33714, trivial, trivial, a33713, trivial⟩

theorem a33716 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0842.g33716 ⟨a33715, a33712, trivial⟩

theorem a33717 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0842.g33717 ⟨trivial, a33716, trivial⟩

theorem a33718 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33718 ⟨trivial, trivial, trivial, trivial⟩

theorem a33719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0842.g33719 ⟨trivial, trivial, trivial, trivial⟩

theorem a33720 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33720 ⟨trivial, a33719, trivial⟩

theorem a33721 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0843.g33721 ⟨trivial, a33720, a33718, trivial⟩

theorem a33722 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0843.g33722 ⟨trivial, trivial, trivial, trivial⟩

theorem a33723 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33723 ⟨trivial, a33722, trivial⟩

theorem a33724 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0843.g33724 ⟨trivial, a33723, trivial, a33721, trivial⟩

theorem a33725 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0843.g33725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33726 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0843.g33726 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33727 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33727 ⟨trivial, a33726, trivial⟩

theorem a33728 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0843.g33728 ⟨trivial, a33727, a33725, trivial⟩

theorem a33729 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33729 ⟨trivial, a33728, trivial⟩

theorem a33730 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0843.g33730 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33731 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0843.g33731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a33730, trivial⟩

theorem a33732 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0843.g33732 ⟨a33731, a33729, trivial, trivial, trivial, trivial, trivial, a33724, trivial⟩

theorem a33733 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0843.g33733 ⟨a33732, a33717, a33706, a33703, trivial, trivial, a33701, trivial⟩

theorem a33734 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0843.g33734 ⟨a33733, trivial, trivial⟩

theorem a33735 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0843.g33735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33736 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0843.g33736 ⟨a33735, trivial, trivial⟩

theorem a33737 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33737 ⟨trivial, a33736, trivial⟩

theorem a33738 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0843.g33738 ⟨a33737, a33734, trivial⟩

theorem a33739 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0843.g33739 ⟨trivial, trivial, trivial⟩

theorem a33740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0843.g33740 ⟨trivial, trivial, a33739, trivial⟩

theorem a33741 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0843.g33741 ⟨trivial, trivial, trivial, trivial⟩

theorem a33742 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33742 ⟨trivial, a33741, trivial⟩

theorem a33743 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33743 ⟨trivial, a33742, trivial⟩

theorem a33744 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0843.g33744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33745 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0843.g33745 ⟨a33744, a33743, trivial, trivial, trivial, trivial, a33740, trivial⟩

theorem a33746 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0843.g33746 ⟨a33745, trivial, trivial⟩

theorem a33747 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0843.g33747 ⟨trivial, trivial, trivial, trivial⟩

theorem a33748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0843.g33748 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0843.g33749 ⟨trivial, trivial, trivial, trivial, trivial, a33748, trivial⟩

theorem a33750 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0843.g33750 ⟨a33749, a33747, trivial⟩

theorem a33751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0843.g33751 ⟨trivial, trivial, trivial, trivial⟩

theorem a33752 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0843.g33752 ⟨trivial, trivial, trivial, trivial, a33751, trivial⟩

theorem a33753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0843.g33753 ⟨a33752, a33750, trivial⟩

theorem a33754 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33754 ⟨trivial, a33753, trivial⟩

theorem a33755 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0843.g33755 ⟨trivial, trivial, trivial⟩

theorem a33756 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0843.g33756 ⟨trivial, trivial, a33755, trivial⟩

theorem a33757 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0843.g33757 ⟨trivial, trivial, trivial, trivial⟩

theorem a33758 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0843.g33758 ⟨trivial, trivial, a33757, trivial⟩

theorem a33759 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0843.g33759 ⟨trivial, a33758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
