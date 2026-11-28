module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1540
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1541
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1542
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1543
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0384

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a61600 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1540.g61600 ⟨trivial, trivial, trivial⟩

theorem a61601 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1540.g61601 ⟨trivial, a61600, trivial, trivial, trivial⟩

theorem a61602 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1540.g61602 ⟨trivial, a61601, trivial⟩

theorem a61603 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1540.g61603 ⟨trivial, a61602, trivial, trivial⟩

theorem a61604 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1540.g61604 ⟨trivial, trivial, trivial⟩

theorem a61605 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1540.g61605 ⟨trivial, a61604, trivial⟩

theorem a61606 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1540.g61606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61607 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1540.g61607 ⟨a61606, trivial, a61605, trivial⟩

theorem a61608 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1540.g61608 ⟨trivial, a61607, trivial⟩

theorem a61609 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1540.g61609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61610 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1540.g61610 ⟨a61609, a61608, trivial, trivial, trivial⟩

theorem a61611 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1540.g61611 ⟨trivial, a61610, trivial⟩

theorem a61612 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1540.g61612 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61613 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1540.g61613 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61614 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1540.g61614 ⟨trivial, a61613, trivial⟩

theorem a61615 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 382 Block1540.g61615 ⟨trivial, a61614, trivial, trivial, trivial, trivial, trivial, trivial, a61612, trivial⟩

theorem a61616 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1540.g61616 ⟨a61615, a61611, trivial, a61603, trivial, trivial, trivial, a61599, trivial⟩

theorem a61617 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1540.g61617 ⟨a61616, a61589, trivial, trivial, trivial, a61561, trivial⟩

theorem a61618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1540.g61618 ⟨a61617, a61512, a61484, trivial⟩

theorem a61619 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1540.g61619 ⟨trivial, trivial, trivial, trivial⟩

theorem a61620 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1540.g61620 ⟨trivial, a61619, trivial⟩

theorem a61621 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1540.g61621 ⟨trivial, a61620, trivial, trivial⟩

theorem a61622 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1540.g61622 ⟨a61621, trivial, trivial⟩

theorem a61623 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1540.g61623 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61624 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1540.g61624 ⟨a61623, trivial⟩

theorem a61625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1540.g61625 ⟨a61624, trivial, trivial, trivial⟩

theorem a61626 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1540.g61626 ⟨a61625, trivial, trivial⟩

theorem a61627 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1540.g61627 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61628 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1540.g61628 ⟨a61627, trivial⟩

theorem a61629 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1540.g61629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61630 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1540.g61630 ⟨a61629, trivial⟩

theorem a61631 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1540.g61631 ⟨a61630, a61628, trivial, trivial, trivial⟩

theorem a61632 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1540.g61632 ⟨a61631, trivial, trivial, trivial⟩

theorem a61633 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1540.g61633 ⟨a61632, a61626, trivial⟩

theorem a61634 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1540.g61634 ⟨trivial, trivial, trivial, trivial⟩

theorem a61635 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1540.g61635 ⟨trivial, a61634, trivial⟩

theorem a61636 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1540.g61636 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61637 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1540.g61637 ⟨a61636, trivial⟩

theorem a61638 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1540.g61638 ⟨trivial, a61637, trivial⟩

theorem a61639 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1540.g61639 ⟨trivial, trivial, trivial⟩

theorem a61640 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1541.g61640 ⟨trivial, a61639, trivial, trivial⟩

theorem a61641 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1541.g61641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61642 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1541.g61642 ⟨a61641, trivial⟩

theorem a61643 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1541.g61643 ⟨trivial, a61642, trivial, trivial, trivial, a61640, trivial⟩

theorem a61644 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1541.g61644 ⟨a61643, a61638, trivial, trivial, a61635, trivial⟩

theorem a61645 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1541.g61645 ⟨a61644, trivial, trivial, trivial⟩

theorem a61646 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1541.g61646 ⟨a61645, a61633, trivial⟩

theorem a61647 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1541.g61647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61648 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1541.g61648 ⟨a61647, trivial, trivial⟩

theorem a61649 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1541.g61649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61650 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1541.g61650 ⟨a61649, a61648, trivial⟩

theorem a61651 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1541.g61651 ⟨trivial, trivial, trivial, trivial⟩

theorem a61652 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1541.g61652 ⟨trivial, trivial, trivial⟩

theorem a61653 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1541.g61653 ⟨trivial, a61652, trivial⟩

theorem a61654 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1541.g61654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61655 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1541.g61655 ⟨a61654, a61653, trivial, trivial, a61651, trivial⟩

theorem a61656 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1541.g61656 ⟨a61655, a61650, trivial⟩

theorem a61657 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1541.g61657 ⟨trivial, trivial, trivial⟩

theorem a61658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1541.g61658 ⟨trivial, trivial, trivial⟩

theorem a61659 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1541.g61659 ⟨trivial, a61658, trivial⟩

theorem a61660 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1541.g61660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61661 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1541.g61661 ⟨a61660, a61659, a61657, trivial⟩

theorem a61662 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1541.g61662 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61663 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1541.g61663 ⟨a61662, trivial⟩

theorem a61664 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1541.g61664 ⟨trivial, a61663, trivial⟩

theorem a61665 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1541.g61665 ⟨trivial, a61664, trivial⟩

theorem a61666 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1541.g61666 ⟨trivial, trivial, trivial, trivial⟩

theorem a61667 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1541.g61667 ⟨trivial, a61666, trivial⟩

theorem a61668 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1541.g61668 ⟨trivial, a61667, trivial⟩

theorem a61669 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1541.g61669 ⟨trivial, trivial, trivial⟩

theorem a61670 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1541.g61670 ⟨trivial, a61669, trivial, trivial, trivial⟩

theorem a61671 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1541.g61671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61672 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1541.g61672 ⟨a61671, trivial⟩

theorem a61673 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1541.g61673 ⟨trivial, a61672, trivial⟩

theorem a61674 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1541.g61674 ⟨trivial, trivial, trivial⟩

theorem a61675 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1541.g61675 ⟨trivial, a61674, trivial, trivial⟩

theorem a61676 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1541.g61676 ⟨trivial, a61675, trivial⟩

theorem a61677 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1541.g61677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61678 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1541.g61678 ⟨a61677, a61676, a61673, trivial, trivial, trivial, a61670, trivial⟩

theorem a61679 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1541.g61679 ⟨a61678, a61668, a61665, trivial, trivial, a61661, trivial⟩

theorem a61680 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1542.g61680 ⟨a61679, trivial, trivial, a61656, trivial⟩

theorem a61681 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1542.g61681 ⟨a61680, a61646, trivial⟩

theorem a61682 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1542.g61682 ⟨trivial, trivial, trivial⟩

theorem a61683 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1542.g61683 ⟨trivial, a61682, trivial⟩

theorem a61684 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1542.g61684 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61685 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1542.g61685 ⟨a61684, trivial, trivial, trivial⟩

theorem a61686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1542.g61686 ⟨a61685, a61683, trivial⟩

theorem a61687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1542.g61687 ⟨trivial, trivial, trivial⟩

theorem a61688 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1542.g61688 ⟨trivial, trivial, trivial⟩

theorem a61689 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1542.g61689 ⟨trivial, a61688, trivial⟩

theorem a61690 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1542.g61690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61691 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1542.g61691 ⟨a61690, a61689, trivial, trivial, a61687, trivial⟩

theorem a61692 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1542.g61692 ⟨a61691, a61686, trivial⟩

theorem a61693 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1542.g61693 ⟨trivial, trivial, trivial⟩

theorem a61694 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1542.g61694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61695 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1542.g61695 ⟨a61694, a61693, trivial⟩

theorem a61696 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1542.g61696 ⟨trivial, trivial, trivial, trivial⟩

theorem a61697 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1542.g61697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61698 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1542.g61698 ⟨a61697, trivial, trivial, trivial, a61696, trivial⟩

theorem a61699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1542.g61699 ⟨a61698, a61695, trivial⟩

theorem a61700 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1542.g61700 ⟨trivial, a61699, trivial⟩

theorem a61701 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1542.g61701 ⟨trivial, trivial, trivial⟩

theorem a61702 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1542.g61702 ⟨trivial, trivial, trivial⟩

theorem a61703 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1542.g61703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61704 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1542.g61704 ⟨a61703, a61702, a61701, trivial⟩

theorem a61705 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1542.g61705 ⟨trivial, trivial, trivial⟩

theorem a61706 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1542.g61706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61707 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1542.g61707 ⟨a61706, trivial, a61705, trivial⟩

theorem a61708 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1542.g61708 ⟨trivial, a61707, trivial⟩

theorem a61709 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1542.g61709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61710 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1542.g61710 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a61709, trivial⟩

theorem a61711 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1542.g61711 ⟨a61710, a61708, trivial, trivial, trivial, a61704, trivial⟩

theorem a61712 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1542.g61712 ⟨a61711, a61700, a61692, trivial⟩

theorem a61713 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1542.g61713 ⟨trivial, trivial, trivial⟩

theorem a61714 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1542.g61714 ⟨trivial, a61713, trivial⟩

theorem a61715 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1542.g61715 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1542.g61716 ⟨a61715, trivial, trivial⟩

theorem a61717 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1542.g61717 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61718 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1542.g61718 ⟨a61717, a61716, trivial⟩

theorem a61719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1542.g61719 ⟨trivial, trivial, trivial, trivial⟩

theorem a61720 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1543.g61720 ⟨trivial, trivial, trivial⟩

theorem a61721 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61721 ⟨trivial, a61720, trivial⟩

theorem a61722 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1543.g61722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61723 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1543.g61723 ⟨a61722, a61721, trivial, trivial, a61719, trivial⟩

theorem a61724 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1543.g61724 ⟨a61723, a61718, trivial⟩

theorem a61725 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61725 ⟨trivial, a61724, trivial⟩

theorem a61726 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1543.g61726 ⟨trivial, trivial, trivial⟩

theorem a61727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1543.g61727 ⟨trivial, trivial, trivial⟩

theorem a61728 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61728 ⟨trivial, a61727, trivial⟩

theorem a61729 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1543.g61729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61730 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1543.g61730 ⟨a61729, a61728, a61726, trivial⟩

theorem a61731 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1543.g61731 ⟨trivial, trivial, trivial⟩

theorem a61732 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1543.g61732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61733 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1543.g61733 ⟨a61732, trivial, a61731, trivial⟩

theorem a61734 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61734 ⟨trivial, a61733, trivial⟩

theorem a61735 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1543.g61735 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61736 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1543.g61736 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61737 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61737 ⟨trivial, a61736, trivial⟩

theorem a61738 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1543.g61738 ⟨trivial, a61737, trivial, trivial, trivial, trivial, a61735, trivial⟩

theorem a61739 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1543.g61739 ⟨a61738, a61734, trivial, a61730, trivial⟩

theorem a61740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1543.g61740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61741 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1543.g61741 ⟨a61740, trivial⟩

theorem a61742 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61742 ⟨trivial, a61741, trivial⟩

theorem a61743 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61743 ⟨trivial, a61742, trivial⟩

theorem a61744 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61744 ⟨trivial, a61743, trivial⟩

theorem a61745 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1543.g61745 ⟨trivial, trivial, trivial, trivial⟩

theorem a61746 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61746 ⟨trivial, a61745, trivial⟩

theorem a61747 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61747 ⟨trivial, a61746, trivial⟩

theorem a61748 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61748 ⟨trivial, a61747, trivial⟩

theorem a61749 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1543.g61749 ⟨trivial, trivial, trivial⟩

theorem a61750 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1543.g61750 ⟨trivial, trivial, trivial⟩

theorem a61751 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61751 ⟨trivial, a61750, trivial⟩

theorem a61752 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1543.g61752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61753 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1543.g61753 ⟨a61752, a61751, a61749, trivial⟩

theorem a61754 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1543.g61754 ⟨trivial, a61753, trivial⟩

theorem a61755 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1543.g61755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61756 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1543.g61756 ⟨trivial, trivial, trivial⟩

theorem a61757 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1543.g61757 ⟨trivial, a61756, trivial, trivial, a61755, trivial⟩

theorem a61758 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1543.g61758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61759 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1543.g61759 ⟨a61758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
