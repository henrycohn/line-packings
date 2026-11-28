module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0516
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0517
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0518
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0519

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a20640 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0516.g20640 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20641 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0516.g20641 ⟨a20640, trivial⟩

theorem a20642 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0516.g20642 ⟨trivial, a20641, trivial, trivial, trivial, trivial⟩

theorem a20643 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0516.g20643 ⟨a20642, trivial, trivial, trivial⟩

theorem a20644 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0516.g20644 ⟨trivial, trivial, a20643, trivial⟩

theorem a20645 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0516.g20645 ⟨trivial, trivial, a20644, trivial⟩

theorem a20646 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0516.g20646 ⟨trivial, a20645, trivial⟩

theorem a20647 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0516.g20647 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20648 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0516.g20648 ⟨a20647, a20646, trivial⟩

theorem a20649 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0516.g20649 ⟨trivial, trivial, trivial⟩

theorem a20650 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0516.g20650 ⟨trivial, a20649, trivial⟩

theorem a20651 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0516.g20651 ⟨trivial, a20650, trivial, trivial, trivial⟩

theorem a20652 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0516.g20652 ⟨trivial, trivial, trivial, trivial⟩

theorem a20653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0516.g20653 ⟨trivial, trivial, a20652, trivial⟩

theorem a20654 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0516.g20654 ⟨trivial, trivial, trivial⟩

theorem a20655 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0516.g20655 ⟨trivial, a20654, a20653, trivial⟩

theorem a20656 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0516.g20656 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20657 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0516.g20657 ⟨a20656, a20655, trivial⟩

theorem a20658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0516.g20658 ⟨trivial, trivial, trivial, trivial⟩

theorem a20659 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0516.g20659 ⟨trivial, trivial, trivial, trivial, a20658, trivial⟩

theorem a20660 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0516.g20660 ⟨a20659, a20657, trivial⟩

theorem a20661 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0516.g20661 ⟨trivial, a20660, trivial⟩

theorem a20662 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0516.g20662 ⟨trivial, trivial, trivial, trivial⟩

theorem a20663 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0516.g20663 ⟨trivial, trivial, trivial, trivial⟩

theorem a20664 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0516.g20664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20665 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0516.g20665 ⟨trivial, trivial, trivial⟩

theorem a20666 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0516.g20666 ⟨trivial, trivial, a20665, trivial⟩

theorem a20667 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0516.g20667 ⟨trivial, a20666, trivial⟩

theorem a20668 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0516.g20668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20669 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 86 Block0516.g20669 ⟨a20668, a20667, trivial, a20664, trivial, a20663, trivial, trivial, a20662, trivial⟩

theorem a20670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0516.g20670 ⟨a20669, a20661, a20651, trivial, trivial, a20648, trivial⟩

theorem a20671 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0516.g20671 ⟨a20670, trivial, trivial⟩

theorem a20672 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0516.g20672 ⟨trivial, trivial, trivial, trivial⟩

theorem a20673 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0516.g20673 ⟨trivial, a20672, trivial⟩

theorem a20674 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0516.g20674 ⟨trivial, trivial, a20673, trivial⟩

theorem a20675 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0516.g20675 ⟨trivial, trivial, trivial⟩

theorem a20676 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0516.g20676 ⟨trivial, a20675, trivial⟩

theorem a20677 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0516.g20677 ⟨trivial, a20676, trivial, trivial⟩

theorem a20678 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0516.g20678 ⟨trivial, trivial, trivial, trivial⟩

theorem a20679 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0516.g20679 ⟨trivial, a20678, trivial⟩

theorem a20680 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0517.g20680 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20681 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0517.g20681 ⟨a20680, a20679, trivial⟩

theorem a20682 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20682 ⟨trivial, a20681, trivial⟩

theorem a20683 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0517.g20683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20684 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0517.g20684 ⟨trivial, trivial, trivial, trivial⟩

theorem a20685 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20685 ⟨trivial, a20684, trivial⟩

theorem a20686 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 766 Block0517.g20686 ⟨trivial, a20685, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a20683, trivial⟩

theorem a20687 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0517.g20687 ⟨a20686, a20682, a20677, trivial, trivial, a20674, trivial⟩

theorem a20688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0517.g20688 ⟨a20687, trivial, trivial⟩

theorem a20689 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20689 ⟨trivial, a20688, trivial⟩

theorem a20690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0517.g20690 ⟨trivial, trivial, trivial, trivial⟩

theorem a20691 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20691 ⟨trivial, a20690, trivial⟩

theorem a20692 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0517.g20692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20693 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0517.g20693 ⟨a20692, a20691, trivial⟩

theorem a20694 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20694 ⟨trivial, a20693, trivial⟩

theorem a20695 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0517.g20695 ⟨trivial, trivial, trivial, trivial⟩

theorem a20696 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20696 ⟨trivial, a20695, trivial⟩

theorem a20697 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0517.g20697 ⟨trivial, a20696, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20698 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0517.g20698 ⟨a20697, a20694, trivial, trivial⟩

theorem a20699 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0517.g20699 ⟨trivial, trivial, trivial, trivial⟩

theorem a20700 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20700 ⟨trivial, a20699, trivial⟩

theorem a20701 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0517.g20701 ⟨trivial, a20700, trivial, trivial, trivial⟩

theorem a20702 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0517.g20702 ⟨trivial, trivial, trivial, trivial⟩

theorem a20703 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20703 ⟨trivial, a20702, trivial⟩

theorem a20704 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0517.g20704 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20705 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0517.g20705 ⟨a20704, a20703, trivial⟩

theorem a20706 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20706 ⟨trivial, a20705, trivial⟩

theorem a20707 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0517.g20707 ⟨trivial, trivial, trivial, trivial⟩

theorem a20708 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20708 ⟨trivial, a20707, trivial⟩

theorem a20709 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0517.g20709 ⟨trivial, a20708, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20710 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0517.g20710 ⟨a20709, a20706, trivial, trivial⟩

theorem a20711 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20711 ⟨trivial, a20710, trivial⟩

theorem a20712 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0517.g20712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20713 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0517.g20713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20714 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0517.g20714 ⟨trivial, a20713, trivial⟩

theorem a20715 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0517.g20715 ⟨trivial, a20714, trivial, trivial, trivial, trivial, trivial, trivial, a20712, trivial⟩

theorem a20716 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0517.g20716 ⟨a20715, a20711, trivial, a20701, trivial, trivial, a20698, trivial⟩

theorem a20717 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0517.g20717 ⟨a20716, a20689, a20671, trivial⟩

theorem a20718 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0517.g20718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20719 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0517.g20719 ⟨a20718, trivial, trivial⟩

theorem a20720 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0518.g20720 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20721 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0518.g20721 ⟨a20720, a20719, trivial⟩

theorem a20722 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0518.g20722 ⟨trivial, trivial, a20721, trivial⟩

theorem a20723 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0518.g20723 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20724 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0518.g20724 ⟨a20723, trivial, trivial, trivial⟩

theorem a20725 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0518.g20725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20726 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0518.g20726 ⟨a20725, trivial, a20724, trivial⟩

theorem a20727 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0518.g20727 ⟨trivial, trivial, trivial⟩

theorem a20728 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0518.g20728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20729 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0518.g20729 ⟨a20728, trivial, trivial, trivial, trivial⟩

theorem a20730 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0518.g20730 ⟨a20729, a20727, a20726, trivial⟩

theorem a20731 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0518.g20731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20732 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0518.g20732 ⟨a20731, trivial, trivial, trivial⟩

theorem a20733 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0518.g20733 ⟨trivial, trivial, trivial⟩

theorem a20734 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0518.g20734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20735 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0518.g20735 ⟨trivial, trivial, trivial⟩

theorem a20736 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0518.g20736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20737 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0518.g20737 ⟨a20736, a20735, trivial, trivial, trivial, trivial, a20734, trivial⟩

theorem a20738 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0518.g20738 ⟨a20737, a20733, trivial, trivial, a20732, trivial⟩

theorem a20739 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0518.g20739 ⟨a20738, a20730, trivial⟩

theorem a20740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0518.g20740 ⟨trivial, trivial, trivial, trivial⟩

theorem a20741 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0518.g20741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20742 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0518.g20742 ⟨a20741, trivial, a20740, trivial⟩

theorem a20743 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0518.g20743 ⟨trivial, trivial, trivial, trivial⟩

theorem a20744 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0518.g20744 ⟨trivial, a20743, trivial⟩

theorem a20745 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0518.g20745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0518.g20746 ⟨a20745, a20744, a20742, trivial⟩

theorem a20747 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0518.g20747 ⟨trivial, trivial, trivial, trivial⟩

theorem a20748 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0518.g20748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20749 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0518.g20749 ⟨a20748, a20747, trivial⟩

theorem a20750 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0518.g20750 ⟨trivial, a20749, trivial⟩

theorem a20751 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0518.g20751 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20752 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0518.g20752 ⟨trivial, trivial, trivial, trivial⟩

theorem a20753 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0518.g20753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20754 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 110 Block0518.g20754 ⟨a20753, trivial, trivial, a20752, trivial, trivial, trivial, a20751, trivial⟩

theorem a20755 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0518.g20755 ⟨a20754, a20750, trivial, trivial, a20746, trivial⟩

theorem a20756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0518.g20756 ⟨a20755, a20739, trivial⟩

theorem a20757 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0518.g20757 ⟨trivial, trivial, trivial⟩

theorem a20758 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0518.g20758 ⟨trivial, a20757, trivial⟩

theorem a20759 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0518.g20759 ⟨a20758, a20756, trivial⟩

theorem a20760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20760 ⟨trivial, trivial, trivial, trivial⟩

theorem a20761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0519.g20761 ⟨trivial, trivial, a20760, trivial⟩

theorem a20762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0519.g20762 ⟨trivial, trivial, a20761, trivial⟩

theorem a20763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0519.g20763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20764 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0519.g20764 ⟨a20763, a20762, trivial⟩

theorem a20765 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0519.g20765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20766 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0519.g20766 ⟨a20765, a20764, trivial⟩

theorem a20767 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20767 ⟨trivial, trivial, trivial, trivial⟩

theorem a20768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0519.g20768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20769 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0519.g20769 ⟨a20768, a20767, trivial⟩

theorem a20770 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20770 ⟨trivial, trivial, trivial, trivial⟩

theorem a20771 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0519.g20771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0519.g20772 ⟨a20771, a20770, trivial⟩

theorem a20773 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0519.g20773 ⟨trivial, a20772, trivial⟩

theorem a20774 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20774 ⟨trivial, trivial, trivial, trivial⟩

theorem a20775 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0519.g20775 ⟨trivial, trivial, trivial, trivial, trivial, a20774, trivial⟩

theorem a20776 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0519.g20776 ⟨a20775, a20773, a20769, trivial⟩

theorem a20777 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0519.g20777 ⟨trivial, a20776, trivial⟩

theorem a20778 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20778 ⟨trivial, trivial, trivial, trivial⟩

theorem a20779 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20779 ⟨trivial, trivial, trivial, trivial⟩

theorem a20780 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0519.g20780 ⟨trivial, trivial, a20779, trivial⟩

theorem a20781 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20781 ⟨trivial, trivial, trivial, trivial⟩

theorem a20782 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20782 ⟨trivial, trivial, trivial, trivial⟩

theorem a20783 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0519.g20783 ⟨trivial, a20782, trivial⟩

theorem a20784 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0519.g20784 ⟨trivial, a20783, trivial, a20781, trivial⟩

theorem a20785 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0519.g20785 ⟨trivial, a20784, trivial⟩

theorem a20786 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 182 Block0519.g20786 ⟨trivial, a20785, trivial, trivial, a20780, trivial, trivial, a20778, trivial⟩

theorem a20787 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0519.g20787 ⟨a20786, a20777, trivial, trivial, trivial, a20766, trivial⟩

theorem a20788 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0519.g20788 ⟨a20787, a20759, trivial, trivial⟩

theorem a20789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0519.g20789 ⟨trivial, trivial, trivial⟩

theorem a20790 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0519.g20790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20791 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0519.g20791 ⟨a20790, trivial, trivial, trivial, trivial⟩

theorem a20792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0519.g20792 ⟨a20791, a20789, trivial, trivial⟩

theorem a20793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20793 ⟨trivial, trivial, trivial, trivial⟩

theorem a20794 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0519.g20794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20795 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0519.g20795 ⟨a20794, trivial, trivial, trivial, a20793, trivial⟩

theorem a20796 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0519.g20796 ⟨a20795, a20792, trivial⟩

theorem a20797 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0519.g20797 ⟨trivial, trivial, trivial, trivial⟩

theorem a20798 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0519.g20798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20799 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0519.g20799 ⟨a20798, trivial, a20797, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
