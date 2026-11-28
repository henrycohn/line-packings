module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0516
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0517
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0518
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0519
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0128

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a20640 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0516.g20640 ⟨trivial, a20639, trivial⟩

theorem a20641 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0516.g20641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20642 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0516.g20642 ⟨trivial, trivial, trivial, trivial, a20641, trivial⟩

theorem a20643 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0516.g20643 ⟨a20642, a20640, trivial, trivial, a20635, trivial⟩

theorem a20644 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0516.g20644 ⟨a20643, a20633, a20623, trivial⟩

theorem a20645 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0516.g20645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20646 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0516.g20646 ⟨a20645, trivial, trivial, trivial⟩

theorem a20647 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0516.g20647 ⟨trivial, a20646, trivial⟩

theorem a20648 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0516.g20648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20649 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0516.g20649 ⟨a20648, a20647, trivial, trivial, trivial⟩

theorem a20650 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0516.g20650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20651 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0516.g20651 ⟨trivial, a20650, trivial⟩

theorem a20652 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0516.g20652 ⟨trivial, a20651, trivial, trivial, trivial⟩

theorem a20653 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0516.g20653 ⟨trivial, a20652, trivial⟩

theorem a20654 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0516.g20654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20655 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0516.g20655 ⟨trivial, trivial, trivial⟩

theorem a20656 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0516.g20656 ⟨trivial, a20655, trivial, trivial, trivial, a20654, trivial⟩

theorem a20657 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0516.g20657 ⟨a20656, a20653, trivial, trivial, a20649, trivial⟩

theorem a20658 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0516.g20658 ⟨a20657, a20644, trivial⟩

theorem a20659 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0516.g20659 ⟨trivial, trivial, trivial, trivial⟩

theorem a20660 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0516.g20660 ⟨trivial, a20659, trivial⟩

theorem a20661 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0516.g20661 ⟨a20660, trivial⟩

theorem a20662 : GoodAt (mkPar 10 4) tab10 [1, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0516.g20662 ⟨a20661, a20658, trivial⟩

theorem a20663 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0516.g20663 ⟨trivial, trivial, trivial, trivial⟩

theorem a20664 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0516.g20664 ⟨trivial, a20663, trivial⟩

theorem a20665 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0516.g20665 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20666 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0516.g20666 ⟨a20665, a20664, trivial, trivial⟩

theorem a20667 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0516.g20667 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20668 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0516.g20668 ⟨a20667, a20666, trivial⟩

theorem a20669 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0516.g20669 ⟨trivial, trivial, trivial, trivial⟩

theorem a20670 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0516.g20670 ⟨trivial, a20669, trivial⟩

theorem a20671 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0516.g20671 ⟨a20670, trivial⟩

theorem a20672 : GoodAt (mkPar 10 4) tab10 [2, 1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0516.g20672 ⟨trivial, a20671, a20668, trivial⟩

theorem a20673 : GoodAt (mkPar 10 4) tab10 [1, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0516.g20673 ⟨a20672, a20662, a20618, trivial⟩

theorem a20674 : GoodAt (mkPar 10 4) tab10 [3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0516.g20674 ⟨a20673, a20569, trivial⟩

theorem a20675 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0516.g20675 ⟨trivial, trivial, trivial⟩

theorem a20676 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0516.g20676 ⟨trivial, trivial, trivial⟩

theorem a20677 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0516.g20677 ⟨trivial, trivial, trivial, trivial, a20676, trivial⟩

theorem a20678 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0516.g20678 ⟨a20677, a20675, trivial, trivial⟩

theorem a20679 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0516.g20679 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20680 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0517.g20680 ⟨trivial, trivial, trivial, trivial, a20679, trivial⟩

theorem a20681 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0517.g20681 ⟨a20680, a20678, trivial⟩

theorem a20682 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0517.g20682 ⟨trivial, trivial, trivial, trivial⟩

theorem a20683 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0517.g20683 ⟨a20682, trivial⟩

theorem a20684 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0517.g20684 ⟨a20683, trivial⟩

theorem a20685 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0517.g20685 ⟨trivial, trivial, trivial, trivial⟩

theorem a20686 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0517.g20686 ⟨trivial, trivial, trivial, trivial⟩

theorem a20687 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0517.g20687 ⟨a20686, trivial⟩

theorem a20688 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0517.g20688 ⟨trivial, a20687, a20685, trivial⟩

theorem a20689 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0517.g20689 ⟨a20688, a20684, a20681, trivial⟩

theorem a20690 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0517.g20690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20691 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0517.g20691 ⟨a20690, trivial, trivial, trivial⟩

theorem a20692 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0517.g20692 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20693 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0517.g20693 ⟨a20692, trivial, trivial, trivial, trivial⟩

theorem a20694 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0517.g20694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20695 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0517.g20695 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20696 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0517.g20696 ⟨a20695, trivial, trivial, trivial, a20694, trivial⟩

theorem a20697 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0517.g20697 ⟨a20696, trivial, a20693, trivial⟩

theorem a20698 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0517.g20698 ⟨trivial, a20697, trivial⟩

theorem a20699 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0517.g20699 ⟨trivial, trivial, trivial, trivial⟩

theorem a20700 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0517.g20700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20701 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0517.g20701 ⟨a20700, trivial, trivial, trivial, a20699, trivial⟩

theorem a20702 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0517.g20702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20703 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0517.g20703 ⟨trivial, trivial, trivial, trivial, trivial, a20702, trivial⟩

theorem a20704 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0517.g20704 ⟨a20703, trivial, a20701, trivial⟩

theorem a20705 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0517.g20705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20706 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0517.g20706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20707 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0517.g20707 ⟨a20706, trivial, trivial, a20705, trivial⟩

theorem a20708 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0517.g20708 ⟨trivial, a20707, trivial⟩

theorem a20709 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0517.g20709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20710 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0517.g20710 ⟨trivial, trivial, trivial, a20709, trivial⟩

theorem a20711 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0517.g20711 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20712 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0517.g20712 ⟨trivial, a20711, trivial⟩

theorem a20713 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0517.g20713 ⟨trivial, a20712, trivial, trivial, trivial, a20710, trivial⟩

theorem a20714 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0517.g20714 ⟨a20713, a20708, trivial, trivial, trivial, a20704, trivial⟩

theorem a20715 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0517.g20715 ⟨a20714, a20698, a20691, trivial, trivial⟩

theorem a20716 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0517.g20716 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20717 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0517.g20717 ⟨trivial, trivial, trivial, trivial⟩

theorem a20718 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0517.g20718 ⟨trivial, trivial, trivial⟩

theorem a20719 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0517.g20719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20720 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0518.g20720 ⟨a20719, trivial, trivial, trivial, a20718, trivial⟩

theorem a20721 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0518.g20721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20722 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0518.g20722 ⟨a20721, trivial, a20720, trivial⟩

theorem a20723 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0518.g20723 ⟨trivial, a20722, trivial⟩

theorem a20724 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0518.g20724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20725 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0518.g20725 ⟨trivial, trivial, trivial, a20724, trivial⟩

theorem a20726 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 4, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0518.g20726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20727 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0518.g20727 ⟨trivial, trivial, trivial, a20726, trivial⟩

theorem a20728 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0518.g20728 ⟨trivial, a20727, trivial⟩

theorem a20729 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0518.g20729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20730 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0518.g20730 ⟨a20729, a20728, trivial, trivial, trivial, trivial, trivial, a20725, trivial⟩

theorem a20731 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block0518.g20731 ⟨a20730, a20723, a20717, a20716, trivial, trivial⟩

theorem a20732 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0518.g20732 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20733 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0518.g20733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20734 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0518.g20734 ⟨a20733, trivial, trivial, a20732, trivial⟩

theorem a20735 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0518.g20735 ⟨trivial, a20734, trivial⟩

theorem a20736 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0518.g20736 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20737 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0518.g20737 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a20736, trivial⟩

theorem a20738 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0518.g20738 ⟨a20737, a20735, trivial, trivial, trivial, trivial⟩

theorem a20739 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0518.g20739 ⟨trivial, a20738, trivial⟩

theorem a20740 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0518.g20740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20741 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0518.g20741 ⟨trivial, trivial, trivial, a20740, trivial⟩

theorem a20742 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0518.g20742 ⟨trivial, a20741, trivial⟩

theorem a20743 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0518.g20743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20744 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block0518.g20744 ⟨a20743, a20742, trivial, trivial, trivial, trivial, trivial⟩

theorem a20745 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0518.g20745 ⟨trivial, trivial, trivial⟩

theorem a20746 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0518.g20746 ⟨trivial, a20745, trivial, trivial, trivial, trivial, trivial⟩

theorem a20747 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0518.g20747 ⟨trivial, a20746, trivial⟩

theorem a20748 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0518.g20748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20749 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0518.g20749 ⟨a20748, a20747, trivial, trivial, trivial, trivial, a20744, trivial⟩

theorem a20750 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0518.g20750 ⟨a20749, a20739, trivial, trivial, trivial, a20731, trivial⟩

theorem a20751 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0518.g20751 ⟨a20750, a20715, trivial⟩

theorem a20752 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0518.g20752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20753 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0518.g20753 ⟨a20752, trivial, trivial, trivial, trivial⟩

theorem a20754 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0518.g20754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20755 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0518.g20755 ⟨a20754, a20753, trivial⟩

theorem a20756 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0518.g20756 ⟨trivial, a20755, trivial⟩

theorem a20757 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0518.g20757 ⟨a20756, a20751, trivial⟩

theorem a20758 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0518.g20758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20759 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0518.g20759 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20760 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0519.g20760 ⟨trivial, trivial, trivial, trivial, trivial, a20759, trivial⟩

theorem a20761 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0519.g20761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20762 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0519.g20762 ⟨a20761, trivial, trivial, a20760, trivial⟩

theorem a20763 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20763 ⟨trivial, a20762, trivial⟩

theorem a20764 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0519.g20764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20765 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0519.g20765 ⟨trivial, trivial, trivial, a20764, trivial⟩

theorem a20766 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0519.g20766 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20767 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20767 ⟨trivial, a20766, trivial⟩

theorem a20768 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0519.g20768 ⟨trivial, a20767, trivial, trivial, trivial, trivial, a20765, trivial⟩

theorem a20769 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0519.g20769 ⟨a20768, a20763, a20758, trivial, trivial⟩

theorem a20770 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0519.g20770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20771 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20771 ⟨trivial, a20770, trivial⟩

theorem a20772 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0519.g20772 ⟨trivial, a20771, trivial, trivial, trivial, trivial⟩

theorem a20773 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0519.g20773 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20774 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20774 ⟨trivial, a20773, trivial⟩

theorem a20775 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0519.g20775 ⟨trivial, a20774, trivial, trivial, trivial, a20772, trivial⟩

theorem a20776 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0519.g20776 ⟨a20775, a20769, trivial⟩

theorem a20777 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0519.g20777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20778 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0519.g20778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20779 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20779 ⟨trivial, a20778, trivial⟩

theorem a20780 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0519.g20780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20781 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0519.g20781 ⟨a20780, a20779, a20777, trivial⟩

theorem a20782 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0519.g20782 ⟨trivial, trivial, a20781, trivial⟩

theorem a20783 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0519.g20783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20784 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0519.g20784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20785 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0519.g20785 ⟨a20784, trivial, trivial, a20783, trivial⟩

theorem a20786 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20786 ⟨trivial, a20785, trivial⟩

theorem a20787 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0519.g20787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20788 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0519.g20788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a20787, trivial⟩

theorem a20789 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0519.g20789 ⟨a20788, a20786, trivial, trivial, trivial, trivial⟩

theorem a20790 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0519.g20790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20791 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0519.g20791 ⟨trivial, trivial, trivial, a20790, trivial⟩

theorem a20792 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20792 ⟨trivial, a20791, trivial⟩

theorem a20793 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0519.g20793 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20794 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0519.g20794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a20793, trivial⟩

theorem a20795 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0519.g20795 ⟨a20794, a20792, trivial, trivial, trivial, trivial⟩

theorem a20796 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20796 ⟨trivial, a20795, trivial⟩

theorem a20797 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0519.g20797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20798 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0519.g20798 ⟨trivial, a20797, trivial⟩

theorem a20799 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 0, 0, 0, 0, 4, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0519.g20799 ⟨trivial, a20798, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
