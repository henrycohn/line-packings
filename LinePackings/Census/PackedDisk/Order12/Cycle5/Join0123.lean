module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0492
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0493
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0494
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0495
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0122

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a19680 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0492.g19680 ⟨a19679, a19670, trivial⟩

theorem a19681 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19681 ⟨trivial, a19680, trivial⟩

theorem a19682 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0492.g19682 ⟨trivial, trivial, trivial⟩

theorem a19683 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0492.g19683 ⟨trivial, trivial, a19682, trivial⟩

theorem a19684 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0492.g19684 ⟨trivial, trivial, trivial, trivial⟩

theorem a19685 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0492.g19685 ⟨a19684, trivial⟩

theorem a19686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0492.g19686 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19687 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0492.g19687 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19688 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19688 ⟨trivial, a19687, trivial⟩

theorem a19689 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19689 ⟨trivial, a19688, trivial⟩

theorem a19690 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0492.g19690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0492.g19691 ⟨a19690, a19689, trivial, trivial, trivial⟩

theorem a19692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19692 ⟨trivial, a19691, trivial⟩

theorem a19693 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0492.g19693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19694 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0492.g19694 ⟨a19693, a19692, a19686, trivial⟩

theorem a19695 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0492.g19695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19696 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0492.g19696 ⟨trivial, trivial, trivial⟩

theorem a19697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0492.g19697 ⟨trivial, a19696, trivial, trivial, trivial⟩

theorem a19698 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19698 ⟨trivial, a19697, trivial⟩

theorem a19699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0492.g19699 ⟨trivial, a19698, a19695, trivial⟩

theorem a19700 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19700 ⟨trivial, a19699, trivial⟩

theorem a19701 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0492.g19701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19702 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0492.g19702 ⟨a19701, a19700, a19694, trivial⟩

theorem a19703 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0492.g19703 ⟨a19702, trivial⟩

theorem a19704 : GoodAt (mkPar 12 5) tab12 [5, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 86 Block0492.g19704 ⟨trivial, a19703, trivial, a19685, trivial, trivial, a19683, trivial⟩

theorem a19705 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0492.g19705 ⟨a19704, a19681, a19655, a19638, trivial, a19625, trivial⟩

theorem a19706 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0492.g19706 ⟨a19705, trivial, trivial⟩

theorem a19707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0492.g19707 ⟨a19706, trivial, trivial⟩

theorem a19708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0492.g19708 ⟨trivial, trivial, trivial, trivial⟩

theorem a19709 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19709 ⟨trivial, a19708, trivial⟩

theorem a19710 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0492.g19710 ⟨trivial, trivial, a19709, trivial⟩

theorem a19711 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0492.g19711 ⟨trivial, trivial, trivial⟩

theorem a19712 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0492.g19712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19713 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0492.g19713 ⟨trivial, trivial, a19712, trivial⟩

theorem a19714 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19714 ⟨trivial, a19713, trivial⟩

theorem a19715 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0492.g19715 ⟨trivial, a19714, trivial, trivial, trivial, trivial⟩

theorem a19716 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0492.g19716 ⟨a19715, a19711, trivial, trivial⟩

theorem a19717 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0492.g19717 ⟨trivial, a19716, trivial⟩

theorem a19718 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0492.g19718 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19719 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0492.g19719 ⟨a19718, a19717, trivial⟩

theorem a19720 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19720 ⟨trivial, a19719, trivial⟩

theorem a19721 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0493.g19721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19722 : GoodAt (mkPar 12 5) tab12 [0, 8, 4, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0493.g19722 ⟨trivial, trivial, trivial, trivial⟩

theorem a19723 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19723 ⟨trivial, a19722, trivial⟩

theorem a19724 : GoodAt (mkPar 12 5) tab12 [9, 4, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0493.g19724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19725 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 223 Block0493.g19725 ⟨a19724, a19723, trivial, trivial, a19721, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19726 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0493.g19726 ⟨a19725, a19720, trivial, trivial, a19710, trivial⟩

theorem a19727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0493.g19727 ⟨a19726, trivial, trivial⟩

theorem a19728 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0493.g19728 ⟨trivial, trivial, trivial, trivial⟩

theorem a19729 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19729 ⟨trivial, a19728, trivial⟩

theorem a19730 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0493.g19730 ⟨trivial, trivial, a19729, trivial⟩

theorem a19731 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0493.g19731 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0493.g19732 ⟨a19731, trivial, trivial, trivial⟩

theorem a19733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0493.g19733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19734 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0493.g19734 ⟨a19733, a19732, trivial⟩

theorem a19735 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0493.g19735 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19736 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0493.g19736 ⟨a19735, a19734, trivial⟩

theorem a19737 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19737 ⟨trivial, a19736, trivial⟩

theorem a19738 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0493.g19738 ⟨trivial, trivial, trivial, trivial⟩

theorem a19739 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0493.g19739 ⟨trivial, trivial, a19738, trivial⟩

theorem a19740 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19740 ⟨trivial, a19739, trivial⟩

theorem a19741 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0493.g19741 ⟨trivial, a19740, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19742 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0493.g19742 ⟨a19741, a19737, trivial, trivial, a19730, trivial⟩

theorem a19743 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0493.g19743 ⟨a19742, trivial, trivial⟩

theorem a19744 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19744 ⟨trivial, a19743, trivial⟩

theorem a19745 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0493.g19745 ⟨trivial, trivial, trivial⟩

theorem a19746 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0493.g19746 ⟨trivial, a19745, trivial, trivial⟩

theorem a19747 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19747 ⟨trivial, a19746, trivial⟩

theorem a19748 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19748 ⟨trivial, a19747, trivial⟩

theorem a19749 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19749 ⟨trivial, a19748, trivial⟩

theorem a19750 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0493.g19750 ⟨trivial, trivial, trivial, trivial⟩

theorem a19751 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19751 ⟨trivial, a19750, trivial⟩

theorem a19752 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0493.g19752 ⟨trivial, a19751, trivial, trivial, trivial, trivial, trivial⟩

theorem a19753 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0493.g19753 ⟨a19752, a19749, trivial, trivial⟩

theorem a19754 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0493.g19754 ⟨trivial, trivial, trivial⟩

theorem a19755 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19755 ⟨trivial, a19754, trivial⟩

theorem a19756 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19756 ⟨trivial, a19755, trivial⟩

theorem a19757 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0493.g19757 ⟨trivial, a19756, trivial, trivial⟩

theorem a19758 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0493.g19758 ⟨trivial, a19757, trivial⟩

theorem a19759 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0493.g19759 ⟨trivial, a19758, trivial, trivial, trivial⟩

theorem a19760 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0494.g19760 ⟨trivial, trivial, trivial⟩

theorem a19761 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0494.g19761 ⟨trivial, a19760, trivial, trivial, trivial, trivial⟩

theorem a19762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0494.g19762 ⟨a19761, trivial, trivial, trivial⟩

theorem a19763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0494.g19763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19764 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0494.g19764 ⟨a19763, a19762, trivial⟩

theorem a19765 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0494.g19765 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0494.g19766 ⟨a19765, a19764, trivial⟩

theorem a19767 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0494.g19767 ⟨trivial, a19766, trivial⟩

theorem a19768 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0494.g19768 ⟨trivial, trivial, trivial, trivial⟩

theorem a19769 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0494.g19769 ⟨trivial, trivial, a19768, trivial⟩

theorem a19770 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0494.g19770 ⟨trivial, a19769, trivial⟩

theorem a19771 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0494.g19771 ⟨trivial, a19770, trivial, trivial, trivial, trivial, trivial⟩

theorem a19772 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0494.g19772 ⟨a19771, a19767, trivial, trivial⟩

theorem a19773 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0494.g19773 ⟨trivial, a19772, trivial⟩

theorem a19774 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0494.g19774 ⟨trivial, trivial, trivial, trivial⟩

theorem a19775 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0494.g19775 ⟨trivial, a19774, trivial⟩

theorem a19776 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0494.g19776 ⟨trivial, a19775, trivial, trivial, trivial⟩

theorem a19777 : GoodAt (mkPar 12 5) tab12 [3, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0494.g19777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19778 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0494.g19778 ⟨trivial, trivial, trivial, trivial⟩

theorem a19779 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0494.g19779 ⟨trivial, trivial, a19778, trivial⟩

theorem a19780 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0494.g19780 ⟨trivial, a19779, trivial⟩

theorem a19781 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0494.g19781 ⟨trivial, a19780, trivial, trivial, trivial⟩

theorem a19782 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0494.g19782 ⟨a19781, trivial⟩

theorem a19783 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0494.g19783 ⟨trivial, a19782, trivial, trivial, trivial⟩

theorem a19784 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0494.g19784 ⟨trivial, trivial, trivial⟩

theorem a19785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0494.g19785 ⟨trivial, trivial, a19784, trivial⟩

theorem a19786 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0494.g19786 ⟨trivial, a19785, trivial⟩

theorem a19787 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0494.g19787 ⟨trivial, a19786, trivial, trivial, trivial⟩

theorem a19788 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0494.g19788 ⟨trivial, a19787, trivial⟩

theorem a19789 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0494.g19789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19790 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0494.g19790 ⟨a19789, a19788, trivial, a19783, a19777, trivial, trivial, a19776, trivial⟩

theorem a19791 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0494.g19791 ⟨a19790, a19773, trivial, a19759, trivial, trivial, a19753, trivial⟩

theorem a19792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0494.g19792 ⟨a19791, a19744, trivial, trivial, a19727, trivial⟩

theorem a19793 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0494.g19793 ⟨a19792, a19707, trivial⟩

theorem a19794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0494.g19794 ⟨trivial, trivial, trivial, trivial⟩

theorem a19795 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0494.g19795 ⟨trivial, trivial, trivial⟩

theorem a19796 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0494.g19796 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19797 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0494.g19797 ⟨trivial, trivial, a19796, trivial⟩

theorem a19798 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0494.g19798 ⟨trivial, a19797, trivial⟩

theorem a19799 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0494.g19799 ⟨trivial, a19798, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19800 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0495.g19800 ⟨a19799, a19795, trivial, trivial, a19794, trivial⟩

theorem a19801 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0495.g19801 ⟨a19800, trivial, trivial⟩

theorem a19802 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0495.g19802 ⟨trivial, trivial, trivial, trivial⟩

theorem a19803 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0495.g19803 ⟨trivial, trivial, trivial, trivial, a19802, trivial⟩

theorem a19804 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0495.g19804 ⟨a19803, a19801, trivial⟩

theorem a19805 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0495.g19805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19806 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0495.g19806 ⟨a19805, trivial, trivial⟩

theorem a19807 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0495.g19807 ⟨trivial, trivial, a19806, trivial⟩

theorem a19808 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0495.g19808 ⟨trivial, trivial, trivial, trivial⟩

theorem a19809 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0495.g19809 ⟨trivial, a19808, trivial⟩

theorem a19810 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0495.g19810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19811 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0495.g19811 ⟨a19810, a19809, trivial, trivial, trivial⟩

theorem a19812 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0495.g19812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19813 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0495.g19813 ⟨trivial, a19812, trivial⟩

theorem a19814 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0495.g19814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19815 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0495.g19815 ⟨a19814, a19813, a19811, trivial⟩

theorem a19816 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0495.g19816 ⟨a19815, trivial⟩

theorem a19817 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0495.g19817 ⟨trivial, a19816, trivial, trivial⟩

theorem a19818 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0495.g19818 ⟨trivial, trivial, a19817, trivial⟩

theorem a19819 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0495.g19819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19820 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0495.g19820 ⟨a19819, trivial, trivial⟩

theorem a19821 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0495.g19821 ⟨trivial, a19820, trivial⟩

theorem a19822 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0495.g19822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0495.g19823 ⟨a19822, a19821, trivial, trivial⟩

theorem a19824 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0495.g19824 ⟨trivial, a19823, trivial⟩

theorem a19825 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0495.g19825 ⟨trivial, a19824, trivial⟩

theorem a19826 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0495.g19826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19827 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0495.g19827 ⟨a19826, a19825, trivial, trivial⟩

theorem a19828 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0495.g19828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19829 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0495.g19829 ⟨trivial, a19828, trivial⟩

theorem a19830 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0495.g19830 ⟨trivial, a19829, trivial, trivial, trivial, trivial, trivial⟩

theorem a19831 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0495.g19831 ⟨a19830, trivial, trivial⟩

theorem a19832 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0495.g19832 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19833 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0495.g19833 ⟨a19832, a19831, trivial⟩

theorem a19834 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0495.g19834 ⟨trivial, a19833, trivial⟩

theorem a19835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0495.g19835 ⟨trivial, trivial, trivial, trivial⟩

theorem a19836 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0495.g19836 ⟨trivial, a19835, trivial⟩

theorem a19837 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0495.g19837 ⟨trivial, a19836, trivial, trivial⟩

theorem a19838 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0495.g19838 ⟨trivial, trivial, trivial, a19837, trivial⟩

theorem a19839 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 6, 3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0495.g19839 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
