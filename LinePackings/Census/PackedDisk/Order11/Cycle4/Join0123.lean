module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0492
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0493
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0494
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0495
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0122

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a19680 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0492.g19680 ⟨trivial, a19679, trivial⟩

theorem a19681 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0492.g19681 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19682 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0492.g19682 ⟨a19681, a19680, trivial, trivial, trivial, trivial, trivial⟩

theorem a19683 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0492.g19683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19684 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0492.g19684 ⟨a19683, trivial, trivial, a19682, trivial⟩

theorem a19685 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0492.g19685 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19686 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0492.g19686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19687 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0492.g19687 ⟨a19686, trivial, a19685, trivial⟩

theorem a19688 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0492.g19688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19689 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0492.g19689 ⟨trivial, trivial, trivial, a19688, trivial⟩

theorem a19690 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0492.g19690 ⟨trivial, trivial, trivial, trivial, trivial, a19689, trivial⟩

theorem a19691 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0492.g19691 ⟨a19690, a19687, a19684, trivial⟩

theorem a19692 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0492.g19692 ⟨trivial, a19691, trivial⟩

theorem a19693 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0492.g19693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19694 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0492.g19694 ⟨trivial, trivial, trivial, a19693, trivial⟩

theorem a19695 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0492.g19695 ⟨trivial, trivial, a19694, trivial⟩

theorem a19696 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0492.g19696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19697 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0492.g19697 ⟨trivial, trivial, trivial, trivial, a19696, trivial⟩

theorem a19698 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0492.g19698 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19699 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0492.g19699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19700 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0492.g19700 ⟨trivial, trivial, trivial, a19699, trivial⟩

theorem a19701 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0492.g19701 ⟨trivial, a19700, trivial⟩

theorem a19702 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0492.g19702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19703 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0492.g19703 ⟨a19702, a19701, a19698, a19697, trivial⟩

theorem a19704 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0492.g19704 ⟨trivial, a19703, trivial⟩

theorem a19705 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0492.g19705 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19706 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0492.g19706 ⟨a19705, trivial⟩

theorem a19707 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0492.g19707 ⟨a19706, trivial, trivial, trivial, trivial, trivial⟩

theorem a19708 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0492.g19708 ⟨a19707, a19704, trivial, trivial, trivial, a19695, trivial⟩

theorem a19709 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 4 Block0492.g19709 ⟨a19708, a19692, trivial, a19677, a19674, trivial⟩

theorem a19710 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0492.g19710 ⟨a19709, trivial⟩

theorem a19711 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0492.g19711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19712 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0492.g19712 ⟨trivial, trivial, trivial, a19711, trivial⟩

theorem a19713 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0492.g19713 ⟨trivial, trivial, trivial, trivial⟩

theorem a19714 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0492.g19714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19715 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0492.g19715 ⟨a19714, a19713, a19712, trivial⟩

theorem a19716 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0492.g19716 ⟨trivial, a19715, trivial⟩

theorem a19717 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0492.g19717 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19718 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0492.g19718 ⟨trivial, a19717, trivial⟩

theorem a19719 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0492.g19719 ⟨trivial, a19718, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19720 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0493.g19720 ⟨a19719, a19716, trivial, trivial⟩

theorem a19721 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19721 ⟨trivial, a19720, trivial⟩

theorem a19722 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0493.g19722 ⟨trivial, trivial, trivial, trivial⟩

theorem a19723 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19723 ⟨trivial, a19722, trivial⟩

theorem a19724 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0493.g19724 ⟨trivial, a19723, trivial, trivial⟩

theorem a19725 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0493.g19725 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19726 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0493.g19726 ⟨trivial, trivial, a19725, trivial⟩

theorem a19727 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19727 ⟨trivial, a19726, trivial⟩

theorem a19728 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0493.g19728 ⟨trivial, a19727, trivial, trivial, trivial⟩

theorem a19729 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19729 ⟨trivial, a19728, trivial⟩

theorem a19730 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0493.g19730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19731 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0493.g19731 ⟨a19730, a19729, trivial, trivial, trivial, trivial, a19724, trivial⟩

theorem a19732 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0493.g19732 ⟨a19731, a19721, trivial, trivial⟩

theorem a19733 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0493.g19733 ⟨a19732, a19710, trivial⟩

theorem a19734 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0493.g19734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19735 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19735 ⟨trivial, a19734, trivial⟩

theorem a19736 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19736 ⟨trivial, a19735, trivial⟩

theorem a19737 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19737 ⟨trivial, a19736, trivial⟩

theorem a19738 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0493.g19738 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19739 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0493.g19739 ⟨trivial, trivial, a19738, trivial⟩

theorem a19740 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19740 ⟨trivial, a19739, trivial⟩

theorem a19741 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0493.g19741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19742 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0493.g19742 ⟨a19741, a19740, trivial, trivial, trivial⟩

theorem a19743 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19743 ⟨trivial, a19742, trivial⟩

theorem a19744 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19744 ⟨trivial, a19743, trivial⟩

theorem a19745 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0493.g19745 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19746 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19746 ⟨trivial, a19745, trivial⟩

theorem a19747 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0493.g19747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19748 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0493.g19748 ⟨a19747, a19746, trivial, trivial, trivial⟩

theorem a19749 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0493.g19749 ⟨trivial, trivial, a19748, trivial⟩

theorem a19750 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0493.g19750 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19751 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0493.g19751 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19752 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0493.g19752 ⟨a19751, a19750, trivial⟩

theorem a19753 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0493.g19753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19754 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0493.g19754 ⟨trivial, trivial, a19753, trivial⟩

theorem a19755 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0493.g19755 ⟨trivial, trivial, trivial, trivial, trivial, a19754, trivial⟩

theorem a19756 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0493.g19756 ⟨a19755, a19752, a19749, trivial⟩

theorem a19757 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0493.g19757 ⟨trivial, a19756, trivial⟩

theorem a19758 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0493.g19758 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19759 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0493.g19759 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19760 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19760 ⟨trivial, a19759, trivial⟩

theorem a19761 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19761 ⟨trivial, a19760, trivial⟩

theorem a19762 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0494.g19762 ⟨trivial, trivial, trivial, trivial⟩

theorem a19763 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0494.g19763 ⟨trivial, trivial, trivial, trivial⟩

theorem a19764 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0494.g19764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19765 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0494.g19765 ⟨trivial, trivial, a19764, trivial⟩

theorem a19766 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19766 ⟨trivial, a19765, trivial⟩

theorem a19767 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0494.g19767 ⟨trivial, a19766, a19763, a19762, trivial⟩

theorem a19768 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19768 ⟨trivial, a19767, trivial⟩

theorem a19769 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0494.g19769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19770 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0494.g19770 ⟨a19769, a19768, a19761, trivial, trivial, trivial, a19758, trivial⟩

theorem a19771 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 3 Block0494.g19771 ⟨a19770, a19757, a19744, a19737, trivial, trivial, trivial⟩

theorem a19772 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0494.g19772 ⟨a19771, trivial, trivial⟩

theorem a19773 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0494.g19773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19774 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0494.g19774 ⟨a19773, trivial, trivial⟩

theorem a19775 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 2, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0494.g19775 ⟨trivial, trivial, trivial, trivial⟩

theorem a19776 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 2, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19776 ⟨trivial, a19775, trivial⟩

theorem a19777 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0494.g19777 ⟨trivial, a19776, trivial, trivial, trivial⟩

theorem a19778 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19778 ⟨trivial, a19777, trivial⟩

theorem a19779 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0494.g19779 ⟨trivial, a19778, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19780 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0494.g19780 ⟨a19779, trivial, a19774, trivial⟩

theorem a19781 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0494.g19781 ⟨a19780, a19772, trivial⟩

theorem a19782 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0494.g19782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19783 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0494.g19783 ⟨a19782, trivial, trivial⟩

theorem a19784 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19784 ⟨trivial, a19783, trivial⟩

theorem a19785 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19785 ⟨trivial, a19784, trivial⟩

theorem a19786 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0494.g19786 ⟨a19785, a19781, trivial⟩

theorem a19787 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0494.g19787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19788 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0494.g19788 ⟨trivial, trivial, trivial, trivial⟩

theorem a19789 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19789 ⟨trivial, a19788, trivial⟩

theorem a19790 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0494.g19790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19791 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 15 Block0494.g19791 ⟨a19790, a19789, a19787, trivial, trivial, trivial, trivial, trivial⟩

theorem a19792 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0494.g19792 ⟨a19791, trivial, trivial⟩

theorem a19793 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0494.g19793 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19794 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0494.g19794 ⟨a19793, a19792, trivial⟩

theorem a19795 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0494.g19795 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19796 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0494.g19796 ⟨trivial, a19795, trivial, trivial⟩

theorem a19797 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0494.g19797 ⟨trivial, a19796, trivial⟩

theorem a19798 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0494.g19798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19799 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0494.g19799 ⟨a19798, a19797, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19800 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0495.g19800 ⟨a19799, trivial, trivial⟩

theorem a19801 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0495.g19801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19802 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0495.g19802 ⟨a19801, trivial, trivial⟩

theorem a19803 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19803 ⟨trivial, a19802, trivial⟩

theorem a19804 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0495.g19804 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19805 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0495.g19805 ⟨a19804, a19803, a19800, trivial⟩

theorem a19806 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19806 ⟨trivial, a19805, trivial⟩

theorem a19807 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0495.g19807 ⟨trivial, trivial, trivial, trivial⟩

theorem a19808 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 4, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0495.g19808 ⟨trivial, trivial, trivial, trivial⟩

theorem a19809 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 4, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0495.g19809 ⟨trivial, trivial, trivial, trivial⟩

theorem a19810 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 4, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19810 ⟨trivial, a19809, trivial⟩

theorem a19811 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0495.g19811 ⟨trivial, a19810, trivial, a19808, trivial⟩

theorem a19812 : GoodAt (mkPar 11 4) tab11 [7, 4, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19812 ⟨trivial, a19811, trivial⟩

theorem a19813 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 9 382 Block0495.g19813 ⟨trivial, a19812, trivial, trivial, trivial, trivial, trivial, trivial, a19807, trivial⟩

theorem a19814 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0495.g19814 ⟨a19813, a19806, trivial, trivial, a19794, trivial⟩

theorem a19815 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0495.g19815 ⟨a19814, a19786, a19733, trivial⟩

theorem a19816 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0495.g19816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19817 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0495.g19817 ⟨a19816, trivial, trivial⟩

theorem a19818 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19818 ⟨trivial, a19817, trivial⟩

theorem a19819 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0495.g19819 ⟨trivial, trivial, a19818, trivial⟩

theorem a19820 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0495.g19820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19821 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0495.g19821 ⟨a19820, trivial, trivial⟩

theorem a19822 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0495.g19822 ⟨a19821, trivial⟩

theorem a19823 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19823 ⟨trivial, a19822, trivial⟩

theorem a19824 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0495.g19824 ⟨trivial, a19823, a19819, trivial⟩

theorem a19825 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0495.g19825 ⟨trivial, trivial, trivial, trivial⟩

theorem a19826 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19826 ⟨trivial, a19825, trivial⟩

theorem a19827 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19827 ⟨trivial, a19826, trivial⟩

theorem a19828 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0495.g19828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19829 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0495.g19829 ⟨a19828, a19827, trivial, trivial, trivial⟩

theorem a19830 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0495.g19830 ⟨a19829, trivial, trivial⟩

theorem a19831 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0495.g19831 ⟨trivial, trivial, trivial⟩

theorem a19832 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19832 ⟨trivial, a19831, trivial⟩

theorem a19833 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0495.g19833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19834 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0495.g19834 ⟨a19833, a19832, trivial, trivial, trivial⟩

theorem a19835 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0495.g19835 ⟨trivial, a19834, trivial⟩

theorem a19836 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0495.g19836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19837 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0495.g19837 ⟨a19836, a19835, trivial, trivial, trivial⟩

theorem a19838 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0495.g19838 ⟨a19837, a19830, trivial⟩

theorem a19839 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0495.g19839 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
