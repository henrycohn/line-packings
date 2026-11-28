module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1568
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1569
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1570
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1571
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0391

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a62720 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 31 Block1568.g62720 ⟨a62719, a62718, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62721 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1568.g62721 ⟨a62720, trivial, trivial, a62715, trivial⟩

theorem a62722 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1568.g62722 ⟨a62721, a62711, trivial⟩

theorem a62723 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1568.g62723 ⟨trivial, trivial, trivial, trivial⟩

theorem a62724 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1568.g62724 ⟨trivial, trivial, trivial, trivial, a62723, trivial⟩

theorem a62725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1568.g62725 ⟨a62724, a62722, trivial⟩

theorem a62726 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1568.g62726 ⟨trivial, trivial, trivial⟩

theorem a62727 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1568.g62727 ⟨a62726, trivial⟩

theorem a62728 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1568.g62728 ⟨trivial, a62727, trivial, trivial, trivial⟩

theorem a62729 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1568.g62729 ⟨a62728, trivial, trivial⟩

theorem a62730 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1568.g62730 ⟨trivial, a62729, trivial⟩

theorem a62731 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1568.g62731 ⟨trivial, trivial, trivial, trivial⟩

theorem a62732 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1568.g62732 ⟨trivial, a62731, trivial⟩

theorem a62733 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1568.g62733 ⟨trivial, a62732, trivial, trivial, trivial, trivial, trivial⟩

theorem a62734 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1568.g62734 ⟨a62733, trivial, trivial, trivial⟩

theorem a62735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1568.g62735 ⟨a62734, a62730, trivial⟩

theorem a62736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1568.g62736 ⟨trivial, trivial, trivial⟩

theorem a62737 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1568.g62737 ⟨trivial, trivial, trivial, trivial⟩

theorem a62738 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1568.g62738 ⟨trivial, a62737, trivial⟩

theorem a62739 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1568.g62739 ⟨trivial, a62738, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62740 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1568.g62740 ⟨a62739, trivial, trivial, a62736, trivial⟩

theorem a62741 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1568.g62741 ⟨a62740, a62735, trivial⟩

theorem a62742 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1568.g62742 ⟨trivial, trivial, trivial, trivial⟩

theorem a62743 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1568.g62743 ⟨trivial, trivial, trivial, trivial, a62742, trivial⟩

theorem a62744 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1568.g62744 ⟨a62743, a62741, trivial⟩

theorem a62745 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1568.g62745 ⟨trivial, a62744, trivial⟩

theorem a62746 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1568.g62746 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62747 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1568.g62747 ⟨a62746, trivial, trivial⟩

theorem a62748 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1568.g62748 ⟨trivial, a62747, trivial⟩

theorem a62749 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1568.g62749 ⟨trivial, a62748, trivial⟩

theorem a62750 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1568.g62750 ⟨trivial, a62749, trivial⟩

theorem a62751 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1568.g62751 ⟨trivial, trivial, a62750, trivial⟩

theorem a62752 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1568.g62752 ⟨trivial, trivial, trivial, trivial⟩

theorem a62753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1568.g62753 ⟨trivial, a62752, trivial⟩

theorem a62754 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1568.g62754 ⟨a62753, trivial⟩

theorem a62755 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1568.g62755 ⟨trivial, trivial, trivial, trivial⟩

theorem a62756 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1568.g62756 ⟨a62755, trivial⟩

theorem a62757 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1568.g62757 ⟨a62756, trivial⟩

theorem a62758 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1568.g62758 ⟨trivial, a62757, a62754, trivial⟩

theorem a62759 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1568.g62759 ⟨trivial, trivial, trivial, trivial⟩

theorem a62760 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62760 ⟨trivial, a62759, trivial⟩

theorem a62761 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1569.g62761 ⟨a62760, trivial⟩

theorem a62762 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62762 ⟨trivial, a62761, trivial⟩

theorem a62763 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1569.g62763 ⟨trivial, a62762, a62758, trivial⟩

theorem a62764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1569.g62764 ⟨trivial, trivial, trivial⟩

theorem a62765 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62765 ⟨trivial, a62764, trivial⟩

theorem a62766 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1569.g62766 ⟨trivial, a62765, trivial, trivial⟩

theorem a62767 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62767 ⟨trivial, a62766, trivial⟩

theorem a62768 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1569.g62768 ⟨trivial, trivial, trivial⟩

theorem a62769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1569.g62769 ⟨trivial, trivial, trivial⟩

theorem a62770 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1569.g62770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1569.g62771 ⟨a62770, a62769, trivial⟩

theorem a62772 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62772 ⟨trivial, a62771, trivial⟩

theorem a62773 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1569.g62773 ⟨trivial, trivial, trivial, trivial⟩

theorem a62774 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62774 ⟨trivial, a62773, trivial⟩

theorem a62775 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1569.g62775 ⟨trivial, a62774, trivial, trivial, trivial, trivial, trivial⟩

theorem a62776 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1569.g62776 ⟨a62775, a62772, a62768, trivial⟩

theorem a62777 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1569.g62777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62778 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1569.g62778 ⟨a62777, a62776, trivial⟩

theorem a62779 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62779 ⟨trivial, a62778, trivial⟩

theorem a62780 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1569.g62780 ⟨trivial, a62779, a62767, trivial⟩

theorem a62781 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1569.g62781 ⟨trivial, trivial, trivial⟩

theorem a62782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1569.g62782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62783 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1569.g62783 ⟨a62782, a62781, trivial⟩

theorem a62784 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1569.g62784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62785 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1569.g62785 ⟨a62784, trivial, a62783, trivial⟩

theorem a62786 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62786 ⟨trivial, a62785, trivial⟩

theorem a62787 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1569.g62787 ⟨trivial, trivial, trivial, trivial⟩

theorem a62788 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1569.g62788 ⟨trivial, trivial, trivial, a62787, trivial⟩

theorem a62789 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1569.g62789 ⟨trivial, trivial, trivial, trivial⟩

theorem a62790 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1569.g62790 ⟨trivial, trivial, trivial, trivial⟩

theorem a62791 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62791 ⟨trivial, a62790, trivial⟩

theorem a62792 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1569.g62792 ⟨trivial, a62791, trivial, trivial, trivial⟩

theorem a62793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1569.g62793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62794 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1569.g62794 ⟨trivial, a62793, trivial⟩

theorem a62795 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1569.g62795 ⟨trivial, a62794, a62792, trivial⟩

theorem a62796 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1569.g62796 ⟨a62795, trivial⟩

theorem a62797 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1569.g62797 ⟨trivial, a62796, a62789, trivial⟩

theorem a62798 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1569.g62798 ⟨trivial, trivial, trivial, trivial⟩

theorem a62799 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1569.g62799 ⟨trivial, trivial, trivial, a62798, trivial⟩

theorem a62800 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62800 ⟨trivial, a62799, trivial⟩

theorem a62801 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1570.g62801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62802 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1570.g62802 ⟨a62801, a62800, a62797, trivial, trivial, trivial, trivial, a62788, trivial⟩

theorem a62803 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1570.g62803 ⟨a62802, a62786, a62780, a62763, trivial, trivial, a62751, trivial⟩

theorem a62804 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1570.g62804 ⟨a62803, a62745, trivial, trivial, a62725, trivial⟩

theorem a62805 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1570.g62805 ⟨a62804, trivial, trivial⟩

theorem a62806 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1570.g62806 ⟨trivial, trivial, trivial⟩

theorem a62807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1570.g62807 ⟨trivial, trivial, a62806, trivial⟩

theorem a62808 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1570.g62808 ⟨trivial, trivial, trivial⟩

theorem a62809 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62809 ⟨trivial, a62808, trivial⟩

theorem a62810 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1570.g62810 ⟨a62809, trivial⟩

theorem a62811 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1570.g62811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62812 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1570.g62812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62813 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1570.g62813 ⟨a62812, trivial, trivial⟩

theorem a62814 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62814 ⟨trivial, a62813, trivial⟩

theorem a62815 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1570.g62815 ⟨trivial, a62814, trivial, trivial⟩

theorem a62816 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62816 ⟨trivial, a62815, trivial⟩

theorem a62817 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62817 ⟨trivial, a62816, trivial⟩

theorem a62818 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62818 ⟨trivial, a62817, trivial⟩

theorem a62819 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1570.g62819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62820 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1570.g62820 ⟨trivial, trivial, a62819, trivial⟩

theorem a62821 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62821 ⟨trivial, a62820, trivial⟩

theorem a62822 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62822 ⟨trivial, a62821, trivial⟩

theorem a62823 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 447 Block1570.g62823 ⟨trivial, trivial, a62822, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62824 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 94 Block1570.g62824 ⟨a62823, trivial, a62818, trivial, trivial, trivial, trivial, a62811, trivial⟩

theorem a62825 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1570.g62825 ⟨a62824, a62810, trivial, trivial, a62807, trivial⟩

theorem a62826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1570.g62826 ⟨a62825, trivial, trivial⟩

theorem a62827 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62827 ⟨trivial, a62826, trivial⟩

theorem a62828 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1570.g62828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62829 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1570.g62829 ⟨trivial, trivial, a62828, trivial⟩

theorem a62830 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1570.g62830 ⟨a62829, trivial⟩

theorem a62831 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1570.g62831 ⟨a62830, trivial, trivial, trivial⟩

theorem a62832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1570.g62832 ⟨a62831, trivial, trivial⟩

theorem a62833 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62833 ⟨trivial, a62832, trivial⟩

theorem a62834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1570.g62834 ⟨trivial, a62833, trivial⟩

theorem a62835 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1570.g62835 ⟨trivial, trivial, trivial⟩

theorem a62836 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1570.g62836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62837 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1570.g62837 ⟨a62836, trivial, trivial, a62835, trivial⟩

theorem a62838 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1570.g62838 ⟨a62837, a62834, trivial⟩

theorem a62839 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1570.g62839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1571.g62840 ⟨a62839, a62838, trivial⟩

theorem a62841 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62841 ⟨trivial, a62840, trivial⟩

theorem a62842 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1571.g62842 ⟨trivial, trivial, trivial⟩

theorem a62843 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62843 ⟨trivial, a62842, trivial⟩

theorem a62844 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1571.g62844 ⟨trivial, trivial, a62843, trivial⟩

theorem a62845 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62845 ⟨trivial, a62844, trivial⟩

theorem a62846 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1571.g62846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62847 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 31 Block1571.g62847 ⟨a62846, a62845, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62848 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1571.g62848 ⟨a62847, a62841, trivial, trivial⟩

theorem a62849 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1571.g62849 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62850 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1571.g62850 ⟨a62849, trivial, trivial⟩

theorem a62851 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1571.g62851 ⟨trivial, trivial, trivial⟩

theorem a62852 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62852 ⟨trivial, a62851, trivial⟩

theorem a62853 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1571.g62853 ⟨trivial, a62852, trivial, trivial, trivial, trivial⟩

theorem a62854 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1571.g62854 ⟨a62853, trivial, trivial⟩

theorem a62855 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62855 ⟨trivial, a62854, trivial⟩

theorem a62856 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1571.g62856 ⟨trivial, a62855, a62850, trivial⟩

theorem a62857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1571.g62857 ⟨trivial, trivial, trivial⟩

theorem a62858 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1571.g62858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62859 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1571.g62859 ⟨a62858, trivial, trivial, trivial, trivial⟩

theorem a62860 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1571.g62860 ⟨a62859, a62857, trivial⟩

theorem a62861 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1571.g62861 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1571.g62862 ⟨a62861, a62860, trivial⟩

theorem a62863 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62863 ⟨trivial, a62862, trivial⟩

theorem a62864 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1571.g62864 ⟨trivial, trivial, trivial⟩

theorem a62865 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1571.g62865 ⟨trivial, trivial, a62864, trivial⟩

theorem a62866 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62866 ⟨trivial, a62865, trivial⟩

theorem a62867 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1571.g62867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62868 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1571.g62868 ⟨a62867, a62866, trivial, trivial, trivial, trivial, trivial⟩

theorem a62869 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1571.g62869 ⟨a62868, a62863, trivial, trivial⟩

theorem a62870 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62870 ⟨trivial, a62869, trivial⟩

theorem a62871 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1571.g62871 ⟨trivial, trivial, trivial⟩

theorem a62872 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1571.g62872 ⟨trivial, trivial, a62871, trivial⟩

theorem a62873 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62873 ⟨trivial, a62872, trivial⟩

theorem a62874 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1571.g62874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62875 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1571.g62875 ⟨a62874, a62873, trivial, trivial, trivial⟩

theorem a62876 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1571.g62876 ⟨trivial, trivial, trivial⟩

theorem a62877 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62877 ⟨trivial, a62876, trivial⟩

theorem a62878 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1571.g62878 ⟨trivial, a62877, trivial⟩

theorem a62879 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1571.g62879 ⟨trivial, a62878, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
