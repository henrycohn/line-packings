module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0168
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0169
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0170
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0171
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0041

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a6720 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6720 ⟨trivial, a6719, trivial⟩

theorem a6721 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0168.g6721 ⟨trivial, trivial, trivial, trivial⟩

theorem a6722 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0168.g6722 ⟨a6721, trivial⟩

theorem a6723 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0168.g6723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6724 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0168.g6724 ⟨a6723, a6722, a6720, trivial, a6717, trivial⟩

theorem a6725 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0168.g6725 ⟨a6724, a6715, a6709, trivial, trivial⟩

theorem a6726 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0168.g6726 ⟨a6725, trivial, trivial⟩

theorem a6727 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0168.g6727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6728 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0168.g6728 ⟨a6727, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6729 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0168.g6729 ⟨a6728, trivial, trivial⟩

theorem a6730 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0168.g6730 ⟨trivial, trivial, trivial, trivial⟩

theorem a6731 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0168.g6731 ⟨trivial, trivial, trivial, trivial⟩

theorem a6732 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6732 ⟨trivial, a6731, trivial⟩

theorem a6733 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6733 ⟨trivial, a6732, trivial⟩

theorem a6734 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0168.g6734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6735 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0168.g6735 ⟨a6734, trivial⟩

theorem a6736 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0168.g6736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6737 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0168.g6737 ⟨a6736, a6735, a6733, trivial, trivial, a6730, trivial⟩

theorem a6738 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0168.g6738 ⟨a6737, trivial, a6729, trivial⟩

theorem a6739 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0168.g6739 ⟨a6738, a6726, trivial⟩

theorem a6740 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0168.g6740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6741 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0168.g6741 ⟨a6740, trivial, trivial⟩

theorem a6742 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6742 ⟨trivial, a6741, trivial⟩

theorem a6743 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6743 ⟨trivial, a6742, trivial⟩

theorem a6744 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0168.g6744 ⟨a6743, trivial⟩

theorem a6745 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0168.g6745 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6746 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0168.g6746 ⟨a6745, trivial, trivial⟩

theorem a6747 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6747 ⟨trivial, a6746, trivial⟩

theorem a6748 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0168.g6748 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6749 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0168.g6749 ⟨a6748, trivial, trivial⟩

theorem a6750 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6750 ⟨trivial, a6749, trivial⟩

theorem a6751 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6751 ⟨trivial, a6750, trivial⟩

theorem a6752 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0168.g6752 ⟨trivial, a6751, a6747, trivial⟩

theorem a6753 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0168.g6753 ⟨a6752, a6744, a6739, trivial⟩

theorem a6754 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0168.g6754 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6755 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0168.g6755 ⟨a6754, trivial, trivial⟩

theorem a6756 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0168.g6756 ⟨a6755, trivial, trivial⟩

theorem a6757 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0168.g6757 ⟨trivial, trivial, trivial⟩

theorem a6758 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6758 ⟨trivial, a6757, trivial⟩

theorem a6759 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0168.g6759 ⟨trivial, trivial, trivial, trivial⟩

theorem a6760 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6760 ⟨trivial, a6759, trivial⟩

theorem a6761 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6761 ⟨trivial, a6760, trivial⟩

theorem a6762 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6763 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0169.g6763 ⟨a6762, trivial, trivial⟩

theorem a6764 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6764 ⟨trivial, a6763, trivial⟩

theorem a6765 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6766 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0169.g6766 ⟨trivial, trivial, a6765, trivial⟩

theorem a6767 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0169.g6767 ⟨trivial, trivial, trivial, trivial⟩

theorem a6768 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6768 ⟨trivial, a6767, trivial⟩

theorem a6769 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6769 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6770 : GoodAt (mkPar 11 4) tab11 [4, 3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0169.g6770 ⟨trivial, trivial, trivial, trivial, a6769, trivial⟩

theorem a6771 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0169.g6771 ⟨a6770, a6768, trivial, trivial, a6766, trivial⟩

theorem a6772 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0169.g6772 ⟨a6771, a6764, a6761, trivial, trivial⟩

theorem a6773 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0169.g6773 ⟨a6772, a6758, a6756, trivial⟩

theorem a6774 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6774 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6775 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0169.g6775 ⟨a6774, trivial, trivial⟩

theorem a6776 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0169.g6776 ⟨trivial, trivial, trivial, trivial⟩

theorem a6777 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0169.g6777 ⟨a6776, a6775, trivial⟩

theorem a6778 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6779 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0169.g6779 ⟨a6778, trivial, trivial⟩

theorem a6780 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6780 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6781 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6781 ⟨trivial, a6780, trivial⟩

theorem a6782 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6783 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0169.g6783 ⟨trivial, trivial, a6782, trivial⟩

theorem a6784 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6784 ⟨trivial, a6783, trivial⟩

theorem a6785 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6785 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6786 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6786 ⟨trivial, a6785, trivial⟩

theorem a6787 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0169.g6787 ⟨trivial, a6786, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6788 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0169.g6788 ⟨a6787, a6784, trivial, trivial, trivial, a6781, trivial⟩

theorem a6789 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0169.g6789 ⟨a6788, a6779, a6777, trivial⟩

theorem a6790 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0169.g6790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6791 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0169.g6791 ⟨a6790, trivial, trivial, trivial, trivial⟩

theorem a6792 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6792 ⟨trivial, a6791, trivial⟩

theorem a6793 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6793 ⟨trivial, a6792, trivial⟩

theorem a6794 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0169.g6794 ⟨trivial, trivial, trivial⟩

theorem a6795 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0169.g6795 ⟨trivial, trivial, trivial, trivial⟩

theorem a6796 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6796 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6797 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6797 ⟨trivial, a6796, trivial⟩

theorem a6798 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6798 ⟨trivial, a6797, trivial⟩

theorem a6799 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0169.g6799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6800 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0170.g6800 ⟨a6799, a6798, a6795, a6794, trivial⟩

theorem a6801 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0170.g6801 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6802 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6802 ⟨trivial, a6801, trivial⟩

theorem a6803 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6803 ⟨trivial, a6802, trivial⟩

theorem a6804 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0170.g6804 ⟨trivial, trivial, trivial⟩

theorem a6805 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6805 ⟨trivial, a6804, trivial⟩

theorem a6806 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0170.g6806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6807 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0170.g6807 ⟨a6806, a6805, trivial, trivial, trivial, trivial⟩

theorem a6808 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6808 ⟨trivial, a6807, trivial⟩

theorem a6809 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0170.g6809 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6810 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0170.g6810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6811 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6811 ⟨trivial, a6810, trivial⟩

theorem a6812 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0170.g6812 ⟨trivial, a6811, trivial, trivial, trivial, a6809, trivial⟩

theorem a6813 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0170.g6813 ⟨a6812, a6808, a6803, trivial, trivial, a6800, trivial⟩

theorem a6814 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0170.g6814 ⟨a6813, a6793, trivial, a6789, trivial⟩

theorem a6815 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0170.g6815 ⟨a6814, a6773, trivial⟩

theorem a6816 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0170.g6816 ⟨trivial, trivial, trivial, trivial⟩

theorem a6817 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0170.g6817 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6818 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0170.g6818 ⟨a6817, a6816, trivial⟩

theorem a6819 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6819 ⟨trivial, a6818, trivial⟩

theorem a6820 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0170.g6820 ⟨a6819, a6815, trivial⟩

theorem a6821 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0170.g6821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6822 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0170.g6822 ⟨a6821, trivial, trivial⟩

theorem a6823 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0170.g6823 ⟨trivial, trivial, trivial, trivial⟩

theorem a6824 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0170.g6824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6825 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0170.g6825 ⟨a6824, trivial, trivial, trivial, trivial⟩

theorem a6826 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0170.g6826 ⟨a6825, a6823, trivial⟩

theorem a6827 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6827 ⟨trivial, a6826, trivial⟩

theorem a6828 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0170.g6828 ⟨trivial, trivial, trivial, trivial⟩

theorem a6829 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0170.g6829 ⟨a6828, a6827, a6822, trivial⟩

theorem a6830 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0170.g6830 ⟨a6829, a6820, trivial⟩

theorem a6831 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0170.g6831 ⟨trivial, trivial, trivial⟩

theorem a6832 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6832 ⟨trivial, a6831, trivial⟩

theorem a6833 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0170.g6833 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6834 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0170.g6834 ⟨a6833, a6832, trivial, trivial⟩

theorem a6835 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0170.g6835 ⟨trivial, trivial, trivial, trivial⟩

theorem a6836 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0170.g6836 ⟨a6835, trivial, a6834, trivial⟩

theorem a6837 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0170.g6837 ⟨trivial, trivial, trivial⟩

theorem a6838 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6838 ⟨trivial, a6837, trivial⟩

theorem a6839 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0170.g6839 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6840 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0171.g6840 ⟨a6839, a6838, trivial, trivial⟩

theorem a6841 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6841 ⟨trivial, a6840, trivial⟩

theorem a6842 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0171.g6842 ⟨trivial, trivial, trivial, trivial⟩

theorem a6843 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0171.g6843 ⟨trivial, trivial, a6842, trivial, trivial⟩

theorem a6844 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0171.g6844 ⟨a6843, a6841, a6836, trivial⟩

theorem a6845 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0171.g6845 ⟨trivial, trivial, trivial, trivial⟩

theorem a6846 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6846 ⟨trivial, a6845, trivial⟩

theorem a6847 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0171.g6847 ⟨trivial, trivial, trivial, trivial⟩

theorem a6848 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0171.g6848 ⟨a6847, a6846, trivial⟩

theorem a6849 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6850 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6850 ⟨trivial, a6849, trivial⟩

theorem a6851 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6851 ⟨trivial, a6850, trivial⟩

theorem a6852 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0171.g6852 ⟨trivial, trivial, trivial, trivial⟩

theorem a6853 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6853 ⟨trivial, a6852, trivial⟩

theorem a6854 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0171.g6854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6855 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0171.g6855 ⟨a6854, a6853, trivial, trivial, a6851, trivial⟩

theorem a6856 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0171.g6856 ⟨a6855, a6848, trivial⟩

theorem a6857 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6857 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6858 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0171.g6858 ⟨a6857, trivial, trivial, trivial⟩

theorem a6859 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6860 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0171.g6860 ⟨a6859, trivial, a6858, trivial⟩

theorem a6861 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6862 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0171.g6862 ⟨a6861, trivial, trivial, trivial⟩

theorem a6863 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6864 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6864 ⟨trivial, a6863, trivial⟩

theorem a6865 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6866 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0171.g6866 ⟨trivial, trivial, trivial, trivial, trivial, a6865, trivial⟩

theorem a6867 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0171.g6867 ⟨a6866, a6864, trivial, trivial, trivial, trivial⟩

theorem a6868 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0171.g6868 ⟨a6867, a6862, a6860, trivial⟩

theorem a6869 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6870 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0171.g6870 ⟨a6869, trivial, trivial, trivial⟩

theorem a6871 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0171.g6871 ⟨trivial, trivial, trivial, trivial⟩

theorem a6872 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0171.g6872 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6873 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0171.g6873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6874 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0171.g6874 ⟨a6873, trivial, a6872, trivial⟩

theorem a6875 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6876 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6876 ⟨trivial, a6875, trivial⟩

theorem a6877 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6878 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0171.g6878 ⟨trivial, trivial, trivial, trivial, trivial, a6877, trivial⟩

theorem a6879 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0171.g6879 ⟨a6878, a6876, trivial, trivial, trivial, a6874, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
