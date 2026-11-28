module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0168
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0169
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0170
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0171
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0041

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a6720 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0168.g6720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6721 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0168.g6721 ⟨a6720, trivial, a6719, trivial⟩

theorem a6722 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0168.g6722 ⟨trivial, trivial, trivial⟩

theorem a6723 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6723 ⟨trivial, a6722, trivial⟩

theorem a6724 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0168.g6724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6725 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0168.g6725 ⟨trivial, trivial, trivial, trivial, trivial, a6724, trivial⟩

theorem a6726 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0168.g6726 ⟨a6725, a6723, trivial, trivial, trivial, a6721, trivial⟩

theorem a6727 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0168.g6727 ⟨a6726, a6718, trivial, trivial⟩

theorem a6728 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0168.g6728 ⟨trivial, trivial, trivial⟩

theorem a6729 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0168.g6729 ⟨trivial, trivial, trivial⟩

theorem a6730 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0168.g6730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6731 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0168.g6731 ⟨a6730, trivial, a6729, trivial⟩

theorem a6732 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0168.g6732 ⟨trivial, trivial, trivial⟩

theorem a6733 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6733 ⟨trivial, a6732, trivial⟩

theorem a6734 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0168.g6734 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6735 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0168.g6735 ⟨trivial, trivial, trivial, trivial, trivial, a6734, trivial⟩

theorem a6736 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0168.g6736 ⟨a6735, a6733, trivial, trivial, trivial, a6731, trivial⟩

theorem a6737 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0168.g6737 ⟨a6736, a6728, trivial, trivial⟩

theorem a6738 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6738 ⟨trivial, a6737, trivial⟩

theorem a6739 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0168.g6739 ⟨trivial, trivial, trivial, trivial⟩

theorem a6740 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0168.g6740 ⟨a6739, a6738, a6727, trivial⟩

theorem a6741 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0168.g6741 ⟨trivial, trivial, trivial, trivial⟩

theorem a6742 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0168.g6742 ⟨trivial, trivial, trivial, trivial⟩

theorem a6743 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0168.g6743 ⟨trivial, trivial, a6742, a6741, trivial⟩

theorem a6744 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0168.g6744 ⟨a6743, a6740, trivial⟩

theorem a6745 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0168.g6745 ⟨trivial, trivial, trivial, trivial⟩

theorem a6746 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6746 ⟨trivial, a6745, trivial⟩

theorem a6747 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0168.g6747 ⟨a6746, trivial⟩

theorem a6748 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0168.g6748 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6749 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6749 ⟨trivial, a6748, trivial⟩

theorem a6750 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6750 ⟨trivial, a6749, trivial⟩

theorem a6751 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6751 ⟨trivial, a6750, trivial⟩

theorem a6752 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0168.g6752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6753 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0168.g6753 ⟨a6752, trivial, trivial, a6751, trivial⟩

theorem a6754 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0168.g6754 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6755 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0168.g6755 ⟨a6754, a6753, trivial⟩

theorem a6756 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0168.g6756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6757 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0168.g6757 ⟨trivial, trivial, trivial, a6756, trivial⟩

theorem a6758 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0168.g6758 ⟨trivial, a6757, trivial⟩

theorem a6759 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0168.g6759 ⟨trivial, trivial, a6758, trivial⟩

theorem a6760 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0169.g6760 ⟨trivial, trivial, trivial⟩

theorem a6761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6761 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6762 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6762 ⟨trivial, a6761, trivial⟩

theorem a6763 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0169.g6763 ⟨trivial, trivial, a6762, trivial⟩

theorem a6764 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6764 ⟨trivial, a6763, trivial⟩

theorem a6765 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0169.g6765 ⟨trivial, trivial, trivial, trivial⟩

theorem a6766 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0169.g6766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6765, trivial⟩

theorem a6767 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 118 Block0169.g6767 ⟨a6766, a6764, trivial, trivial, trivial, a6760, trivial, trivial, a6759, trivial⟩

theorem a6768 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0169.g6768 ⟨a6767, trivial, a6755, trivial, trivial⟩

theorem a6769 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0169.g6769 ⟨trivial, trivial, trivial⟩

theorem a6770 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6770 ⟨trivial, a6769, trivial⟩

theorem a6771 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0169.g6771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6772 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0169.g6772 ⟨a6771, a6770, trivial, trivial, trivial⟩

theorem a6773 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0169.g6773 ⟨trivial, trivial, trivial⟩

theorem a6774 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6774 ⟨trivial, a6773, trivial⟩

theorem a6775 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0169.g6775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6776 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0169.g6776 ⟨a6775, a6774, trivial, trivial, trivial⟩

theorem a6777 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6777 ⟨trivial, a6776, trivial⟩

theorem a6778 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0169.g6778 ⟨trivial, a6777, a6772, trivial⟩

theorem a6779 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6779 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6780 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0169.g6780 ⟨a6779, a6778, trivial⟩

theorem a6781 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0169.g6781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6782 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0169.g6782 ⟨a6781, trivial, trivial, trivial⟩

theorem a6783 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0169.g6783 ⟨trivial, trivial, trivial, trivial⟩

theorem a6784 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0169.g6784 ⟨trivial, trivial, trivial, trivial⟩

theorem a6785 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0169.g6785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6784, trivial⟩

theorem a6786 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0169.g6786 ⟨a6785, a6783, trivial, trivial⟩

theorem a6787 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6787 ⟨trivial, a6786, trivial⟩

theorem a6788 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0169.g6788 ⟨trivial, a6787, a6782, trivial⟩

theorem a6789 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0169.g6789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6790 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6790 ⟨trivial, a6789, trivial⟩

theorem a6791 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0169.g6791 ⟨trivial, trivial, trivial, trivial⟩

theorem a6792 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6792 ⟨trivial, a6791, trivial⟩

theorem a6793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6793 ⟨trivial, a6792, trivial⟩

theorem a6794 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6794 ⟨trivial, a6793, trivial⟩

theorem a6795 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0169.g6795 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6796 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0169.g6796 ⟨trivial, trivial, trivial, a6795, trivial⟩

theorem a6797 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0169.g6797 ⟨trivial, a6796, trivial⟩

theorem a6798 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0169.g6798 ⟨trivial, trivial, a6797, trivial⟩

theorem a6799 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0169.g6799 ⟨trivial, trivial, trivial, trivial⟩

theorem a6800 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6800 ⟨trivial, a6799, trivial⟩

theorem a6801 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0170.g6801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6802 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0170.g6802 ⟨a6801, a6800, trivial, trivial, trivial, trivial, trivial, a6798, trivial⟩

theorem a6803 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0170.g6803 ⟨a6802, a6794, a6790, trivial, trivial⟩

theorem a6804 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6804 ⟨trivial, a6803, trivial⟩

theorem a6805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0170.g6805 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6806 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0170.g6806 ⟨trivial, trivial, a6805, trivial⟩

theorem a6807 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0170.g6807 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6808 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6808 ⟨trivial, a6807, trivial⟩

theorem a6809 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0170.g6809 ⟨trivial, trivial, a6808, trivial⟩

theorem a6810 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6810 ⟨trivial, a6809, trivial⟩

theorem a6811 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0170.g6811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6812 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0170.g6812 ⟨a6811, a6810, trivial, a6806, trivial, trivial⟩

theorem a6813 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0170.g6813 ⟨trivial, trivial, trivial, trivial⟩

theorem a6814 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6814 ⟨trivial, a6813, trivial⟩

theorem a6815 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0170.g6815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6816 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6816 ⟨trivial, a6815, trivial⟩

theorem a6817 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0170.g6817 ⟨trivial, a6816, trivial, trivial⟩

theorem a6818 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0170.g6818 ⟨trivial, trivial, trivial, trivial⟩

theorem a6819 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6819 ⟨trivial, a6818, trivial⟩

theorem a6820 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0170.g6820 ⟨trivial, a6819, trivial, trivial, trivial, trivial⟩

theorem a6821 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6821 ⟨trivial, a6820, trivial⟩

theorem a6822 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0170.g6822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6823 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 30 Block0170.g6823 ⟨a6822, a6821, a6817, a6814, trivial, trivial, trivial, trivial, a6812, trivial⟩

theorem a6824 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0170.g6824 ⟨a6823, a6804, a6788, a6780, trivial, trivial, trivial, a6768, trivial⟩

theorem a6825 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0170.g6825 ⟨a6824, a6747, a6744, trivial, trivial⟩

theorem a6826 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0170.g6826 ⟨trivial, trivial, trivial⟩

theorem a6827 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0170.g6827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6828 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0170.g6828 ⟨a6827, trivial, a6826, trivial, trivial⟩

theorem a6829 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6829 ⟨trivial, a6828, trivial⟩

theorem a6830 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0170.g6830 ⟨a6829, a6825, trivial⟩

theorem a6831 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0170.g6831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6832 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0170.g6832 ⟨trivial, trivial, a6831, trivial, trivial⟩

theorem a6833 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6833 ⟨trivial, a6832, trivial⟩

theorem a6834 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0170.g6834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6835 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0170.g6835 ⟨a6834, trivial, trivial, trivial⟩

theorem a6836 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0170.g6836 ⟨trivial, trivial, trivial, trivial⟩

theorem a6837 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0170.g6837 ⟨trivial, a6836, trivial⟩

theorem a6838 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0170.g6838 ⟨trivial, a6837, trivial, a6835, trivial⟩

theorem a6839 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0170.g6839 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6840 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6840 ⟨trivial, a6839, trivial⟩

theorem a6841 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0171.g6841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6842 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0171.g6842 ⟨a6841, trivial, a6840, trivial, trivial⟩

theorem a6843 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6843 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6844 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6844 ⟨trivial, a6843, trivial⟩

theorem a6845 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6846 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6846 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6847 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6847 ⟨trivial, a6846, trivial⟩

theorem a6848 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0171.g6848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6849 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0171.g6849 ⟨a6848, a6847, a6845, trivial, a6844, trivial, trivial, trivial, a6842, trivial⟩

theorem a6850 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0171.g6850 ⟨a6849, trivial, a6838, a6833, trivial, trivial⟩

theorem a6851 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0171.g6851 ⟨trivial, trivial, trivial⟩

theorem a6852 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6852 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6853 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0171.g6853 ⟨trivial, trivial, a6852, trivial⟩

theorem a6854 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0171.g6854 ⟨trivial, trivial, trivial, trivial⟩

theorem a6855 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0171.g6855 ⟨trivial, trivial, a6854, trivial⟩

theorem a6856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6856 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6857 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6857 ⟨trivial, a6856, trivial⟩

theorem a6858 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6859 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6859 ⟨trivial, a6858, trivial⟩

theorem a6860 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0171.g6860 ⟨trivial, trivial, a6859, trivial⟩

theorem a6861 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0171.g6861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6862 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 126 Block0171.g6862 ⟨a6861, trivial, trivial, trivial, trivial, trivial, trivial, a6860, trivial⟩

theorem a6863 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0171.g6863 ⟨a6862, trivial, a6857, trivial, trivial⟩

theorem a6864 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6864 ⟨trivial, a6863, trivial⟩

theorem a6865 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0171.g6865 ⟨trivial, trivial, trivial⟩

theorem a6866 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0171.g6866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6867 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 13 Block0171.g6867 ⟨a6866, trivial, trivial, a6865, trivial, trivial⟩

theorem a6868 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0171.g6868 ⟨trivial, trivial, trivial, trivial⟩

theorem a6869 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0171.g6869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6870 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6870 ⟨trivial, a6869, trivial⟩

theorem a6871 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0171.g6871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6872 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 110 Block0171.g6872 ⟨a6871, a6870, trivial, trivial, a6868, trivial, trivial, trivial, a6867, trivial⟩

theorem a6873 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0171.g6873 ⟨a6872, a6864, a6855, a6853, trivial, trivial⟩

theorem a6874 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6874 ⟨trivial, a6873, trivial⟩

theorem a6875 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0171.g6875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6876 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6876 ⟨trivial, a6875, trivial⟩

theorem a6877 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 47 Block0171.g6877 ⟨trivial, a6876, trivial, trivial, trivial, trivial, trivial⟩

theorem a6878 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0171.g6878 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6879 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0171.g6879 ⟨trivial, a6878, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
