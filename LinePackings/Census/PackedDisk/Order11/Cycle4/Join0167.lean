module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0668
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0669
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0670
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0671
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0165
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0166

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a26720 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0668.g26720 ⟨trivial, a26719, trivial, trivial, trivial⟩

theorem a26721 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26721 ⟨trivial, a26720, trivial⟩

theorem a26722 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0668.g26722 ⟨a26721, a26717, trivial⟩

theorem a26723 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26723 ⟨trivial, trivial, trivial, trivial⟩

theorem a26724 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0668.g26724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26725 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0668.g26725 ⟨a26724, trivial, trivial, trivial⟩

theorem a26726 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26726 ⟨trivial, a26725, trivial⟩

theorem a26727 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26727 ⟨trivial, a26726, trivial⟩

theorem a26728 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26728 ⟨trivial, trivial, trivial, trivial⟩

theorem a26729 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0668.g26729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26730 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26730 ⟨trivial, a26729, trivial⟩

theorem a26731 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26731 ⟨trivial, a26730, trivial⟩

theorem a26732 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0668.g26732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a26731, trivial⟩

theorem a26733 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0668.g26733 ⟨a26732, a26728, a26727, trivial⟩

theorem a26734 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26734 ⟨trivial, a26733, trivial⟩

theorem a26735 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26735 ⟨trivial, trivial, trivial, trivial⟩

theorem a26736 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0668.g26736 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26737 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26737 ⟨trivial, a26736, trivial⟩

theorem a26738 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0668.g26738 ⟨trivial, a26737, trivial, trivial, trivial, trivial, trivial, a26735, trivial⟩

theorem a26739 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0668.g26739 ⟨a26738, a26734, a26723, trivial, trivial⟩

theorem a26740 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26740 ⟨trivial, trivial, trivial, trivial⟩

theorem a26741 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26741 ⟨trivial, trivial, trivial, trivial⟩

theorem a26742 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26742 ⟨trivial, trivial, trivial, trivial⟩

theorem a26743 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0668.g26743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26744 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0668.g26744 ⟨a26743, a26742, trivial, a26741, trivial⟩

theorem a26745 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26745 ⟨trivial, a26744, trivial⟩

theorem a26746 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0668.g26746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26747 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0668.g26747 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26748 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26748 ⟨trivial, a26747, trivial⟩

theorem a26749 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0668.g26749 ⟨trivial, a26748, trivial, trivial, trivial, trivial, a26746, trivial⟩

theorem a26750 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0668.g26750 ⟨a26749, a26745, a26740, trivial, trivial, trivial⟩

theorem a26751 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26751 ⟨trivial, a26750, trivial⟩

theorem a26752 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26752 ⟨trivial, a26751, trivial⟩

theorem a26753 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26753 ⟨trivial, trivial, trivial, trivial⟩

theorem a26754 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0668.g26754 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26755 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0668.g26755 ⟨trivial, a26754, trivial⟩

theorem a26756 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0668.g26756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26757 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0668.g26757 ⟨a26756, trivial, a26755, trivial⟩

theorem a26758 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26758 ⟨trivial, trivial, trivial, trivial⟩

theorem a26759 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0668.g26759 ⟨trivial, trivial, trivial, trivial⟩

theorem a26760 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0669.g26760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a26759, trivial⟩

theorem a26761 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0669.g26761 ⟨a26760, a26758, a26757, trivial⟩

theorem a26762 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26762 ⟨trivial, a26761, trivial⟩

theorem a26763 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0669.g26763 ⟨trivial, trivial, trivial, trivial⟩

theorem a26764 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0669.g26764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26765 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26765 ⟨trivial, a26764, trivial⟩

theorem a26766 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0669.g26766 ⟨trivial, a26765, trivial, trivial, trivial, trivial, trivial, a26763, trivial⟩

theorem a26767 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0669.g26767 ⟨a26766, a26762, a26753, trivial, trivial, trivial⟩

theorem a26768 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26768 ⟨trivial, a26767, trivial⟩

theorem a26769 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0669.g26769 ⟨trivial, trivial, trivial, trivial⟩

theorem a26770 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0669.g26770 ⟨trivial, trivial, trivial, a26769, trivial⟩

theorem a26771 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26771 ⟨trivial, a26770, trivial⟩

theorem a26772 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0669.g26772 ⟨trivial, a26771, trivial, trivial, trivial, trivial⟩

theorem a26773 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0669.g26773 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26774 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26774 ⟨trivial, a26773, trivial⟩

theorem a26775 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0669.g26775 ⟨trivial, a26774, trivial, trivial, trivial, trivial, trivial⟩

theorem a26776 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0669.g26776 ⟨a26775, trivial⟩

theorem a26777 : GoodAt (mkPar 11 4) tab11 [3, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26777 ⟨trivial, a26776, trivial⟩

theorem a26778 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0669.g26778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26779 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26779 ⟨trivial, a26778, trivial⟩

theorem a26780 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0669.g26780 ⟨trivial, a26779, trivial, trivial, trivial, trivial, trivial⟩

theorem a26781 : GoodAt (mkPar 11 4) tab11 [4, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26781 ⟨trivial, a26780, trivial⟩

theorem a26782 : GoodAt (mkPar 11 4) tab11 [5, 5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0669.g26782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26783 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0669.g26783 ⟨a26782, a26781, a26777, trivial, trivial, a26772, trivial⟩

theorem a26784 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0669.g26784 ⟨a26783, a26768, a26752, trivial, trivial, a26739, trivial⟩

theorem a26785 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0669.g26785 ⟨a26784, a26722, a26674, trivial, trivial, a26641, trivial⟩

theorem a26786 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0669.g26786 ⟨a26785, trivial, a26582, trivial⟩

theorem a26787 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0669.g26787 ⟨a26786, a26478, trivial⟩

theorem a26788 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0669.g26788 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26789 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0669.g26789 ⟨a26788, trivial, trivial, trivial⟩

theorem a26790 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26790 ⟨trivial, a26789, trivial⟩

theorem a26791 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0669.g26791 ⟨trivial, a26790, trivial⟩

theorem a26792 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0669.g26792 ⟨trivial, trivial, trivial, trivial⟩

theorem a26793 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0669.g26793 ⟨a26792, trivial, trivial⟩

theorem a26794 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0669.g26794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26795 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0669.g26795 ⟨a26794, trivial, trivial, trivial, trivial⟩

theorem a26796 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0669.g26796 ⟨a26795, a26793, trivial⟩

theorem a26797 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0669.g26797 ⟨a26796, trivial⟩

theorem a26798 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0669.g26798 ⟨trivial, trivial, trivial⟩

theorem a26799 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0669.g26799 ⟨trivial, trivial, a26798, trivial⟩

theorem a26800 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0670.g26800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26801 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0670.g26801 ⟨trivial, a26800, trivial⟩

theorem a26802 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0670.g26802 ⟨trivial, a26801, trivial⟩

theorem a26803 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0670.g26803 ⟨trivial, trivial, trivial, trivial⟩

theorem a26804 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0670.g26804 ⟨a26803, trivial⟩

theorem a26805 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0670.g26805 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26806 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0670.g26806 ⟨a26805, a26804, a26802, trivial, a26799, trivial⟩

theorem a26807 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0670.g26807 ⟨a26806, a26797, a26791, trivial, trivial⟩

theorem a26808 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0670.g26808 ⟨a26807, trivial, trivial⟩

theorem a26809 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0670.g26809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26810 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0670.g26810 ⟨a26809, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26811 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0670.g26811 ⟨a26810, trivial, trivial⟩

theorem a26812 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0670.g26812 ⟨trivial, trivial, trivial, trivial⟩

theorem a26813 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0670.g26813 ⟨trivial, trivial, trivial, trivial⟩

theorem a26814 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0670.g26814 ⟨trivial, a26813, trivial⟩

theorem a26815 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0670.g26815 ⟨trivial, a26814, trivial⟩

theorem a26816 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0670.g26816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26817 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0670.g26817 ⟨a26816, trivial⟩

theorem a26818 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0670.g26818 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26819 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0670.g26819 ⟨a26818, a26817, a26815, trivial, trivial, a26812, trivial⟩

theorem a26820 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0670.g26820 ⟨a26819, trivial, a26811, trivial⟩

theorem a26821 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0670.g26821 ⟨a26820, a26808, trivial⟩

theorem a26822 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0670.g26822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26823 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0670.g26823 ⟨a26822, trivial, trivial⟩

theorem a26824 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0670.g26824 ⟨trivial, a26823, trivial⟩

theorem a26825 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0670.g26825 ⟨trivial, a26824, trivial⟩

theorem a26826 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0670.g26826 ⟨a26825, a26821, trivial⟩

theorem a26827 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0670.g26827 ⟨a26826, a26787, trivial⟩

theorem a26828 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0670.g26828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26829 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0670.g26829 ⟨a26828, trivial, trivial, trivial⟩

theorem a26830 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0670.g26830 ⟨trivial, trivial, trivial⟩

theorem a26831 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0670.g26831 ⟨trivial, trivial, trivial⟩

theorem a26832 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0670.g26832 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26833 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0670.g26833 ⟨a26832, a26831, a26830, trivial⟩

theorem a26834 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0670.g26834 ⟨trivial, a26833, trivial⟩

theorem a26835 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0670.g26835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26836 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0670.g26836 ⟨a26835, a26834, trivial, a26829, trivial⟩

theorem a26837 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0670.g26837 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26838 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0670.g26838 ⟨a26837, trivial, trivial⟩

theorem a26839 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0670.g26839 ⟨trivial, a26838, trivial⟩

theorem a26840 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0671.g26840 ⟨trivial, trivial, trivial, trivial⟩

theorem a26841 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0671.g26841 ⟨trivial, trivial, trivial, trivial, a26840, trivial⟩

theorem a26842 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0671.g26842 ⟨a26841, a26839, a26836, trivial⟩

theorem a26843 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0671.g26843 ⟨trivial, trivial, trivial, trivial⟩

theorem a26844 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0671.g26844 ⟨trivial, a26843, trivial⟩

theorem a26845 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0671.g26845 ⟨trivial, trivial, trivial, trivial⟩

theorem a26846 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0671.g26846 ⟨a26845, a26844, trivial⟩

theorem a26847 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0671.g26847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26848 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0671.g26848 ⟨a26847, trivial, trivial, trivial, trivial⟩

theorem a26849 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0671.g26849 ⟨a26848, a26846, trivial⟩

theorem a26850 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0671.g26850 ⟨trivial, trivial, trivial, trivial⟩

theorem a26851 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0671.g26851 ⟨a26850, trivial, trivial⟩

theorem a26852 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0671.g26852 ⟨trivial, trivial, trivial⟩

theorem a26853 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0671.g26853 ⟨trivial, trivial, trivial, trivial⟩

theorem a26854 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0671.g26854 ⟨trivial, a26853, trivial⟩

theorem a26855 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0671.g26855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26856 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0671.g26856 ⟨a26855, a26854, trivial, trivial, trivial⟩

theorem a26857 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0671.g26857 ⟨a26856, a26852, trivial⟩

theorem a26858 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0671.g26858 ⟨trivial, trivial, trivial⟩

theorem a26859 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0671.g26859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26860 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0671.g26860 ⟨a26859, trivial, trivial, a26858, trivial⟩

theorem a26861 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0671.g26861 ⟨a26860, a26857, trivial⟩

theorem a26862 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0671.g26862 ⟨trivial, a26861, trivial⟩

theorem a26863 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0671.g26863 ⟨trivial, trivial, trivial⟩

theorem a26864 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0671.g26864 ⟨trivial, trivial, trivial⟩

theorem a26865 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0671.g26865 ⟨trivial, a26864, trivial⟩

theorem a26866 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0671.g26866 ⟨trivial, a26865, trivial, a26863, trivial⟩

theorem a26867 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0671.g26867 ⟨a26866, a26862, a26851, a26849, trivial⟩

theorem a26868 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0671.g26868 ⟨trivial, trivial, trivial, trivial⟩

theorem a26869 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0671.g26869 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26870 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0671.g26870 ⟨a26869, trivial, trivial, trivial, a26868, trivial⟩

theorem a26871 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0671.g26871 ⟨a26870, trivial, trivial, trivial⟩

theorem a26872 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0671.g26872 ⟨trivial, a26871, trivial⟩

theorem a26873 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0671.g26873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26874 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0671.g26874 ⟨a26873, trivial, trivial, trivial, trivial⟩

theorem a26875 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0671.g26875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26876 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0671.g26876 ⟨a26875, trivial, trivial, trivial, trivial⟩

theorem a26877 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0671.g26877 ⟨trivial, a26876, trivial⟩

theorem a26878 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0671.g26878 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26879 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0671.g26879 ⟨a26878, a26877, trivial, trivial, a26874, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
