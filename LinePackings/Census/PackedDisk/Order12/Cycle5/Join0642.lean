module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2568
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2569
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2570
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2571
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0641

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a102720 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2568.g102720 ⟨trivial, trivial, a102719, trivial, trivial, trivial, trivial, trivial⟩

theorem a102721 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2568.g102721 ⟨a102720, a102718, a102713, a102709, trivial⟩

theorem a102722 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102722 ⟨trivial, a102721, trivial⟩

theorem a102723 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2568.g102723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102724 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2568.g102724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102725 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102725 ⟨trivial, a102724, trivial⟩

theorem a102726 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2568.g102726 ⟨trivial, a102725, trivial, trivial, trivial, trivial, trivial, a102723, trivial⟩

theorem a102727 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2568.g102727 ⟨a102726, a102722, a102706, trivial, a102705, trivial⟩

theorem a102728 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2568.g102728 ⟨a102727, trivial⟩

theorem a102729 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2568.g102729 ⟨a102728, a102688, trivial⟩

theorem a102730 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2568.g102730 ⟨trivial, trivial, trivial, trivial⟩

theorem a102731 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2568.g102731 ⟨trivial, trivial, a102730, trivial⟩

theorem a102732 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2568.g102732 ⟨a102731, trivial⟩

theorem a102733 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2568.g102733 ⟨trivial, trivial, trivial, trivial⟩

theorem a102734 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102734 ⟨trivial, a102733, trivial⟩

theorem a102735 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102735 ⟨trivial, a102734, trivial⟩

theorem a102736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2568.g102736 ⟨trivial, trivial, a102735, trivial⟩

theorem a102737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2568.g102737 ⟨trivial, trivial, trivial, trivial⟩

theorem a102738 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102738 ⟨trivial, a102737, trivial⟩

theorem a102739 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102739 ⟨trivial, a102738, trivial⟩

theorem a102740 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102740 ⟨trivial, a102739, trivial⟩

theorem a102741 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2568.g102741 ⟨trivial, a102740, a102736, trivial⟩

theorem a102742 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2568.g102742 ⟨trivial, trivial, trivial⟩

theorem a102743 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102743 ⟨trivial, a102742, trivial⟩

theorem a102744 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102744 ⟨trivial, a102743, trivial⟩

theorem a102745 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2568.g102745 ⟨a102744, trivial⟩

theorem a102746 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2568.g102746 ⟨trivial, trivial, trivial⟩

theorem a102747 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102747 ⟨trivial, a102746, trivial⟩

theorem a102748 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2568.g102748 ⟨trivial, trivial, trivial⟩

theorem a102749 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102749 ⟨trivial, a102748, trivial⟩

theorem a102750 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102750 ⟨trivial, a102749, trivial⟩

theorem a102751 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2568.g102751 ⟨trivial, a102750, a102747, trivial⟩

theorem a102752 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2568.g102752 ⟨a102751, a102745, trivial⟩

theorem a102753 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2568.g102753 ⟨trivial, trivial, trivial, trivial⟩

theorem a102754 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2568.g102754 ⟨trivial, trivial, a102753, trivial⟩

theorem a102755 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2568.g102755 ⟨trivial, trivial, trivial, trivial⟩

theorem a102756 : GoodAt (mkPar 12 5) tab12 [2, 2, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2568.g102756 ⟨trivial, a102755, trivial⟩

theorem a102757 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2568.g102757 ⟨trivial, a102756, a102754, trivial, trivial⟩

theorem a102758 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2568.g102758 ⟨trivial, trivial, trivial⟩

theorem a102759 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2568.g102759 ⟨trivial, trivial, a102758, trivial⟩

theorem a102760 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2569.g102760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102761 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2569.g102761 ⟨trivial, trivial, a102760, trivial⟩

theorem a102762 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2569.g102762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102763 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2569.g102763 ⟨a102762, a102761, trivial, trivial, trivial⟩

theorem a102764 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2569.g102764 ⟨trivial, a102763, trivial⟩

theorem a102765 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2569.g102765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102766 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2569.g102766 ⟨a102765, a102764, trivial⟩

theorem a102767 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2569.g102767 ⟨trivial, a102766, trivial⟩

theorem a102768 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2569.g102768 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102769 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 3 Block2569.g102769 ⟨a102768, a102767, a102759, a102757, trivial, trivial, trivial⟩

theorem a102770 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2569.g102770 ⟨a102769, a102752, a102741, a102732, trivial⟩

theorem a102771 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2569.g102771 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102772 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2569.g102772 ⟨trivial, trivial, trivial, trivial⟩

theorem a102773 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2569.g102773 ⟨trivial, trivial, a102772, trivial⟩

theorem a102774 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2569.g102774 ⟨trivial, trivial, trivial, trivial⟩

theorem a102775 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2569.g102775 ⟨trivial, a102774, trivial⟩

theorem a102776 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2569.g102776 ⟨trivial, a102775, a102773, trivial, trivial⟩

theorem a102777 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2569.g102777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102778 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2569.g102778 ⟨a102777, trivial, trivial⟩

theorem a102779 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2569.g102779 ⟨trivial, a102778, trivial⟩

theorem a102780 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2569.g102780 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102781 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2569.g102781 ⟨a102780, a102779, trivial⟩

theorem a102782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2569.g102782 ⟨trivial, trivial, trivial⟩

theorem a102783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2569.g102783 ⟨trivial, a102782, trivial, trivial⟩

theorem a102784 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2569.g102784 ⟨trivial, a102783, trivial⟩

theorem a102785 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2569.g102785 ⟨trivial, a102784, trivial⟩

theorem a102786 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2569.g102786 ⟨trivial, a102785, trivial⟩

theorem a102787 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2569.g102787 ⟨trivial, a102786, trivial, trivial⟩

theorem a102788 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2569.g102788 ⟨trivial, trivial, trivial, trivial⟩

theorem a102789 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2569.g102789 ⟨trivial, trivial, trivial, trivial⟩

theorem a102790 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2569.g102790 ⟨trivial, trivial, a102789, trivial, trivial, trivial, a102788, trivial⟩

theorem a102791 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2569.g102791 ⟨a102790, a102787, a102781, trivial⟩

theorem a102792 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2569.g102792 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102793 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2569.g102793 ⟨trivial, trivial, a102792, trivial⟩

theorem a102794 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2569.g102794 ⟨a102793, trivial, a102791, trivial⟩

theorem a102795 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2569.g102795 ⟨trivial, trivial, trivial, trivial⟩

theorem a102796 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2569.g102796 ⟨a102795, trivial⟩

theorem a102797 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2569.g102797 ⟨trivial, a102796, trivial, trivial⟩

theorem a102798 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2569.g102798 ⟨trivial, trivial, trivial, trivial⟩

theorem a102799 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2569.g102799 ⟨a102798, trivial⟩

theorem a102800 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102800 ⟨trivial, a102799, trivial⟩

theorem a102801 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2570.g102801 ⟨trivial, a102800, a102797, trivial⟩

theorem a102802 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2570.g102802 ⟨trivial, trivial, trivial⟩

theorem a102803 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2570.g102803 ⟨trivial, trivial, trivial, trivial⟩

theorem a102804 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2570.g102804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102805 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2570.g102805 ⟨trivial, trivial, trivial, a102804, trivial⟩

theorem a102806 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2570.g102806 ⟨a102805, trivial⟩

theorem a102807 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102807 ⟨trivial, a102806, trivial⟩

theorem a102808 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2570.g102808 ⟨trivial, a102807, a102803, trivial, trivial, trivial⟩

theorem a102809 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2570.g102809 ⟨a102808, a102802, a102801, trivial⟩

theorem a102810 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2570.g102810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102811 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2570.g102811 ⟨trivial, trivial, trivial, trivial⟩

theorem a102812 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2570.g102812 ⟨trivial, a102811, trivial, trivial⟩

theorem a102813 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2570.g102813 ⟨trivial, a102812, a102810, trivial, trivial⟩

theorem a102814 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2570.g102814 ⟨a102813, a102809, trivial⟩

theorem a102815 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2570.g102815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102816 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102816 ⟨trivial, a102815, trivial⟩

theorem a102817 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2570.g102817 ⟨trivial, trivial, trivial, trivial⟩

theorem a102818 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2570.g102818 ⟨trivial, trivial, a102817, trivial⟩

theorem a102819 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2570.g102819 ⟨trivial, trivial, a102818, trivial, trivial⟩

theorem a102820 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 4, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2570.g102820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102821 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 4, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102821 ⟨trivial, a102820, trivial⟩

theorem a102822 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2570.g102822 ⟨trivial, a102821, trivial, trivial, trivial, trivial⟩

theorem a102823 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102823 ⟨trivial, a102822, trivial⟩

theorem a102824 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102824 ⟨trivial, a102823, trivial⟩

theorem a102825 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2570.g102825 ⟨trivial, a102824, trivial, trivial⟩

theorem a102826 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2570.g102826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102827 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2570.g102827 ⟨a102826, a102825, a102819, trivial, trivial, a102816, trivial⟩

theorem a102828 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2570.g102828 ⟨a102827, a102814, trivial⟩

theorem a102829 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2570.g102829 ⟨trivial, trivial, trivial, trivial⟩

theorem a102830 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2570.g102830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102831 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2570.g102831 ⟨a102830, a102829, trivial⟩

theorem a102832 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2570.g102832 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102833 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2570.g102833 ⟨a102832, a102831, trivial⟩

theorem a102834 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2570.g102834 ⟨trivial, trivial, a102833, trivial⟩

theorem a102835 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2570.g102835 ⟨trivial, trivial, trivial⟩

theorem a102836 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2570.g102836 ⟨trivial, a102835, trivial, trivial⟩

theorem a102837 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102837 ⟨trivial, a102836, trivial⟩

theorem a102838 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102838 ⟨trivial, a102837, trivial⟩

theorem a102839 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2570.g102839 ⟨trivial, a102838, trivial⟩

theorem a102840 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2571.g102840 ⟨trivial, a102839, a102834, trivial, trivial⟩

theorem a102841 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2571.g102841 ⟨trivial, trivial, trivial⟩

theorem a102842 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2571.g102842 ⟨trivial, trivial, trivial, trivial⟩

theorem a102843 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2571.g102843 ⟨trivial, a102842, trivial, trivial, trivial, trivial⟩

theorem a102844 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2571.g102844 ⟨a102843, a102841, trivial, trivial⟩

theorem a102845 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2571.g102845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102846 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2571.g102846 ⟨trivial, a102845, trivial⟩

theorem a102847 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2571.g102847 ⟨trivial, a102846, trivial, trivial⟩

theorem a102848 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2571.g102848 ⟨trivial, a102847, trivial, trivial, trivial, trivial, trivial⟩

theorem a102849 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2571.g102849 ⟨a102848, a102844, trivial⟩

theorem a102850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2571.g102850 ⟨trivial, trivial, trivial, trivial⟩

theorem a102851 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2571.g102851 ⟨trivial, trivial, trivial, trivial⟩

theorem a102852 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2571.g102852 ⟨trivial, a102851, trivial⟩

theorem a102853 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2571.g102853 ⟨trivial, a102852, trivial, trivial⟩

theorem a102854 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block2571.g102854 ⟨trivial, trivial, a102853, trivial, trivial, a102850, trivial⟩

theorem a102855 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2571.g102855 ⟨a102854, a102849, trivial⟩

theorem a102856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2571.g102856 ⟨trivial, trivial, trivial, trivial⟩

theorem a102857 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2571.g102857 ⟨trivial, trivial, a102856, trivial⟩

theorem a102858 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2571.g102858 ⟨trivial, trivial, trivial, trivial⟩

theorem a102859 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2571.g102859 ⟨trivial, trivial, trivial, trivial⟩

theorem a102860 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2571.g102860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102861 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2571.g102861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a102860, trivial⟩

theorem a102862 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2571.g102862 ⟨a102861, a102859, trivial, a102858, trivial⟩

theorem a102863 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2571.g102863 ⟨trivial, a102862, trivial⟩

theorem a102864 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2571.g102864 ⟨trivial, trivial, trivial, trivial⟩

theorem a102865 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2571.g102865 ⟨a102864, a102863, trivial⟩

theorem a102866 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2571.g102866 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102867 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2571.g102867 ⟨trivial, a102866, trivial⟩

theorem a102868 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2571.g102868 ⟨trivial, a102867, trivial, trivial⟩

theorem a102869 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2571.g102869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102870 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2571.g102870 ⟨trivial, a102869, trivial⟩

theorem a102871 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2571.g102871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102872 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block2571.g102872 ⟨a102871, a102870, a102868, trivial, trivial, trivial, trivial⟩

theorem a102873 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2571.g102873 ⟨a102872, a102865, a102857, trivial, trivial⟩

theorem a102874 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2571.g102874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102875 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 1, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2571.g102875 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102876 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 1, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2571.g102876 ⟨trivial, a102875, trivial⟩

theorem a102877 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2571.g102877 ⟨trivial, a102876, trivial, trivial, trivial, trivial⟩

theorem a102878 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2571.g102878 ⟨trivial, a102877, trivial⟩

theorem a102879 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2571.g102879 ⟨trivial, a102878, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
