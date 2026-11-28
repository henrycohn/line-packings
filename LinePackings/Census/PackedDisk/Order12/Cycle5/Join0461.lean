module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1844
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1845
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1846
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1847
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0460

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a73760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1844.g73760 ⟨a73759, a73758, trivial⟩

theorem a73761 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1844.g73761 ⟨a73760, trivial⟩

theorem a73762 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1844.g73762 ⟨trivial, trivial, trivial, trivial⟩

theorem a73763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1844.g73763 ⟨trivial, a73762, trivial⟩

theorem a73764 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1844.g73764 ⟨trivial, a73763, trivial, trivial⟩

theorem a73765 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1844.g73765 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1844.g73766 ⟨a73765, a73764, trivial⟩

theorem a73767 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1844.g73767 ⟨a73766, trivial⟩

theorem a73768 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1844.g73768 ⟨trivial, a73767, a73761, trivial⟩

theorem a73769 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1844.g73769 ⟨trivial, trivial, trivial⟩

theorem a73770 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1844.g73770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1844.g73771 ⟨a73770, a73769, trivial, trivial⟩

theorem a73772 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1844.g73772 ⟨trivial, a73771, trivial⟩

theorem a73773 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1844.g73773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73774 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1844.g73774 ⟨a73773, a73772, trivial, trivial⟩

theorem a73775 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1844.g73775 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73776 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1844.g73776 ⟨a73775, a73774, trivial⟩

theorem a73777 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1844.g73777 ⟨a73776, trivial⟩

theorem a73778 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1844.g73778 ⟨trivial, a73777, trivial⟩

theorem a73779 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1844.g73779 ⟨trivial, a73778, a73768, trivial⟩

theorem a73780 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1844.g73780 ⟨trivial, trivial, trivial, trivial⟩

theorem a73781 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1844.g73781 ⟨trivial, trivial, a73780, trivial⟩

theorem a73782 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1844.g73782 ⟨trivial, trivial, trivial, trivial⟩

theorem a73783 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1844.g73783 ⟨trivial, a73782, trivial⟩

theorem a73784 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1844.g73784 ⟨trivial, a73783, a73781, trivial⟩

theorem a73785 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1844.g73785 ⟨trivial, trivial, trivial, trivial⟩

theorem a73786 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1844.g73786 ⟨trivial, trivial, trivial⟩

theorem a73787 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1844.g73787 ⟨trivial, a73786, trivial⟩

theorem a73788 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1844.g73788 ⟨trivial, a73787, trivial⟩

theorem a73789 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1844.g73789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73790 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1844.g73790 ⟨a73789, a73788, trivial, trivial⟩

theorem a73791 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1844.g73791 ⟨trivial, a73790, trivial⟩

theorem a73792 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1844.g73792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73793 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1844.g73793 ⟨a73792, a73791, a73785, trivial⟩

theorem a73794 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1844.g73794 ⟨trivial, trivial, trivial, trivial⟩

theorem a73795 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1844.g73795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73796 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1844.g73796 ⟨a73795, a73794, trivial, trivial⟩

theorem a73797 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1844.g73797 ⟨trivial, trivial, a73796, trivial⟩

theorem a73798 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1844.g73798 ⟨trivial, a73797, trivial⟩

theorem a73799 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1844.g73799 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73800 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1845.g73800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73801 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73801 ⟨trivial, a73800, trivial⟩

theorem a73802 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1845.g73802 ⟨trivial, a73801, trivial, trivial, trivial, trivial, a73799, trivial⟩

theorem a73803 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1845.g73803 ⟨a73802, a73798, trivial, a73793, trivial⟩

theorem a73804 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1845.g73804 ⟨trivial, trivial, trivial⟩

theorem a73805 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73805 ⟨trivial, a73804, trivial⟩

theorem a73806 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1845.g73806 ⟨trivial, a73805, trivial, trivial, trivial, trivial⟩

theorem a73807 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1845.g73807 ⟨a73806, trivial, trivial, trivial⟩

theorem a73808 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1845.g73808 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73809 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1845.g73809 ⟨a73808, trivial, trivial⟩

theorem a73810 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1845.g73810 ⟨trivial, trivial, trivial⟩

theorem a73811 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1845.g73811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73812 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1845.g73812 ⟨a73811, a73810, trivial⟩

theorem a73813 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73813 ⟨trivial, a73812, trivial⟩

theorem a73814 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73814 ⟨trivial, a73813, trivial⟩

theorem a73815 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1845.g73815 ⟨trivial, trivial, trivial, trivial⟩

theorem a73816 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73816 ⟨trivial, a73815, trivial⟩

theorem a73817 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73817 ⟨trivial, a73816, trivial⟩

theorem a73818 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1845.g73818 ⟨trivial, trivial, a73817, trivial, trivial, trivial, trivial, trivial⟩

theorem a73819 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1845.g73819 ⟨a73818, a73814, a73809, trivial⟩

theorem a73820 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73820 ⟨trivial, a73819, trivial⟩

theorem a73821 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1845.g73821 ⟨trivial, trivial, trivial, trivial⟩

theorem a73822 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1845.g73822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73823 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73823 ⟨trivial, a73822, trivial⟩

theorem a73824 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1845.g73824 ⟨trivial, a73823, trivial, trivial, trivial, a73821, trivial⟩

theorem a73825 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1845.g73825 ⟨a73824, a73820, a73807, trivial⟩

theorem a73826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1845.g73826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73827 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1845.g73827 ⟨a73826, trivial, trivial⟩

theorem a73828 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1845.g73828 ⟨trivial, trivial, trivial⟩

theorem a73829 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1845.g73829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73830 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1845.g73830 ⟨a73829, a73828, trivial⟩

theorem a73831 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73831 ⟨trivial, a73830, trivial⟩

theorem a73832 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1845.g73832 ⟨trivial, a73831, trivial, trivial⟩

theorem a73833 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1845.g73833 ⟨trivial, trivial, trivial, trivial⟩

theorem a73834 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1845.g73834 ⟨trivial, trivial, a73833, trivial, trivial, trivial, trivial, trivial⟩

theorem a73835 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1845.g73835 ⟨a73834, a73832, a73827, trivial⟩

theorem a73836 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1845.g73836 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73837 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1845.g73837 ⟨a73836, trivial, trivial⟩

theorem a73838 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73838 ⟨trivial, a73837, trivial⟩

theorem a73839 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1845.g73839 ⟨trivial, a73838, trivial⟩

theorem a73840 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1846.g73840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73841 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1846.g73841 ⟨a73840, a73839, trivial, trivial⟩

theorem a73842 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1846.g73842 ⟨trivial, a73841, trivial⟩

theorem a73843 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73843 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73844 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1846.g73844 ⟨trivial, trivial, trivial, trivial, trivial, a73843, trivial⟩

theorem a73845 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1846.g73845 ⟨a73844, a73842, a73835, trivial⟩

theorem a73846 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1846.g73846 ⟨trivial, a73845, trivial⟩

theorem a73847 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73847 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73848 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73849 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73850 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1846.g73850 ⟨trivial, a73849, trivial⟩

theorem a73851 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1846.g73851 ⟨trivial, a73850, trivial, a73848, trivial⟩

theorem a73852 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1846.g73852 ⟨trivial, a73851, trivial⟩

theorem a73853 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1846.g73853 ⟨trivial, a73852, trivial, trivial, trivial, trivial, a73847, trivial⟩

theorem a73854 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1846.g73854 ⟨a73853, a73846, trivial, a73825, trivial⟩

theorem a73855 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73856 : GoodAt (mkPar 12 5) tab12 [1, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1846.g73856 ⟨a73855, trivial⟩

theorem a73857 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1846.g73857 ⟨a73856, a73854, trivial⟩

theorem a73858 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73859 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73860 : GoodAt (mkPar 12 5) tab12 [1, 2, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1846.g73860 ⟨a73859, trivial⟩

theorem a73861 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1846.g73861 ⟨trivial, a73860, a73858, trivial⟩

theorem a73862 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1846.g73862 ⟨a73861, a73857, a73803, trivial⟩

theorem a73863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73863 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1846.g73864 ⟨a73863, trivial, trivial⟩

theorem a73865 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1846.g73865 ⟨trivial, trivial, trivial⟩

theorem a73866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1846.g73866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73867 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1846.g73867 ⟨a73866, a73865, trivial⟩

theorem a73868 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1846.g73868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73869 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1846.g73869 ⟨a73868, a73867, trivial⟩

theorem a73870 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1846.g73870 ⟨trivial, a73869, trivial⟩

theorem a73871 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1846.g73871 ⟨trivial, trivial, trivial, trivial⟩

theorem a73872 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1846.g73872 ⟨trivial, a73871, trivial⟩

theorem a73873 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1846.g73873 ⟨trivial, a73872, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73874 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1846.g73874 ⟨a73873, a73870, trivial, a73864, trivial⟩

theorem a73875 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1846.g73875 ⟨trivial, trivial, trivial, trivial⟩

theorem a73876 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1846.g73876 ⟨trivial, trivial, trivial⟩

theorem a73877 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1846.g73877 ⟨trivial, trivial, trivial, trivial⟩

theorem a73878 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block1846.g73878 ⟨trivial, trivial, a73877, trivial, trivial, trivial, trivial⟩

theorem a73879 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1846.g73879 ⟨a73878, a73876, trivial⟩

theorem a73880 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1847.g73880 ⟨trivial, trivial, trivial⟩

theorem a73881 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73881 ⟨trivial, a73880, trivial⟩

theorem a73882 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1847.g73882 ⟨trivial, a73881, trivial, trivial⟩

theorem a73883 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1847.g73883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73884 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1847.g73884 ⟨a73883, trivial, trivial⟩

theorem a73885 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73885 ⟨trivial, a73884, trivial⟩

theorem a73886 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1847.g73886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73887 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1847.g73887 ⟨a73886, a73885, a73882, a73879, trivial⟩

theorem a73888 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73888 ⟨trivial, a73887, trivial⟩

theorem a73889 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1847.g73889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73890 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1847.g73890 ⟨trivial, trivial, trivial, trivial⟩

theorem a73891 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1847.g73891 ⟨trivial, trivial, trivial, trivial, a73890, trivial⟩

theorem a73892 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73892 ⟨trivial, a73891, trivial⟩

theorem a73893 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1847.g73893 ⟨trivial, a73892, trivial, trivial, trivial, trivial, trivial, a73889, trivial⟩

theorem a73894 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1847.g73894 ⟨a73893, a73888, a73875, trivial, a73874, trivial⟩

theorem a73895 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73895 ⟨trivial, a73894, trivial⟩

theorem a73896 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1847.g73896 ⟨trivial, trivial, trivial, trivial⟩

theorem a73897 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1847.g73897 ⟨trivial, a73896, trivial, trivial⟩

theorem a73898 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73898 ⟨trivial, a73897, trivial⟩

theorem a73899 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1847.g73899 ⟨trivial, a73898, trivial, trivial, trivial, trivial⟩

theorem a73900 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1847.g73900 ⟨trivial, trivial, trivial, trivial⟩

theorem a73901 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1847.g73901 ⟨trivial, trivial, trivial, trivial, a73900, trivial⟩

theorem a73902 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73902 ⟨trivial, a73901, trivial⟩

theorem a73903 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1847.g73903 ⟨trivial, a73902, trivial, trivial, trivial, a73899, trivial⟩

theorem a73904 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1847.g73904 ⟨trivial, trivial, trivial, trivial⟩

theorem a73905 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73905 ⟨trivial, a73904, trivial⟩

theorem a73906 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1847.g73906 ⟨trivial, a73905, trivial, trivial, trivial⟩

theorem a73907 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1847.g73907 ⟨a73906, trivial⟩

theorem a73908 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1847.g73908 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73909 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1847.g73909 ⟨a73908, trivial⟩

theorem a73910 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1847.g73910 ⟨trivial, a73909, a73907, trivial⟩

theorem a73911 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1847.g73911 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73912 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73912 ⟨trivial, a73911, trivial⟩

theorem a73913 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1847.g73913 ⟨trivial, a73912, trivial, trivial, trivial⟩

theorem a73914 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1847.g73914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73915 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1847.g73915 ⟨trivial, a73914, trivial⟩

theorem a73916 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1847.g73916 ⟨trivial, a73915, trivial, trivial, a73913, trivial⟩

theorem a73917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1847.g73917 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73918 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1847.g73918 ⟨trivial, trivial, trivial, trivial⟩

theorem a73919 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1847.g73919 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
