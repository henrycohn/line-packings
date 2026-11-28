module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0244
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0245
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0246
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0247
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0060

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a9760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9760 ⟨trivial, a9759, trivial⟩

theorem a9761 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0244.g9761 ⟨trivial, a9760, trivial, trivial⟩

theorem a9762 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9762 ⟨trivial, a9761, trivial⟩

theorem a9763 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9763 ⟨trivial, a9762, trivial⟩

theorem a9764 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0244.g9764 ⟨a9763, a9758, trivial⟩

theorem a9765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0244.g9765 ⟨trivial, trivial, trivial⟩

theorem a9766 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9766 ⟨trivial, a9765, trivial⟩

theorem a9767 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0244.g9767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9768 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0244.g9768 ⟨a9767, a9766, trivial, trivial⟩

theorem a9769 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0244.g9769 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9770 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0244.g9770 ⟨a9769, a9768, trivial⟩

theorem a9771 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0244.g9771 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0244.g9772 ⟨a9771, a9770, trivial⟩

theorem a9773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9773 ⟨trivial, a9772, trivial⟩

theorem a9774 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9774 ⟨trivial, trivial, trivial, trivial⟩

theorem a9775 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9775 ⟨trivial, a9774, trivial⟩

theorem a9776 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0244.g9776 ⟨trivial, a9775, trivial, trivial, trivial, trivial, trivial⟩

theorem a9777 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0244.g9777 ⟨a9776, a9773, trivial, trivial⟩

theorem a9778 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9778 ⟨trivial, trivial, trivial, trivial⟩

theorem a9779 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9779 ⟨trivial, a9778, trivial⟩

theorem a9780 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0244.g9780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9781 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0244.g9781 ⟨a9780, a9779, trivial, a9777, trivial⟩

theorem a9782 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0244.g9782 ⟨trivial, trivial, trivial⟩

theorem a9783 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0244.g9783 ⟨trivial, trivial, a9782, trivial⟩

theorem a9784 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0244.g9784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9785 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0244.g9785 ⟨a9784, trivial, trivial, trivial, trivial⟩

theorem a9786 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0244.g9786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9787 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0244.g9787 ⟨a9786, a9785, trivial⟩

theorem a9788 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9788 ⟨trivial, trivial, trivial, trivial⟩

theorem a9789 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9789 ⟨trivial, trivial, trivial, trivial⟩

theorem a9790 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0244.g9790 ⟨trivial, trivial, trivial⟩

theorem a9791 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9791 ⟨trivial, a9790, trivial⟩

theorem a9792 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0244.g9792 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9793 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0244.g9793 ⟨a9792, a9791, a9789, trivial, trivial, a9788, trivial⟩

theorem a9794 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0244.g9794 ⟨a9793, a9787, trivial⟩

theorem a9795 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9795 ⟨trivial, a9794, trivial⟩

theorem a9796 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0244.g9796 ⟨trivial, trivial, trivial⟩

theorem a9797 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9797 ⟨trivial, a9796, trivial⟩

theorem a9798 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9798 ⟨trivial, trivial, trivial, trivial⟩

theorem a9799 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9799 ⟨trivial, a9798, trivial⟩

theorem a9800 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0245.g9800 ⟨trivial, a9799, trivial, trivial, trivial, trivial, a9797, trivial⟩

theorem a9801 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0245.g9801 ⟨a9800, a9795, a9783, trivial, trivial⟩

theorem a9802 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0245.g9802 ⟨trivial, trivial, trivial⟩

theorem a9803 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9803 ⟨trivial, a9802, trivial⟩

theorem a9804 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9804 ⟨trivial, a9803, trivial⟩

theorem a9805 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0245.g9805 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9806 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0245.g9806 ⟨a9805, trivial, trivial⟩

theorem a9807 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0245.g9807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9808 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0245.g9808 ⟨a9807, a9806, trivial⟩

theorem a9809 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9809 ⟨trivial, a9808, trivial⟩

theorem a9810 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0245.g9810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0245.g9811 ⟨a9810, a9809, a9804, trivial, trivial⟩

theorem a9812 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9812 ⟨trivial, a9811, trivial⟩

theorem a9813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0245.g9813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9814 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0245.g9814 ⟨trivial, trivial, trivial, trivial, trivial, a9813, trivial⟩

theorem a9815 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0245.g9815 ⟨a9814, a9812, a9801, trivial⟩

theorem a9816 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0245.g9816 ⟨trivial, trivial, trivial, trivial⟩

theorem a9817 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0245.g9817 ⟨a9816, trivial⟩

theorem a9818 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0245.g9818 ⟨a9817, a9815, trivial⟩

theorem a9819 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0245.g9819 ⟨trivial, trivial, trivial⟩

theorem a9820 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9820 ⟨trivial, a9819, trivial⟩

theorem a9821 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9821 ⟨trivial, a9820, trivial⟩

theorem a9822 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0245.g9822 ⟨trivial, a9821, trivial, trivial, trivial⟩

theorem a9823 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0245.g9823 ⟨trivial, trivial, trivial, trivial, a9822, trivial⟩

theorem a9824 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0245.g9824 ⟨trivial, trivial, trivial, trivial⟩

theorem a9825 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0245.g9825 ⟨trivial, trivial, trivial, trivial⟩

theorem a9826 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0245.g9826 ⟨trivial, a9825, a9824, trivial⟩

theorem a9827 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9827 ⟨trivial, a9826, trivial⟩

theorem a9828 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0245.g9828 ⟨trivial, a9827, trivial, trivial, trivial, trivial⟩

theorem a9829 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0245.g9829 ⟨trivial, trivial, trivial, trivial⟩

theorem a9830 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9830 ⟨trivial, a9829, trivial⟩

theorem a9831 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0245.g9831 ⟨trivial, a9830, trivial, trivial, trivial, trivial⟩

theorem a9832 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9832 ⟨trivial, a9831, trivial⟩

theorem a9833 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0245.g9833 ⟨trivial, a9832, trivial, a9828, trivial⟩

theorem a9834 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0245.g9834 ⟨a9833, trivial⟩

theorem a9835 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0245.g9835 ⟨trivial, a9834, trivial, trivial, trivial, trivial, a9823, trivial⟩

theorem a9836 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0245.g9836 ⟨a9835, a9818, trivial, trivial, trivial, trivial, a9781, trivial⟩

theorem a9837 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0245.g9837 ⟨a9836, a9764, a9688, trivial, trivial, a9677, trivial⟩

theorem a9838 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0245.g9838 ⟨a9837, trivial, trivial, a9653, trivial⟩

theorem a9839 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0245.g9839 ⟨a9838, trivial, trivial⟩

theorem a9840 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0246.g9840 ⟨trivial, trivial, trivial⟩

theorem a9841 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9841 ⟨trivial, a9840, trivial⟩

theorem a9842 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0246.g9842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0246.g9843 ⟨a9842, a9841, trivial, trivial, trivial⟩

theorem a9844 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0246.g9844 ⟨a9843, trivial, trivial⟩

theorem a9845 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9845 ⟨trivial, a9844, trivial⟩

theorem a9846 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0246.g9846 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9847 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0246.g9847 ⟨a9846, a9845, trivial⟩

theorem a9848 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0246.g9848 ⟨trivial, trivial, trivial, trivial⟩

theorem a9849 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0246.g9849 ⟨trivial, trivial, trivial⟩

theorem a9850 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9850 ⟨trivial, a9849, trivial⟩

theorem a9851 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0246.g9851 ⟨trivial, trivial, trivial, trivial⟩

theorem a9852 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9852 ⟨trivial, a9851, trivial⟩

theorem a9853 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0246.g9853 ⟨trivial, a9852, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9854 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0246.g9854 ⟨a9853, a9850, trivial, trivial, trivial, trivial, a9848, trivial⟩

theorem a9855 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0246.g9855 ⟨a9854, trivial, trivial, a9847, trivial⟩

theorem a9856 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0246.g9856 ⟨a9855, trivial, trivial⟩

theorem a9857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0246.g9857 ⟨trivial, trivial, trivial, trivial⟩

theorem a9858 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0246.g9858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9859 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0246.g9859 ⟨a9858, trivial, trivial, trivial, a9857, trivial⟩

theorem a9860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0246.g9860 ⟨a9859, a9856, trivial⟩

theorem a9861 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9861 ⟨trivial, a9860, trivial⟩

theorem a9862 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0246.g9862 ⟨trivial, trivial, trivial⟩

theorem a9863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0246.g9863 ⟨trivial, trivial, trivial, a9862, trivial⟩

theorem a9864 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0246.g9864 ⟨a9863, trivial, trivial⟩

theorem a9865 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0246.g9865 ⟨trivial, trivial, a9864, trivial⟩

theorem a9866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0246.g9866 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0246.g9867 ⟨a9866, trivial, trivial⟩

theorem a9868 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9868 ⟨trivial, a9867, trivial⟩

theorem a9869 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9869 ⟨trivial, a9868, trivial⟩

theorem a9870 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0246.g9870 ⟨trivial, trivial, trivial⟩

theorem a9871 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9871 ⟨trivial, a9870, trivial⟩

theorem a9872 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0246.g9872 ⟨trivial, trivial, trivial⟩

theorem a9873 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0246.g9873 ⟨trivial, a9872, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9874 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0246.g9874 ⟨a9873, a9871, trivial, trivial, a9869, trivial⟩

theorem a9875 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0246.g9875 ⟨a9874, trivial, trivial⟩

theorem a9876 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0246.g9876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9877 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0246.g9877 ⟨a9876, trivial, a9875, trivial⟩

theorem a9878 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9878 ⟨trivial, a9877, trivial⟩

theorem a9879 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0246.g9879 ⟨trivial, trivial, trivial, trivial⟩

theorem a9880 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0247.g9880 ⟨trivial, trivial, trivial, a9879, trivial⟩

theorem a9881 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0247.g9881 ⟨trivial, trivial, trivial, trivial⟩

theorem a9882 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9882 ⟨trivial, a9881, trivial⟩

theorem a9883 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0247.g9883 ⟨a9882, trivial⟩

theorem a9884 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0247.g9884 ⟨trivial, a9883, trivial, trivial⟩

theorem a9885 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9885 ⟨trivial, a9884, trivial⟩

theorem a9886 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9886 ⟨trivial, a9885, trivial⟩

theorem a9887 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0247.g9887 ⟨trivial, trivial, trivial⟩

theorem a9888 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9888 ⟨trivial, a9887, trivial⟩

theorem a9889 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0247.g9889 ⟨trivial, a9888, trivial, trivial⟩

theorem a9890 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9890 ⟨trivial, a9889, trivial⟩

theorem a9891 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9891 ⟨trivial, a9890, trivial⟩

theorem a9892 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0247.g9892 ⟨trivial, a9891, trivial, trivial⟩

theorem a9893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0247.g9893 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9894 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0247.g9894 ⟨a9893, trivial, trivial⟩

theorem a9895 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9895 ⟨trivial, a9894, trivial⟩

theorem a9896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9896 ⟨trivial, a9895, trivial⟩

theorem a9897 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9897 ⟨trivial, a9896, trivial⟩

theorem a9898 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0247.g9898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9899 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0247.g9899 ⟨a9898, a9897, trivial, trivial⟩

theorem a9900 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0247.g9900 ⟨trivial, trivial, trivial, a9899, trivial⟩

theorem a9901 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9901 ⟨trivial, a9900, trivial⟩

theorem a9902 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0247.g9902 ⟨trivial, trivial, trivial, trivial⟩

theorem a9903 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9903 ⟨trivial, a9902, trivial⟩

theorem a9904 : GoodAt (mkPar 12 5) tab12 [6, 8, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0247.g9904 ⟨trivial, a9903, trivial, trivial⟩

theorem a9905 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0247.g9905 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9906 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0247.g9906 ⟨trivial, trivial, trivial, trivial, a9905, trivial⟩

theorem a9907 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9907 ⟨trivial, a9906, trivial⟩

theorem a9908 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 10 703 Block0247.g9908 ⟨trivial, a9907, trivial, a9904, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9909 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0247.g9909 ⟨a9908, a9901, trivial, a9892, a9886, trivial, trivial, trivial, a9880, trivial⟩

theorem a9910 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0247.g9910 ⟨a9909, a9878, trivial, trivial, trivial, a9865, trivial⟩

theorem a9911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0247.g9911 ⟨a9910, a9861, trivial, trivial⟩

theorem a9912 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0247.g9912 ⟨trivial, trivial, trivial⟩

theorem a9913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0247.g9913 ⟨trivial, trivial, trivial, trivial, a9912, trivial⟩

theorem a9914 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0247.g9914 ⟨a9913, trivial, trivial⟩

theorem a9915 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0247.g9915 ⟨trivial, trivial, a9914, trivial⟩

theorem a9916 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0247.g9916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9917 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0247.g9917 ⟨a9916, trivial, trivial, trivial, trivial⟩

theorem a9918 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0247.g9918 ⟨a9917, trivial, trivial⟩

theorem a9919 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9919 ⟨trivial, a9918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
