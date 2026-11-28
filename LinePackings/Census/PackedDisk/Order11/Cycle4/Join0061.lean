module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0244
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0245
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0246
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0247
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0059
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0060

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a9760 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0244.g9760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9761 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0244.g9761 ⟨a9760, trivial, trivial, trivial, trivial⟩

theorem a9762 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0244.g9762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9763 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0244.g9763 ⟨a9762, trivial, trivial, trivial, trivial⟩

theorem a9764 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9764 ⟨trivial, a9763, trivial⟩

theorem a9765 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0244.g9765 ⟨trivial, a9764, trivial, a9761, trivial⟩

theorem a9766 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0244.g9766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9767 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0244.g9767 ⟨a9766, trivial, trivial, trivial⟩

theorem a9768 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9768 ⟨trivial, a9767, trivial⟩

theorem a9769 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0244.g9769 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9770 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0244.g9770 ⟨a9769, a9768, a9765, a9759, trivial⟩

theorem a9771 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0244.g9771 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9772 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0244.g9772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9773 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0244.g9773 ⟨a9772, trivial, a9771, trivial, trivial⟩

theorem a9774 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0244.g9774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9775 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0244.g9775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9776 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0244.g9776 ⟨trivial, trivial, trivial, a9775, trivial, trivial⟩

theorem a9777 : GoodAt (mkPar 11 4) tab11 [0, 2, 5, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0244.g9777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9778 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9778 ⟨trivial, a9777, trivial⟩

theorem a9779 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0244.g9779 ⟨trivial, a9778, trivial, trivial, trivial⟩

theorem a9780 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0244.g9780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9781 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0244.g9781 ⟨a9780, trivial, trivial, trivial, trivial, trivial⟩

theorem a9782 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9782 ⟨trivial, a9781, trivial⟩

theorem a9783 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0244.g9783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9784 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0244.g9784 ⟨a9783, a9782, a9779, a9776, a9774, trivial, trivial, a9773, trivial⟩

theorem a9785 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0244.g9785 ⟨a9784, a9770, a9758, trivial, trivial⟩

theorem a9786 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9786 ⟨trivial, trivial, trivial, trivial⟩

theorem a9787 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0244.g9787 ⟨trivial, trivial, a9786, trivial⟩

theorem a9788 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9788 ⟨trivial, trivial, trivial, trivial⟩

theorem a9789 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9789 ⟨trivial, a9788, trivial⟩

theorem a9790 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0244.g9790 ⟨trivial, a9789, a9787, trivial⟩

theorem a9791 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0244.g9791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9792 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0244.g9792 ⟨a9791, trivial, trivial, trivial⟩

theorem a9793 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0244.g9793 ⟨trivial, a9792, trivial⟩

theorem a9794 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0244.g9794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9795 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0244.g9795 ⟨a9794, a9793, trivial, trivial, trivial⟩

theorem a9796 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9796 ⟨trivial, trivial, trivial, trivial⟩

theorem a9797 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0244.g9797 ⟨a9796, trivial, a9795, trivial⟩

theorem a9798 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0244.g9798 ⟨trivial, trivial, trivial, trivial⟩

theorem a9799 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0244.g9799 ⟨trivial, trivial, a9798, trivial⟩

theorem a9800 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0245.g9800 ⟨trivial, trivial, trivial, trivial⟩

theorem a9801 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0245.g9801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9802 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0245.g9802 ⟨a9801, trivial, trivial, trivial, trivial⟩

theorem a9803 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0245.g9803 ⟨trivial, trivial, a9802, trivial⟩

theorem a9804 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0245.g9804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9805 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0245.g9805 ⟨a9804, trivial, trivial, trivial, trivial⟩

theorem a9806 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9806 ⟨trivial, a9805, trivial⟩

theorem a9807 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0245.g9807 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9808 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0245.g9808 ⟨a9807, a9806, a9803, a9800, trivial⟩

theorem a9809 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0245.g9809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9810 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0245.g9810 ⟨trivial, trivial, trivial, a9809, trivial, trivial⟩

theorem a9811 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0245.g9811 ⟨trivial, trivial, trivial, trivial⟩

theorem a9812 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0245.g9812 ⟨trivial, trivial, trivial⟩

theorem a9813 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9813 ⟨trivial, a9812, trivial⟩

theorem a9814 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0245.g9814 ⟨trivial, trivial, trivial⟩

theorem a9815 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0245.g9815 ⟨trivial, a9814, a9813, a9811, trivial⟩

theorem a9816 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0245.g9816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9817 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0245.g9817 ⟨trivial, trivial, a9816, trivial, trivial⟩

theorem a9818 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0245.g9818 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9819 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0245.g9819 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9820 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0245.g9820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9821 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9821 ⟨trivial, a9820, trivial⟩

theorem a9822 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0245.g9822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9823 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0245.g9823 ⟨a9822, a9821, trivial, a9819, a9818, trivial, trivial, a9817, trivial⟩

theorem a9824 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0245.g9824 ⟨a9823, a9815, a9810, trivial, trivial⟩

theorem a9825 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9825 ⟨trivial, a9824, trivial⟩

theorem a9826 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0245.g9826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9827 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0245.g9827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9828 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0245.g9828 ⟨a9827, trivial, a9826, trivial, trivial⟩

theorem a9829 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0245.g9829 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9830 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0245.g9830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9831 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0245.g9831 ⟨trivial, trivial, trivial, trivial⟩

theorem a9832 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0245.g9832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9833 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9833 ⟨trivial, a9832, trivial⟩

theorem a9834 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0245.g9834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9835 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0245.g9835 ⟨a9834, a9833, trivial, trivial, trivial, trivial⟩

theorem a9836 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0245.g9836 ⟨trivial, a9835, trivial⟩

theorem a9837 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0245.g9837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9838 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0245.g9838 ⟨a9837, a9836, a9831, a9830, a9829, trivial, trivial, a9828, trivial⟩

theorem a9839 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0245.g9839 ⟨a9838, a9825, a9808, a9799, trivial, trivial⟩

theorem a9840 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0246.g9840 ⟨trivial, trivial, trivial⟩

theorem a9841 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0246.g9841 ⟨trivial, a9840, trivial, trivial, trivial, trivial⟩

theorem a9842 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9842 ⟨trivial, a9841, trivial⟩

theorem a9843 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0246.g9843 ⟨a9842, a9839, trivial⟩

theorem a9844 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0246.g9844 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9845 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0246.g9845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9846 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0246.g9846 ⟨a9845, trivial, trivial, trivial, trivial⟩

theorem a9847 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9847 ⟨trivial, a9846, trivial⟩

theorem a9848 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0246.g9848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9849 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0246.g9849 ⟨a9848, a9847, a9844, trivial, trivial, trivial⟩

theorem a9850 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0246.g9850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9851 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0246.g9851 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9852 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0246.g9852 ⟨trivial, trivial, a9851, trivial⟩

theorem a9853 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0246.g9853 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9854 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0246.g9854 ⟨trivial, trivial, trivial, trivial⟩

theorem a9855 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0246.g9855 ⟨trivial, trivial, trivial, trivial⟩

theorem a9856 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0246.g9856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9857 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0246.g9857 ⟨a9856, a9855, trivial, trivial, trivial, trivial⟩

theorem a9858 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9858 ⟨trivial, a9857, trivial⟩

theorem a9859 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0246.g9859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9860 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0246.g9860 ⟨a9859, a9858, a9854, a9853, trivial, trivial, trivial⟩

theorem a9861 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9861 ⟨trivial, a9860, trivial⟩

theorem a9862 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0246.g9862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9863 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0246.g9863 ⟨a9862, trivial⟩

theorem a9864 : GoodAt (mkPar 11 4) tab11 [7, 5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0246.g9864 ⟨a9863, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9865 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0246.g9865 ⟨a9864, a9861, a9852, a9850, trivial, trivial, trivial, a9849, trivial⟩

theorem a9866 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0246.g9866 ⟨a9865, a9843, a9797, a9790, trivial, a9785, trivial⟩

theorem a9867 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0246.g9867 ⟨a9866, a9756, a9589, a9571, trivial⟩

theorem a9868 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0246.g9868 ⟨a9867, trivial⟩

theorem a9869 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0246.g9869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9870 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0246.g9870 ⟨trivial, trivial, trivial, a9869, trivial⟩

theorem a9871 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0246.g9871 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9872 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9872 ⟨trivial, a9871, trivial⟩

theorem a9873 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0246.g9873 ⟨trivial, trivial, a9872, trivial⟩

theorem a9874 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0246.g9874 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9875 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0246.g9875 ⟨a9874, trivial, trivial⟩

theorem a9876 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0246.g9876 ⟨trivial, a9875, trivial⟩

theorem a9877 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0246.g9877 ⟨trivial, a9876, a9873, trivial⟩

theorem a9878 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0246.g9878 ⟨trivial, trivial, trivial⟩

theorem a9879 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0246.g9879 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9880 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0247.g9880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9881 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0247.g9881 ⟨trivial, trivial, trivial, trivial⟩

theorem a9882 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0247.g9882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9883 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0247.g9883 ⟨trivial, trivial, trivial, a9882, trivial⟩

theorem a9884 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9884 ⟨trivial, a9883, trivial⟩

theorem a9885 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0247.g9885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9886 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 1 Block0247.g9886 ⟨a9885, a9884, a9881, a9880, a9879, trivial, trivial⟩

theorem a9887 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0247.g9887 ⟨a9886, a9878, a9877, a9870, trivial⟩

theorem a9888 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0247.g9888 ⟨trivial, trivial, trivial, trivial⟩

theorem a9889 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0247.g9889 ⟨trivial, trivial, a9888, trivial⟩

theorem a9890 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0247.g9890 ⟨trivial, trivial, trivial, trivial⟩

theorem a9891 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9891 ⟨trivial, a9890, trivial⟩

theorem a9892 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0247.g9892 ⟨trivial, a9891, a9889, trivial⟩

theorem a9893 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0247.g9893 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9894 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9894 ⟨trivial, a9893, trivial⟩

theorem a9895 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0247.g9895 ⟨a9894, trivial⟩

theorem a9896 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0247.g9896 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9897 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9897 ⟨trivial, a9896, trivial⟩

theorem a9898 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0247.g9898 ⟨trivial, a9897, trivial, trivial⟩

theorem a9899 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0247.g9899 ⟨a9898, a9895, trivial⟩

theorem a9900 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0247.g9900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9901 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0247.g9901 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9902 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0247.g9902 ⟨trivial, trivial, a9901, trivial⟩

theorem a9903 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0247.g9903 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9904 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0247.g9904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9905 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0247.g9905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9906 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0247.g9906 ⟨trivial, trivial, trivial, a9905, trivial⟩

theorem a9907 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9907 ⟨trivial, a9906, trivial⟩

theorem a9908 : GoodAt (mkPar 11 4) tab11 [5, 0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0247.g9908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9909 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0247.g9909 ⟨a9908, a9907, a9904, a9903, trivial, trivial, trivial⟩

theorem a9910 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9910 ⟨trivial, a9909, trivial⟩

theorem a9911 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0247.g9911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9912 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0247.g9912 ⟨a9911, trivial⟩

theorem a9913 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0247.g9913 ⟨a9912, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9914 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0247.g9914 ⟨a9913, a9910, a9902, a9900, trivial, trivial, trivial⟩

theorem a9915 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0247.g9915 ⟨a9914, a9899, a9892, a9887, trivial⟩

theorem a9916 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0247.g9916 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9917 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0247.g9917 ⟨trivial, trivial, trivial, trivial⟩

theorem a9918 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0247.g9918 ⟨trivial, a9917, trivial⟩

theorem a9919 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0247.g9919 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
