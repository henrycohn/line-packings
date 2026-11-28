module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0244
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0245
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0246
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0247
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0060

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a9760 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0244.g9760 ⟨a9759, a9689, trivial⟩

theorem a9761 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0244.g9761 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9762 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0244.g9762 ⟨a9761, trivial, trivial⟩

theorem a9763 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0244.g9763 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9764 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0244.g9764 ⟨a9763, a9762, trivial⟩

theorem a9765 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0244.g9765 ⟨trivial, a9764, trivial⟩

theorem a9766 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0244.g9766 ⟨a9765, a9760, trivial⟩

theorem a9767 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0244.g9767 ⟨trivial, trivial, trivial, trivial⟩

theorem a9768 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0244.g9768 ⟨a9767, trivial, trivial⟩

theorem a9769 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0244.g9769 ⟨trivial, trivial, trivial⟩

theorem a9770 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0244.g9770 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9771 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0244.g9771 ⟨a9770, a9769, trivial, trivial, trivial⟩

theorem a9772 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0244.g9772 ⟨a9771, trivial, a9768, trivial⟩

theorem a9773 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0244.g9773 ⟨trivial, trivial, trivial, trivial⟩

theorem a9774 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0244.g9774 ⟨trivial, trivial, trivial⟩

theorem a9775 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0244.g9775 ⟨trivial, a9774, trivial⟩

theorem a9776 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0244.g9776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9777 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0244.g9777 ⟨a9776, a9775, trivial, trivial, a9773, trivial⟩

theorem a9778 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0244.g9778 ⟨a9777, a9772, trivial⟩

theorem a9779 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0244.g9779 ⟨trivial, trivial, trivial, trivial⟩

theorem a9780 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0244.g9780 ⟨trivial, trivial, trivial⟩

theorem a9781 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0244.g9781 ⟨trivial, a9780, trivial⟩

theorem a9782 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0244.g9782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9783 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0244.g9783 ⟨trivial, trivial, trivial, trivial⟩

theorem a9784 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0244.g9784 ⟨trivial, a9783, trivial⟩

theorem a9785 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0244.g9785 ⟨trivial, a9784, trivial, trivial, trivial, trivial, a9782, trivial⟩

theorem a9786 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0244.g9786 ⟨a9785, a9781, trivial, trivial, a9779, trivial⟩

theorem a9787 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0244.g9787 ⟨a9786, a9778, trivial⟩

theorem a9788 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0244.g9788 ⟨trivial, trivial, trivial⟩

theorem a9789 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0244.g9789 ⟨trivial, a9788, trivial⟩

theorem a9790 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0244.g9790 ⟨a9789, a9787, trivial⟩

theorem a9791 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0244.g9791 ⟨trivial, trivial, trivial, trivial⟩

theorem a9792 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0244.g9792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9793 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0244.g9793 ⟨a9792, trivial, a9791, trivial⟩

theorem a9794 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0244.g9794 ⟨trivial, a9793, trivial⟩

theorem a9795 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0244.g9795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9796 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0244.g9796 ⟨a9795, a9794, trivial⟩

theorem a9797 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0244.g9797 ⟨trivial, trivial, trivial⟩

theorem a9798 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0244.g9798 ⟨trivial, trivial, a9797, trivial⟩

theorem a9799 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0244.g9799 ⟨trivial, trivial, trivial, trivial⟩

theorem a9800 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0245.g9800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9801 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0245.g9801 ⟨a9800, a9799, trivial⟩

theorem a9802 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0245.g9802 ⟨trivial, trivial, trivial⟩

theorem a9803 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0245.g9803 ⟨trivial, a9802, trivial⟩

theorem a9804 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0245.g9804 ⟨trivial, trivial, trivial, trivial⟩

theorem a9805 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0245.g9805 ⟨trivial, trivial, trivial⟩

theorem a9806 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0245.g9806 ⟨trivial, a9805, trivial, trivial, trivial, a9804, trivial⟩

theorem a9807 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0245.g9807 ⟨a9806, a9803, a9801, trivial⟩

theorem a9808 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0245.g9808 ⟨trivial, a9807, trivial⟩

theorem a9809 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0245.g9809 ⟨trivial, trivial, trivial, trivial⟩

theorem a9810 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0245.g9810 ⟨trivial, trivial, trivial, trivial⟩

theorem a9811 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0245.g9811 ⟨trivial, trivial, trivial, trivial⟩

theorem a9812 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0245.g9812 ⟨trivial, a9811, trivial⟩

theorem a9813 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0245.g9813 ⟨trivial, a9812, trivial, a9810, trivial⟩

theorem a9814 : GoodAt (mkPar 10 4) tab10 [5, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0245.g9814 ⟨trivial, a9813, trivial⟩

theorem a9815 : GoodAt (mkPar 10 4) tab10 [6, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0245.g9815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9816 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0245.g9816 ⟨a9815, a9814, trivial, trivial, trivial, trivial, a9809, trivial⟩

theorem a9817 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0245.g9817 ⟨a9816, a9808, a9798, trivial, a9796, trivial⟩

theorem a9818 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0245.g9818 ⟨a9817, a9790, trivial, trivial⟩

theorem a9819 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0245.g9819 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9820 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0245.g9820 ⟨a9819, trivial, trivial, trivial, trivial, trivial⟩

theorem a9821 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0245.g9821 ⟨a9820, trivial, trivial⟩

theorem a9822 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0245.g9822 ⟨trivial, trivial, a9821, trivial⟩

theorem a9823 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0245.g9823 ⟨trivial, trivial, trivial⟩

theorem a9824 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0245.g9824 ⟨trivial, trivial, trivial⟩

theorem a9825 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0245.g9825 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9826 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0245.g9826 ⟨a9825, trivial, trivial, trivial, a9824, trivial⟩

theorem a9827 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0245.g9827 ⟨a9826, a9823, trivial⟩

theorem a9828 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0245.g9828 ⟨trivial, trivial, trivial, trivial⟩

theorem a9829 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0245.g9829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9830 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0245.g9830 ⟨a9829, trivial, trivial, trivial, a9828, trivial⟩

theorem a9831 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0245.g9831 ⟨a9830, a9827, trivial⟩

theorem a9832 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0245.g9832 ⟨trivial, a9831, trivial⟩

theorem a9833 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0245.g9833 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9834 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0245.g9834 ⟨a9833, trivial, trivial⟩

theorem a9835 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0245.g9835 ⟨trivial, trivial, a9834, trivial⟩

theorem a9836 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0245.g9836 ⟨trivial, trivial, trivial, trivial⟩

theorem a9837 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0245.g9837 ⟨trivial, a9836, trivial⟩

theorem a9838 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0245.g9838 ⟨trivial, a9837, trivial⟩

theorem a9839 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0245.g9839 ⟨trivial, a9838, trivial, trivial⟩

theorem a9840 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0246.g9840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9841 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0246.g9841 ⟨a9840, trivial, trivial⟩

theorem a9842 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0246.g9842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9843 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0246.g9843 ⟨a9842, trivial, a9841, trivial⟩

theorem a9844 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9844 ⟨trivial, a9843, trivial⟩

theorem a9845 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0246.g9845 ⟨trivial, trivial, trivial, trivial⟩

theorem a9846 : GoodAt (mkPar 10 4) tab10 [1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9846 ⟨trivial, a9845, trivial⟩

theorem a9847 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0246.g9847 ⟨trivial, a9846, trivial, trivial⟩

theorem a9848 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0246.g9848 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9849 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9849 ⟨trivial, a9848, trivial⟩

theorem a9850 : GoodAt (mkPar 10 4) tab10 [7, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0246.g9850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9851 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 31 Block0246.g9851 ⟨a9850, a9849, a9847, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9852 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0246.g9852 ⟨a9851, a9844, a9839, trivial, trivial, a9835, trivial⟩

theorem a9853 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0246.g9853 ⟨a9852, a9832, trivial, trivial⟩

theorem a9854 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0246.g9854 ⟨trivial, trivial, trivial, trivial⟩

theorem a9855 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9855 ⟨trivial, a9854, trivial⟩

theorem a9856 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0246.g9856 ⟨a9855, a9853, trivial⟩

theorem a9857 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0246.g9857 ⟨trivial, trivial, trivial⟩

theorem a9858 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9858 ⟨trivial, a9857, trivial⟩

theorem a9859 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0246.g9859 ⟨trivial, a9858, trivial, trivial, trivial⟩

theorem a9860 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0246.g9860 ⟨trivial, trivial, trivial, trivial⟩

theorem a9861 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0246.g9861 ⟨trivial, trivial, a9860, trivial⟩

theorem a9862 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9862 ⟨trivial, a9861, trivial⟩

theorem a9863 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0246.g9863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9864 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0246.g9864 ⟨a9863, a9862, trivial⟩

theorem a9865 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9865 ⟨trivial, a9864, trivial⟩

theorem a9866 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0246.g9866 ⟨trivial, trivial, trivial, trivial⟩

theorem a9867 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9867 ⟨trivial, a9866, trivial⟩

theorem a9868 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0246.g9868 ⟨trivial, a9867, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9869 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0246.g9869 ⟨a9868, a9865, a9859, trivial, trivial⟩

theorem a9870 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0246.g9870 ⟨trivial, trivial, trivial, trivial⟩

theorem a9871 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0246.g9871 ⟨trivial, trivial, a9870, trivial⟩

theorem a9872 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0246.g9872 ⟨trivial, trivial, trivial, trivial⟩

theorem a9873 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0246.g9873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9874 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0246.g9874 ⟨a9873, a9872, trivial⟩

theorem a9875 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0246.g9875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9876 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0246.g9876 ⟨a9875, trivial, a9874, trivial⟩

theorem a9877 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9877 ⟨trivial, a9876, trivial⟩

theorem a9878 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0246.g9878 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9879 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0246.g9879 ⟨trivial, a9878, trivial⟩

theorem a9880 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0247.g9880 ⟨trivial, a9879, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9881 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0247.g9881 ⟨a9880, a9877, trivial, trivial, trivial⟩

theorem a9882 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9882 ⟨trivial, a9881, trivial⟩

theorem a9883 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0247.g9883 ⟨trivial, trivial, trivial, trivial⟩

theorem a9884 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9884 ⟨trivial, a9883, trivial⟩

theorem a9885 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0247.g9885 ⟨trivial, a9884, trivial, trivial, trivial, trivial⟩

theorem a9886 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0247.g9886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9887 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9887 ⟨trivial, a9886, trivial⟩

theorem a9888 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0247.g9888 ⟨trivial, a9887, trivial, trivial, trivial, trivial⟩

theorem a9889 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9889 ⟨trivial, a9888, trivial⟩

theorem a9890 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0247.g9890 ⟨trivial, a9889, trivial, trivial, trivial, trivial, trivial, a9885, trivial⟩

theorem a9891 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0247.g9891 ⟨a9890, a9882, a9871, trivial, trivial, trivial, a9869, trivial⟩

theorem a9892 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0247.g9892 ⟨a9891, a9856, a9822, a9818, trivial⟩

theorem a9893 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0247.g9893 ⟨trivial, trivial, trivial, trivial⟩

theorem a9894 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9894 ⟨trivial, a9893, trivial⟩

theorem a9895 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9895 ⟨trivial, a9894, trivial⟩

theorem a9896 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0247.g9896 ⟨a9895, trivial⟩

theorem a9897 : GoodAt (mkPar 10 4) tab10 [1, 3, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0247.g9897 ⟨trivial, trivial, trivial, trivial⟩

theorem a9898 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0247.g9898 ⟨a9897, a9896, trivial⟩

theorem a9899 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0247.g9899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9900 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0247.g9900 ⟨a9899, trivial, trivial, trivial⟩

theorem a9901 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0247.g9901 ⟨trivial, trivial, trivial, trivial⟩

theorem a9902 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0247.g9902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9903 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0247.g9903 ⟨a9902, trivial, trivial, trivial, a9901, trivial⟩

theorem a9904 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0247.g9904 ⟨a9903, a9900, trivial⟩

theorem a9905 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0247.g9905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9906 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0247.g9906 ⟨a9905, trivial, trivial, trivial⟩

theorem a9907 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0247.g9907 ⟨trivial, trivial, trivial⟩

theorem a9908 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0247.g9908 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9909 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0247.g9909 ⟨trivial, trivial, trivial, trivial, trivial, a9908, trivial⟩

theorem a9910 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0247.g9910 ⟨a9909, a9907, a9906, trivial⟩

theorem a9911 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0247.g9911 ⟨trivial, trivial, trivial, trivial⟩

theorem a9912 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9912 ⟨trivial, a9911, trivial⟩

theorem a9913 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9913 ⟨trivial, a9912, trivial⟩

theorem a9914 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0247.g9914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9915 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0247.g9915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9916 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0247.g9916 ⟨a9915, a9914, trivial⟩

theorem a9917 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0247.g9917 ⟨trivial, a9916, trivial⟩

theorem a9918 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0247.g9918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9919 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0247.g9919 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
