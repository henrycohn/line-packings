module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1944
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1945
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1946
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1947
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0485

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a77760 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1944.g77760 ⟨trivial, a77759, trivial⟩

theorem a77761 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1944.g77761 ⟨trivial, a77760, a77757, trivial⟩

theorem a77762 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1944.g77762 ⟨trivial, trivial, trivial, trivial⟩

theorem a77763 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1944.g77763 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77764 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1944.g77764 ⟨trivial, trivial, trivial, trivial, a77763, trivial⟩

theorem a77765 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1944.g77765 ⟨trivial, a77764, trivial⟩

theorem a77766 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1944.g77766 ⟨trivial, a77765, trivial, trivial, trivial, trivial⟩

theorem a77767 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1944.g77767 ⟨a77766, trivial⟩

theorem a77768 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1944.g77768 ⟨trivial, a77767, trivial⟩

theorem a77769 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1944.g77769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77770 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1944.g77770 ⟨a77769, a77768, trivial, trivial, trivial, a77762, trivial⟩

theorem a77771 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1944.g77771 ⟨a77770, a77761, trivial, trivial⟩

theorem a77772 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1944.g77772 ⟨a77771, a77754, trivial⟩

theorem a77773 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1944.g77773 ⟨trivial, trivial, trivial⟩

theorem a77774 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1944.g77774 ⟨trivial, trivial, trivial, trivial⟩

theorem a77775 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1944.g77775 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77776 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 23 Block1944.g77776 ⟨a77775, trivial, a77774, trivial, trivial, trivial, trivial⟩

theorem a77777 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1944.g77777 ⟨a77776, trivial, trivial, a77773, trivial⟩

theorem a77778 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1944.g77778 ⟨a77777, a77772, trivial⟩

theorem a77779 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1944.g77779 ⟨trivial, trivial, trivial, trivial⟩

theorem a77780 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1944.g77780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77781 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1944.g77781 ⟨a77780, trivial, trivial, trivial, trivial, trivial⟩

theorem a77782 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1944.g77782 ⟨a77781, a77779, trivial, trivial⟩

theorem a77783 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1944.g77783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77784 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1944.g77784 ⟨a77783, a77782, trivial⟩

theorem a77785 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1944.g77785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77786 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1944.g77786 ⟨a77785, trivial, a77784, trivial⟩

theorem a77787 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1944.g77787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77788 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1944.g77788 ⟨trivial, a77787, trivial⟩

theorem a77789 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1944.g77789 ⟨trivial, a77788, trivial, trivial, trivial, trivial, trivial⟩

theorem a77790 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1944.g77790 ⟨a77789, trivial, trivial, trivial⟩

theorem a77791 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1944.g77791 ⟨trivial, a77790, trivial⟩

theorem a77792 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1944.g77792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77793 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1944.g77793 ⟨a77792, a77791, trivial⟩

theorem a77794 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1944.g77794 ⟨trivial, a77793, trivial⟩

theorem a77795 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1944.g77795 ⟨trivial, trivial, trivial, trivial⟩

theorem a77796 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1944.g77796 ⟨trivial, trivial, trivial, a77795, trivial⟩

theorem a77797 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1944.g77797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1944.g77798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77799 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1944.g77799 ⟨trivial, a77798, trivial⟩

theorem a77800 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1945.g77800 ⟨trivial, a77799, trivial, trivial⟩

theorem a77801 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77801 ⟨trivial, a77800, trivial⟩

theorem a77802 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77802 ⟨trivial, a77801, trivial⟩

theorem a77803 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77803 ⟨trivial, a77802, trivial⟩

theorem a77804 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1945.g77804 ⟨trivial, trivial, trivial, trivial⟩

theorem a77805 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77805 ⟨trivial, a77804, trivial⟩

theorem a77806 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1945.g77806 ⟨trivial, trivial, trivial⟩

theorem a77807 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1945.g77807 ⟨a77806, trivial⟩

theorem a77808 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1945.g77808 ⟨a77807, trivial⟩

theorem a77809 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1945.g77809 ⟨trivial, a77808, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77810 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1945.g77810 ⟨a77809, a77805, a77803, a77797, trivial, trivial, trivial, a77796, trivial⟩

theorem a77811 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1945.g77811 ⟨a77810, a77794, trivial, trivial, a77786, trivial⟩

theorem a77812 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1945.g77812 ⟨a77811, a77778, trivial⟩

theorem a77813 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1945.g77813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77814 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1945.g77814 ⟨a77813, trivial, trivial⟩

theorem a77815 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77815 ⟨trivial, a77814, trivial⟩

theorem a77816 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77816 ⟨trivial, a77815, trivial⟩

theorem a77817 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77817 ⟨trivial, a77816, trivial⟩

theorem a77818 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77818 ⟨trivial, a77817, trivial⟩

theorem a77819 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1945.g77819 ⟨a77818, a77812, trivial⟩

theorem a77820 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1945.g77820 ⟨trivial, trivial, trivial⟩

theorem a77821 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1945.g77821 ⟨a77820, trivial⟩

theorem a77822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1945.g77822 ⟨trivial, a77821, trivial, trivial, trivial⟩

theorem a77823 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1945.g77823 ⟨trivial, trivial, a77822, trivial⟩

theorem a77824 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1945.g77824 ⟨trivial, trivial, trivial, trivial⟩

theorem a77825 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1945.g77825 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1945.g77826 ⟨a77825, a77824, trivial, trivial, trivial⟩

theorem a77827 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1945.g77827 ⟨a77826, a77823, trivial⟩

theorem a77828 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77828 ⟨trivial, a77827, trivial⟩

theorem a77829 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77829 ⟨trivial, a77828, trivial⟩

theorem a77830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1945.g77830 ⟨trivial, trivial, trivial, trivial⟩

theorem a77831 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1945.g77831 ⟨trivial, trivial, trivial, trivial, trivial, a77830, trivial⟩

theorem a77832 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1945.g77832 ⟨a77831, a77829, trivial⟩

theorem a77833 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1945.g77833 ⟨trivial, trivial, trivial, trivial⟩

theorem a77834 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block1945.g77834 ⟨trivial, trivial, trivial, a77833, trivial, trivial⟩

theorem a77835 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1945.g77835 ⟨trivial, trivial, trivial⟩

theorem a77836 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77836 ⟨trivial, a77835, trivial⟩

theorem a77837 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1945.g77837 ⟨trivial, a77836, trivial⟩

theorem a77838 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1945.g77838 ⟨trivial, trivial, a77837, trivial⟩

theorem a77839 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1945.g77839 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1946.g77840 ⟨trivial, trivial, a77839, trivial⟩

theorem a77841 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1946.g77841 ⟨trivial, trivial, trivial, trivial⟩

theorem a77842 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1946.g77842 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77843 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1946.g77843 ⟨a77842, a77841, trivial, trivial, trivial⟩

theorem a77844 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1946.g77844 ⟨a77843, a77840, trivial⟩

theorem a77845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1946.g77845 ⟨trivial, trivial, trivial, trivial⟩

theorem a77846 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1946.g77846 ⟨a77845, a77844, trivial⟩

theorem a77847 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1946.g77847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77848 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1946.g77848 ⟨a77847, a77846, trivial⟩

theorem a77849 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1946.g77849 ⟨trivial, trivial, trivial, trivial⟩

theorem a77850 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1946.g77850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77851 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1946.g77851 ⟨a77850, trivial⟩

theorem a77852 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77852 ⟨trivial, a77851, trivial⟩

theorem a77853 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77853 ⟨trivial, a77852, trivial⟩

theorem a77854 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1946.g77854 ⟨trivial, a77853, trivial, trivial, trivial, trivial⟩

theorem a77855 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1946.g77855 ⟨a77854, a77849, trivial, trivial⟩

theorem a77856 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1946.g77856 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77857 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1946.g77857 ⟨a77856, a77855, trivial⟩

theorem a77858 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1946.g77858 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77859 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1946.g77859 ⟨a77858, a77857, trivial⟩

theorem a77860 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77860 ⟨trivial, a77859, trivial⟩

theorem a77861 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1946.g77861 ⟨trivial, trivial, trivial, trivial⟩

theorem a77862 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1946.g77862 ⟨trivial, trivial, trivial, trivial⟩

theorem a77863 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77863 ⟨trivial, a77862, trivial⟩

theorem a77864 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1946.g77864 ⟨trivial, a77863, trivial, trivial, trivial, a77861, trivial⟩

theorem a77865 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1946.g77865 ⟨a77864, a77860, a77848, trivial⟩

theorem a77866 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77866 ⟨trivial, a77865, trivial⟩

theorem a77867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1946.g77867 ⟨trivial, trivial, trivial⟩

theorem a77868 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77868 ⟨trivial, a77867, trivial⟩

theorem a77869 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77869 ⟨trivial, a77868, trivial⟩

theorem a77870 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1946.g77870 ⟨trivial, trivial, trivial⟩

theorem a77871 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1946.g77871 ⟨trivial, a77870, a77869, trivial⟩

theorem a77872 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1946.g77872 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77873 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1946.g77873 ⟨trivial, trivial, trivial, trivial⟩

theorem a77874 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1946.g77874 ⟨trivial, trivial, trivial, trivial⟩

theorem a77875 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77875 ⟨trivial, a77874, trivial⟩

theorem a77876 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1946.g77876 ⟨trivial, trivial, a77875, trivial⟩

theorem a77877 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77877 ⟨trivial, a77876, trivial⟩

theorem a77878 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1946.g77878 ⟨trivial, a77877, trivial, a77873, trivial⟩

theorem a77879 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1946.g77879 ⟨trivial, a77878, trivial⟩

theorem a77880 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1947.g77880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77881 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block1947.g77881 ⟨a77880, a77879, trivial, trivial, a77872, trivial, trivial, trivial, a77871, trivial⟩

theorem a77882 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1947.g77882 ⟨a77881, a77866, a77838, a77834, trivial, trivial, a77832, trivial⟩

theorem a77883 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1947.g77883 ⟨a77882, a77819, a77707, trivial⟩

theorem a77884 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1947.g77884 ⟨trivial, trivial, trivial⟩

theorem a77885 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1947.g77885 ⟨trivial, trivial, trivial⟩

theorem a77886 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1947.g77886 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77887 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1947.g77887 ⟨a77886, a77885, trivial⟩

theorem a77888 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1947.g77888 ⟨trivial, trivial, a77887, trivial⟩

theorem a77889 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1947.g77889 ⟨trivial, trivial, trivial⟩

theorem a77890 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1947.g77890 ⟨a77889, trivial⟩

theorem a77891 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1947.g77891 ⟨a77890, trivial⟩

theorem a77892 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1947.g77892 ⟨trivial, a77891, trivial⟩

theorem a77893 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1947.g77893 ⟨trivial, a77892, trivial⟩

theorem a77894 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1947.g77894 ⟨trivial, a77893, trivial⟩

theorem a77895 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1947.g77895 ⟨trivial, a77894, a77888, trivial⟩

theorem a77896 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1947.g77896 ⟨trivial, trivial, trivial⟩

theorem a77897 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1947.g77897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77898 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1947.g77898 ⟨a77897, a77896, trivial⟩

theorem a77899 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1947.g77899 ⟨trivial, trivial, a77898, trivial⟩

theorem a77900 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1947.g77900 ⟨trivial, trivial, trivial⟩

theorem a77901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1947.g77901 ⟨a77900, trivial⟩

theorem a77902 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1947.g77902 ⟨trivial, a77901, trivial⟩

theorem a77903 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1947.g77903 ⟨trivial, a77902, trivial⟩

theorem a77904 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1947.g77904 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77905 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1947.g77905 ⟨a77904, a77903, trivial⟩

theorem a77906 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1947.g77906 ⟨trivial, a77905, trivial⟩

theorem a77907 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1947.g77907 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77908 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1947.g77908 ⟨a77907, a77906, a77899, a77895, a77884, trivial⟩

theorem a77909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1947.g77909 ⟨trivial, trivial, trivial⟩

theorem a77910 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1947.g77910 ⟨a77909, trivial⟩

theorem a77911 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1947.g77911 ⟨trivial, a77910, trivial⟩

theorem a77912 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1947.g77912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1947.g77913 ⟨a77912, trivial, trivial, trivial, trivial⟩

theorem a77914 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1947.g77914 ⟨a77913, a77911, trivial⟩

theorem a77915 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1947.g77915 ⟨trivial, trivial, trivial, trivial⟩

theorem a77916 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1947.g77916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77917 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1947.g77917 ⟨trivial, trivial, trivial⟩

theorem a77918 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1947.g77918 ⟨a77917, trivial⟩

theorem a77919 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1947.g77919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
