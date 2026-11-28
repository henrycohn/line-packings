module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1544
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1545
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1546
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1547
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0385

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a61760 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1544.g61760 ⟨trivial, a61759, trivial⟩

theorem a61761 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1544.g61761 ⟨trivial, a61760, trivial⟩

theorem a61762 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1544.g61762 ⟨trivial, trivial, trivial⟩

theorem a61763 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1544.g61763 ⟨trivial, a61762, trivial, trivial⟩

theorem a61764 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1544.g61764 ⟨trivial, a61763, trivial⟩

theorem a61765 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1544.g61765 ⟨trivial, a61764, trivial⟩

theorem a61766 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1544.g61766 ⟨trivial, trivial, trivial⟩

theorem a61767 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1544.g61767 ⟨trivial, a61766, trivial, trivial, trivial⟩

theorem a61768 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1544.g61768 ⟨trivial, a61767, trivial⟩

theorem a61769 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1544.g61769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61770 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1544.g61770 ⟨a61769, a61768, a61765, a61761, trivial, trivial, trivial, a61757, trivial⟩

theorem a61771 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1544.g61771 ⟨a61770, a61754, a61748, a61744, trivial, trivial, a61739, trivial⟩

theorem a61772 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1544.g61772 ⟨a61771, a61725, a61714, trivial, a61712, trivial⟩

theorem a61773 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1544.g61773 ⟨a61772, a61681, trivial⟩

theorem a61774 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1544.g61774 ⟨trivial, trivial, trivial⟩

theorem a61775 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1544.g61775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61776 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1544.g61776 ⟨a61775, a61774, trivial⟩

theorem a61777 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1544.g61777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61778 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1544.g61778 ⟨a61777, trivial, trivial, trivial, trivial, trivial⟩

theorem a61779 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1544.g61779 ⟨a61778, a61776, trivial⟩

theorem a61780 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1544.g61780 ⟨trivial, a61779, trivial⟩

theorem a61781 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1544.g61781 ⟨a61780, a61773, trivial⟩

theorem a61782 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1544.g61782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61783 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1544.g61783 ⟨a61782, trivial⟩

theorem a61784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1544.g61784 ⟨a61783, trivial, trivial, trivial⟩

theorem a61785 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1544.g61785 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61786 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1544.g61786 ⟨a61785, trivial⟩

theorem a61787 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1544.g61787 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61788 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1544.g61788 ⟨a61787, trivial⟩

theorem a61789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1544.g61789 ⟨a61788, a61786, trivial, trivial, trivial⟩

theorem a61790 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1544.g61790 ⟨a61789, a61784, trivial⟩

theorem a61791 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1544.g61791 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1544.g61792 ⟨a61791, trivial, trivial, trivial⟩

theorem a61793 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1544.g61793 ⟨a61792, a61790, trivial⟩

theorem a61794 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1544.g61794 ⟨trivial, trivial, trivial, trivial⟩

theorem a61795 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1544.g61795 ⟨a61794, a61793, trivial⟩

theorem a61796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1544.g61796 ⟨trivial, trivial, trivial⟩

theorem a61797 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1544.g61797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61798 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1544.g61798 ⟨a61797, trivial, trivial, a61796, trivial⟩

theorem a61799 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1544.g61799 ⟨a61798, a61795, trivial⟩

theorem a61800 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1545.g61800 ⟨trivial, trivial, trivial, trivial⟩

theorem a61801 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61801 ⟨trivial, a61800, trivial⟩

theorem a61802 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61802 ⟨trivial, a61801, trivial⟩

theorem a61803 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61803 ⟨trivial, a61802, trivial⟩

theorem a61804 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1545.g61804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1545.g61805 ⟨a61804, trivial, a61803, trivial⟩

theorem a61806 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1545.g61806 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61807 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1545.g61807 ⟨trivial, trivial, trivial⟩

theorem a61808 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61808 ⟨trivial, a61807, trivial⟩

theorem a61809 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61809 ⟨trivial, a61808, trivial⟩

theorem a61810 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61810 ⟨trivial, a61809, trivial⟩

theorem a61811 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1545.g61811 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61812 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1545.g61812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a61811, trivial⟩

theorem a61813 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1545.g61813 ⟨a61812, a61810, a61806, trivial, trivial, a61805, trivial⟩

theorem a61814 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1545.g61814 ⟨a61813, a61799, trivial⟩

theorem a61815 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1545.g61815 ⟨trivial, trivial, trivial⟩

theorem a61816 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1545.g61816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61817 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1545.g61817 ⟨a61816, trivial, trivial⟩

theorem a61818 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1545.g61818 ⟨trivial, trivial, trivial, trivial⟩

theorem a61819 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1545.g61819 ⟨a61818, a61817, trivial⟩

theorem a61820 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1545.g61820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61821 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1545.g61821 ⟨a61820, trivial, trivial, trivial⟩

theorem a61822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1545.g61822 ⟨a61821, a61819, trivial⟩

theorem a61823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1545.g61823 ⟨trivial, trivial, trivial⟩

theorem a61824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61824 ⟨trivial, a61823, trivial⟩

theorem a61825 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1545.g61825 ⟨trivial, trivial, trivial⟩

theorem a61826 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61826 ⟨trivial, a61825, trivial⟩

theorem a61827 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1545.g61827 ⟨trivial, trivial, trivial, trivial⟩

theorem a61828 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1545.g61828 ⟨trivial, a61827, trivial⟩

theorem a61829 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1545.g61829 ⟨trivial, a61828, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61830 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1545.g61830 ⟨a61829, a61826, trivial, trivial, a61824, trivial⟩

theorem a61831 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1545.g61831 ⟨a61830, a61822, trivial⟩

theorem a61832 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1545.g61832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61833 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1545.g61833 ⟨a61832, trivial, trivial, trivial⟩

theorem a61834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1545.g61834 ⟨a61833, trivial, trivial⟩

theorem a61835 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1545.g61835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61836 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1545.g61836 ⟨a61835, a61834, trivial⟩

theorem a61837 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1545.g61837 ⟨trivial, trivial, trivial, trivial⟩

theorem a61838 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1545.g61838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61839 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1545.g61839 ⟨a61838, trivial, trivial, trivial, a61837, trivial⟩

theorem a61840 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1546.g61840 ⟨a61839, a61836, trivial⟩

theorem a61841 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61841 ⟨trivial, a61840, trivial⟩

theorem a61842 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1546.g61842 ⟨trivial, trivial, trivial⟩

theorem a61843 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61843 ⟨trivial, a61842, trivial⟩

theorem a61844 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1546.g61844 ⟨trivial, trivial, trivial⟩

theorem a61845 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61845 ⟨trivial, a61844, trivial⟩

theorem a61846 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1546.g61846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61847 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1546.g61847 ⟨a61846, a61845, a61843, trivial⟩

theorem a61848 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1546.g61848 ⟨trivial, trivial, trivial⟩

theorem a61849 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1546.g61849 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61850 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1546.g61850 ⟨a61849, trivial, a61848, trivial⟩

theorem a61851 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61851 ⟨trivial, a61850, trivial⟩

theorem a61852 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1546.g61852 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61853 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1546.g61853 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61854 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61854 ⟨trivial, a61853, trivial⟩

theorem a61855 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1546.g61855 ⟨trivial, a61854, trivial, trivial, trivial, trivial, trivial, a61852, trivial⟩

theorem a61856 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1546.g61856 ⟨a61855, a61851, trivial, trivial, trivial, a61847, trivial⟩

theorem a61857 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1546.g61857 ⟨a61856, a61841, a61831, trivial⟩

theorem a61858 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1546.g61858 ⟨trivial, trivial, trivial, trivial⟩

theorem a61859 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61859 ⟨trivial, a61858, trivial⟩

theorem a61860 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1546.g61860 ⟨a61859, a61857, trivial⟩

theorem a61861 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1546.g61861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61862 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61862 ⟨trivial, a61861, trivial⟩

theorem a61863 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61863 ⟨trivial, a61862, trivial⟩

theorem a61864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61864 ⟨trivial, a61863, trivial⟩

theorem a61865 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61865 ⟨trivial, a61864, trivial⟩

theorem a61866 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1546.g61866 ⟨trivial, trivial, trivial⟩

theorem a61867 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61867 ⟨trivial, a61866, trivial⟩

theorem a61868 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61868 ⟨trivial, a61867, trivial⟩

theorem a61869 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1546.g61869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61870 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1546.g61870 ⟨a61869, a61868, a61865, trivial⟩

theorem a61871 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1546.g61871 ⟨trivial, trivial, trivial⟩

theorem a61872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1546.g61872 ⟨trivial, trivial, trivial⟩

theorem a61873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61873 ⟨trivial, a61872, trivial⟩

theorem a61874 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1546.g61874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61875 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1546.g61875 ⟨a61874, a61873, a61871, trivial⟩

theorem a61876 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1546.g61876 ⟨trivial, trivial, trivial⟩

theorem a61877 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1546.g61877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61878 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1546.g61878 ⟨a61877, trivial, a61876, trivial⟩

theorem a61879 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1546.g61879 ⟨trivial, a61878, trivial⟩

theorem a61880 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1547.g61880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61881 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1547.g61881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61882 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61882 ⟨trivial, a61881, trivial⟩

theorem a61883 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1547.g61883 ⟨trivial, a61882, trivial, trivial, trivial, trivial, a61880, trivial⟩

theorem a61884 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1547.g61884 ⟨a61883, a61879, trivial, a61875, trivial⟩

theorem a61885 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61885 ⟨trivial, a61884, trivial⟩

theorem a61886 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1547.g61886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61887 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1547.g61887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61888 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1547.g61888 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61889 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61889 ⟨trivial, a61888, trivial⟩

theorem a61890 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1547.g61890 ⟨trivial, a61889, trivial, trivial, a61887, trivial⟩

theorem a61891 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61891 ⟨trivial, a61890, trivial⟩

theorem a61892 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1547.g61892 ⟨trivial, a61891, trivial, trivial, trivial, trivial, a61886, trivial⟩

theorem a61893 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1547.g61893 ⟨a61892, a61885, trivial, trivial, trivial, trivial, a61870, trivial⟩

theorem a61894 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1547.g61894 ⟨a61893, a61860, a61815, trivial, trivial, a61814, trivial⟩

theorem a61895 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1547.g61895 ⟨a61894, a61781, trivial, trivial⟩

theorem a61896 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1547.g61896 ⟨trivial, trivial, trivial⟩

theorem a61897 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1547.g61897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61898 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1547.g61898 ⟨a61897, a61896, trivial⟩

theorem a61899 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61899 ⟨trivial, a61898, trivial⟩

theorem a61900 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1547.g61900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61901 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1547.g61901 ⟨a61900, a61899, trivial, trivial⟩

theorem a61902 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1547.g61902 ⟨trivial, trivial, trivial⟩

theorem a61903 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61903 ⟨trivial, a61902, trivial⟩

theorem a61904 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61904 ⟨trivial, a61903, trivial⟩

theorem a61905 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61905 ⟨trivial, a61904, trivial⟩

theorem a61906 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1547.g61906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61907 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1547.g61907 ⟨a61906, trivial, trivial, trivial, trivial⟩

theorem a61908 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1547.g61908 ⟨a61907, a61905, trivial⟩

theorem a61909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1547.g61909 ⟨trivial, trivial, trivial⟩

theorem a61910 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61910 ⟨trivial, a61909, trivial⟩

theorem a61911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1547.g61911 ⟨trivial, trivial, a61910, trivial⟩

theorem a61912 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1547.g61912 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61913 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1547.g61913 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61914 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1547.g61914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a61913, trivial⟩

theorem a61915 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 22 Block1547.g61915 ⟨a61914, trivial, a61912, trivial, trivial, a61911, trivial⟩

theorem a61916 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1547.g61916 ⟨a61915, a61908, trivial⟩

theorem a61917 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61917 ⟨trivial, a61916, trivial⟩

theorem a61918 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1547.g61918 ⟨trivial, trivial, trivial⟩

theorem a61919 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1547.g61919 ⟨trivial, a61918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
