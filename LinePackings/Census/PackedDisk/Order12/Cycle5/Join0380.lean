module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1520
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1521
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1522
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1523
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0379

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a60800 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1520.g60800 ⟨a60799, a60792, trivial⟩

theorem a60801 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60801 ⟨trivial, a60800, trivial⟩

theorem a60802 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1520.g60802 ⟨trivial, trivial, trivial, trivial⟩

theorem a60803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60803 ⟨trivial, a60802, trivial⟩

theorem a60804 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1520.g60804 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60805 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1520.g60805 ⟨a60804, a60803, trivial, trivial⟩

theorem a60806 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1520.g60806 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60807 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1520.g60807 ⟨a60806, a60805, trivial⟩

theorem a60808 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1520.g60808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60809 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1520.g60809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60810 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60810 ⟨trivial, a60809, trivial⟩

theorem a60811 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1520.g60811 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60812 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1520.g60812 ⟨trivial, trivial, trivial, trivial, trivial, a60811, trivial⟩

theorem a60813 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1520.g60813 ⟨a60812, a60810, a60808, trivial⟩

theorem a60814 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60814 ⟨trivial, a60813, trivial⟩

theorem a60815 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1520.g60815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60816 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1520.g60816 ⟨trivial, trivial, a60815, trivial⟩

theorem a60817 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1520.g60817 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60818 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1520.g60818 ⟨a60817, trivial⟩

theorem a60819 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1520.g60819 ⟨trivial, a60818, trivial, trivial, trivial, a60816, trivial⟩

theorem a60820 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1520.g60820 ⟨a60819, a60814, trivial, trivial, trivial, a60807, trivial⟩

theorem a60821 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1520.g60821 ⟨a60820, a60801, trivial, trivial, trivial⟩

theorem a60822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1520.g60822 ⟨a60821, trivial, trivial⟩

theorem a60823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1520.g60823 ⟨trivial, trivial, trivial⟩

theorem a60824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1520.g60824 ⟨trivial, trivial, a60823, trivial⟩

theorem a60825 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1520.g60825 ⟨trivial, trivial, trivial, trivial⟩

theorem a60826 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1520.g60826 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60827 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1520.g60827 ⟨a60826, a60825, trivial⟩

theorem a60828 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60828 ⟨trivial, a60827, trivial⟩

theorem a60829 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1520.g60829 ⟨trivial, trivial, trivial, trivial⟩

theorem a60830 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60830 ⟨trivial, a60829, trivial⟩

theorem a60831 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1520.g60831 ⟨trivial, a60830, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60832 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1520.g60832 ⟨a60831, a60828, trivial, trivial, trivial, a60824, trivial⟩

theorem a60833 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1520.g60833 ⟨a60832, trivial, trivial⟩

theorem a60834 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1520.g60834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60835 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1520.g60835 ⟨a60834, trivial, trivial⟩

theorem a60836 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60836 ⟨trivial, a60835, trivial⟩

theorem a60837 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60837 ⟨trivial, a60836, trivial⟩

theorem a60838 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1520.g60838 ⟨trivial, trivial, trivial, trivial⟩

theorem a60839 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1520.g60839 ⟨trivial, a60838, trivial⟩

theorem a60840 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1521.g60840 ⟨trivial, a60839, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60841 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1521.g60841 ⟨a60840, a60837, trivial, trivial⟩

theorem a60842 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1521.g60842 ⟨trivial, trivial, trivial, trivial⟩

theorem a60843 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1521.g60843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60844 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1521.g60844 ⟨a60843, trivial, a60842, trivial⟩

theorem a60845 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60845 ⟨trivial, a60844, trivial⟩

theorem a60846 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1521.g60846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60847 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1521.g60847 ⟨a60846, a60845, trivial, trivial, trivial⟩

theorem a60848 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60848 ⟨trivial, a60847, trivial⟩

theorem a60849 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1521.g60849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60850 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1521.g60850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60851 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60851 ⟨trivial, a60850, trivial⟩

theorem a60852 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1521.g60852 ⟨trivial, a60851, trivial, trivial, trivial, trivial⟩

theorem a60853 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60853 ⟨trivial, a60852, trivial⟩

theorem a60854 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1521.g60854 ⟨trivial, a60853, trivial, trivial, trivial, trivial, a60849, trivial⟩

theorem a60855 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1521.g60855 ⟨a60854, a60848, trivial, trivial, trivial, a60841, trivial⟩

theorem a60856 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1521.g60856 ⟨a60855, trivial, trivial, a60833, trivial⟩

theorem a60857 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1521.g60857 ⟨a60856, a60822, trivial⟩

theorem a60858 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1521.g60858 ⟨trivial, trivial, trivial⟩

theorem a60859 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60859 ⟨trivial, a60858, trivial⟩

theorem a60860 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1521.g60860 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60861 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1521.g60861 ⟨a60860, a60859, trivial⟩

theorem a60862 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1521.g60862 ⟨trivial, trivial, trivial, trivial⟩

theorem a60863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1521.g60863 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60864 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1521.g60864 ⟨a60863, trivial, trivial⟩

theorem a60865 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1521.g60865 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60866 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1521.g60866 ⟨a60865, a60864, trivial⟩

theorem a60867 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60867 ⟨trivial, a60866, trivial⟩

theorem a60868 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1521.g60868 ⟨trivial, trivial, trivial, trivial⟩

theorem a60869 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1521.g60869 ⟨trivial, trivial, trivial, trivial⟩

theorem a60870 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60870 ⟨trivial, a60869, trivial⟩

theorem a60871 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1521.g60871 ⟨trivial, a60870, trivial, trivial, trivial, trivial, trivial, a60868, trivial⟩

theorem a60872 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1521.g60872 ⟨a60871, a60867, a60862, trivial, trivial, a60861, trivial⟩

theorem a60873 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1521.g60873 ⟨a60872, trivial, trivial⟩

theorem a60874 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1521.g60874 ⟨trivial, trivial, trivial, trivial⟩

theorem a60875 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1521.g60875 ⟨trivial, trivial, trivial⟩

theorem a60876 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60876 ⟨trivial, a60875, trivial⟩

theorem a60877 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1521.g60877 ⟨trivial, a60876, trivial⟩

theorem a60878 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1521.g60878 ⟨trivial, trivial, trivial⟩

theorem a60879 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1521.g60879 ⟨trivial, a60878, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60880 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1522.g60880 ⟨a60879, a60877, trivial, trivial, trivial, a60874, trivial⟩

theorem a60881 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1522.g60881 ⟨a60880, trivial, trivial⟩

theorem a60882 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60882 ⟨trivial, a60881, trivial⟩

theorem a60883 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1522.g60883 ⟨trivial, trivial, trivial⟩

theorem a60884 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60884 ⟨trivial, a60883, trivial⟩

theorem a60885 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60885 ⟨trivial, a60884, trivial⟩

theorem a60886 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1522.g60886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60887 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1522.g60887 ⟨a60886, a60885, trivial, trivial⟩

theorem a60888 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1522.g60888 ⟨trivial, trivial, trivial⟩

theorem a60889 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60889 ⟨trivial, a60888, trivial⟩

theorem a60890 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60890 ⟨trivial, a60889, trivial⟩

theorem a60891 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1522.g60891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60892 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1522.g60892 ⟨a60891, a60890, trivial, trivial⟩

theorem a60893 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60893 ⟨trivial, a60892, trivial⟩

theorem a60894 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1522.g60894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60895 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1522.g60895 ⟨a60894, a60893, trivial, trivial, trivial, a60887, trivial⟩

theorem a60896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1522.g60896 ⟨a60895, a60882, a60873, trivial⟩

theorem a60897 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1522.g60897 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60898 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1522.g60898 ⟨a60897, trivial, trivial⟩

theorem a60899 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1522.g60899 ⟨trivial, trivial, trivial, trivial⟩

theorem a60900 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1522.g60900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60901 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1522.g60901 ⟨a60900, trivial, trivial, trivial, a60899, trivial⟩

theorem a60902 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1522.g60902 ⟨a60901, a60898, trivial⟩

theorem a60903 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60903 ⟨trivial, a60902, trivial⟩

theorem a60904 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1522.g60904 ⟨trivial, trivial, trivial⟩

theorem a60905 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1522.g60905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60906 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1522.g60906 ⟨a60905, a60904, trivial⟩

theorem a60907 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1522.g60907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60908 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1522.g60908 ⟨a60907, trivial, trivial, trivial⟩

theorem a60909 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60909 ⟨trivial, a60908, trivial⟩

theorem a60910 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1522.g60910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60911 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60911 ⟨trivial, a60910, trivial⟩

theorem a60912 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1522.g60912 ⟨trivial, a60911, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60913 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1522.g60913 ⟨a60912, a60909, trivial, trivial, trivial, a60906, trivial⟩

theorem a60914 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1522.g60914 ⟨a60913, a60903, trivial, trivial⟩

theorem a60915 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1522.g60915 ⟨trivial, trivial, trivial⟩

theorem a60916 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1522.g60916 ⟨trivial, a60915, trivial⟩

theorem a60917 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1522.g60917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60918 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1522.g60918 ⟨a60917, a60916, trivial, trivial, trivial⟩

theorem a60919 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1522.g60919 ⟨trivial, trivial, trivial, trivial⟩

theorem a60920 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60920 ⟨trivial, a60919, trivial⟩

theorem a60921 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1523.g60921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60922 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1523.g60922 ⟨a60921, a60920, trivial, trivial, trivial⟩

theorem a60923 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60923 ⟨trivial, a60922, trivial⟩

theorem a60924 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1523.g60924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60925 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1523.g60925 ⟨a60924, a60923, trivial, trivial, a60918, trivial⟩

theorem a60926 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1523.g60926 ⟨a60925, a60914, trivial⟩

theorem a60927 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1523.g60927 ⟨trivial, trivial, trivial⟩

theorem a60928 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60928 ⟨trivial, a60927, trivial⟩

theorem a60929 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1523.g60929 ⟨a60928, a60926, trivial⟩

theorem a60930 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1523.g60930 ⟨trivial, trivial, trivial⟩

theorem a60931 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1523.g60931 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60932 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1523.g60932 ⟨a60931, a60930, trivial⟩

theorem a60933 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60933 ⟨trivial, a60932, trivial⟩

theorem a60934 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1523.g60934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60935 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1523.g60935 ⟨a60934, a60933, trivial, trivial⟩

theorem a60936 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1523.g60936 ⟨trivial, trivial, trivial⟩

theorem a60937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60937 ⟨trivial, a60936, trivial⟩

theorem a60938 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60938 ⟨trivial, a60937, trivial⟩

theorem a60939 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1523.g60939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60940 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1523.g60940 ⟨a60939, a60938, trivial, trivial⟩

theorem a60941 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60941 ⟨trivial, a60940, trivial⟩

theorem a60942 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1523.g60942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a60943 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1523.g60943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a60942, trivial⟩

theorem a60944 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1523.g60944 ⟨a60943, a60941, trivial, a60935, trivial⟩

theorem a60945 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1523.g60945 ⟨trivial, trivial, trivial⟩

theorem a60946 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1523.g60946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60947 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1523.g60947 ⟨a60946, a60945, trivial⟩

theorem a60948 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60948 ⟨trivial, a60947, trivial⟩

theorem a60949 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1523.g60949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60950 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1523.g60950 ⟨a60949, a60948, trivial, trivial, trivial⟩

theorem a60951 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1523.g60951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60952 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1523.g60952 ⟨a60951, trivial, trivial⟩

theorem a60953 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60953 ⟨trivial, a60952, trivial⟩

theorem a60954 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1523.g60954 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60955 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1523.g60955 ⟨a60954, a60953, trivial, trivial, trivial⟩

theorem a60956 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1523.g60956 ⟨trivial, a60955, trivial⟩

theorem a60957 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1523.g60957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a60958 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1523.g60958 ⟨trivial, trivial, trivial, trivial, trivial, a60957, trivial⟩

theorem a60959 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1523.g60959 ⟨a60958, a60956, a60950, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
