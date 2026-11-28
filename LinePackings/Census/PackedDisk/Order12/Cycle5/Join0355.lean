module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1420
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1421
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1422
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1423
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0353
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0354

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a56800 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1420.g56800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56801 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56801 ⟨trivial, a56800, trivial⟩

theorem a56802 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1420.g56802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56803 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1420.g56803 ⟨a56802, a56801, a56799, trivial, trivial, trivial, a56798, trivial⟩

theorem a56804 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1420.g56804 ⟨a56803, a56796, a56790, a56787, trivial, trivial, a56785, trivial⟩

theorem a56805 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 5 Block1420.g56805 ⟨a56804, trivial, a56778, trivial, trivial⟩

theorem a56806 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1420.g56806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56807 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1420.g56807 ⟨a56806, trivial, trivial, trivial, trivial⟩

theorem a56808 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56808 ⟨trivial, a56807, trivial⟩

theorem a56809 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1420.g56809 ⟨a56808, a56805, trivial⟩

theorem a56810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1420.g56810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56811 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56811 ⟨trivial, a56810, trivial⟩

theorem a56812 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1420.g56812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56813 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1420.g56813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56814 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56814 ⟨trivial, a56813, trivial⟩

theorem a56815 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1420.g56815 ⟨trivial, trivial, a56814, trivial⟩

theorem a56816 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1420.g56816 ⟨trivial, trivial, trivial, trivial⟩

theorem a56817 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56817 ⟨trivial, a56816, trivial⟩

theorem a56818 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1420.g56818 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56819 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1420.g56819 ⟨a56818, a56817, trivial, trivial, trivial, trivial, trivial, a56815, trivial⟩

theorem a56820 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 9 Block1420.g56820 ⟨a56819, trivial, a56812, a56811, trivial, trivial⟩

theorem a56821 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1420.g56821 ⟨trivial, trivial, trivial, trivial⟩

theorem a56822 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1420.g56822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56823 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56823 ⟨trivial, a56822, trivial⟩

theorem a56824 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1420.g56824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56825 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1420.g56825 ⟨a56824, trivial, a56823, trivial⟩

theorem a56826 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56826 ⟨trivial, a56825, trivial⟩

theorem a56827 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1420.g56827 ⟨trivial, trivial, trivial⟩

theorem a56828 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1420.g56828 ⟨trivial, trivial, trivial, a56827, trivial⟩

theorem a56829 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1420.g56829 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56830 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56830 ⟨trivial, a56829, trivial⟩

theorem a56831 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1420.g56831 ⟨trivial, a56830, trivial, trivial, trivial, trivial, trivial, a56828, trivial⟩

theorem a56832 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 5 Block1420.g56832 ⟨a56831, a56826, trivial, a56821, trivial, trivial⟩

theorem a56833 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56833 ⟨trivial, a56832, trivial⟩

theorem a56834 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1420.g56834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56835 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1420.g56835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56836 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56836 ⟨trivial, a56835, trivial⟩

theorem a56837 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1420.g56837 ⟨trivial, a56836, trivial, trivial, trivial, trivial, trivial⟩

theorem a56838 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1420.g56838 ⟨trivial, a56837, trivial⟩

theorem a56839 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1420.g56839 ⟨trivial, a56838, trivial, trivial, trivial, trivial, trivial, a56834, trivial⟩

theorem a56840 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1421.g56840 ⟨a56839, a56833, trivial, trivial, trivial, trivial, a56820, trivial⟩

theorem a56841 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1421.g56841 ⟨a56840, a56809, a56772, trivial, trivial⟩

theorem a56842 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1421.g56842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56843 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1421.g56843 ⟨a56842, trivial, trivial, trivial, trivial⟩

theorem a56844 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1421.g56844 ⟨trivial, a56843, trivial⟩

theorem a56845 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1421.g56845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56846 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1421.g56846 ⟨a56845, a56844, trivial, trivial, trivial⟩

theorem a56847 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1421.g56847 ⟨trivial, a56846, trivial⟩

theorem a56848 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1421.g56848 ⟨a56847, a56841, trivial⟩

theorem a56849 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1421.g56849 ⟨trivial, trivial, trivial, trivial⟩

theorem a56850 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1421.g56850 ⟨trivial, trivial, trivial, a56849, trivial⟩

theorem a56851 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1421.g56851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56852 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1421.g56852 ⟨a56851, trivial, trivial, trivial⟩

theorem a56853 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1421.g56853 ⟨trivial, trivial, a56852, trivial⟩

theorem a56854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1421.g56854 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56855 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1421.g56855 ⟨trivial, trivial, a56854, trivial⟩

theorem a56856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1421.g56856 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56857 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1421.g56857 ⟨trivial, a56856, trivial⟩

theorem a56858 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1421.g56858 ⟨trivial, trivial, a56857, trivial⟩

theorem a56859 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1421.g56859 ⟨trivial, trivial, trivial, trivial⟩

theorem a56860 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1421.g56860 ⟨trivial, trivial, trivial, trivial⟩

theorem a56861 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1421.g56861 ⟨trivial, a56860, trivial⟩

theorem a56862 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1421.g56862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56863 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1421.g56863 ⟨a56862, a56861, a56859, trivial, trivial, trivial, trivial, a56858, trivial⟩

theorem a56864 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 5 Block1421.g56864 ⟨a56863, trivial, a56855, trivial, trivial⟩

theorem a56865 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1421.g56865 ⟨trivial, a56864, trivial⟩

theorem a56866 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1421.g56866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56867 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1421.g56867 ⟨a56866, trivial, trivial, trivial, trivial, trivial⟩

theorem a56868 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1421.g56868 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56869 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1421.g56869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56870 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1421.g56870 ⟨trivial, trivial, a56869, trivial⟩

theorem a56871 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1421.g56871 ⟨trivial, trivial, trivial, trivial⟩

theorem a56872 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1421.g56872 ⟨trivial, a56871, trivial⟩

theorem a56873 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1421.g56873 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56874 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1421.g56874 ⟨a56873, a56872, trivial, trivial, trivial, trivial⟩

theorem a56875 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1421.g56875 ⟨trivial, a56874, trivial⟩

theorem a56876 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1421.g56876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56877 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 46 Block1421.g56877 ⟨a56876, a56875, a56870, trivial, a56868, trivial, trivial, trivial, a56867, trivial⟩

theorem a56878 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1421.g56878 ⟨a56877, a56865, a56853, a56850, trivial, trivial⟩

theorem a56879 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1421.g56879 ⟨trivial, trivial, trivial⟩

theorem a56880 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1422.g56880 ⟨trivial, trivial, trivial, trivial⟩

theorem a56881 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1422.g56881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56882 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1422.g56882 ⟨a56881, trivial, trivial, trivial, trivial⟩

theorem a56883 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1422.g56883 ⟨trivial, trivial, a56882, trivial⟩

theorem a56884 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1422.g56884 ⟨trivial, trivial, trivial, trivial⟩

theorem a56885 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1422.g56885 ⟨trivial, trivial, trivial⟩

theorem a56886 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1422.g56886 ⟨trivial, trivial, trivial⟩

theorem a56887 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56887 ⟨trivial, a56886, trivial⟩

theorem a56888 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1422.g56888 ⟨trivial, a56887, a56885, trivial⟩

theorem a56889 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1422.g56889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56890 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56890 ⟨trivial, a56889, trivial⟩

theorem a56891 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1422.g56891 ⟨trivial, trivial, a56890, trivial⟩

theorem a56892 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1422.g56892 ⟨trivial, trivial, trivial, trivial⟩

theorem a56893 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1422.g56893 ⟨trivial, trivial, trivial, trivial⟩

theorem a56894 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56894 ⟨trivial, a56893, trivial⟩

theorem a56895 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1422.g56895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56896 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1422.g56896 ⟨a56895, a56894, a56892, trivial, trivial, trivial, trivial, a56891, trivial⟩

theorem a56897 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 9 Block1422.g56897 ⟨a56896, trivial, a56888, a56884, trivial, trivial⟩

theorem a56898 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56898 ⟨trivial, a56897, trivial⟩

theorem a56899 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1422.g56899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56900 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1422.g56900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56901 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56901 ⟨trivial, a56900, trivial⟩

theorem a56902 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1422.g56902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56903 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1422.g56903 ⟨a56902, a56901, trivial, trivial, trivial, trivial, trivial, a56899, trivial⟩

theorem a56904 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1422.g56904 ⟨a56903, a56898, a56883, a56880, trivial, trivial⟩

theorem a56905 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1422.g56905 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56906 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56906 ⟨trivial, a56905, trivial⟩

theorem a56907 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1422.g56907 ⟨a56906, a56904, trivial⟩

theorem a56908 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1422.g56908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56909 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1422.g56909 ⟨a56908, trivial, trivial, trivial, trivial, trivial⟩

theorem a56910 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56910 ⟨trivial, a56909, trivial⟩

theorem a56911 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1422.g56911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56912 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1422.g56912 ⟨a56911, a56910, trivial, trivial, trivial, trivial, trivial⟩

theorem a56913 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1422.g56913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56914 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56914 ⟨trivial, a56913, trivial⟩

theorem a56915 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1422.g56915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56916 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1422.g56916 ⟨a56915, a56914, trivial, trivial, trivial, trivial, trivial⟩

theorem a56917 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1422.g56917 ⟨trivial, a56916, trivial⟩

theorem a56918 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1422.g56918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56919 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1422.g56919 ⟨a56918, a56917, trivial, trivial, trivial, trivial, trivial, a56912, trivial⟩

theorem a56920 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1423.g56920 ⟨a56919, a56907, a56879, trivial, trivial, trivial, a56878, trivial⟩

theorem a56921 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1423.g56921 ⟨a56920, a56848, trivial, trivial, a56770, trivial⟩

theorem a56922 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1423.g56922 ⟨a56921, a56624, trivial⟩

theorem a56923 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1423.g56923 ⟨a56922, trivial⟩

theorem a56924 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1423.g56924 ⟨trivial, trivial, trivial⟩

theorem a56925 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1423.g56925 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56926 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1423.g56926 ⟨a56925, trivial, trivial, trivial, a56924, trivial⟩

theorem a56927 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1423.g56927 ⟨a56926, trivial, trivial, trivial, trivial⟩

theorem a56928 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1423.g56928 ⟨trivial, trivial, trivial⟩

theorem a56929 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1423.g56929 ⟨trivial, a56928, trivial⟩

theorem a56930 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1423.g56930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56931 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1423.g56931 ⟨a56930, a56929, trivial, trivial, trivial, trivial⟩

theorem a56932 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1423.g56932 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56933 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1423.g56933 ⟨trivial, a56932, trivial⟩

theorem a56934 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1423.g56934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56935 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1423.g56935 ⟨trivial, trivial, trivial, trivial, trivial, a56934, trivial⟩

theorem a56936 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1423.g56936 ⟨a56935, a56933, trivial, trivial, trivial, a56931, trivial⟩

theorem a56937 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1423.g56937 ⟨a56936, trivial, a56927, trivial⟩

theorem a56938 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1423.g56938 ⟨trivial, trivial, trivial, trivial⟩

theorem a56939 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1423.g56939 ⟨trivial, a56938, trivial⟩

theorem a56940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1423.g56940 ⟨a56939, a56937, trivial⟩

theorem a56941 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1423.g56941 ⟨trivial, trivial, trivial, trivial⟩

theorem a56942 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1423.g56942 ⟨trivial, trivial, trivial⟩

theorem a56943 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1423.g56943 ⟨trivial, a56942, a56941, trivial⟩

theorem a56944 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1423.g56944 ⟨a56943, a56940, trivial⟩

theorem a56945 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1423.g56945 ⟨trivial, trivial, trivial⟩

theorem a56946 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1423.g56946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a56947 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1423.g56947 ⟨trivial, a56946, trivial⟩

theorem a56948 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1423.g56948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a56947, trivial⟩

theorem a56949 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 5 Block1423.g56949 ⟨a56948, trivial, a56945, trivial, trivial⟩

theorem a56950 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1423.g56950 ⟨trivial, trivial, trivial⟩

theorem a56951 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1423.g56951 ⟨trivial, a56950, trivial⟩

theorem a56952 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1423.g56952 ⟨trivial, a56951, trivial, trivial, trivial, trivial⟩

theorem a56953 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1423.g56953 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56954 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1423.g56954 ⟨trivial, a56953, trivial⟩

theorem a56955 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1423.g56955 ⟨trivial, a56954, trivial, trivial, trivial, trivial, trivial, a56952, trivial⟩

theorem a56956 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1423.g56956 ⟨a56955, trivial, trivial, a56949, trivial⟩

theorem a56957 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1423.g56957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a56958 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1423.g56958 ⟨a56957, trivial, trivial, trivial, trivial, trivial⟩

theorem a56959 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1423.g56959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
