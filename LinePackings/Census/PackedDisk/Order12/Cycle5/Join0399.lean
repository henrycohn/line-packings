module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1596
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1597
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1598
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1599
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0395
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0397
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0398

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a63840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1596.g63840 ⟨a63839, a63838, trivial⟩

theorem a63841 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1596.g63841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63842 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1596.g63842 ⟨a63841, a63840, trivial⟩

theorem a63843 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1596.g63843 ⟨trivial, trivial, trivial, trivial⟩

theorem a63844 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1596.g63844 ⟨trivial, trivial, trivial, trivial, trivial, a63843, trivial⟩

theorem a63845 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1596.g63845 ⟨a63844, a63842, trivial⟩

theorem a63846 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63846 ⟨trivial, a63845, trivial⟩

theorem a63847 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1596.g63847 ⟨trivial, trivial, trivial⟩

theorem a63848 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1596.g63848 ⟨trivial, trivial, trivial, trivial⟩

theorem a63849 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63849 ⟨trivial, a63848, trivial⟩

theorem a63850 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1596.g63850 ⟨trivial, a63849, trivial, trivial, trivial, trivial, trivial, a63847, trivial⟩

theorem a63851 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1596.g63851 ⟨a63850, a63846, a63837, trivial, trivial⟩

theorem a63852 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1596.g63852 ⟨trivial, trivial, trivial⟩

theorem a63853 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63853 ⟨trivial, a63852, trivial⟩

theorem a63854 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63854 ⟨trivial, a63853, trivial⟩

theorem a63855 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1596.g63855 ⟨trivial, a63854, trivial, trivial⟩

theorem a63856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1596.g63856 ⟨trivial, trivial, trivial⟩

theorem a63857 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63857 ⟨trivial, a63856, trivial⟩

theorem a63858 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1596.g63858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63859 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1596.g63859 ⟨a63858, a63857, trivial⟩

theorem a63860 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63860 ⟨trivial, a63859, trivial⟩

theorem a63861 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1596.g63861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63862 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1596.g63862 ⟨a63861, a63860, a63855, trivial, trivial⟩

theorem a63863 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63863 ⟨trivial, a63862, trivial⟩

theorem a63864 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1596.g63864 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63865 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1596.g63865 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63866 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63866 ⟨trivial, a63865, trivial⟩

theorem a63867 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1596.g63867 ⟨trivial, a63866, trivial, trivial, trivial, trivial, a63864, trivial⟩

theorem a63868 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1596.g63868 ⟨a63867, a63863, trivial, a63851, trivial⟩

theorem a63869 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1596.g63869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63870 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63870 ⟨trivial, a63869, trivial⟩

theorem a63871 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1596.g63871 ⟨a63870, a63868, trivial⟩

theorem a63872 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1596.g63872 ⟨trivial, trivial, trivial, trivial⟩

theorem a63873 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63873 ⟨trivial, a63872, trivial⟩

theorem a63874 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63874 ⟨trivial, a63873, trivial⟩

theorem a63875 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63875 ⟨trivial, a63874, trivial⟩

theorem a63876 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63876 ⟨trivial, a63875, trivial⟩

theorem a63877 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1596.g63877 ⟨trivial, a63876, trivial, trivial, trivial⟩

theorem a63878 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1596.g63878 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63879 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1596.g63879 ⟨trivial, a63878, trivial⟩

theorem a63880 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1597.g63880 ⟨trivial, a63879, trivial, trivial, a63877, trivial⟩

theorem a63881 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1597.g63881 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63882 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1597.g63882 ⟨trivial, trivial, a63881, trivial⟩

theorem a63883 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1597.g63883 ⟨trivial, trivial, trivial, trivial⟩

theorem a63884 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1597.g63884 ⟨trivial, a63883, trivial⟩

theorem a63885 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1597.g63885 ⟨trivial, a63884, trivial, trivial, trivial, trivial⟩

theorem a63886 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1597.g63886 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63887 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1597.g63887 ⟨trivial, a63886, trivial⟩

theorem a63888 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1597.g63888 ⟨trivial, a63887, trivial, trivial, a63885, trivial⟩

theorem a63889 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1597.g63889 ⟨trivial, a63888, trivial⟩

theorem a63890 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1597.g63890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63891 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 62 Block1597.g63891 ⟨a63890, a63889, a63882, trivial, trivial, trivial, trivial, trivial, a63880, trivial⟩

theorem a63892 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1597.g63892 ⟨a63891, a63871, a63835, a63826, trivial, trivial, trivial, a63824, trivial⟩

theorem a63893 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1597.g63893 ⟨a63892, a63799, a63677, trivial, trivial, a63652, trivial⟩

theorem a63894 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1597.g63894 ⟨a63893, a63578, a63350, trivial⟩

theorem a63895 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1597.g63895 ⟨trivial, trivial, trivial⟩

theorem a63896 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1597.g63896 ⟨trivial, a63895, trivial⟩

theorem a63897 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1597.g63897 ⟨trivial, a63896, trivial, trivial, trivial⟩

theorem a63898 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1597.g63898 ⟨a63897, trivial, trivial⟩

theorem a63899 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1597.g63899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63900 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1597.g63900 ⟨a63899, a63898, trivial⟩

theorem a63901 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1597.g63901 ⟨trivial, trivial, trivial⟩

theorem a63902 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1597.g63902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63903 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1597.g63903 ⟨a63902, trivial, trivial, trivial, trivial, a63901, trivial⟩

theorem a63904 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1597.g63904 ⟨a63903, trivial, trivial⟩

theorem a63905 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1597.g63905 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63906 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1597.g63906 ⟨a63905, a63904, trivial⟩

theorem a63907 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1597.g63907 ⟨trivial, a63906, trivial⟩

theorem a63908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1597.g63908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63909 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1597.g63909 ⟨a63908, trivial, trivial⟩

theorem a63910 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1597.g63910 ⟨trivial, trivial, a63909, trivial⟩

theorem a63911 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1597.g63911 ⟨trivial, trivial, trivial, trivial⟩

theorem a63912 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1597.g63912 ⟨trivial, trivial, trivial⟩

theorem a63913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1597.g63913 ⟨trivial, a63912, trivial⟩

theorem a63914 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1597.g63914 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63915 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1597.g63915 ⟨a63914, a63913, trivial, trivial⟩

theorem a63916 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1597.g63916 ⟨trivial, trivial, a63915, trivial⟩

theorem a63917 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1597.g63917 ⟨trivial, a63916, trivial⟩

theorem a63918 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1597.g63918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63919 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1597.g63919 ⟨trivial, a63918, trivial⟩

theorem a63920 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1598.g63920 ⟨trivial, a63919, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63921 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1598.g63921 ⟨a63920, a63917, a63911, trivial, trivial, a63910, trivial⟩

theorem a63922 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1598.g63922 ⟨a63921, a63907, a63900, trivial⟩

theorem a63923 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1598.g63923 ⟨trivial, trivial, trivial, trivial⟩

theorem a63924 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63924 ⟨trivial, a63923, trivial⟩

theorem a63925 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1598.g63925 ⟨a63924, a63922, trivial⟩

theorem a63926 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1598.g63926 ⟨a63925, a63894, trivial⟩

theorem a63927 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1598.g63927 ⟨trivial, trivial, trivial⟩

theorem a63928 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1598.g63928 ⟨trivial, trivial, a63927, trivial⟩

theorem a63929 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1598.g63929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63930 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63930 ⟨trivial, a63929, trivial⟩

theorem a63931 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1598.g63931 ⟨trivial, a63930, trivial, trivial, trivial, trivial, trivial⟩

theorem a63932 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1598.g63932 ⟨a63931, trivial, trivial⟩

theorem a63933 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63933 ⟨trivial, a63932, trivial⟩

theorem a63934 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1598.g63934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63935 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1598.g63935 ⟨a63934, a63933, trivial⟩

theorem a63936 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63936 ⟨trivial, a63935, trivial⟩

theorem a63937 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1598.g63937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63938 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1598.g63938 ⟨trivial, trivial, trivial, trivial⟩

theorem a63939 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63939 ⟨trivial, a63938, trivial⟩

theorem a63940 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 87 Block1598.g63940 ⟨trivial, a63939, trivial, a63937, trivial, trivial, trivial, trivial⟩

theorem a63941 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1598.g63941 ⟨a63940, a63936, a63928, trivial, trivial⟩

theorem a63942 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1598.g63942 ⟨a63941, trivial, trivial⟩

theorem a63943 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1598.g63943 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1598.g63944 ⟨a63943, trivial, trivial⟩

theorem a63945 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1598.g63945 ⟨trivial, trivial, a63944, trivial⟩

theorem a63946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1598.g63946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1598.g63947 ⟨a63946, trivial, trivial⟩

theorem a63948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63948 ⟨trivial, a63947, trivial⟩

theorem a63949 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1598.g63949 ⟨trivial, trivial, a63948, trivial⟩

theorem a63950 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1598.g63950 ⟨trivial, trivial, trivial⟩

theorem a63951 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63951 ⟨trivial, a63950, trivial⟩

theorem a63952 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63952 ⟨trivial, a63951, trivial⟩

theorem a63953 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1598.g63953 ⟨trivial, a63952, trivial, trivial⟩

theorem a63954 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1598.g63954 ⟨trivial, trivial, trivial⟩

theorem a63955 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63955 ⟨trivial, a63954, trivial⟩

theorem a63956 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1598.g63956 ⟨trivial, a63955, trivial, trivial, trivial, trivial, trivial⟩

theorem a63957 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1598.g63957 ⟨a63956, trivial, trivial⟩

theorem a63958 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63958 ⟨trivial, a63957, trivial⟩

theorem a63959 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1598.g63959 ⟨trivial, a63958, trivial⟩

theorem a63960 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63960 ⟨trivial, a63959, trivial⟩

theorem a63961 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1599.g63961 ⟨trivial, trivial, trivial, trivial⟩

theorem a63962 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63962 ⟨trivial, a63961, trivial⟩

theorem a63963 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1599.g63963 ⟨trivial, a63962, trivial, trivial⟩

theorem a63964 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 447 Block1599.g63964 ⟨trivial, trivial, a63963, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63965 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1599.g63965 ⟨a63964, a63960, a63953, trivial, trivial, a63949, trivial⟩

theorem a63966 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1599.g63966 ⟨a63965, trivial, trivial⟩

theorem a63967 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63967 ⟨trivial, a63966, trivial⟩

theorem a63968 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1599.g63968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63969 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1599.g63969 ⟨a63968, trivial, trivial⟩

theorem a63970 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1599.g63970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63971 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1599.g63971 ⟨a63970, trivial, trivial⟩

theorem a63972 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63972 ⟨trivial, a63971, trivial⟩

theorem a63973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63973 ⟨trivial, a63972, trivial⟩

theorem a63974 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63974 ⟨trivial, a63973, trivial⟩

theorem a63975 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1599.g63975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63976 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1599.g63976 ⟨a63975, a63974, trivial, trivial⟩

theorem a63977 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63977 ⟨trivial, a63976, trivial⟩

theorem a63978 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1599.g63978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63979 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1599.g63979 ⟨a63978, a63977, trivial, trivial, trivial, trivial, a63969, trivial⟩

theorem a63980 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1599.g63980 ⟨a63979, a63967, a63945, a63942, trivial⟩

theorem a63981 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1599.g63981 ⟨trivial, trivial, trivial⟩

theorem a63982 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1599.g63982 ⟨trivial, trivial, a63981, trivial⟩

theorem a63983 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1599.g63983 ⟨trivial, trivial, trivial⟩

theorem a63984 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63984 ⟨trivial, a63983, trivial⟩

theorem a63985 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 9 Block1599.g63985 ⟨trivial, a63984, a63982, trivial, trivial⟩

theorem a63986 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1599.g63986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63987 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1599.g63987 ⟨a63986, trivial, trivial, trivial, trivial, trivial⟩

theorem a63988 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1599.g63988 ⟨a63987, trivial, trivial⟩

theorem a63989 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1599.g63989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63990 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1599.g63990 ⟨a63989, trivial, a63988, trivial⟩

theorem a63991 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1599.g63991 ⟨trivial, trivial, a63990, trivial⟩

theorem a63992 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1599.g63992 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1599.g63993 ⟨a63992, trivial, trivial, trivial⟩

theorem a63994 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1599.g63994 ⟨trivial, trivial, a63993, trivial⟩

theorem a63995 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63995 ⟨trivial, a63994, trivial⟩

theorem a63996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63996 ⟨trivial, a63995, trivial⟩

theorem a63997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1599.g63997 ⟨trivial, a63996, trivial⟩

theorem a63998 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1599.g63998 ⟨trivial, trivial, trivial⟩

theorem a63999 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1599.g63999 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
