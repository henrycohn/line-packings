module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1496
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1497
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1498
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1499
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0373

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a59840 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1496.g59840 ⟨a59839, trivial, trivial, a59830, trivial⟩

theorem a59841 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1496.g59841 ⟨a59840, trivial, trivial⟩

theorem a59842 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1496.g59842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59843 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1496.g59843 ⟨a59842, trivial, trivial, trivial⟩

theorem a59844 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1496.g59844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59845 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 63 Block1496.g59845 ⟨a59844, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59846 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1496.g59846 ⟨a59845, trivial, trivial, trivial, a59843, trivial⟩

theorem a59847 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1496.g59847 ⟨a59846, a59841, trivial⟩

theorem a59848 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1496.g59848 ⟨trivial, a59847, trivial⟩

theorem a59849 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1496.g59849 ⟨a59848, a59827, trivial⟩

theorem a59850 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1496.g59850 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59851 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1496.g59851 ⟨trivial, trivial, a59850, trivial⟩

theorem a59852 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1496.g59852 ⟨trivial, trivial, trivial, trivial⟩

theorem a59853 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1496.g59853 ⟨trivial, a59852, trivial⟩

theorem a59854 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1496.g59854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59855 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1496.g59855 ⟨a59854, a59853, trivial, trivial, trivial, a59851, trivial⟩

theorem a59856 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1496.g59856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59857 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1496.g59857 ⟨a59856, trivial, a59855, trivial⟩

theorem a59858 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1496.g59858 ⟨a59857, trivial⟩

theorem a59859 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1496.g59859 ⟨trivial, trivial, trivial, trivial⟩

theorem a59860 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1496.g59860 ⟨trivial, trivial, trivial, trivial, trivial, a59859, trivial⟩

theorem a59861 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1496.g59861 ⟨trivial, trivial, a59860, trivial⟩

theorem a59862 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1496.g59862 ⟨a59861, trivial⟩

theorem a59863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1496.g59863 ⟨a59862, a59858, trivial, trivial, trivial⟩

theorem a59864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1496.g59864 ⟨a59863, trivial, trivial⟩

theorem a59865 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1496.g59865 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59866 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1496.g59866 ⟨trivial, trivial, trivial, a59865, trivial⟩

theorem a59867 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1496.g59867 ⟨trivial, a59866, trivial⟩

theorem a59868 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1496.g59868 ⟨trivial, a59867, trivial, trivial, trivial, trivial⟩

theorem a59869 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1496.g59869 ⟨a59868, trivial⟩

theorem a59870 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1496.g59870 ⟨trivial, a59869, trivial, trivial, trivial, trivial⟩

theorem a59871 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1496.g59871 ⟨a59870, trivial, trivial, trivial⟩

theorem a59872 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1496.g59872 ⟨a59871, a59864, trivial⟩

theorem a59873 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1496.g59873 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59874 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1496.g59874 ⟨a59873, trivial, trivial, trivial⟩

theorem a59875 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1496.g59875 ⟨a59874, a59872, trivial⟩

theorem a59876 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1496.g59876 ⟨trivial, trivial, trivial⟩

theorem a59877 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1496.g59877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59878 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1496.g59878 ⟨a59877, trivial, trivial, a59876, trivial⟩

theorem a59879 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1496.g59879 ⟨a59878, a59875, trivial⟩

theorem a59880 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1497.g59880 ⟨trivial, trivial, trivial, trivial⟩

theorem a59881 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1497.g59881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59882 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1497.g59882 ⟨a59881, trivial, trivial, trivial, a59880, trivial⟩

theorem a59883 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1497.g59883 ⟨a59882, a59879, trivial⟩

theorem a59884 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1497.g59884 ⟨trivial, trivial, trivial, trivial⟩

theorem a59885 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1497.g59885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59886 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1497.g59886 ⟨a59885, trivial, trivial, trivial, a59884, trivial⟩

theorem a59887 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1497.g59887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59888 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1497.g59888 ⟨a59887, a59886, trivial⟩

theorem a59889 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1497.g59889 ⟨a59888, trivial⟩

theorem a59890 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1497.g59890 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59891 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1497.g59891 ⟨trivial, a59890, trivial⟩

theorem a59892 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1497.g59892 ⟨a59891, trivial⟩

theorem a59893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1497.g59893 ⟨a59892, a59889, trivial, trivial, trivial⟩

theorem a59894 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1497.g59894 ⟨a59893, trivial, trivial⟩

theorem a59895 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1497.g59895 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59896 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1497.g59896 ⟨a59895, trivial⟩

theorem a59897 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1497.g59897 ⟨trivial, a59896, trivial, trivial, trivial, trivial⟩

theorem a59898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1497.g59898 ⟨a59897, trivial, trivial, trivial⟩

theorem a59899 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1497.g59899 ⟨a59898, a59894, trivial⟩

theorem a59900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1497.g59900 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59901 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1497.g59901 ⟨trivial, a59900, trivial⟩

theorem a59902 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1497.g59902 ⟨trivial, a59901, trivial, trivial⟩

theorem a59903 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1497.g59903 ⟨trivial, a59902, trivial⟩

theorem a59904 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1497.g59904 ⟨trivial, a59903, trivial, trivial, trivial, trivial, trivial⟩

theorem a59905 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1497.g59905 ⟨a59904, trivial, trivial, trivial⟩

theorem a59906 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1497.g59906 ⟨a59905, a59899, trivial⟩

theorem a59907 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1497.g59907 ⟨trivial, trivial, trivial, trivial⟩

theorem a59908 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1497.g59908 ⟨trivial, a59907, trivial⟩

theorem a59909 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1497.g59909 ⟨trivial, a59908, trivial, trivial, trivial, trivial, trivial⟩

theorem a59910 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1497.g59910 ⟨a59909, trivial, trivial, trivial, trivial⟩

theorem a59911 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1497.g59911 ⟨a59910, a59906, trivial⟩

theorem a59912 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1497.g59912 ⟨trivial, trivial, trivial, trivial⟩

theorem a59913 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1497.g59913 ⟨trivial, trivial, trivial⟩

theorem a59914 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1497.g59914 ⟨trivial, a59913, trivial⟩

theorem a59915 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1497.g59915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59916 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1497.g59916 ⟨a59915, a59914, trivial, trivial, a59912, trivial⟩

theorem a59917 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1497.g59917 ⟨a59916, a59911, trivial⟩

theorem a59918 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1497.g59918 ⟨trivial, a59917, trivial⟩

theorem a59919 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1497.g59919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59920 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1498.g59920 ⟨trivial, trivial, a59919, trivial⟩

theorem a59921 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1498.g59921 ⟨a59920, trivial⟩

theorem a59922 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1498.g59922 ⟨trivial, a59921, trivial, trivial, trivial, trivial⟩

theorem a59923 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1498.g59923 ⟨a59922, trivial, trivial⟩

theorem a59924 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59924 ⟨trivial, a59923, trivial⟩

theorem a59925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59925 ⟨trivial, a59924, trivial⟩

theorem a59926 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59926 ⟨trivial, a59925, trivial⟩

theorem a59927 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1498.g59927 ⟨trivial, trivial, a59926, trivial⟩

theorem a59928 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1498.g59928 ⟨trivial, trivial, trivial⟩

theorem a59929 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1498.g59929 ⟨a59928, trivial⟩

theorem a59930 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1498.g59930 ⟨trivial, trivial, trivial, trivial⟩

theorem a59931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1498.g59931 ⟨a59930, trivial⟩

theorem a59932 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1498.g59932 ⟨a59931, trivial⟩

theorem a59933 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1498.g59933 ⟨trivial, a59932, a59929, trivial⟩

theorem a59934 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1498.g59934 ⟨trivial, trivial, trivial, trivial⟩

theorem a59935 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59935 ⟨trivial, a59934, trivial⟩

theorem a59936 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1498.g59936 ⟨a59935, trivial⟩

theorem a59937 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1498.g59937 ⟨trivial, a59936, trivial, trivial⟩

theorem a59938 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1498.g59938 ⟨trivial, a59937, a59933, trivial⟩

theorem a59939 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1498.g59939 ⟨trivial, trivial, trivial⟩

theorem a59940 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1498.g59940 ⟨trivial, trivial, trivial⟩

theorem a59941 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59941 ⟨trivial, a59940, trivial⟩

theorem a59942 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1498.g59942 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59943 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1498.g59943 ⟨a59942, a59941, trivial⟩

theorem a59944 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59944 ⟨trivial, a59943, trivial⟩

theorem a59945 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1498.g59945 ⟨trivial, a59944, trivial, a59939, trivial⟩

theorem a59946 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1498.g59946 ⟨trivial, trivial, trivial, trivial⟩

theorem a59947 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1498.g59947 ⟨a59946, trivial⟩

theorem a59948 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1498.g59948 ⟨trivial, a59947, trivial, trivial, trivial, trivial⟩

theorem a59949 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1498.g59949 ⟨a59948, trivial, trivial, trivial⟩

theorem a59950 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59950 ⟨trivial, a59949, trivial⟩

theorem a59951 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1498.g59951 ⟨trivial, trivial, trivial⟩

theorem a59952 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59952 ⟨trivial, a59951, trivial⟩

theorem a59953 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1498.g59953 ⟨trivial, a59952, trivial, trivial, trivial⟩

theorem a59954 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1498.g59954 ⟨a59953, a59950, trivial⟩

theorem a59955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1498.g59955 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59956 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1498.g59956 ⟨a59955, a59954, trivial⟩

theorem a59957 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1498.g59957 ⟨trivial, trivial, trivial⟩

theorem a59958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59958 ⟨trivial, a59957, trivial⟩

theorem a59959 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1498.g59959 ⟨trivial, a59958, trivial⟩

theorem a59960 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1499.g59960 ⟨trivial, trivial, trivial, trivial⟩

theorem a59961 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1499.g59961 ⟨trivial, a59960, trivial⟩

theorem a59962 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1499.g59962 ⟨trivial, a59961, trivial, trivial, trivial, trivial, trivial⟩

theorem a59963 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1499.g59963 ⟨a59962, a59959, a59956, trivial⟩

theorem a59964 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1499.g59964 ⟨trivial, a59963, trivial⟩

theorem a59965 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1499.g59965 ⟨trivial, trivial, trivial, trivial⟩

theorem a59966 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1499.g59966 ⟨trivial, trivial, trivial, a59965, trivial⟩

theorem a59967 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1499.g59967 ⟨trivial, trivial, trivial, trivial⟩

theorem a59968 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1499.g59968 ⟨trivial, trivial, a59967, trivial⟩

theorem a59969 : GoodAt (mkPar 12 5) tab12 [2, 5, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1499.g59969 ⟨a59968, trivial⟩

theorem a59970 : GoodAt (mkPar 12 5) tab12 [5, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1499.g59970 ⟨trivial, a59969, trivial, trivial, trivial⟩

theorem a59971 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1499.g59971 ⟨trivial, trivial, trivial, trivial⟩

theorem a59972 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1499.g59972 ⟨trivial, trivial, trivial, a59971, trivial⟩

theorem a59973 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1499.g59973 ⟨trivial, a59972, trivial⟩

theorem a59974 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1499.g59974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59975 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 94 Block1499.g59975 ⟨a59974, a59973, trivial, a59970, trivial, trivial, trivial, trivial, a59966, trivial⟩

theorem a59976 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 38 Block1499.g59976 ⟨a59975, a59964, trivial, a59945, a59938, trivial, trivial, a59927, trivial⟩

theorem a59977 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1499.g59977 ⟨a59976, a59918, trivial, trivial, a59883, trivial⟩

theorem a59978 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1499.g59978 ⟨a59977, trivial, trivial⟩

theorem a59979 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1499.g59979 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59980 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1499.g59980 ⟨a59979, trivial, trivial⟩

theorem a59981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1499.g59981 ⟨a59980, trivial, trivial⟩

theorem a59982 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1499.g59982 ⟨trivial, a59981, trivial⟩

theorem a59983 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1499.g59983 ⟨trivial, trivial, a59982, trivial⟩

theorem a59984 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1499.g59984 ⟨trivial, trivial, trivial, trivial⟩

theorem a59985 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1499.g59985 ⟨trivial, a59984, trivial⟩

theorem a59986 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1499.g59986 ⟨trivial, a59985, trivial, trivial, trivial, trivial, trivial⟩

theorem a59987 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1499.g59987 ⟨a59986, trivial, trivial, trivial⟩

theorem a59988 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1499.g59988 ⟨a59987, trivial, trivial⟩

theorem a59989 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1499.g59989 ⟨trivial, a59988, trivial⟩

theorem a59990 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1499.g59990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59991 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1499.g59991 ⟨a59990, a59989, trivial⟩

theorem a59992 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1499.g59992 ⟨trivial, a59991, trivial⟩

theorem a59993 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1499.g59993 ⟨trivial, trivial, trivial, trivial⟩

theorem a59994 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1499.g59994 ⟨trivial, trivial, trivial, a59993, trivial⟩

theorem a59995 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1499.g59995 ⟨trivial, trivial, trivial⟩

theorem a59996 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1499.g59996 ⟨a59995, trivial⟩

theorem a59997 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1499.g59997 ⟨trivial, a59996, trivial, trivial⟩

theorem a59998 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1499.g59998 ⟨trivial, a59997, trivial⟩

theorem a59999 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1499.g59999 ⟨trivial, trivial, a59998, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
