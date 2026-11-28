module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2196
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2197
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2198
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2199
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0541
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0542
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0546
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0547
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0548

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a87840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2196.g87840 ⟨a87839, trivial, trivial⟩

theorem a87841 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87841 ⟨trivial, a87840, trivial⟩

theorem a87842 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2196.g87842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87843 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2196.g87843 ⟨a87842, trivial, trivial, trivial, trivial, trivial⟩

theorem a87844 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2196.g87844 ⟨a87843, a87841, trivial⟩

theorem a87845 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87845 ⟨trivial, a87844, trivial⟩

theorem a87846 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2196.g87846 ⟨trivial, trivial, trivial⟩

theorem a87847 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2196.g87847 ⟨trivial, trivial, a87846, trivial⟩

theorem a87848 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87848 ⟨trivial, a87847, trivial⟩

theorem a87849 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2196.g87849 ⟨trivial, a87848, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87850 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2196.g87850 ⟨a87849, a87845, a87835, trivial⟩

theorem a87851 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2196.g87851 ⟨trivial, trivial, trivial, trivial⟩

theorem a87852 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2196.g87852 ⟨trivial, trivial, trivial, trivial⟩

theorem a87853 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2196.g87853 ⟨trivial, trivial, a87852, trivial⟩

theorem a87854 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2196.g87854 ⟨trivial, trivial, trivial, trivial⟩

theorem a87855 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87855 ⟨trivial, a87854, trivial⟩

theorem a87856 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2196.g87856 ⟨trivial, a87855, a87853, a87851, trivial⟩

theorem a87857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2196.g87857 ⟨trivial, trivial, trivial⟩

theorem a87858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87858 ⟨trivial, a87857, trivial⟩

theorem a87859 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2196.g87859 ⟨trivial, a87858, trivial, trivial⟩

theorem a87860 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2196.g87860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87861 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2196.g87861 ⟨a87860, trivial, trivial⟩

theorem a87862 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87862 ⟨trivial, a87861, trivial⟩

theorem a87863 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2196.g87863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87864 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2196.g87864 ⟨a87863, trivial, a87862, trivial⟩

theorem a87865 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87865 ⟨trivial, a87864, trivial⟩

theorem a87866 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2196.g87866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87867 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2196.g87867 ⟨a87866, a87865, trivial, a87859, trivial⟩

theorem a87868 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2196.g87868 ⟨trivial, trivial, trivial, trivial⟩

theorem a87869 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2196.g87869 ⟨a87868, trivial, a87867, trivial⟩

theorem a87870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2196.g87870 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87871 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2196.g87871 ⟨a87870, trivial⟩

theorem a87872 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87872 ⟨trivial, a87871, trivial⟩

theorem a87873 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2196.g87873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87874 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87874 ⟨trivial, a87873, trivial⟩

theorem a87875 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2196.g87875 ⟨trivial, a87874, trivial⟩

theorem a87876 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2196.g87876 ⟨trivial, a87875, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87877 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2196.g87877 ⟨a87876, trivial, trivial⟩

theorem a87878 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2196.g87878 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87879 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2196.g87879 ⟨a87878, a87877, trivial⟩

theorem a87880 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87880 ⟨trivial, a87879, trivial⟩

theorem a87881 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2197.g87881 ⟨trivial, trivial, trivial, trivial⟩

theorem a87882 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87882 ⟨trivial, a87881, trivial⟩

theorem a87883 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2197.g87883 ⟨trivial, a87882, trivial, trivial, trivial, trivial, trivial⟩

theorem a87884 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2197.g87884 ⟨a87883, a87880, a87872, trivial⟩

theorem a87885 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2197.g87885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87886 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2197.g87886 ⟨a87885, trivial, trivial⟩

theorem a87887 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87887 ⟨trivial, a87886, trivial⟩

theorem a87888 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87888 ⟨trivial, a87887, trivial⟩

theorem a87889 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2197.g87889 ⟨trivial, trivial, a87888, trivial⟩

theorem a87890 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2197.g87890 ⟨trivial, trivial, trivial, trivial⟩

theorem a87891 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2197.g87891 ⟨trivial, trivial, trivial, trivial⟩

theorem a87892 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block2197.g87892 ⟨trivial, trivial, a87891, a87890, trivial⟩

theorem a87893 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2197.g87893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87894 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87894 ⟨trivial, a87893, trivial⟩

theorem a87895 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2197.g87895 ⟨trivial, a87894, trivial, trivial⟩

theorem a87896 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2197.g87896 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87897 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block2197.g87897 ⟨a87896, a87895, a87892, trivial, trivial, trivial⟩

theorem a87898 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2197.g87898 ⟨a87897, trivial, trivial⟩

theorem a87899 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2197.g87899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87900 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2197.g87900 ⟨a87899, a87898, trivial⟩

theorem a87901 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2197.g87901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87902 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2197.g87902 ⟨a87901, trivial, trivial⟩

theorem a87903 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87903 ⟨trivial, a87902, trivial⟩

theorem a87904 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87904 ⟨trivial, a87903, trivial⟩

theorem a87905 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2197.g87905 ⟨trivial, trivial, trivial, trivial⟩

theorem a87906 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2197.g87906 ⟨trivial, trivial, trivial, trivial⟩

theorem a87907 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87907 ⟨trivial, a87906, trivial⟩

theorem a87908 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87908 ⟨trivial, a87907, trivial⟩

theorem a87909 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2197.g87909 ⟨trivial, a87908, trivial, trivial⟩

theorem a87910 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2197.g87910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87911 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2197.g87911 ⟨a87910, trivial, a87909, trivial, trivial, a87905, trivial⟩

theorem a87912 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2197.g87912 ⟨a87911, a87904, a87900, trivial⟩

theorem a87913 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87913 ⟨trivial, a87912, trivial⟩

theorem a87914 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2197.g87914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87915 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2197.g87915 ⟨trivial, trivial, trivial, trivial⟩

theorem a87916 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2197.g87916 ⟨trivial, trivial, trivial, trivial⟩

theorem a87917 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87917 ⟨trivial, a87916, trivial⟩

theorem a87918 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2197.g87918 ⟨trivial, a87917, trivial, a87915, trivial⟩

theorem a87919 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2197.g87919 ⟨trivial, a87918, trivial⟩

theorem a87920 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2198.g87920 ⟨trivial, a87919, trivial, trivial, trivial, trivial, trivial, a87914, trivial⟩

theorem a87921 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2198.g87921 ⟨a87920, a87913, a87889, a87884, trivial⟩

theorem a87922 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2198.g87922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87923 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2198.g87923 ⟨trivial, a87922, trivial⟩

theorem a87924 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2198.g87924 ⟨a87923, a87921, trivial⟩

theorem a87925 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2198.g87925 ⟨trivial, trivial, trivial, trivial⟩

theorem a87926 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2198.g87926 ⟨trivial, a87925, trivial⟩

theorem a87927 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2198.g87927 ⟨trivial, a87926, trivial, trivial, trivial⟩

theorem a87928 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2198.g87928 ⟨trivial, trivial, trivial, trivial⟩

theorem a87929 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2198.g87929 ⟨trivial, a87928, trivial⟩

theorem a87930 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2198.g87930 ⟨trivial, a87929, trivial, trivial, trivial⟩

theorem a87931 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2198.g87931 ⟨a87930, trivial⟩

theorem a87932 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2198.g87932 ⟨trivial, trivial, trivial, trivial⟩

theorem a87933 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2198.g87933 ⟨trivial, a87932, trivial⟩

theorem a87934 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2198.g87934 ⟨trivial, a87933, trivial, trivial, trivial⟩

theorem a87935 : GoodAt (mkPar 12 5) tab12 [2, 5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2198.g87935 ⟨a87934, trivial⟩

theorem a87936 : GoodAt (mkPar 12 5) tab12 [5, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2198.g87936 ⟨trivial, a87935, a87931, trivial, trivial⟩

theorem a87937 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2198.g87937 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87938 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2198.g87938 ⟨trivial, trivial, a87937, trivial⟩

theorem a87939 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2198.g87939 ⟨trivial, trivial, trivial⟩

theorem a87940 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2198.g87940 ⟨trivial, a87939, trivial⟩

theorem a87941 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2198.g87941 ⟨trivial, a87940, trivial, trivial, trivial⟩

theorem a87942 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2198.g87942 ⟨trivial, trivial, trivial⟩

theorem a87943 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2198.g87943 ⟨trivial, a87942, trivial⟩

theorem a87944 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2198.g87944 ⟨trivial, trivial, trivial, a87943, trivial⟩

theorem a87945 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2198.g87945 ⟨trivial, a87944, trivial⟩

theorem a87946 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2198.g87946 ⟨trivial, a87945, trivial, trivial, a87941, trivial⟩

theorem a87947 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2198.g87947 ⟨trivial, a87946, trivial⟩

theorem a87948 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2198.g87948 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87949 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2198.g87949 ⟨a87948, trivial⟩

theorem a87950 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2198.g87950 ⟨a87949, trivial, trivial, trivial, trivial, trivial⟩

theorem a87951 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2198.g87951 ⟨a87950, trivial⟩

theorem a87952 : GoodAt (mkPar 12 5) tab12 [8, 7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 127 Block2198.g87952 ⟨a87951, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87953 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2198.g87953 ⟨a87952, a87947, a87938, a87936, trivial, trivial, trivial, trivial, a87927, trivial⟩

theorem a87954 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2198.g87954 ⟨a87953, a87924, a87869, a87856, trivial, trivial, trivial, a87850, trivial⟩

theorem a87955 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2198.g87955 ⟨a87954, a87829, a87614, a87577, trivial, trivial, a87565, trivial⟩

theorem a87956 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2198.g87956 ⟨a87955, a87436, a86732, a86634, trivial⟩

theorem a87957 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2198.g87957 ⟨trivial, trivial, trivial⟩

theorem a87958 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2198.g87958 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87959 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2198.g87959 ⟨a87958, trivial, trivial, trivial, trivial⟩

theorem a87960 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2199.g87960 ⟨a87959, a87957, trivial⟩

theorem a87961 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2199.g87961 ⟨trivial, trivial, trivial, trivial⟩

theorem a87962 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2199.g87962 ⟨trivial, trivial, trivial⟩

theorem a87963 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2199.g87963 ⟨a87962, trivial⟩

theorem a87964 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2199.g87964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87965 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2199.g87965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87966 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2199.g87966 ⟨a87965, trivial, trivial, trivial, trivial, trivial, a87964, trivial⟩

theorem a87967 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2199.g87967 ⟨a87966, a87963, trivial, trivial, a87961, trivial⟩

theorem a87968 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2199.g87968 ⟨a87967, a87960, trivial⟩

theorem a87969 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2199.g87969 ⟨trivial, trivial, trivial, trivial⟩

theorem a87970 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2199.g87970 ⟨trivial, a87969, trivial⟩

theorem a87971 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2199.g87971 ⟨a87970, trivial⟩

theorem a87972 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2199.g87972 ⟨trivial, a87971, trivial⟩

theorem a87973 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2199.g87973 ⟨a87972, trivial⟩

theorem a87974 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2199.g87974 ⟨a87973, trivial⟩

theorem a87975 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2199.g87975 ⟨trivial, a87974, trivial⟩

theorem a87976 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2199.g87976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87977 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2199.g87977 ⟨a87976, trivial, trivial, trivial, trivial⟩

theorem a87978 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2199.g87978 ⟨a87977, a87975, trivial⟩

theorem a87979 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2199.g87979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2199.g87980 ⟨a87979, trivial, trivial, trivial⟩

theorem a87981 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2199.g87981 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87982 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2199.g87982 ⟨a87981, trivial, trivial⟩

theorem a87983 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2199.g87983 ⟨trivial, a87982, trivial⟩

theorem a87984 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2199.g87984 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a87985 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2199.g87985 ⟨trivial, trivial, trivial, trivial⟩

theorem a87986 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2199.g87986 ⟨trivial, a87985, trivial⟩

theorem a87987 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2199.g87987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a87988 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2199.g87988 ⟨a87987, a87986, trivial, trivial, trivial, trivial, a87984, trivial⟩

theorem a87989 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2199.g87989 ⟨a87988, a87983, trivial, trivial, a87980, trivial⟩

theorem a87990 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2199.g87990 ⟨a87989, a87978, trivial⟩

theorem a87991 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2199.g87991 ⟨trivial, trivial, trivial⟩

theorem a87992 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2199.g87992 ⟨trivial, trivial, trivial⟩

theorem a87993 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2199.g87993 ⟨trivial, a87992, trivial⟩

theorem a87994 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2199.g87994 ⟨trivial, a87993, a87991, trivial⟩

theorem a87995 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2199.g87995 ⟨a87994, trivial, a87990, trivial⟩

theorem a87996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2199.g87996 ⟨trivial, trivial, trivial⟩

theorem a87997 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2199.g87997 ⟨a87996, trivial⟩

theorem a87998 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2199.g87998 ⟨trivial, a87997, trivial⟩

theorem a87999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2199.g87999 ⟨a87998, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
