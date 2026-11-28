module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0572
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0573
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0574
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0575
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0142

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a22880 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0572.g22880 ⟨a22879, a22878, trivial, trivial, trivial, trivial, trivial, a22875, trivial⟩

theorem a22881 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0572.g22881 ⟨a22880, a22874, trivial, trivial, trivial⟩

theorem a22882 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22882 ⟨trivial, a22881, trivial⟩

theorem a22883 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0572.g22883 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22884 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0572.g22884 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22885 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22885 ⟨trivial, a22884, trivial⟩

theorem a22886 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0572.g22886 ⟨trivial, a22885, trivial, trivial, trivial, trivial⟩

theorem a22887 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22887 ⟨trivial, a22886, trivial⟩

theorem a22888 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0572.g22888 ⟨trivial, a22887, trivial, trivial, trivial, trivial, a22883, trivial⟩

theorem a22889 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0572.g22889 ⟨a22888, a22882, trivial, trivial, trivial, trivial, a22865, trivial⟩

theorem a22890 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0572.g22890 ⟨a22889, a22855, a22799, trivial, trivial, a22798, trivial⟩

theorem a22891 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0572.g22891 ⟨a22890, a22756, trivial, trivial⟩

theorem a22892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0572.g22892 ⟨trivial, trivial, trivial, trivial⟩

theorem a22893 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0572.g22893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22894 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0572.g22894 ⟨a22893, trivial, trivial, trivial, trivial, a22892, trivial⟩

theorem a22895 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0572.g22895 ⟨a22894, trivial, trivial⟩

theorem a22896 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22896 ⟨trivial, a22895, trivial⟩

theorem a22897 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0572.g22897 ⟨trivial, a22896, trivial, trivial⟩

theorem a22898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0572.g22898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22899 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0572.g22899 ⟨a22898, trivial, trivial⟩

theorem a22900 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22900 ⟨trivial, a22899, trivial⟩

theorem a22901 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22901 ⟨trivial, a22900, trivial⟩

theorem a22902 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0572.g22902 ⟨trivial, trivial, a22901, trivial⟩

theorem a22903 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0572.g22903 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22904 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22904 ⟨trivial, a22903, trivial⟩

theorem a22905 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22905 ⟨trivial, a22904, trivial⟩

theorem a22906 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0572.g22906 ⟨trivial, trivial, trivial⟩

theorem a22907 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0572.g22907 ⟨trivial, trivial, trivial⟩

theorem a22908 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22908 ⟨trivial, a22907, trivial⟩

theorem a22909 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0572.g22909 ⟨trivial, a22908, trivial, a22906, trivial⟩

theorem a22910 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0572.g22910 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22911 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0572.g22911 ⟨a22910, trivial, trivial⟩

theorem a22912 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22912 ⟨trivial, a22911, trivial⟩

theorem a22913 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22913 ⟨trivial, a22912, trivial⟩

theorem a22914 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22914 ⟨trivial, a22913, trivial⟩

theorem a22915 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22915 ⟨trivial, a22914, trivial⟩

theorem a22916 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0572.g22916 ⟨trivial, trivial, trivial, trivial⟩

theorem a22917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0572.g22917 ⟨trivial, a22916, trivial⟩

theorem a22918 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0572.g22918 ⟨trivial, trivial, a22917, trivial⟩

theorem a22919 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0572.g22919 ⟨trivial, trivial, trivial, a22918, trivial⟩

theorem a22920 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0573.g22920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22921 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0573.g22921 ⟨trivial, trivial, trivial, trivial⟩

theorem a22922 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22922 ⟨trivial, a22921, trivial⟩

theorem a22923 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0573.g22923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22924 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 190 Block0573.g22924 ⟨a22923, a22922, trivial, a22920, trivial, trivial, trivial, trivial, trivial, a22919, trivial⟩

theorem a22925 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0573.g22925 ⟨a22924, a22915, a22909, a22905, trivial, trivial, a22902, trivial⟩

theorem a22926 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0573.g22926 ⟨a22925, trivial, trivial⟩

theorem a22927 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22927 ⟨trivial, a22926, trivial⟩

theorem a22928 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0573.g22928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22929 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0573.g22929 ⟨a22928, trivial, trivial, trivial⟩

theorem a22930 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0573.g22930 ⟨trivial, trivial, trivial, trivial⟩

theorem a22931 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22931 ⟨trivial, a22930, trivial⟩

theorem a22932 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0573.g22932 ⟨trivial, a22931, trivial, trivial⟩

theorem a22933 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0573.g22933 ⟨trivial, trivial, trivial⟩

theorem a22934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22934 ⟨trivial, a22933, trivial⟩

theorem a22935 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22935 ⟨trivial, a22934, trivial⟩

theorem a22936 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0573.g22936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22937 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0573.g22937 ⟨a22936, a22935, trivial, trivial⟩

theorem a22938 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22938 ⟨trivial, a22937, trivial⟩

theorem a22939 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0573.g22939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22940 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0573.g22940 ⟨a22939, a22938, trivial, a22932, trivial, trivial, trivial, a22929, trivial⟩

theorem a22941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0573.g22941 ⟨a22940, a22927, a22897, trivial, trivial⟩

theorem a22942 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0573.g22942 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22943 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0573.g22943 ⟨a22942, trivial, trivial⟩

theorem a22944 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22944 ⟨trivial, a22943, trivial⟩

theorem a22945 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0573.g22945 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22946 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0573.g22946 ⟨a22945, a22944, trivial⟩

theorem a22947 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0573.g22947 ⟨trivial, trivial, a22946, trivial⟩

theorem a22948 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0573.g22948 ⟨trivial, trivial, trivial, trivial⟩

theorem a22949 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22949 ⟨trivial, a22948, trivial⟩

theorem a22950 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22950 ⟨trivial, a22949, trivial⟩

theorem a22951 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0573.g22951 ⟨trivial, trivial, trivial⟩

theorem a22952 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22952 ⟨trivial, a22951, trivial⟩

theorem a22953 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0573.g22953 ⟨trivial, a22952, trivial, trivial⟩

theorem a22954 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0573.g22954 ⟨trivial, trivial, trivial⟩

theorem a22955 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0573.g22955 ⟨trivial, trivial, a22954, trivial⟩

theorem a22956 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0573.g22956 ⟨trivial, a22955, trivial⟩

theorem a22957 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0573.g22957 ⟨trivial, trivial, trivial, trivial⟩

theorem a22958 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0573.g22958 ⟨trivial, trivial, trivial, a22957, trivial⟩

theorem a22959 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0573.g22959 ⟨trivial, trivial, trivial⟩

theorem a22960 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22960 ⟨trivial, a22959, trivial⟩

theorem a22961 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 494 Block0574.g22961 ⟨trivial, trivial, trivial, trivial, a22960, trivial, trivial, trivial, a22958, trivial⟩

theorem a22962 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0574.g22962 ⟨a22961, a22956, a22953, a22950, trivial, trivial, a22947, trivial⟩

theorem a22963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0574.g22963 ⟨a22962, trivial, trivial, trivial⟩

theorem a22964 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22964 ⟨trivial, a22963, trivial⟩

theorem a22965 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0574.g22965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22966 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0574.g22966 ⟨a22965, trivial, trivial, trivial, trivial⟩

theorem a22967 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0574.g22967 ⟨trivial, trivial, trivial⟩

theorem a22968 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0574.g22968 ⟨trivial, trivial, a22967, trivial⟩

theorem a22969 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22969 ⟨trivial, a22968, trivial⟩

theorem a22970 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0574.g22970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22971 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0574.g22971 ⟨a22970, a22969, trivial, trivial, trivial⟩

theorem a22972 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22972 ⟨trivial, a22971, trivial⟩

theorem a22973 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0574.g22973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22974 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0574.g22974 ⟨a22973, a22972, trivial, trivial, trivial, trivial, a22966, trivial⟩

theorem a22975 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0574.g22975 ⟨a22974, a22964, trivial, trivial, trivial⟩

theorem a22976 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0574.g22976 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22977 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22977 ⟨trivial, a22976, trivial⟩

theorem a22978 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0574.g22978 ⟨a22977, a22975, trivial⟩

theorem a22979 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0574.g22979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22980 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0574.g22980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22981 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0574.g22981 ⟨a22980, trivial, trivial, trivial⟩

theorem a22982 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22982 ⟨trivial, a22981, trivial⟩

theorem a22983 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0574.g22983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22984 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0574.g22984 ⟨a22983, a22982, trivial, a22979, trivial, trivial⟩

theorem a22985 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0574.g22985 ⟨trivial, trivial, trivial, trivial⟩

theorem a22986 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0574.g22986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22987 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0574.g22987 ⟨a22986, trivial, a22985, trivial, trivial⟩

theorem a22988 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22988 ⟨trivial, a22987, trivial⟩

theorem a22989 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0574.g22989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22990 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0574.g22990 ⟨a22989, a22988, trivial, trivial, trivial, trivial⟩

theorem a22991 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22991 ⟨trivial, a22990, trivial⟩

theorem a22992 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0574.g22992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22993 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0574.g22993 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22994 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22994 ⟨trivial, a22993, trivial⟩

theorem a22995 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0574.g22995 ⟨trivial, a22994, trivial, trivial, trivial, trivial, trivial⟩

theorem a22996 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0574.g22996 ⟨trivial, a22995, trivial⟩

theorem a22997 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0574.g22997 ⟨trivial, a22996, trivial, trivial, trivial, trivial, trivial, a22992, trivial⟩

theorem a22998 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0574.g22998 ⟨a22997, a22991, trivial, trivial, trivial, trivial, a22984, trivial⟩

theorem a22999 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0574.g22999 ⟨a22998, a22978, trivial, trivial, a22941, trivial⟩

theorem a23000 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0575.g23000 ⟨a22999, a22891, trivial⟩

theorem a23001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0575.g23001 ⟨trivial, trivial, trivial, trivial⟩

theorem a23002 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0575.g23002 ⟨trivial, trivial, trivial⟩

theorem a23003 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0575.g23003 ⟨trivial, trivial, trivial⟩

theorem a23004 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23004 ⟨trivial, a23003, trivial⟩

theorem a23005 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0575.g23005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23006 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0575.g23006 ⟨a23005, a23004, a23002, trivial, trivial, a23001, trivial⟩

theorem a23007 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0575.g23007 ⟨a23006, trivial, trivial⟩

theorem a23008 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23008 ⟨trivial, a23007, trivial⟩

theorem a23009 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0575.g23009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23010 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0575.g23010 ⟨a23009, trivial, trivial⟩

theorem a23011 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0575.g23011 ⟨trivial, trivial, trivial, trivial⟩

theorem a23012 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23012 ⟨trivial, a23011, trivial⟩

theorem a23013 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0575.g23013 ⟨trivial, a23012, trivial, trivial, trivial, a23010, trivial⟩

theorem a23014 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0575.g23014 ⟨a23013, a23008, trivial, trivial⟩

theorem a23015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0575.g23015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23016 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0575.g23016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23017 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23017 ⟨trivial, a23016, trivial⟩

theorem a23018 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0575.g23018 ⟨trivial, a23017, trivial, trivial, a23015, trivial⟩

theorem a23019 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0575.g23019 ⟨a23018, a23014, trivial⟩

theorem a23020 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23020 ⟨trivial, a23019, trivial⟩

theorem a23021 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0575.g23021 ⟨a23020, a23000, trivial⟩

theorem a23022 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0575.g23022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23023 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0575.g23023 ⟨a23022, trivial, trivial, trivial⟩

theorem a23024 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23024 ⟨trivial, a23023, trivial⟩

theorem a23025 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0575.g23025 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23026 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0575.g23026 ⟨a23025, a23024, trivial⟩

theorem a23027 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0575.g23027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0575.g23028 ⟨a23027, trivial, a23026, trivial⟩

theorem a23029 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0575.g23029 ⟨trivial, trivial, trivial⟩

theorem a23030 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0575.g23030 ⟨trivial, trivial, trivial⟩

theorem a23031 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0575.g23031 ⟨trivial, a23030, a23029, trivial, trivial⟩

theorem a23032 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0575.g23032 ⟨trivial, trivial, trivial⟩

theorem a23033 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0575.g23033 ⟨trivial, a23032, a23031, trivial⟩

theorem a23034 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0575.g23034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23035 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23035 ⟨trivial, a23034, trivial⟩

theorem a23036 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23036 ⟨trivial, a23035, trivial⟩

theorem a23037 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0575.g23037 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23038 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0575.g23038 ⟨a23037, a23036, trivial⟩

theorem a23039 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0575.g23039 ⟨trivial, a23038, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
