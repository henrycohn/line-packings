module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0572
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0573
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0574
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0575
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0142

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a22880 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22880 ⟨trivial, a22879, trivial⟩

theorem a22881 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22881 ⟨trivial, a22880, trivial⟩

theorem a22882 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0572.g22882 ⟨trivial, trivial, trivial, trivial⟩

theorem a22883 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22883 ⟨trivial, a22882, trivial⟩

theorem a22884 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0572.g22884 ⟨trivial, a22883, a22881, trivial⟩

theorem a22885 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0572.g22885 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22886 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0572.g22886 ⟨a22885, trivial, trivial⟩

theorem a22887 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0572.g22887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22888 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0572.g22888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22889 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0572.g22889 ⟨a22888, a22887, trivial⟩

theorem a22890 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22890 ⟨trivial, a22889, trivial⟩

theorem a22891 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0572.g22891 ⟨trivial, trivial, trivial, trivial⟩

theorem a22892 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22892 ⟨trivial, a22891, trivial⟩

theorem a22893 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0572.g22893 ⟨trivial, a22892, trivial, trivial, trivial, trivial⟩

theorem a22894 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0572.g22894 ⟨a22893, a22890, a22886, trivial⟩

theorem a22895 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22895 ⟨trivial, a22894, trivial⟩

theorem a22896 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22896 ⟨trivial, a22895, trivial⟩

theorem a22897 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0572.g22897 ⟨trivial, trivial, trivial⟩

theorem a22898 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0572.g22898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22899 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22899 ⟨trivial, a22898, trivial⟩

theorem a22900 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0572.g22900 ⟨trivial, a22899, trivial, trivial, trivial, trivial⟩

theorem a22901 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0572.g22901 ⟨a22900, a22897, trivial⟩

theorem a22902 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0572.g22902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22903 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0572.g22903 ⟨a22902, trivial, trivial, trivial⟩

theorem a22904 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0572.g22904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22905 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22905 ⟨trivial, a22904, trivial⟩

theorem a22906 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0572.g22906 ⟨trivial, a22905, trivial, trivial, trivial, trivial, trivial⟩

theorem a22907 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0572.g22907 ⟨a22906, a22903, trivial⟩

theorem a22908 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22908 ⟨trivial, a22907, trivial⟩

theorem a22909 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0572.g22909 ⟨trivial, trivial, trivial, trivial⟩

theorem a22910 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22910 ⟨trivial, a22909, trivial⟩

theorem a22911 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0572.g22911 ⟨trivial, a22910, trivial, trivial, trivial, trivial⟩

theorem a22912 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0572.g22912 ⟨a22911, a22908, a22901, trivial⟩

theorem a22913 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22913 ⟨trivial, a22912, trivial⟩

theorem a22914 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0572.g22914 ⟨trivial, trivial, trivial, trivial⟩

theorem a22915 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0572.g22915 ⟨trivial, trivial, a22914, trivial⟩

theorem a22916 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22916 ⟨trivial, a22915, trivial⟩

theorem a22917 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0572.g22917 ⟨trivial, a22916, trivial, trivial, trivial⟩

theorem a22918 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 3, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0572.g22918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22919 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0572.g22919 ⟨trivial, a22918, trivial⟩

theorem a22920 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0573.g22920 ⟨trivial, a22919, trivial, trivial, trivial⟩

theorem a22921 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0573.g22921 ⟨a22920, trivial⟩

theorem a22922 : GoodAt (mkPar 11 4) tab11 [0, 3, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0573.g22922 ⟨trivial, a22921, trivial⟩

theorem a22923 : GoodAt (mkPar 11 4) tab11 [3, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0573.g22923 ⟨trivial, trivial, a22922, trivial⟩

theorem a22924 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0573.g22924 ⟨trivial, trivial, trivial, trivial⟩

theorem a22925 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0573.g22925 ⟨trivial, a22924, trivial⟩

theorem a22926 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0573.g22926 ⟨trivial, a22925, trivial, trivial, trivial⟩

theorem a22927 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0573.g22927 ⟨trivial, a22926, trivial⟩

theorem a22928 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0573.g22928 ⟨trivial, a22927, trivial⟩

theorem a22929 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0573.g22929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22930 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0573.g22930 ⟨trivial, trivial, a22929, trivial⟩

theorem a22931 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0573.g22931 ⟨trivial, a22930, trivial⟩

theorem a22932 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0573.g22932 ⟨trivial, a22931, trivial, trivial, trivial⟩

theorem a22933 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0573.g22933 ⟨trivial, a22932, trivial⟩

theorem a22934 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0573.g22934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22935 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0573.g22935 ⟨a22934, a22933, a22928, a22923, trivial, trivial, a22917, trivial⟩

theorem a22936 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0573.g22936 ⟨a22935, a22913, a22896, a22884, trivial, trivial, a22874, trivial⟩

theorem a22937 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0573.g22937 ⟨a22936, a22866, trivial, a22841, trivial⟩

theorem a22938 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0573.g22938 ⟨a22937, a22813, trivial⟩

theorem a22939 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0573.g22939 ⟨trivial, trivial, trivial⟩

theorem a22940 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0573.g22940 ⟨a22939, trivial⟩

theorem a22941 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0573.g22941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22942 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0573.g22942 ⟨a22941, trivial, trivial⟩

theorem a22943 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0573.g22943 ⟨a22942, a22940, trivial⟩

theorem a22944 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0573.g22944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22945 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0573.g22945 ⟨a22944, trivial, trivial, trivial, trivial⟩

theorem a22946 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0573.g22946 ⟨a22945, a22943, trivial⟩

theorem a22947 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0573.g22947 ⟨trivial, a22946, trivial⟩

theorem a22948 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0573.g22948 ⟨a22947, a22938, trivial⟩

theorem a22949 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0573.g22949 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22950 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0573.g22950 ⟨trivial, trivial, trivial, trivial⟩

theorem a22951 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0573.g22951 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22952 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 23 Block0573.g22952 ⟨a22951, trivial, a22950, trivial, trivial, trivial, trivial⟩

theorem a22953 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0573.g22953 ⟨a22952, a22949, trivial⟩

theorem a22954 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0573.g22954 ⟨a22953, trivial⟩

theorem a22955 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0573.g22955 ⟨trivial, trivial, trivial, trivial⟩

theorem a22956 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0573.g22956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22957 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0573.g22957 ⟨trivial, a22956, trivial⟩

theorem a22958 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0573.g22958 ⟨trivial, a22957, trivial, trivial, trivial, trivial, trivial⟩

theorem a22959 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0573.g22959 ⟨a22958, trivial, a22955, trivial⟩

theorem a22960 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22960 ⟨trivial, a22959, trivial⟩

theorem a22961 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22961 ⟨trivial, a22960, trivial⟩

theorem a22962 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0574.g22962 ⟨trivial, trivial, trivial, trivial⟩

theorem a22963 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0574.g22963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22964 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0574.g22964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22965 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0574.g22965 ⟨trivial, trivial, trivial, trivial⟩

theorem a22966 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0574.g22966 ⟨trivial, trivial, a22965, trivial⟩

theorem a22967 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22967 ⟨trivial, a22966, trivial⟩

theorem a22968 : GoodAt (mkPar 11 4) tab11 [7, 2, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0574.g22968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22969 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 42 Block0574.g22969 ⟨a22968, a22967, trivial, a22964, trivial, a22963, trivial, a22962, trivial⟩

theorem a22970 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0574.g22970 ⟨a22969, a22961, trivial, trivial⟩

theorem a22971 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0574.g22971 ⟨a22970, a22954, trivial⟩

theorem a22972 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0574.g22972 ⟨trivial, trivial, trivial, trivial⟩

theorem a22973 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22973 ⟨trivial, a22972, trivial⟩

theorem a22974 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0574.g22974 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22975 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0574.g22975 ⟨a22974, a22973, trivial⟩

theorem a22976 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0574.g22976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22977 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0574.g22977 ⟨a22976, a22975, trivial⟩

theorem a22978 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0574.g22978 ⟨trivial, trivial, trivial⟩

theorem a22979 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22979 ⟨trivial, a22978, trivial⟩

theorem a22980 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0574.g22980 ⟨trivial, a22979, trivial, trivial, trivial⟩

theorem a22981 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0574.g22981 ⟨trivial, trivial, trivial, trivial⟩

theorem a22982 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22982 ⟨trivial, a22981, trivial⟩

theorem a22983 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0574.g22983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22984 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0574.g22984 ⟨a22983, a22982, trivial⟩

theorem a22985 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0574.g22985 ⟨trivial, trivial, trivial, trivial⟩

theorem a22986 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22986 ⟨trivial, a22985, trivial⟩

theorem a22987 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22987 ⟨trivial, a22986, trivial⟩

theorem a22988 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0574.g22988 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22989 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0574.g22989 ⟨a22988, a22987, a22984, trivial⟩

theorem a22990 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22990 ⟨trivial, a22989, trivial⟩

theorem a22991 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0574.g22991 ⟨trivial, trivial, trivial, trivial⟩

theorem a22992 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0574.g22992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22993 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0574.g22993 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22994 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0574.g22994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22995 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0574.g22995 ⟨trivial, trivial, trivial, trivial⟩

theorem a22996 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22996 ⟨trivial, a22995, trivial⟩

theorem a22997 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22997 ⟨trivial, a22996, trivial⟩

theorem a22998 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0574.g22998 ⟨trivial, a22997, trivial, trivial, trivial⟩

theorem a22999 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0574.g22999 ⟨trivial, a22998, trivial⟩

theorem a23000 : GoodAt (mkPar 11 4) tab11 [8, 4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0575.g23000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23001 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 9 70 Block0575.g23001 ⟨a23000, a22999, trivial, a22994, a22993, a22992, trivial, trivial, a22991, trivial⟩

theorem a23002 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0575.g23002 ⟨a23001, a22990, a22980, trivial, a22977, trivial⟩

theorem a23003 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0575.g23003 ⟨a23002, a22971, trivial⟩

theorem a23004 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0575.g23004 ⟨trivial, trivial, trivial, trivial⟩

theorem a23005 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0575.g23005 ⟨a23004, trivial, trivial⟩

theorem a23006 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0575.g23006 ⟨trivial, a23005, trivial⟩

theorem a23007 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0575.g23007 ⟨trivial, trivial, a23006, trivial⟩

theorem a23008 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0575.g23008 ⟨trivial, trivial, trivial, trivial⟩

theorem a23009 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0575.g23009 ⟨a23008, trivial, trivial⟩

theorem a23010 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0575.g23010 ⟨trivial, a23009, trivial⟩

theorem a23011 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0575.g23011 ⟨trivial, a23010, trivial⟩

theorem a23012 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0575.g23012 ⟨trivial, a23011, a23007, trivial⟩

theorem a23013 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0575.g23013 ⟨trivial, trivial, trivial, trivial⟩

theorem a23014 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0575.g23014 ⟨a23013, trivial, trivial⟩

theorem a23015 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0575.g23015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23016 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0575.g23016 ⟨a23015, a23014, trivial⟩

theorem a23017 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0575.g23017 ⟨trivial, trivial, trivial, trivial⟩

theorem a23018 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0575.g23018 ⟨a23017, trivial, a23016, trivial⟩

theorem a23019 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0575.g23019 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23020 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0575.g23020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23021 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0575.g23021 ⟨trivial, a23020, trivial⟩

theorem a23022 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0575.g23022 ⟨trivial, a23021, trivial, trivial, trivial, trivial, trivial⟩

theorem a23023 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0575.g23023 ⟨a23022, a23019, trivial⟩

theorem a23024 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0575.g23024 ⟨a23023, trivial⟩

theorem a23025 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0575.g23025 ⟨trivial, trivial, trivial, trivial⟩

theorem a23026 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0575.g23026 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23027 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0575.g23027 ⟨trivial, a23026, trivial⟩

theorem a23028 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0575.g23028 ⟨trivial, a23027, trivial, trivial, trivial, trivial⟩

theorem a23029 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0575.g23029 ⟨a23028, a23025, trivial⟩

theorem a23030 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0575.g23030 ⟨trivial, a23029, trivial⟩

theorem a23031 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0575.g23031 ⟨trivial, trivial, trivial, trivial⟩

theorem a23032 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0575.g23032 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23033 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0575.g23033 ⟨trivial, trivial, trivial, trivial⟩

theorem a23034 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0575.g23034 ⟨trivial, a23033, trivial⟩

theorem a23035 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0575.g23035 ⟨trivial, a23034, trivial, trivial⟩

theorem a23036 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0575.g23036 ⟨trivial, a23035, trivial⟩

theorem a23037 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0575.g23037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23038 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 26 Block0575.g23038 ⟨a23037, a23036, trivial, trivial, a23032, trivial, a23031, trivial⟩

theorem a23039 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0575.g23039 ⟨a23038, a23030, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
