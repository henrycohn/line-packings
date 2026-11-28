module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1572
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1573
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1574
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1575
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0392

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a62880 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62880 ⟨trivial, a62879, trivial⟩

theorem a62881 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1572.g62881 ⟨trivial, a62880, trivial, trivial⟩

theorem a62882 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1572.g62882 ⟨trivial, trivial, trivial⟩

theorem a62883 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1572.g62883 ⟨trivial, trivial, a62882, trivial⟩

theorem a62884 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62884 ⟨trivial, a62883, trivial⟩

theorem a62885 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1572.g62885 ⟨trivial, a62884, trivial, trivial, trivial⟩

theorem a62886 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62886 ⟨trivial, a62885, trivial⟩

theorem a62887 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1572.g62887 ⟨trivial, trivial, trivial, trivial⟩

theorem a62888 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1572.g62888 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62889 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62889 ⟨trivial, a62888, trivial⟩

theorem a62890 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1572.g62890 ⟨trivial, a62889, trivial, trivial⟩

theorem a62891 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 431 Block1572.g62891 ⟨trivial, trivial, a62890, trivial, a62887, trivial, trivial, trivial, trivial, trivial⟩

theorem a62892 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1572.g62892 ⟨a62891, a62886, a62881, trivial, trivial, trivial, trivial, a62875, trivial⟩

theorem a62893 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1572.g62893 ⟨a62892, a62870, a62856, trivial, trivial, a62848, trivial⟩

theorem a62894 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1572.g62894 ⟨a62893, a62827, a62805, trivial⟩

theorem a62895 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1572.g62895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1572.g62896 ⟨a62895, trivial, trivial, trivial, trivial, trivial⟩

theorem a62897 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1572.g62897 ⟨a62896, trivial, trivial⟩

theorem a62898 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1572.g62898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62899 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1572.g62899 ⟨a62898, trivial, a62897, trivial⟩

theorem a62900 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62900 ⟨trivial, a62899, trivial⟩

theorem a62901 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1572.g62901 ⟨a62900, a62894, trivial⟩

theorem a62902 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1572.g62902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62903 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1572.g62903 ⟨trivial, trivial, trivial, a62902, trivial⟩

theorem a62904 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1572.g62904 ⟨a62903, trivial⟩

theorem a62905 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1572.g62905 ⟨trivial, a62904, trivial, trivial, trivial, trivial⟩

theorem a62906 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1572.g62906 ⟨a62905, trivial, trivial, trivial⟩

theorem a62907 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1572.g62907 ⟨trivial, trivial, a62906, trivial⟩

theorem a62908 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62908 ⟨trivial, a62907, trivial⟩

theorem a62909 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62909 ⟨trivial, a62908, trivial⟩

theorem a62910 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62910 ⟨trivial, a62909, trivial⟩

theorem a62911 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1572.g62911 ⟨trivial, trivial, trivial⟩

theorem a62912 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62912 ⟨trivial, a62911, trivial⟩

theorem a62913 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1572.g62913 ⟨trivial, a62912, trivial, trivial, trivial⟩

theorem a62914 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1572.g62914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62915 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1572.g62915 ⟨a62914, trivial, trivial, trivial⟩

theorem a62916 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1572.g62916 ⟨trivial, trivial, a62915, trivial⟩

theorem a62917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62917 ⟨trivial, a62916, trivial⟩

theorem a62918 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62918 ⟨trivial, a62917, trivial⟩

theorem a62919 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1572.g62919 ⟨trivial, a62918, trivial⟩

theorem a62920 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62920 ⟨trivial, a62919, trivial⟩

theorem a62921 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1573.g62921 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62922 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1573.g62922 ⟨trivial, trivial, trivial, trivial⟩

theorem a62923 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62923 ⟨trivial, a62922, trivial⟩

theorem a62924 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 367 Block1573.g62924 ⟨trivial, a62923, trivial, trivial, a62921, trivial, trivial, trivial, trivial, trivial⟩

theorem a62925 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1573.g62925 ⟨a62924, a62920, a62913, trivial, trivial, a62910, trivial⟩

theorem a62926 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1573.g62926 ⟨a62925, trivial, trivial⟩

theorem a62927 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1573.g62927 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62928 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1573.g62928 ⟨a62927, trivial, trivial⟩

theorem a62929 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62929 ⟨trivial, a62928, trivial⟩

theorem a62930 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1573.g62930 ⟨trivial, a62929, trivial, trivial, trivial⟩

theorem a62931 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1573.g62931 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62932 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1573.g62932 ⟨trivial, trivial, trivial⟩

theorem a62933 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62933 ⟨trivial, a62932, trivial⟩

theorem a62934 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62934 ⟨trivial, a62933, trivial⟩

theorem a62935 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1573.g62935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62936 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 7 Block1573.g62936 ⟨a62935, a62934, a62931, trivial, trivial, trivial, trivial⟩

theorem a62937 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1573.g62937 ⟨a62936, trivial, trivial⟩

theorem a62938 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62938 ⟨trivial, a62937, trivial⟩

theorem a62939 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1573.g62939 ⟨trivial, trivial, trivial⟩

theorem a62940 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62940 ⟨trivial, a62939, trivial⟩

theorem a62941 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1573.g62941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62942 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1573.g62942 ⟨a62941, a62940, trivial, trivial⟩

theorem a62943 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1573.g62943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1573.g62944 ⟨trivial, trivial, trivial⟩

theorem a62945 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62945 ⟨trivial, a62944, trivial⟩

theorem a62946 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1573.g62946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62947 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1573.g62947 ⟨a62946, a62945, trivial, trivial⟩

theorem a62948 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1573.g62948 ⟨trivial, a62947, trivial⟩

theorem a62949 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1573.g62949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62950 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1573.g62950 ⟨a62949, a62948, trivial, a62943, trivial, trivial, trivial, a62942, trivial⟩

theorem a62951 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1573.g62951 ⟨a62950, a62938, a62930, a62926, trivial⟩

theorem a62952 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1573.g62952 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62953 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1573.g62953 ⟨a62952, trivial, trivial⟩

theorem a62954 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1573.g62954 ⟨trivial, trivial, trivial⟩

theorem a62955 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1573.g62955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62956 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1573.g62956 ⟨a62955, a62954, a62953, trivial⟩

theorem a62957 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1573.g62957 ⟨trivial, trivial, a62956, trivial⟩

theorem a62958 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1573.g62958 ⟨trivial, trivial, trivial⟩

theorem a62959 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1573.g62959 ⟨a62958, trivial⟩

theorem a62960 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1574.g62960 ⟨trivial, a62959, trivial, trivial, trivial⟩

theorem a62961 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1574.g62961 ⟨a62960, trivial, trivial, trivial⟩

theorem a62962 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1574.g62962 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62963 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1574.g62963 ⟨a62962, trivial⟩

theorem a62964 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62964 ⟨trivial, a62963, trivial⟩

theorem a62965 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1574.g62965 ⟨trivial, a62964, trivial, trivial, trivial⟩

theorem a62966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1574.g62966 ⟨a62965, trivial, a62961, trivial⟩

theorem a62967 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1574.g62967 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62968 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1574.g62968 ⟨a62967, trivial⟩

theorem a62969 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62969 ⟨trivial, a62968, trivial⟩

theorem a62970 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62970 ⟨trivial, a62969, trivial⟩

theorem a62971 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1574.g62971 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62972 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1574.g62972 ⟨a62971, trivial⟩

theorem a62973 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62973 ⟨trivial, a62972, trivial⟩

theorem a62974 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1574.g62974 ⟨trivial, a62973, trivial, trivial, trivial, trivial, trivial⟩

theorem a62975 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1574.g62975 ⟨a62974, a62970, trivial, trivial, trivial⟩

theorem a62976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1574.g62976 ⟨a62975, a62966, trivial⟩

theorem a62977 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1574.g62977 ⟨trivial, trivial, trivial⟩

theorem a62978 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1574.g62978 ⟨trivial, trivial, trivial⟩

theorem a62979 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 111 Block1574.g62979 ⟨trivial, trivial, a62978, trivial, trivial, trivial, trivial, trivial⟩

theorem a62980 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1574.g62980 ⟨a62979, trivial, trivial, a62977, trivial⟩

theorem a62981 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1574.g62981 ⟨a62980, a62976, trivial⟩

theorem a62982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1574.g62982 ⟨trivial, trivial, trivial, trivial⟩

theorem a62983 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1574.g62983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62984 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1574.g62984 ⟨a62983, trivial, trivial, trivial, a62982, trivial⟩

theorem a62985 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1574.g62985 ⟨a62984, a62981, trivial⟩

theorem a62986 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1574.g62986 ⟨trivial, trivial, trivial⟩

theorem a62987 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62987 ⟨trivial, a62986, trivial⟩

theorem a62988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1574.g62988 ⟨a62987, a62985, trivial⟩

theorem a62989 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1574.g62989 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62990 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1574.g62990 ⟨a62989, trivial, trivial, trivial⟩

theorem a62991 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1574.g62991 ⟨trivial, trivial, a62990, trivial⟩

theorem a62992 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62992 ⟨trivial, a62991, trivial⟩

theorem a62993 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62993 ⟨trivial, a62992, trivial⟩

theorem a62994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62994 ⟨trivial, a62993, trivial⟩

theorem a62995 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1574.g62995 ⟨trivial, trivial, trivial, trivial⟩

theorem a62996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1574.g62996 ⟨trivial, a62995, trivial⟩

theorem a62997 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1574.g62997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62998 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1574.g62998 ⟨a62997, a62996, trivial⟩

theorem a62999 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1574.g62999 ⟨trivial, trivial, trivial⟩

theorem a63000 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1575.g63000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63001 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1575.g63001 ⟨a63000, a62999, a62998, trivial⟩

theorem a63002 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63002 ⟨trivial, a63001, trivial⟩

theorem a63003 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1575.g63003 ⟨trivial, trivial, trivial, trivial⟩

theorem a63004 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1575.g63004 ⟨trivial, trivial, trivial, a63003, trivial⟩

theorem a63005 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63005 ⟨trivial, a63004, trivial⟩

theorem a63006 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1575.g63006 ⟨trivial, a63005, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63007 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1575.g63007 ⟨a63006, a63002, trivial, trivial, trivial, a62994, trivial⟩

theorem a63008 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1575.g63008 ⟨a63007, a62988, trivial, trivial⟩

theorem a63009 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1575.g63009 ⟨trivial, trivial, trivial, trivial⟩

theorem a63010 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1575.g63010 ⟨a63009, trivial⟩

theorem a63011 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63011 ⟨trivial, a63010, trivial⟩

theorem a63012 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63012 ⟨trivial, a63011, trivial⟩

theorem a63013 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1575.g63013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63014 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1575.g63014 ⟨a63013, a63012, trivial, trivial, trivial⟩

theorem a63015 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1575.g63015 ⟨a63014, trivial, trivial⟩

theorem a63016 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1575.g63016 ⟨trivial, trivial, trivial⟩

theorem a63017 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1575.g63017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63018 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1575.g63018 ⟨a63017, trivial, trivial, a63016, trivial⟩

theorem a63019 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1575.g63019 ⟨a63018, a63015, trivial⟩

theorem a63020 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1575.g63020 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63021 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1575.g63021 ⟨a63020, a63019, trivial⟩

theorem a63022 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63022 ⟨trivial, a63021, trivial⟩

theorem a63023 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1575.g63023 ⟨trivial, trivial, trivial, trivial⟩

theorem a63024 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1575.g63024 ⟨trivial, trivial, trivial⟩

theorem a63025 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63025 ⟨trivial, a63024, trivial⟩

theorem a63026 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1575.g63026 ⟨trivial, a63025, trivial, trivial⟩

theorem a63027 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1575.g63027 ⟨trivial, trivial, trivial⟩

theorem a63028 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63028 ⟨trivial, a63027, trivial⟩

theorem a63029 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1575.g63029 ⟨trivial, trivial, a63028, trivial⟩

theorem a63030 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63030 ⟨trivial, a63029, trivial⟩

theorem a63031 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1575.g63031 ⟨trivial, trivial, trivial, trivial⟩

theorem a63032 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 479 Block1575.g63032 ⟨trivial, trivial, trivial, a63031, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63033 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1575.g63033 ⟨a63032, a63030, a63026, trivial, trivial, a63023, trivial⟩

theorem a63034 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1575.g63034 ⟨a63033, a63022, trivial, trivial⟩

theorem a63035 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63035 ⟨trivial, a63034, trivial⟩

theorem a63036 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1575.g63036 ⟨trivial, trivial, trivial⟩

theorem a63037 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1575.g63037 ⟨trivial, a63036, trivial⟩

theorem a63038 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1575.g63038 ⟨trivial, a63037, trivial, trivial, trivial⟩

theorem a63039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1575.g63039 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
