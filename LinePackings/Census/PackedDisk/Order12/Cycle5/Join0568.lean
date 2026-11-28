module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2272
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2273
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2274
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2275
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0567

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a90880 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2272.g90880 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90881 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2272.g90881 ⟨a90880, a90879, trivial⟩

theorem a90882 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2272.g90882 ⟨trivial, trivial, trivial, trivial⟩

theorem a90883 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2272.g90883 ⟨trivial, a90882, trivial, trivial, trivial⟩

theorem a90884 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2272.g90884 ⟨a90883, trivial, trivial⟩

theorem a90885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90885 ⟨trivial, a90884, trivial⟩

theorem a90886 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2272.g90886 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90887 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2272.g90887 ⟨a90886, a90885, trivial⟩

theorem a90888 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90888 ⟨trivial, a90887, trivial⟩

theorem a90889 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2272.g90889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90890 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2272.g90890 ⟨trivial, trivial, trivial, trivial⟩

theorem a90891 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2272.g90891 ⟨trivial, trivial, trivial⟩

theorem a90892 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2272.g90892 ⟨trivial, trivial, a90891, trivial⟩

theorem a90893 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90893 ⟨trivial, a90892, trivial⟩

theorem a90894 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2272.g90894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90895 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 15 Block2272.g90895 ⟨a90894, a90893, a90890, a90889, trivial, trivial, trivial, trivial, trivial⟩

theorem a90896 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2272.g90896 ⟨a90895, a90888, a90881, trivial⟩

theorem a90897 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90897 ⟨trivial, a90896, trivial⟩

theorem a90898 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2272.g90898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90899 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2272.g90899 ⟨trivial, trivial, trivial⟩

theorem a90900 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90900 ⟨trivial, a90899, trivial⟩

theorem a90901 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2272.g90901 ⟨trivial, a90900, a90898, trivial, trivial⟩

theorem a90902 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 8, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2272.g90902 ⟨trivial, trivial, trivial⟩

theorem a90903 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90903 ⟨trivial, a90902, trivial⟩

theorem a90904 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90904 ⟨trivial, a90903, trivial⟩

theorem a90905 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2272.g90905 ⟨trivial, a90904, trivial, trivial⟩

theorem a90906 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2272.g90906 ⟨trivial, trivial, trivial, trivial⟩

theorem a90907 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90907 ⟨trivial, a90906, trivial⟩

theorem a90908 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2272.g90908 ⟨trivial, a90907, trivial, a90905, trivial⟩

theorem a90909 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90909 ⟨trivial, a90908, trivial⟩

theorem a90910 : GoodAt (mkPar 12 5) tab12 [9, 5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block2272.g90910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90911 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 254 Block2272.g90911 ⟨a90910, a90909, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a90901, trivial⟩

theorem a90912 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block2272.g90912 ⟨a90911, a90897, a90876, a90873, a90869, a90868, trivial⟩

theorem a90913 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2272.g90913 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90914 : GoodAt (mkPar 12 5) tab12 [5, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2272.g90914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90915 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2272.g90915 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90916 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2272.g90916 ⟨trivial, trivial, trivial, trivial⟩

theorem a90917 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2272.g90917 ⟨trivial, trivial, trivial, trivial⟩

theorem a90918 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2272.g90918 ⟨trivial, a90917, trivial⟩

theorem a90919 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2272.g90919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90920 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2273.g90920 ⟨a90919, a90918, trivial, a90916, trivial⟩

theorem a90921 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2273.g90921 ⟨trivial, trivial, a90920, trivial⟩

theorem a90922 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2273.g90922 ⟨trivial, trivial, trivial, trivial⟩

theorem a90923 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2273.g90923 ⟨trivial, trivial, trivial, trivial⟩

theorem a90924 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90924 ⟨trivial, a90923, trivial⟩

theorem a90925 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2273.g90925 ⟨trivial, a90924, trivial, a90922, trivial⟩

theorem a90926 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90926 ⟨trivial, a90925, trivial⟩

theorem a90927 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2273.g90927 ⟨trivial, a90926, a90921, a90915, trivial⟩

theorem a90928 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2273.g90928 ⟨trivial, trivial, trivial⟩

theorem a90929 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90929 ⟨trivial, a90928, trivial⟩

theorem a90930 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90930 ⟨trivial, a90929, trivial⟩

theorem a90931 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2273.g90931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90932 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2273.g90932 ⟨a90931, a90930, trivial⟩

theorem a90933 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90933 ⟨trivial, a90932, trivial⟩

theorem a90934 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2273.g90934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90935 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2273.g90935 ⟨a90934, a90933, trivial, trivial, trivial⟩

theorem a90936 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2273.g90936 ⟨trivial, trivial, trivial, trivial⟩

theorem a90937 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2273.g90937 ⟨trivial, trivial, trivial⟩

theorem a90938 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90938 ⟨trivial, a90937, trivial⟩

theorem a90939 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2273.g90939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90940 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2273.g90940 ⟨a90939, a90938, a90936, trivial, trivial⟩

theorem a90941 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90941 ⟨trivial, a90940, trivial⟩

theorem a90942 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2273.g90942 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90943 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2273.g90943 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90944 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90944 ⟨trivial, a90943, trivial⟩

theorem a90945 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2273.g90945 ⟨trivial, a90944, trivial, trivial, trivial, trivial, trivial, a90942, trivial⟩

theorem a90946 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2273.g90946 ⟨a90945, a90941, trivial, trivial, a90935, trivial⟩

theorem a90947 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2273.g90947 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90948 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90948 ⟨trivial, a90947, trivial⟩

theorem a90949 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2273.g90949 ⟨a90948, trivial⟩

theorem a90950 : GoodAt (mkPar 12 5) tab12 [0, 2, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2273.g90950 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90951 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2273.g90951 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90952 : GoodAt (mkPar 12 5) tab12 [1, 2, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90952 ⟨trivial, a90951, trivial⟩

theorem a90953 : GoodAt (mkPar 12 5) tab12 [2, 7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2273.g90953 ⟨trivial, a90952, a90950, trivial⟩

theorem a90954 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2273.g90954 ⟨a90953, a90949, a90946, trivial⟩

theorem a90955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2273.g90955 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90956 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2273.g90956 ⟨a90955, trivial, trivial⟩

theorem a90957 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2273.g90957 ⟨trivial, trivial, trivial, trivial⟩

theorem a90958 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90958 ⟨trivial, a90957, trivial⟩

theorem a90959 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2273.g90959 ⟨trivial, a90958, trivial⟩

theorem a90960 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2274.g90960 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90961 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2274.g90961 ⟨a90960, a90959, trivial⟩

theorem a90962 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2274.g90962 ⟨trivial, trivial, a90961, trivial⟩

theorem a90963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2274.g90963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90964 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2274.g90964 ⟨trivial, trivial, trivial, trivial⟩

theorem a90965 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2274.g90965 ⟨trivial, trivial, a90964, trivial⟩

theorem a90966 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2274.g90966 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90967 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2274.g90967 ⟨a90966, trivial⟩

theorem a90968 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90968 ⟨trivial, a90967, trivial⟩

theorem a90969 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2274.g90969 ⟨trivial, a90968, trivial, trivial, trivial, trivial⟩

theorem a90970 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2274.g90970 ⟨a90969, a90965, a90963, trivial⟩

theorem a90971 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2274.g90971 ⟨trivial, trivial, trivial, trivial⟩

theorem a90972 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2274.g90972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90973 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2274.g90973 ⟨a90972, a90971, trivial, trivial, trivial⟩

theorem a90974 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2274.g90974 ⟨a90973, a90970, trivial⟩

theorem a90975 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2274.g90975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90976 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2274.g90976 ⟨a90975, trivial, trivial, trivial, trivial⟩

theorem a90977 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2274.g90977 ⟨a90976, a90974, trivial⟩

theorem a90978 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2274.g90978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90979 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90979 ⟨trivial, a90978, trivial⟩

theorem a90980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2274.g90980 ⟨trivial, trivial, a90979, trivial⟩

theorem a90981 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2274.g90981 ⟨trivial, trivial, trivial, trivial⟩

theorem a90982 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2274.g90982 ⟨trivial, trivial, trivial⟩

theorem a90983 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90983 ⟨trivial, a90982, trivial⟩

theorem a90984 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90984 ⟨trivial, a90983, trivial⟩

theorem a90985 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2274.g90985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90986 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2274.g90986 ⟨a90985, a90984, a90981, trivial, trivial, a90980, trivial⟩

theorem a90987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2274.g90987 ⟨a90986, a90977, trivial⟩

theorem a90988 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90988 ⟨trivial, a90987, trivial⟩

theorem a90989 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2274.g90989 ⟨trivial, trivial, trivial, trivial⟩

theorem a90990 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90990 ⟨trivial, a90989, trivial⟩

theorem a90991 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90991 ⟨trivial, a90990, trivial⟩

theorem a90992 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90992 ⟨trivial, a90991, trivial⟩

theorem a90993 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2274.g90993 ⟨trivial, trivial, trivial, trivial⟩

theorem a90994 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2274.g90994 ⟨trivial, trivial, a90993, trivial⟩

theorem a90995 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2274.g90995 ⟨trivial, trivial, trivial, trivial⟩

theorem a90996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90996 ⟨trivial, a90995, trivial⟩

theorem a90997 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90997 ⟨trivial, a90996, trivial⟩

theorem a90998 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2274.g90998 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90999 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2274.g90999 ⟨trivial, a90998, trivial⟩

theorem a91000 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2275.g91000 ⟨trivial, a90999, trivial⟩

theorem a91001 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2275.g91001 ⟨trivial, a91000, trivial⟩

theorem a91002 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2275.g91002 ⟨trivial, a91001, a90997, trivial⟩

theorem a91003 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2275.g91003 ⟨trivial, a91002, trivial⟩

theorem a91004 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2275.g91004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91005 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2275.g91005 ⟨a91004, a91003, a90994, trivial, trivial, trivial, trivial, a90992, trivial⟩

theorem a91006 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2275.g91006 ⟨a91005, a90988, a90962, a90956, trivial⟩

theorem a91007 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2275.g91007 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91008 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2275.g91008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91009 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2275.g91009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91010 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2275.g91010 ⟨a91009, trivial, trivial, trivial⟩

theorem a91011 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2275.g91011 ⟨trivial, trivial, a91010, trivial⟩

theorem a91012 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2275.g91012 ⟨trivial, trivial, trivial, trivial⟩

theorem a91013 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2275.g91013 ⟨a91012, trivial⟩

theorem a91014 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2275.g91014 ⟨trivial, a91013, trivial⟩

theorem a91015 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2275.g91015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91016 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2275.g91016 ⟨a91015, a91014, trivial⟩

theorem a91017 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2275.g91017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2275.g91018 ⟨a91017, trivial, trivial⟩

theorem a91019 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2275.g91019 ⟨trivial, a91018, trivial⟩

theorem a91020 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2275.g91020 ⟨trivial, a91019, trivial⟩

theorem a91021 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2275.g91021 ⟨trivial, trivial, trivial, trivial⟩

theorem a91022 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2275.g91022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a91023 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2275.g91023 ⟨a91022, a91021, trivial⟩

theorem a91024 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2275.g91024 ⟨trivial, a91023, trivial⟩

theorem a91025 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2275.g91025 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91026 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2275.g91026 ⟨a91025, a91024, trivial⟩

theorem a91027 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2275.g91027 ⟨trivial, a91026, trivial⟩

theorem a91028 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2275.g91028 ⟨trivial, a91027, a91020, trivial⟩

theorem a91029 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2275.g91029 ⟨trivial, trivial, trivial, trivial⟩

theorem a91030 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2275.g91030 ⟨trivial, trivial, trivial, trivial⟩

theorem a91031 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2275.g91031 ⟨trivial, a91030, trivial, trivial, trivial⟩

theorem a91032 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2275.g91032 ⟨a91031, a91029, trivial⟩

theorem a91033 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2275.g91033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2275.g91034 ⟨a91033, trivial, trivial, trivial, trivial⟩

theorem a91035 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2275.g91035 ⟨a91034, a91032, trivial⟩

theorem a91036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2275.g91036 ⟨trivial, trivial, trivial, trivial⟩

theorem a91037 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2275.g91037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a91038 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2275.g91038 ⟨a91037, trivial, trivial, trivial, trivial, a91036, trivial⟩

theorem a91039 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 8, 7, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2275.g91039 ⟨a91038, a91035, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
