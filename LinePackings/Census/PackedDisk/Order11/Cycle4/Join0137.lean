module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0548
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0549
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0550
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0551
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0136

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a21920 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21920 ⟨trivial, a21919, trivial⟩

theorem a21921 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0548.g21921 ⟨trivial, trivial, trivial, trivial⟩

theorem a21922 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0548.g21922 ⟨a21921, trivial, trivial⟩

theorem a21923 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0548.g21923 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21924 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0548.g21924 ⟨a21923, a21922, trivial⟩

theorem a21925 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0548.g21925 ⟨a21924, trivial⟩

theorem a21926 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0548.g21926 ⟨trivial, trivial, trivial⟩

theorem a21927 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0548.g21927 ⟨trivial, a21926, trivial, trivial⟩

theorem a21928 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0548.g21928 ⟨trivial, trivial, trivial, trivial⟩

theorem a21929 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21929 ⟨trivial, a21928, trivial⟩

theorem a21930 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21930 ⟨trivial, a21929, trivial⟩

theorem a21931 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0548.g21931 ⟨trivial, trivial, trivial⟩

theorem a21932 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0548.g21932 ⟨trivial, trivial, trivial⟩

theorem a21933 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21933 ⟨trivial, a21932, trivial⟩

theorem a21934 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0548.g21934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21935 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0548.g21935 ⟨a21934, a21933, a21931, trivial⟩

theorem a21936 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0548.g21936 ⟨a21935, trivial⟩

theorem a21937 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0548.g21937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21938 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21938 ⟨trivial, a21937, trivial⟩

theorem a21939 : GoodAt (mkPar 11 4) tab11 [4, 6, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21939 ⟨trivial, a21938, trivial⟩

theorem a21940 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0548.g21940 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21941 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0548.g21941 ⟨a21940, trivial⟩

theorem a21942 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 79 Block0548.g21942 ⟨trivial, a21941, a21939, trivial, trivial, trivial, trivial, trivial⟩

theorem a21943 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0548.g21943 ⟨a21942, a21936, a21930, trivial, trivial, trivial, a21927, trivial⟩

theorem a21944 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0548.g21944 ⟨a21943, a21925, a21920, trivial, a21915, trivial⟩

theorem a21945 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0548.g21945 ⟨a21944, a21904, trivial⟩

theorem a21946 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0548.g21946 ⟨trivial, trivial, trivial⟩

theorem a21947 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0548.g21947 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21948 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0548.g21948 ⟨a21947, a21946, trivial⟩

theorem a21949 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21949 ⟨trivial, a21948, trivial⟩

theorem a21950 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0548.g21950 ⟨a21949, a21945, trivial⟩

theorem a21951 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0548.g21951 ⟨a21950, a21874, trivial⟩

theorem a21952 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0548.g21952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21953 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21953 ⟨trivial, a21952, trivial⟩

theorem a21954 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0548.g21954 ⟨trivial, a21953, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21955 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0548.g21955 ⟨a21954, trivial, trivial, trivial⟩

theorem a21956 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0548.g21956 ⟨trivial, a21955, trivial⟩

theorem a21957 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0548.g21957 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21958 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0548.g21958 ⟨a21957, trivial⟩

theorem a21959 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0548.g21959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21960 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0549.g21960 ⟨a21959, trivial, trivial, trivial, trivial⟩

theorem a21961 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21961 ⟨trivial, a21960, trivial⟩

theorem a21962 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0549.g21962 ⟨trivial, a21961, trivial, trivial, trivial⟩

theorem a21963 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0549.g21963 ⟨a21962, trivial⟩

theorem a21964 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0549.g21964 ⟨trivial, a21963, a21958, trivial⟩

theorem a21965 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0549.g21965 ⟨trivial, trivial, trivial⟩

theorem a21966 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0549.g21966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21967 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0549.g21967 ⟨a21966, trivial, trivial, trivial, trivial⟩

theorem a21968 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21968 ⟨trivial, a21967, trivial⟩

theorem a21969 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0549.g21969 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21970 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0549.g21970 ⟨a21969, a21968, trivial, trivial⟩

theorem a21971 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0549.g21971 ⟨a21970, trivial⟩

theorem a21972 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0549.g21972 ⟨trivial, a21971, a21965, trivial⟩

theorem a21973 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0549.g21973 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21974 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21974 ⟨trivial, a21973, trivial⟩

theorem a21975 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0549.g21975 ⟨trivial, a21974, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21976 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0549.g21976 ⟨a21975, trivial, trivial, trivial, trivial⟩

theorem a21977 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0549.g21977 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21978 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21978 ⟨trivial, a21977, trivial⟩

theorem a21979 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0549.g21979 ⟨trivial, a21978, trivial, trivial, trivial, trivial, trivial⟩

theorem a21980 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0549.g21980 ⟨a21979, a21976, trivial⟩

theorem a21981 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21981 ⟨trivial, a21980, trivial⟩

theorem a21982 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0549.g21982 ⟨trivial, trivial, trivial, trivial⟩

theorem a21983 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 2, 0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0549.g21983 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21984 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 2, 0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21984 ⟨trivial, a21983, trivial⟩

theorem a21985 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0549.g21985 ⟨trivial, a21984, trivial, trivial⟩

theorem a21986 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0549.g21986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21987 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0549.g21987 ⟨a21986, a21985, trivial, trivial, trivial, trivial⟩

theorem a21988 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21988 ⟨trivial, a21987, trivial⟩

theorem a21989 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0549.g21989 ⟨trivial, a21988, trivial, trivial, trivial⟩

theorem a21990 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0549.g21990 ⟨a21989, trivial⟩

theorem a21991 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0549.g21991 ⟨trivial, a21990, trivial, trivial, a21982, trivial⟩

theorem a21992 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0549.g21992 ⟨a21991, a21981, a21972, a21964, a21956, trivial⟩

theorem a21993 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0549.g21993 ⟨a21992, trivial⟩

theorem a21994 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0549.g21994 ⟨a21993, trivial⟩

theorem a21995 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0549.g21995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21996 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21996 ⟨trivial, a21995, trivial⟩

theorem a21997 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21997 ⟨trivial, a21996, trivial⟩

theorem a21998 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0549.g21998 ⟨trivial, a21997, trivial⟩

theorem a21999 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0549.g21999 ⟨trivial, a21998, trivial, trivial, trivial⟩

theorem a22000 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0550.g22000 ⟨a21999, trivial, trivial⟩

theorem a22001 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0550.g22001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22002 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0550.g22002 ⟨a22001, trivial, trivial, trivial, trivial⟩

theorem a22003 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0550.g22003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22004 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0550.g22004 ⟨a22003, trivial, trivial, a22002, trivial⟩

theorem a22005 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0550.g22005 ⟨trivial, trivial, a22004, trivial⟩

theorem a22006 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0550.g22006 ⟨trivial, a22005, trivial⟩

theorem a22007 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0550.g22007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22008 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0550.g22008 ⟨trivial, trivial, trivial, a22007, trivial⟩

theorem a22009 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0550.g22009 ⟨trivial, a22008, trivial⟩

theorem a22010 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0550.g22010 ⟨trivial, a22009, trivial, trivial, trivial, trivial, trivial⟩

theorem a22011 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0550.g22011 ⟨a22010, a22006, trivial, trivial, trivial, trivial⟩

theorem a22012 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0550.g22012 ⟨a22011, a22000, trivial⟩

theorem a22013 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0550.g22013 ⟨trivial, trivial, trivial, trivial⟩

theorem a22014 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0550.g22014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22015 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0550.g22015 ⟨trivial, trivial, trivial, a22014, trivial⟩

theorem a22016 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0550.g22016 ⟨trivial, trivial, a22015, trivial⟩

theorem a22017 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0550.g22017 ⟨trivial, a22016, trivial⟩

theorem a22018 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0550.g22018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22019 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0550.g22019 ⟨trivial, trivial, a22018, trivial⟩

theorem a22020 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0550.g22020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22021 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0550.g22021 ⟨trivial, a22020, trivial⟩

theorem a22022 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0550.g22022 ⟨trivial, a22021, trivial, trivial, trivial, trivial, trivial, a22019, trivial⟩

theorem a22023 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0550.g22023 ⟨a22022, a22017, a22013, trivial, trivial⟩

theorem a22024 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0550.g22024 ⟨trivial, a22023, trivial⟩

theorem a22025 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0550.g22025 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22026 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0550.g22026 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22027 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0550.g22027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22028 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0550.g22028 ⟨trivial, trivial, a22027, trivial⟩

theorem a22029 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0550.g22029 ⟨trivial, a22028, trivial⟩

theorem a22030 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 21 Block0550.g22030 ⟨trivial, a22029, trivial, a22026, trivial, trivial⟩

theorem a22031 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0550.g22031 ⟨trivial, a22030, trivial⟩

theorem a22032 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0550.g22032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22033 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0550.g22033 ⟨a22032, a22031, trivial, trivial, trivial, trivial, a22025, trivial⟩

theorem a22034 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0550.g22034 ⟨a22033, a22024, trivial, trivial, trivial, trivial⟩

theorem a22035 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0550.g22035 ⟨a22034, a22012, trivial⟩

theorem a22036 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0550.g22036 ⟨trivial, trivial, trivial⟩

theorem a22037 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0550.g22037 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22038 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0550.g22038 ⟨trivial, a22037, trivial⟩

theorem a22039 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0550.g22039 ⟨trivial, a22038, trivial, trivial, trivial⟩

theorem a22040 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22040 ⟨trivial, a22039, trivial⟩

theorem a22041 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0551.g22041 ⟨trivial, a22040, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22042 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0551.g22042 ⟨a22041, trivial, a22036, trivial⟩

theorem a22043 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0551.g22043 ⟨a22042, a22035, trivial⟩

theorem a22044 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0551.g22044 ⟨trivial, trivial, trivial⟩

theorem a22045 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22045 ⟨trivial, a22044, trivial⟩

theorem a22046 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22046 ⟨trivial, a22045, trivial⟩

theorem a22047 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0551.g22047 ⟨a22046, a22043, trivial⟩

theorem a22048 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0551.g22048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22049 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0551.g22049 ⟨a22048, trivial, trivial, trivial, trivial⟩

theorem a22050 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0551.g22050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22051 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0551.g22051 ⟨trivial, trivial, a22050, trivial⟩

theorem a22052 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22052 ⟨trivial, a22051, trivial⟩

theorem a22053 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0551.g22053 ⟨trivial, a22052, trivial, trivial, trivial, trivial, trivial⟩

theorem a22054 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0551.g22054 ⟨a22053, a22049, trivial⟩

theorem a22055 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0551.g22055 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22056 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22056 ⟨trivial, a22055, trivial⟩

theorem a22057 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0551.g22057 ⟨trivial, a22056, trivial, trivial, trivial, trivial⟩

theorem a22058 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0551.g22058 ⟨a22057, a22054, trivial⟩

theorem a22059 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0551.g22059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22060 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0551.g22060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22061 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0551.g22061 ⟨a22060, a22059, trivial, trivial⟩

theorem a22062 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22062 ⟨trivial, a22061, trivial⟩

theorem a22063 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22063 ⟨trivial, a22062, trivial⟩

theorem a22064 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0551.g22064 ⟨trivial, trivial, trivial, trivial⟩

theorem a22065 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22065 ⟨trivial, a22064, trivial⟩

theorem a22066 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0551.g22066 ⟨trivial, a22065, trivial, trivial, trivial, trivial⟩

theorem a22067 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0551.g22067 ⟨a22066, a22063, a22058, trivial⟩

theorem a22068 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0551.g22068 ⟨trivial, trivial, trivial, trivial⟩

theorem a22069 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0551.g22069 ⟨trivial, trivial, trivial⟩

theorem a22070 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0551.g22070 ⟨trivial, a22069, trivial, trivial⟩

theorem a22071 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0551.g22071 ⟨a22070, trivial⟩

theorem a22072 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0551.g22072 ⟨trivial, a22071, trivial, a22068, trivial⟩

theorem a22073 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0551.g22073 ⟨trivial, trivial, trivial, trivial⟩

theorem a22074 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22074 ⟨trivial, a22073, trivial⟩

theorem a22075 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0551.g22075 ⟨trivial, a22074, trivial, a22072, trivial⟩

theorem a22076 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0551.g22076 ⟨trivial, trivial, trivial⟩

theorem a22077 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0551.g22077 ⟨trivial, trivial, trivial⟩

theorem a22078 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0551.g22078 ⟨trivial, a22077, trivial⟩

theorem a22079 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0551.g22079 ⟨trivial, a22078, a22076, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
