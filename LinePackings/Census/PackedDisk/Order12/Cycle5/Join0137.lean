module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0548
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0549
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0550
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0551
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0136

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a21920 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0548.g21920 ⟨a21919, trivial, trivial⟩

theorem a21921 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 2, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0548.g21921 ⟨trivial, trivial, trivial, trivial⟩

theorem a21922 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0548.g21922 ⟨trivial, trivial, a21921, trivial⟩

theorem a21923 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0548.g21923 ⟨trivial, a21922, trivial⟩

theorem a21924 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0548.g21924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21925 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0548.g21925 ⟨a21924, a21923, trivial, trivial, trivial⟩

theorem a21926 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0548.g21926 ⟨a21925, trivial⟩

theorem a21927 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0548.g21927 ⟨a21926, trivial, trivial⟩

theorem a21928 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0548.g21928 ⟨trivial, trivial, trivial⟩

theorem a21929 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0548.g21929 ⟨trivial, a21928, trivial⟩

theorem a21930 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0548.g21930 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21931 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0548.g21931 ⟨trivial, a21930, trivial⟩

theorem a21932 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0548.g21932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a21931, trivial⟩

theorem a21933 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0548.g21933 ⟨a21932, a21929, trivial, trivial, trivial⟩

theorem a21934 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0548.g21934 ⟨trivial, trivial, trivial⟩

theorem a21935 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0548.g21935 ⟨trivial, a21934, trivial, trivial, trivial, trivial⟩

theorem a21936 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0548.g21936 ⟨trivial, trivial, trivial, trivial, trivial, a21935, trivial⟩

theorem a21937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0548.g21937 ⟨a21936, a21933, trivial⟩

theorem a21938 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0548.g21938 ⟨trivial, trivial, trivial, trivial⟩

theorem a21939 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0548.g21939 ⟨trivial, a21938, trivial⟩

theorem a21940 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0548.g21940 ⟨trivial, a21939, trivial⟩

theorem a21941 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0548.g21941 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21942 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0548.g21942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21943 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0548.g21943 ⟨a21942, a21941, trivial⟩

theorem a21944 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0548.g21944 ⟨trivial, a21943, trivial⟩

theorem a21945 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0548.g21945 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21946 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0548.g21946 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21947 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0548.g21947 ⟨trivial, a21946, trivial⟩

theorem a21948 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0548.g21948 ⟨trivial, a21947, a21945, trivial⟩

theorem a21949 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0548.g21949 ⟨trivial, trivial, trivial, trivial⟩

theorem a21950 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0548.g21950 ⟨trivial, a21949, trivial⟩

theorem a21951 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0548.g21951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21952 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0548.g21952 ⟨a21951, a21950, trivial, trivial, trivial, trivial, a21948, trivial⟩

theorem a21953 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0548.g21953 ⟨a21952, a21944, a21940, trivial, trivial, a21937, trivial⟩

theorem a21954 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0548.g21954 ⟨a21953, trivial, trivial⟩

theorem a21955 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0548.g21955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21956 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0548.g21956 ⟨a21955, trivial, trivial, trivial⟩

theorem a21957 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0548.g21957 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21958 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0548.g21958 ⟨trivial, trivial, trivial, trivial, trivial, a21957, trivial⟩

theorem a21959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0548.g21959 ⟨a21958, a21956, trivial⟩

theorem a21960 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21960 ⟨trivial, a21959, trivial⟩

theorem a21961 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0549.g21961 ⟨trivial, trivial, trivial, trivial⟩

theorem a21962 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0549.g21962 ⟨trivial, trivial, trivial, trivial⟩

theorem a21963 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21963 ⟨trivial, a21962, trivial⟩

theorem a21964 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0549.g21964 ⟨trivial, a21963, trivial, trivial, trivial, trivial, trivial, a21961, trivial⟩

theorem a21965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0549.g21965 ⟨a21964, a21960, trivial, trivial⟩

theorem a21966 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0549.g21966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0549.g21967 ⟨a21966, trivial, trivial⟩

theorem a21968 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21968 ⟨trivial, a21967, trivial⟩

theorem a21969 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0549.g21969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21970 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0549.g21970 ⟨a21969, a21968, trivial, trivial⟩

theorem a21971 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21971 ⟨trivial, a21970, trivial⟩

theorem a21972 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0549.g21972 ⟨trivial, trivial, trivial, trivial⟩

theorem a21973 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21973 ⟨trivial, a21972, trivial⟩

theorem a21974 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0549.g21974 ⟨trivial, a21973, trivial, trivial, trivial⟩

theorem a21975 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0549.g21975 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21976 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21976 ⟨trivial, a21975, trivial⟩

theorem a21977 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0549.g21977 ⟨trivial, a21976, trivial, trivial, trivial, trivial, a21974, trivial⟩

theorem a21978 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0549.g21978 ⟨a21977, a21971, trivial, trivial, a21965, trivial⟩

theorem a21979 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0549.g21979 ⟨a21978, a21954, trivial⟩

theorem a21980 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0549.g21980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21981 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0549.g21981 ⟨a21980, trivial, trivial⟩

theorem a21982 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21982 ⟨trivial, a21981, trivial⟩

theorem a21983 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21983 ⟨trivial, a21982, trivial⟩

theorem a21984 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0549.g21984 ⟨a21983, a21979, trivial⟩

theorem a21985 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0549.g21985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a21986 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21986 ⟨trivial, a21985, trivial⟩

theorem a21987 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0549.g21987 ⟨trivial, trivial, trivial⟩

theorem a21988 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21988 ⟨trivial, a21987, trivial⟩

theorem a21989 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0549.g21989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a21990 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0549.g21990 ⟨a21989, a21988, trivial, trivial, trivial, trivial, a21986, trivial⟩

theorem a21991 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0549.g21991 ⟨a21990, trivial, trivial⟩

theorem a21992 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0549.g21992 ⟨trivial, trivial, trivial, trivial⟩

theorem a21993 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0549.g21993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a21992, trivial⟩

theorem a21994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0549.g21994 ⟨a21993, trivial, a21991, trivial⟩

theorem a21995 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0549.g21995 ⟨trivial, trivial, trivial, trivial⟩

theorem a21996 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0549.g21996 ⟨trivial, trivial, a21995, trivial⟩

theorem a21997 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0549.g21997 ⟨trivial, trivial, trivial, trivial⟩

theorem a21998 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0549.g21998 ⟨trivial, a21997, trivial⟩

theorem a21999 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0549.g21999 ⟨trivial, trivial, a21998, trivial⟩

theorem a22000 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0550.g22000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22001 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0550.g22001 ⟨a22000, trivial, trivial, trivial, trivial⟩

theorem a22002 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0550.g22002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22003 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0550.g22003 ⟨a22002, a22001, trivial⟩

theorem a22004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22004 ⟨trivial, a22003, trivial⟩

theorem a22005 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0550.g22005 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22006 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22006 ⟨trivial, a22005, trivial⟩

theorem a22007 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0550.g22007 ⟨trivial, trivial, trivial, trivial⟩

theorem a22008 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22008 ⟨trivial, a22007, trivial⟩

theorem a22009 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0550.g22009 ⟨trivial, a22008, trivial, trivial, trivial, trivial, a22006, trivial⟩

theorem a22010 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0550.g22010 ⟨a22009, a22004, trivial, trivial⟩

theorem a22011 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0550.g22011 ⟨trivial, trivial, trivial⟩

theorem a22012 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22012 ⟨trivial, a22011, trivial⟩

theorem a22013 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0550.g22013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22014 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0550.g22014 ⟨a22013, a22012, trivial, trivial⟩

theorem a22015 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22015 ⟨trivial, a22014, trivial⟩

theorem a22016 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0550.g22016 ⟨trivial, trivial, trivial⟩

theorem a22017 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22017 ⟨trivial, a22016, trivial⟩

theorem a22018 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0550.g22018 ⟨trivial, a22017, trivial, trivial, trivial⟩

theorem a22019 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0550.g22019 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22020 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22020 ⟨trivial, a22019, trivial⟩

theorem a22021 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0550.g22021 ⟨trivial, a22020, trivial, trivial, trivial, a22018, trivial⟩

theorem a22022 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0550.g22022 ⟨a22021, a22015, a22010, trivial⟩

theorem a22023 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22023 ⟨trivial, a22022, trivial⟩

theorem a22024 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0550.g22024 ⟨trivial, trivial, trivial⟩

theorem a22025 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22025 ⟨trivial, a22024, trivial⟩

theorem a22026 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0550.g22026 ⟨trivial, a22025, trivial, trivial⟩

theorem a22027 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0550.g22027 ⟨trivial, trivial, trivial, a22026, trivial⟩

theorem a22028 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0550.g22028 ⟨trivial, trivial, trivial, trivial⟩

theorem a22029 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0550.g22029 ⟨trivial, trivial, a22028, trivial⟩

theorem a22030 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0550.g22030 ⟨trivial, trivial, trivial, trivial⟩

theorem a22031 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0550.g22031 ⟨trivial, trivial, trivial⟩

theorem a22032 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22032 ⟨trivial, a22031, trivial⟩

theorem a22033 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0550.g22033 ⟨trivial, a22032, trivial, trivial, trivial⟩

theorem a22034 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0550.g22034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22035 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22035 ⟨trivial, a22034, trivial⟩

theorem a22036 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0550.g22036 ⟨trivial, a22035, trivial, a22033, trivial⟩

theorem a22037 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0550.g22037 ⟨trivial, a22036, trivial⟩

theorem a22038 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0550.g22038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22039 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0550.g22039 ⟨a22038, a22037, a22030, trivial, a22029, trivial, trivial, trivial, a22027, trivial⟩

theorem a22040 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0551.g22040 ⟨a22039, a22023, a21999, a21996, trivial, trivial, a21994, trivial⟩

theorem a22041 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0551.g22041 ⟨a22040, a21984, trivial, trivial⟩

theorem a22042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0551.g22042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22043 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0551.g22043 ⟨a22042, trivial, trivial⟩

theorem a22044 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22044 ⟨trivial, a22043, trivial⟩

theorem a22045 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22045 ⟨trivial, a22044, trivial⟩

theorem a22046 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0551.g22046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22047 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0551.g22047 ⟨a22046, a22045, trivial, trivial⟩

theorem a22048 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0551.g22048 ⟨a22047, trivial⟩

theorem a22049 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0551.g22049 ⟨a22048, a22041, trivial⟩

theorem a22050 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0551.g22050 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22051 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22051 ⟨trivial, a22050, trivial⟩

theorem a22052 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0551.g22052 ⟨trivial, trivial, trivial, trivial, trivial, a22051, trivial⟩

theorem a22053 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0551.g22053 ⟨a22052, trivial, trivial⟩

theorem a22054 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0551.g22054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0551.g22055 ⟨a22054, a22053, trivial⟩

theorem a22056 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22056 ⟨trivial, a22055, trivial⟩

theorem a22057 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0551.g22057 ⟨trivial, trivial, trivial⟩

theorem a22058 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22058 ⟨trivial, a22057, trivial⟩

theorem a22059 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0551.g22059 ⟨trivial, a22058, trivial, trivial⟩

theorem a22060 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0551.g22060 ⟨trivial, trivial, a22059, trivial⟩

theorem a22061 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22061 ⟨trivial, a22060, trivial⟩

theorem a22062 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0551.g22062 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22063 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0551.g22063 ⟨a22062, a22061, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22064 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0551.g22064 ⟨a22063, a22056, trivial, trivial⟩

theorem a22065 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0551.g22065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a22066 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0551.g22066 ⟨a22065, trivial, trivial⟩

theorem a22067 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22067 ⟨trivial, a22066, trivial⟩

theorem a22068 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0551.g22068 ⟨trivial, trivial, a22067, trivial⟩

theorem a22069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0551.g22069 ⟨trivial, trivial, trivial, trivial⟩

theorem a22070 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0551.g22070 ⟨trivial, trivial, trivial, trivial⟩

theorem a22071 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22071 ⟨trivial, a22070, trivial⟩

theorem a22072 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0551.g22072 ⟨trivial, a22071, a22069, trivial⟩

theorem a22073 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0551.g22073 ⟨trivial, trivial, trivial, trivial⟩

theorem a22074 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0551.g22074 ⟨trivial, trivial, trivial, trivial⟩

theorem a22075 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 110 Block0551.g22075 ⟨trivial, trivial, a22074, trivial, trivial, trivial, a22073, trivial⟩

theorem a22076 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0551.g22076 ⟨a22075, a22072, trivial, trivial⟩

theorem a22077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0551.g22077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22078 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0551.g22078 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a22079 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0551.g22079 ⟨trivial, a22078, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
