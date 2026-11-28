module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0348
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0349
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0350
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0351
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0086

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a13920 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0348.g13920 ⟨a13919, a13918, trivial, trivial, trivial, trivial, trivial, a13916, trivial⟩

theorem a13921 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block0348.g13921 ⟨a13920, a13915, a13911, a13910, trivial, trivial⟩

theorem a13922 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0348.g13922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13923 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0348.g13923 ⟨a13922, trivial, trivial, trivial, trivial⟩

theorem a13924 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0348.g13924 ⟨trivial, a13923, trivial⟩

theorem a13925 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0348.g13925 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13926 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0348.g13926 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13927 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0348.g13927 ⟨trivial, a13926, trivial⟩

theorem a13928 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0348.g13928 ⟨trivial, a13927, trivial, trivial, trivial, trivial, a13925, trivial⟩

theorem a13929 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0348.g13929 ⟨a13928, a13924, trivial, trivial, trivial, trivial⟩

theorem a13930 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0348.g13930 ⟨trivial, a13929, trivial⟩

theorem a13931 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0348.g13931 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13932 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0348.g13932 ⟨trivial, a13931, trivial⟩

theorem a13933 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0348.g13933 ⟨trivial, a13932, trivial, trivial, trivial, trivial, trivial⟩

theorem a13934 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0348.g13934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13935 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0348.g13935 ⟨trivial, a13934, trivial⟩

theorem a13936 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0348.g13936 ⟨trivial, a13935, trivial, trivial, trivial, a13933, trivial⟩

theorem a13937 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0348.g13937 ⟨a13936, a13930, trivial, trivial, trivial, a13921, trivial⟩

theorem a13938 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0348.g13938 ⟨a13937, a13909, trivial, trivial, a13890, trivial⟩

theorem a13939 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0348.g13939 ⟨a13938, a13852, trivial⟩

theorem a13940 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0348.g13940 ⟨trivial, trivial, trivial⟩

theorem a13941 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0348.g13941 ⟨trivial, trivial, trivial⟩

theorem a13942 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0348.g13942 ⟨trivial, trivial, trivial, trivial, a13941, trivial⟩

theorem a13943 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0348.g13943 ⟨a13942, a13940, trivial, trivial⟩

theorem a13944 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0348.g13944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13945 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0348.g13945 ⟨trivial, trivial, trivial, trivial, a13944, trivial⟩

theorem a13946 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0348.g13946 ⟨a13945, a13943, trivial⟩

theorem a13947 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0348.g13947 ⟨trivial, a13946, trivial⟩

theorem a13948 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0348.g13948 ⟨a13947, a13939, trivial⟩

theorem a13949 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0348.g13949 ⟨trivial, trivial, trivial⟩

theorem a13950 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0348.g13950 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13951 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0348.g13951 ⟨a13950, trivial, trivial, trivial, a13949, trivial⟩

theorem a13952 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0348.g13952 ⟨a13951, trivial, trivial, trivial, trivial⟩

theorem a13953 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0348.g13953 ⟨trivial, trivial, trivial⟩

theorem a13954 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0348.g13954 ⟨trivial, a13953, trivial⟩

theorem a13955 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0348.g13955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13956 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0348.g13956 ⟨a13955, a13954, trivial, trivial, trivial, trivial⟩

theorem a13957 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0348.g13957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13958 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0348.g13958 ⟨trivial, a13957, trivial⟩

theorem a13959 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0348.g13959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13960 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0349.g13960 ⟨trivial, trivial, trivial, trivial, trivial, a13959, trivial⟩

theorem a13961 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0349.g13961 ⟨a13960, a13958, trivial, trivial, trivial, a13956, trivial⟩

theorem a13962 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0349.g13962 ⟨a13961, trivial, a13952, trivial⟩

theorem a13963 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0349.g13963 ⟨trivial, trivial, trivial⟩

theorem a13964 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0349.g13964 ⟨a13963, a13962, trivial⟩

theorem a13965 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0349.g13965 ⟨trivial, trivial, trivial⟩

theorem a13966 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0349.g13966 ⟨trivial, a13965, trivial⟩

theorem a13967 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0349.g13967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13968 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0349.g13968 ⟨a13967, a13966, trivial, trivial, trivial, trivial⟩

theorem a13969 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0349.g13969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13970 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0349.g13970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a13969, trivial⟩

theorem a13971 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0349.g13971 ⟨a13970, trivial, a13968, trivial⟩

theorem a13972 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0349.g13972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13973 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block0349.g13973 ⟨a13972, trivial, trivial, trivial, trivial, trivial⟩

theorem a13974 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0349.g13974 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13975 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0349.g13975 ⟨trivial, a13974, trivial⟩

theorem a13976 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0349.g13976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13977 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block0349.g13977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a13976, trivial⟩

theorem a13978 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0349.g13978 ⟨a13977, a13975, trivial, a13973, trivial⟩

theorem a13979 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0349.g13979 ⟨trivial, a13978, trivial⟩

theorem a13980 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0349.g13980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13981 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0349.g13981 ⟨trivial, trivial, trivial, a13980, trivial⟩

theorem a13982 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0349.g13982 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13983 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0349.g13983 ⟨trivial, a13982, trivial⟩

theorem a13984 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0349.g13984 ⟨trivial, a13983, trivial, trivial, trivial, a13981, trivial⟩

theorem a13985 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0349.g13985 ⟨a13984, a13979, trivial, trivial, trivial, a13971, trivial⟩

theorem a13986 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0349.g13986 ⟨a13985, a13964, trivial, trivial⟩

theorem a13987 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0349.g13987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13988 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0349.g13988 ⟨a13987, trivial, trivial, trivial, trivial⟩

theorem a13989 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0349.g13989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13990 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0349.g13990 ⟨a13989, trivial, a13988, trivial⟩

theorem a13991 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0349.g13991 ⟨trivial, a13990, trivial⟩

theorem a13992 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0349.g13992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13993 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0349.g13993 ⟨trivial, a13992, trivial⟩

theorem a13994 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block0349.g13994 ⟨trivial, a13993, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13995 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0349.g13995 ⟨a13994, a13991, trivial, trivial, trivial⟩

theorem a13996 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0349.g13996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13997 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0349.g13997 ⟨a13996, trivial, trivial, trivial, trivial⟩

theorem a13998 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0349.g13998 ⟨trivial, a13997, trivial⟩

theorem a13999 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0349.g13999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14000 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0350.g14000 ⟨a13999, a13998, trivial, trivial, trivial⟩

theorem a14001 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0350.g14001 ⟨trivial, a14000, trivial⟩

theorem a14002 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0350.g14002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14003 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0350.g14003 ⟨trivial, a14002, trivial⟩

theorem a14004 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0350.g14004 ⟨trivial, a14003, trivial, trivial, trivial, trivial⟩

theorem a14005 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0350.g14005 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14006 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0350.g14006 ⟨trivial, a14005, trivial⟩

theorem a14007 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0350.g14007 ⟨trivial, a14006, trivial, trivial, trivial, trivial, a14004, trivial⟩

theorem a14008 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0350.g14008 ⟨a14007, a14001, trivial, trivial, a13995, trivial⟩

theorem a14009 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0350.g14009 ⟨a14008, a13986, trivial⟩

theorem a14010 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0350.g14010 ⟨trivial, trivial, trivial, trivial⟩

theorem a14011 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0350.g14011 ⟨trivial, trivial, trivial, trivial⟩

theorem a14012 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0350.g14012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14013 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0350.g14013 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14014 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0350.g14014 ⟨a14013, trivial, trivial, trivial, a14012, trivial⟩

theorem a14015 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0350.g14015 ⟨a14014, trivial, a14011, trivial⟩

theorem a14016 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0350.g14016 ⟨trivial, a14015, trivial⟩

theorem a14017 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0350.g14017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14018 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0350.g14018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14019 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0350.g14019 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14020 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0350.g14020 ⟨trivial, trivial, trivial, trivial, trivial, a14019, trivial⟩

theorem a14021 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0350.g14021 ⟨a14020, a14018, a14017, trivial⟩

theorem a14022 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0350.g14022 ⟨trivial, trivial, trivial, trivial⟩

theorem a14023 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0350.g14023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14024 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0350.g14024 ⟨a14023, trivial, trivial, trivial, trivial⟩

theorem a14025 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0350.g14025 ⟨trivial, a14024, trivial⟩

theorem a14026 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0350.g14026 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14027 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0350.g14027 ⟨trivial, trivial, trivial⟩

theorem a14028 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0350.g14028 ⟨trivial, a14027, trivial, trivial, trivial, a14026, trivial⟩

theorem a14029 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0350.g14029 ⟨a14028, a14025, a14022, trivial, trivial, a14021, trivial⟩

theorem a14030 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0350.g14030 ⟨a14029, a14016, a14010, trivial, trivial⟩

theorem a14031 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0350.g14031 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14032 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0350.g14032 ⟨a14031, trivial, trivial, trivial⟩

theorem a14033 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0350.g14033 ⟨trivial, a14032, trivial⟩

theorem a14034 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0350.g14034 ⟨trivial, a14033, trivial⟩

theorem a14035 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0350.g14035 ⟨trivial, trivial, trivial⟩

theorem a14036 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0350.g14036 ⟨trivial, trivial, trivial, trivial⟩

theorem a14037 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0350.g14037 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14038 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0350.g14038 ⟨a14037, trivial, trivial, trivial, a14036, trivial⟩

theorem a14039 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0350.g14039 ⟨a14038, trivial, a14035, trivial⟩

theorem a14040 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0351.g14040 ⟨trivial, a14039, trivial⟩

theorem a14041 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0351.g14041 ⟨trivial, trivial, trivial⟩

theorem a14042 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0351.g14042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14043 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0351.g14043 ⟨a14042, trivial, trivial, a14041, trivial⟩

theorem a14044 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0351.g14044 ⟨trivial, trivial, trivial⟩

theorem a14045 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0351.g14045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14046 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0351.g14046 ⟨a14045, trivial, trivial, trivial, trivial⟩

theorem a14047 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0351.g14047 ⟨trivial, a14046, trivial⟩

theorem a14048 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0351.g14048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14049 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0351.g14049 ⟨trivial, trivial, trivial, trivial, trivial, a14048, trivial⟩

theorem a14050 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0351.g14050 ⟨a14049, a14047, a14044, trivial, trivial, a14043, trivial⟩

theorem a14051 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block0351.g14051 ⟨a14050, a14040, a14034, trivial, trivial⟩

theorem a14052 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0351.g14052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14053 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0351.g14053 ⟨trivial, a14052, trivial⟩

theorem a14054 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0351.g14054 ⟨a14053, a14051, trivial⟩

theorem a14055 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0351.g14055 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14056 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0351.g14056 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14057 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0351.g14057 ⟨trivial, trivial, trivial, trivial⟩

theorem a14058 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0351.g14058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14059 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0351.g14059 ⟨a14058, trivial, a14057, trivial⟩

theorem a14060 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0351.g14060 ⟨trivial, a14059, trivial⟩

theorem a14061 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0351.g14061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14062 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0351.g14062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14063 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0351.g14063 ⟨trivial, a14062, trivial⟩

theorem a14064 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0351.g14064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14065 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block0351.g14065 ⟨a14064, a14063, trivial, trivial, trivial, trivial, trivial, a14061, trivial⟩

theorem a14066 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block0351.g14066 ⟨a14065, a14060, a14056, a14055, trivial, trivial⟩

theorem a14067 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0351.g14067 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14068 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0351.g14068 ⟨trivial, trivial, a14067, trivial⟩

theorem a14069 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0351.g14069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14070 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0351.g14070 ⟨a14069, trivial, trivial, trivial, trivial⟩

theorem a14071 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0351.g14071 ⟨trivial, a14070, trivial⟩

theorem a14072 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0351.g14072 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14073 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0351.g14073 ⟨trivial, trivial, trivial⟩

theorem a14074 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0351.g14074 ⟨trivial, a14073, trivial, trivial, trivial, trivial, a14072, trivial⟩

theorem a14075 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block0351.g14075 ⟨a14074, a14071, trivial, trivial, trivial, trivial⟩

theorem a14076 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0351.g14076 ⟨trivial, a14075, trivial⟩

theorem a14077 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0351.g14077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14078 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0351.g14078 ⟨trivial, a14077, trivial⟩

theorem a14079 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0351.g14079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
