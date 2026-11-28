module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0348
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0349
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0350
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0351
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0086

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a13920 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0348.g13920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13921 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0348.g13921 ⟨a13920, trivial, trivial, trivial, a13919, trivial⟩

theorem a13922 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0348.g13922 ⟨a13921, a13918, trivial⟩

theorem a13923 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0348.g13923 ⟨trivial, a13922, trivial⟩

theorem a13924 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0348.g13924 ⟨trivial, trivial, trivial⟩

theorem a13925 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0348.g13925 ⟨trivial, trivial, trivial⟩

theorem a13926 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0348.g13926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13927 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0348.g13927 ⟨a13926, a13925, a13924, trivial⟩

theorem a13928 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0348.g13928 ⟨trivial, trivial, trivial⟩

theorem a13929 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0348.g13929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13930 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0348.g13930 ⟨a13929, trivial, a13928, trivial⟩

theorem a13931 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0348.g13931 ⟨trivial, a13930, trivial⟩

theorem a13932 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0348.g13932 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13933 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0348.g13933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a13932, trivial⟩

theorem a13934 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0348.g13934 ⟨a13933, a13931, trivial, trivial, trivial, a13927, trivial⟩

theorem a13935 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0348.g13935 ⟨a13934, a13923, a13915, trivial⟩

theorem a13936 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0348.g13936 ⟨trivial, trivial, trivial⟩

theorem a13937 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0348.g13937 ⟨trivial, a13936, trivial⟩

theorem a13938 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0348.g13938 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13939 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0348.g13939 ⟨a13938, trivial, trivial⟩

theorem a13940 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0348.g13940 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13941 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0348.g13941 ⟨a13940, a13939, trivial⟩

theorem a13942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0348.g13942 ⟨trivial, trivial, trivial, trivial⟩

theorem a13943 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0348.g13943 ⟨trivial, trivial, trivial⟩

theorem a13944 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0348.g13944 ⟨trivial, a13943, trivial⟩

theorem a13945 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0348.g13945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13946 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0348.g13946 ⟨a13945, a13944, trivial, trivial, a13942, trivial⟩

theorem a13947 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0348.g13947 ⟨a13946, a13941, trivial⟩

theorem a13948 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0348.g13948 ⟨trivial, a13947, trivial⟩

theorem a13949 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0348.g13949 ⟨trivial, trivial, trivial⟩

theorem a13950 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0348.g13950 ⟨trivial, trivial, trivial⟩

theorem a13951 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0348.g13951 ⟨trivial, a13950, trivial⟩

theorem a13952 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0348.g13952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13953 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0348.g13953 ⟨a13952, a13951, a13949, trivial⟩

theorem a13954 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0348.g13954 ⟨trivial, trivial, trivial⟩

theorem a13955 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0348.g13955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13956 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0348.g13956 ⟨a13955, trivial, a13954, trivial⟩

theorem a13957 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0348.g13957 ⟨trivial, a13956, trivial⟩

theorem a13958 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0348.g13958 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13959 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0348.g13959 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13960 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13960 ⟨trivial, a13959, trivial⟩

theorem a13961 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0349.g13961 ⟨trivial, a13960, trivial, trivial, trivial, trivial, a13958, trivial⟩

theorem a13962 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0349.g13962 ⟨a13961, a13957, trivial, a13953, trivial⟩

theorem a13963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0349.g13963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13964 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0349.g13964 ⟨a13963, trivial⟩

theorem a13965 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13965 ⟨trivial, a13964, trivial⟩

theorem a13966 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13966 ⟨trivial, a13965, trivial⟩

theorem a13967 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13967 ⟨trivial, a13966, trivial⟩

theorem a13968 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0349.g13968 ⟨trivial, trivial, trivial, trivial⟩

theorem a13969 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13969 ⟨trivial, a13968, trivial⟩

theorem a13970 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13970 ⟨trivial, a13969, trivial⟩

theorem a13971 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13971 ⟨trivial, a13970, trivial⟩

theorem a13972 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0349.g13972 ⟨trivial, trivial, trivial⟩

theorem a13973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0349.g13973 ⟨trivial, trivial, trivial⟩

theorem a13974 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13974 ⟨trivial, a13973, trivial⟩

theorem a13975 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0349.g13975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13976 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0349.g13976 ⟨a13975, a13974, a13972, trivial⟩

theorem a13977 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13977 ⟨trivial, a13976, trivial⟩

theorem a13978 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0349.g13978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13979 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0349.g13979 ⟨trivial, trivial, trivial⟩

theorem a13980 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0349.g13980 ⟨trivial, a13979, trivial, trivial, a13978, trivial⟩

theorem a13981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0349.g13981 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13982 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0349.g13982 ⟨a13981, trivial⟩

theorem a13983 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13983 ⟨trivial, a13982, trivial⟩

theorem a13984 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13984 ⟨trivial, a13983, trivial⟩

theorem a13985 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0349.g13985 ⟨trivial, trivial, trivial⟩

theorem a13986 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0349.g13986 ⟨trivial, a13985, trivial, trivial⟩

theorem a13987 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13987 ⟨trivial, a13986, trivial⟩

theorem a13988 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13988 ⟨trivial, a13987, trivial⟩

theorem a13989 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0349.g13989 ⟨trivial, trivial, trivial⟩

theorem a13990 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0349.g13990 ⟨trivial, a13989, trivial, trivial, trivial⟩

theorem a13991 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0349.g13991 ⟨trivial, a13990, trivial⟩

theorem a13992 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0349.g13992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13993 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0349.g13993 ⟨a13992, a13991, a13988, a13984, trivial, trivial, trivial, a13980, trivial⟩

theorem a13994 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0349.g13994 ⟨a13993, a13977, a13971, a13967, trivial, trivial, a13962, trivial⟩

theorem a13995 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0349.g13995 ⟨a13994, a13948, a13937, trivial, a13935, trivial⟩

theorem a13996 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0349.g13996 ⟨a13995, a13904, trivial⟩

theorem a13997 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0349.g13997 ⟨trivial, trivial, trivial⟩

theorem a13998 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0349.g13998 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13999 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0349.g13999 ⟨a13998, a13997, trivial⟩

theorem a14000 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0350.g14000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14001 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0350.g14001 ⟨a14000, trivial, trivial, trivial, trivial, trivial⟩

theorem a14002 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0350.g14002 ⟨a14001, a13999, trivial⟩

theorem a14003 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0350.g14003 ⟨trivial, a14002, trivial⟩

theorem a14004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0350.g14004 ⟨a14003, a13996, trivial⟩

theorem a14005 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0350.g14005 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14006 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0350.g14006 ⟨a14005, trivial⟩

theorem a14007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0350.g14007 ⟨a14006, trivial, trivial, trivial⟩

theorem a14008 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0350.g14008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14009 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0350.g14009 ⟨a14008, trivial⟩

theorem a14010 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0350.g14010 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14011 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0350.g14011 ⟨a14010, trivial⟩

theorem a14012 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0350.g14012 ⟨a14011, a14009, trivial, trivial, trivial⟩

theorem a14013 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0350.g14013 ⟨a14012, a14007, trivial⟩

theorem a14014 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0350.g14014 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14015 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0350.g14015 ⟨a14014, trivial, trivial, trivial⟩

theorem a14016 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0350.g14016 ⟨a14015, a14013, trivial⟩

theorem a14017 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0350.g14017 ⟨trivial, trivial, trivial, trivial⟩

theorem a14018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0350.g14018 ⟨a14017, a14016, trivial⟩

theorem a14019 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0350.g14019 ⟨trivial, trivial, trivial⟩

theorem a14020 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0350.g14020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0350.g14021 ⟨a14020, trivial, trivial, a14019, trivial⟩

theorem a14022 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0350.g14022 ⟨a14021, a14018, trivial⟩

theorem a14023 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0350.g14023 ⟨trivial, trivial, trivial, trivial⟩

theorem a14024 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0350.g14024 ⟨trivial, a14023, trivial⟩

theorem a14025 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0350.g14025 ⟨trivial, a14024, trivial⟩

theorem a14026 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0350.g14026 ⟨trivial, a14025, trivial⟩

theorem a14027 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0350.g14027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0350.g14028 ⟨a14027, trivial, a14026, trivial⟩

theorem a14029 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0350.g14029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14030 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0350.g14030 ⟨trivial, trivial, trivial⟩

theorem a14031 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0350.g14031 ⟨trivial, a14030, trivial⟩

theorem a14032 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0350.g14032 ⟨trivial, a14031, trivial⟩

theorem a14033 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0350.g14033 ⟨trivial, a14032, trivial⟩

theorem a14034 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0350.g14034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14035 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0350.g14035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a14034, trivial⟩

theorem a14036 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0350.g14036 ⟨a14035, a14033, a14029, trivial, trivial, a14028, trivial⟩

theorem a14037 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0350.g14037 ⟨a14036, a14022, trivial⟩

theorem a14038 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0350.g14038 ⟨trivial, trivial, trivial⟩

theorem a14039 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0350.g14039 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14040 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0351.g14040 ⟨a14039, trivial, trivial⟩

theorem a14041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0351.g14041 ⟨trivial, trivial, trivial, trivial⟩

theorem a14042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0351.g14042 ⟨a14041, a14040, trivial⟩

theorem a14043 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0351.g14043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14044 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0351.g14044 ⟨a14043, trivial, trivial, trivial⟩

theorem a14045 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0351.g14045 ⟨a14044, a14042, trivial⟩

theorem a14046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0351.g14046 ⟨trivial, trivial, trivial⟩

theorem a14047 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0351.g14047 ⟨trivial, a14046, trivial⟩

theorem a14048 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0351.g14048 ⟨trivial, trivial, trivial⟩

theorem a14049 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0351.g14049 ⟨trivial, a14048, trivial⟩

theorem a14050 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0351.g14050 ⟨trivial, trivial, trivial, trivial⟩

theorem a14051 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0351.g14051 ⟨trivial, a14050, trivial⟩

theorem a14052 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0351.g14052 ⟨trivial, a14051, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14053 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0351.g14053 ⟨a14052, a14049, trivial, trivial, a14047, trivial⟩

theorem a14054 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0351.g14054 ⟨a14053, a14045, trivial⟩

theorem a14055 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0351.g14055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14056 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0351.g14056 ⟨a14055, trivial, trivial, trivial⟩

theorem a14057 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0351.g14057 ⟨a14056, trivial, trivial⟩

theorem a14058 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0351.g14058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14059 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0351.g14059 ⟨a14058, a14057, trivial⟩

theorem a14060 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0351.g14060 ⟨trivial, trivial, trivial, trivial⟩

theorem a14061 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0351.g14061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14062 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0351.g14062 ⟨a14061, trivial, trivial, trivial, a14060, trivial⟩

theorem a14063 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0351.g14063 ⟨a14062, a14059, trivial⟩

theorem a14064 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0351.g14064 ⟨trivial, a14063, trivial⟩

theorem a14065 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0351.g14065 ⟨trivial, trivial, trivial⟩

theorem a14066 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0351.g14066 ⟨trivial, a14065, trivial⟩

theorem a14067 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0351.g14067 ⟨trivial, trivial, trivial⟩

theorem a14068 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0351.g14068 ⟨trivial, a14067, trivial⟩

theorem a14069 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0351.g14069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14070 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0351.g14070 ⟨a14069, a14068, a14066, trivial⟩

theorem a14071 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0351.g14071 ⟨trivial, trivial, trivial⟩

theorem a14072 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0351.g14072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a14073 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0351.g14073 ⟨a14072, trivial, a14071, trivial⟩

theorem a14074 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0351.g14074 ⟨trivial, a14073, trivial⟩

theorem a14075 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0351.g14075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14076 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0351.g14076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a14077 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0351.g14077 ⟨trivial, a14076, trivial⟩

theorem a14078 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0351.g14078 ⟨trivial, a14077, trivial, trivial, trivial, trivial, trivial, a14075, trivial⟩

theorem a14079 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0351.g14079 ⟨a14078, a14074, trivial, trivial, trivial, a14070, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
