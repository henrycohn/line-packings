module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1348
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1349
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1350
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1351
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0336

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a53920 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 239 Block1348.g53920 ⟨trivial, trivial, trivial, a53919, trivial, trivial, trivial, trivial, trivial⟩

theorem a53921 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1348.g53921 ⟨a53920, trivial, trivial, trivial, a53915, trivial⟩

theorem a53922 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1348.g53922 ⟨a53921, a53914, trivial⟩

theorem a53923 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53923 ⟨trivial, a53922, trivial⟩

theorem a53924 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1348.g53924 ⟨trivial, trivial, trivial⟩

theorem a53925 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1348.g53925 ⟨trivial, trivial, trivial⟩

theorem a53926 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53926 ⟨trivial, a53925, trivial⟩

theorem a53927 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1348.g53927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53928 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1348.g53928 ⟨a53927, a53926, a53924, trivial⟩

theorem a53929 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1348.g53929 ⟨trivial, trivial, trivial, trivial⟩

theorem a53930 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1348.g53930 ⟨trivial, trivial, trivial⟩

theorem a53931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1348.g53931 ⟨trivial, trivial, trivial⟩

theorem a53932 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53932 ⟨trivial, a53931, trivial⟩

theorem a53933 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1348.g53933 ⟨trivial, a53932, a53930, trivial⟩

theorem a53934 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53934 ⟨trivial, a53933, trivial⟩

theorem a53935 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1348.g53935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53936 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1348.g53936 ⟨trivial, trivial, trivial, trivial⟩

theorem a53937 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53937 ⟨trivial, a53936, trivial⟩

theorem a53938 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1348.g53938 ⟨trivial, a53937, trivial, trivial⟩

theorem a53939 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1348.g53939 ⟨trivial, trivial, a53938, trivial⟩

theorem a53940 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1348.g53940 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53941 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53941 ⟨trivial, a53940, trivial⟩

theorem a53942 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1348.g53942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53943 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1348.g53943 ⟨a53942, a53941, trivial, a53939, trivial, trivial, trivial, a53935, trivial⟩

theorem a53944 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1348.g53944 ⟨a53943, a53934, a53929, trivial, trivial, a53928, trivial⟩

theorem a53945 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1348.g53945 ⟨a53944, a53923, a53904, trivial⟩

theorem a53946 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1348.g53946 ⟨trivial, trivial, trivial, trivial⟩

theorem a53947 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53947 ⟨trivial, a53946, trivial⟩

theorem a53948 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1348.g53948 ⟨a53947, a53945, trivial⟩

theorem a53949 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1348.g53949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53950 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1348.g53950 ⟨a53949, trivial, trivial⟩

theorem a53951 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1348.g53951 ⟨trivial, trivial, trivial⟩

theorem a53952 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53952 ⟨trivial, a53951, trivial⟩

theorem a53953 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1348.g53953 ⟨trivial, a53952, trivial, trivial, trivial⟩

theorem a53954 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1348.g53954 ⟨trivial, trivial, trivial⟩

theorem a53955 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1348.g53955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53956 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1348.g53956 ⟨a53955, a53954, trivial⟩

theorem a53957 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1348.g53957 ⟨trivial, a53956, trivial⟩

theorem a53958 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1348.g53958 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53959 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1348.g53959 ⟨a53958, a53957, a53953, a53950, trivial⟩

theorem a53960 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1349.g53960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53961 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1349.g53961 ⟨trivial, trivial, trivial, trivial⟩

theorem a53962 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1349.g53962 ⟨trivial, trivial, trivial⟩

theorem a53963 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1349.g53963 ⟨trivial, trivial, trivial⟩

theorem a53964 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1349.g53964 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1349.g53965 ⟨a53964, a53963, trivial⟩

theorem a53966 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53966 ⟨trivial, a53965, trivial⟩

theorem a53967 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1349.g53967 ⟨trivial, trivial, trivial⟩

theorem a53968 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1349.g53968 ⟨trivial, a53967, trivial, trivial, trivial, trivial, trivial⟩

theorem a53969 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1349.g53969 ⟨a53968, a53966, a53962, trivial⟩

theorem a53970 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1349.g53970 ⟨trivial, trivial, trivial⟩

theorem a53971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1349.g53971 ⟨trivial, trivial, trivial⟩

theorem a53972 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53972 ⟨trivial, a53971, trivial⟩

theorem a53973 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1349.g53973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53974 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1349.g53974 ⟨a53973, a53972, a53970, trivial⟩

theorem a53975 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53975 ⟨trivial, a53974, trivial⟩

theorem a53976 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1349.g53976 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53977 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1349.g53977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53978 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53978 ⟨trivial, a53977, trivial⟩

theorem a53979 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1349.g53979 ⟨trivial, a53978, trivial, trivial, trivial, trivial, a53976, trivial⟩

theorem a53980 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1349.g53980 ⟨a53979, a53975, trivial, a53969, trivial⟩

theorem a53981 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53981 ⟨trivial, a53980, trivial⟩

theorem a53982 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1349.g53982 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53983 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1349.g53983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53984 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1349.g53984 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53985 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53985 ⟨trivial, a53984, trivial⟩

theorem a53986 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1349.g53986 ⟨trivial, a53985, trivial, trivial, a53983, trivial⟩

theorem a53987 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53987 ⟨trivial, a53986, trivial⟩

theorem a53988 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1349.g53988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53989 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block1349.g53989 ⟨a53988, a53987, trivial, trivial, trivial, trivial, trivial, trivial, a53982, trivial⟩

theorem a53990 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1349.g53990 ⟨a53989, a53981, a53961, a53960, trivial, trivial, a53959, trivial⟩

theorem a53991 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1349.g53991 ⟨a53990, a53948, a53884, a53881, trivial⟩

theorem a53992 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1349.g53992 ⟨trivial, trivial, trivial⟩

theorem a53993 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53993 ⟨trivial, a53992, trivial⟩

theorem a53994 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1349.g53994 ⟨trivial, a53993, trivial, trivial⟩

theorem a53995 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1349.g53995 ⟨trivial, trivial, trivial, trivial⟩

theorem a53996 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53996 ⟨trivial, a53995, trivial⟩

theorem a53997 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1349.g53997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53998 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1349.g53998 ⟨a53997, a53996, trivial, a53994, trivial⟩

theorem a53999 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1349.g53999 ⟨trivial, a53998, trivial⟩

theorem a54000 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1350.g54000 ⟨a53999, a53991, trivial⟩

theorem a54001 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1350.g54001 ⟨trivial, trivial, trivial, trivial⟩

theorem a54002 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1350.g54002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54003 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1350.g54003 ⟨a54002, trivial⟩

theorem a54004 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54004 ⟨trivial, a54003, trivial⟩

theorem a54005 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1350.g54005 ⟨trivial, a54004, trivial, trivial, trivial, trivial⟩

theorem a54006 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1350.g54006 ⟨a54005, a54001, trivial, trivial⟩

theorem a54007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54007 ⟨trivial, a54006, trivial⟩

theorem a54008 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54008 ⟨trivial, a54007, trivial⟩

theorem a54009 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1350.g54009 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54010 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1350.g54010 ⟨a54009, a54008, trivial⟩

theorem a54011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54011 ⟨trivial, a54010, trivial⟩

theorem a54012 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1350.g54012 ⟨trivial, trivial, trivial, trivial⟩

theorem a54013 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54013 ⟨trivial, a54012, trivial⟩

theorem a54014 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1350.g54014 ⟨trivial, a54013, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54015 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1350.g54015 ⟨a54014, a54011, trivial, trivial⟩

theorem a54016 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1350.g54016 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54017 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1350.g54017 ⟨trivial, trivial, trivial⟩

theorem a54018 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1350.g54018 ⟨trivial, trivial, a54017, trivial⟩

theorem a54019 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1350.g54019 ⟨trivial, trivial, trivial⟩

theorem a54020 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1350.g54020 ⟨trivial, trivial, trivial⟩

theorem a54021 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54021 ⟨trivial, a54020, trivial⟩

theorem a54022 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54022 ⟨trivial, a54021, trivial⟩

theorem a54023 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1350.g54023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54024 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1350.g54024 ⟨a54023, a54022, a54019, trivial⟩

theorem a54025 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54025 ⟨trivial, a54024, trivial⟩

theorem a54026 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1350.g54026 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54027 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1350.g54027 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54028 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54028 ⟨trivial, a54027, trivial⟩

theorem a54029 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block1350.g54029 ⟨trivial, a54028, trivial, trivial, trivial, trivial, trivial, trivial, a54026, trivial⟩

theorem a54030 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1350.g54030 ⟨a54029, a54025, a54018, a54016, a54015, trivial⟩

theorem a54031 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1350.g54031 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54032 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1350.g54032 ⟨trivial, trivial, trivial, trivial⟩

theorem a54033 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1350.g54033 ⟨trivial, trivial, a54032, trivial⟩

theorem a54034 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1350.g54034 ⟨trivial, trivial, a54033, trivial, trivial⟩

theorem a54035 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1350.g54035 ⟨trivial, trivial, trivial, trivial⟩

theorem a54036 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1350.g54036 ⟨trivial, trivial, trivial, trivial⟩

theorem a54037 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1350.g54037 ⟨trivial, a54036, trivial⟩

theorem a54038 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1350.g54038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54039 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1350.g54039 ⟨a54038, a54037, trivial, a54035, trivial⟩

theorem a54040 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1351.g54040 ⟨trivial, trivial, a54039, trivial⟩

theorem a54041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1351.g54041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a54042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1351.g54042 ⟨a54041, trivial, trivial⟩

theorem a54043 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1351.g54043 ⟨trivial, trivial, trivial⟩

theorem a54044 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1351.g54044 ⟨trivial, trivial, a54043, trivial⟩

theorem a54045 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1351.g54045 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54046 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1351.g54046 ⟨a54045, trivial, trivial, trivial⟩

theorem a54047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54047 ⟨trivial, a54046, trivial⟩

theorem a54048 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54048 ⟨trivial, a54047, trivial⟩

theorem a54049 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1351.g54049 ⟨trivial, trivial, trivial, trivial⟩

theorem a54050 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1351.g54050 ⟨trivial, trivial, trivial, trivial, trivial, a54049, trivial⟩

theorem a54051 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1351.g54051 ⟨a54050, a54048, trivial⟩

theorem a54052 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54052 ⟨trivial, a54051, trivial⟩

theorem a54053 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1351.g54053 ⟨trivial, trivial, trivial, trivial⟩

theorem a54054 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54054 ⟨trivial, a54053, trivial⟩

theorem a54055 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1351.g54055 ⟨trivial, a54054, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54056 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1351.g54056 ⟨a54055, a54052, a54044, a54042, trivial⟩

theorem a54057 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1351.g54057 ⟨trivial, trivial, trivial, trivial⟩

theorem a54058 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1351.g54058 ⟨trivial, trivial, a54057, trivial⟩

theorem a54059 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1351.g54059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54060 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1351.g54060 ⟨a54059, trivial, trivial⟩

theorem a54061 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1351.g54061 ⟨trivial, trivial, trivial⟩

theorem a54062 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54062 ⟨trivial, a54061, trivial⟩

theorem a54063 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54063 ⟨trivial, a54062, trivial⟩

theorem a54064 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1351.g54064 ⟨trivial, a54063, trivial, trivial⟩

theorem a54065 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1351.g54065 ⟨trivial, trivial, trivial⟩

theorem a54066 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54066 ⟨trivial, a54065, trivial⟩

theorem a54067 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1351.g54067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1351.g54068 ⟨a54067, a54066, trivial⟩

theorem a54069 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54069 ⟨trivial, a54068, trivial⟩

theorem a54070 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1351.g54070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54071 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1351.g54071 ⟨a54070, a54069, a54064, a54060, trivial⟩

theorem a54072 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54072 ⟨trivial, a54071, trivial⟩

theorem a54073 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1351.g54073 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a54074 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1351.g54074 ⟨trivial, trivial, trivial⟩

theorem a54075 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1351.g54075 ⟨trivial, a54074, trivial, trivial, trivial, trivial⟩

theorem a54076 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1351.g54076 ⟨trivial, a54075, trivial⟩

theorem a54077 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1351.g54077 ⟨trivial, a54076, trivial, trivial, trivial, trivial, trivial, a54073, trivial⟩

theorem a54078 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1351.g54078 ⟨a54077, a54072, a54058, trivial, a54056, trivial⟩

theorem a54079 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 6, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1351.g54079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
