module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0848
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0849
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0850
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0851
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0211

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a33920 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0848.g33920 ⟨trivial, a33919, trivial, trivial⟩

theorem a33921 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0848.g33921 ⟨trivial, trivial, trivial⟩

theorem a33922 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0848.g33922 ⟨trivial, trivial, a33921, trivial⟩

theorem a33923 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0848.g33923 ⟨trivial, trivial, trivial⟩

theorem a33924 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33924 ⟨trivial, a33923, trivial⟩

theorem a33925 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0848.g33925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33926 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0848.g33926 ⟨a33925, a33924, trivial, trivial, trivial, trivial, a33922, trivial⟩

theorem a33927 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0848.g33927 ⟨a33926, trivial, trivial⟩

theorem a33928 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33928 ⟨trivial, a33927, trivial⟩

theorem a33929 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0848.g33929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33930 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0848.g33930 ⟨trivial, trivial, trivial, trivial⟩

theorem a33931 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33931 ⟨trivial, a33930, trivial⟩

theorem a33932 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 10 766 Block0848.g33932 ⟨trivial, a33931, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a33929, trivial⟩

theorem a33933 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0848.g33933 ⟨a33932, a33928, a33920, a33916, trivial, trivial, a33912, trivial⟩

theorem a33934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0848.g33934 ⟨a33933, trivial, trivial⟩

theorem a33935 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33935 ⟨trivial, a33934, trivial⟩

theorem a33936 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0848.g33936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0848.g33937 ⟨a33936, trivial, trivial⟩

theorem a33938 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33938 ⟨trivial, a33937, trivial⟩

theorem a33939 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0848.g33939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33940 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0848.g33940 ⟨a33939, a33938, trivial, trivial⟩

theorem a33941 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0848.g33941 ⟨trivial, trivial, trivial, trivial⟩

theorem a33942 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33942 ⟨trivial, a33941, trivial⟩

theorem a33943 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0848.g33943 ⟨trivial, a33942, trivial, trivial⟩

theorem a33944 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0848.g33944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33945 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0848.g33945 ⟨a33944, trivial, trivial⟩

theorem a33946 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33946 ⟨trivial, a33945, trivial⟩

theorem a33947 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0848.g33947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33948 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0848.g33948 ⟨a33947, a33946, trivial, trivial⟩

theorem a33949 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33949 ⟨trivial, a33948, trivial⟩

theorem a33950 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0848.g33950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33951 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0848.g33951 ⟨a33950, a33949, trivial, a33943, trivial, trivial, a33940, trivial⟩

theorem a33952 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0848.g33952 ⟨a33951, a33935, a33910, trivial⟩

theorem a33953 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0848.g33953 ⟨trivial, trivial, trivial, trivial⟩

theorem a33954 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0848.g33954 ⟨trivial, a33953, trivial⟩

theorem a33955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0848.g33955 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33956 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0848.g33956 ⟨a33955, a33954, trivial⟩

theorem a33957 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0848.g33957 ⟨trivial, trivial, trivial, trivial⟩

theorem a33958 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0848.g33958 ⟨trivial, trivial, trivial, trivial, trivial, a33957, trivial⟩

theorem a33959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0848.g33959 ⟨a33958, trivial, a33956, trivial⟩

theorem a33960 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0849.g33960 ⟨trivial, trivial, trivial⟩

theorem a33961 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33961 ⟨trivial, a33960, trivial⟩

theorem a33962 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33962 ⟨trivial, a33961, trivial⟩

theorem a33963 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33963 ⟨trivial, a33962, trivial⟩

theorem a33964 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0849.g33964 ⟨trivial, trivial, trivial⟩

theorem a33965 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33965 ⟨trivial, a33964, trivial⟩

theorem a33966 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33966 ⟨trivial, a33965, trivial⟩

theorem a33967 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0849.g33967 ⟨trivial, trivial, trivial, trivial⟩

theorem a33968 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0849.g33968 ⟨trivial, trivial, a33967, trivial⟩

theorem a33969 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0849.g33969 ⟨trivial, trivial, trivial, a33968, trivial⟩

theorem a33970 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0849.g33970 ⟨trivial, trivial, trivial, trivial⟩

theorem a33971 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33971 ⟨trivial, a33970, trivial⟩

theorem a33972 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0849.g33972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33973 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0849.g33973 ⟨a33972, a33971, trivial, trivial, trivial, trivial, trivial, a33969, trivial⟩

theorem a33974 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0849.g33974 ⟨a33973, a33966, a33963, trivial, trivial, trivial, a33959, trivial⟩

theorem a33975 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0849.g33975 ⟨a33974, trivial, trivial⟩

theorem a33976 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33976 ⟨trivial, a33975, trivial⟩

theorem a33977 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0849.g33977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33978 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0849.g33978 ⟨a33977, trivial, trivial⟩

theorem a33979 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0849.g33979 ⟨trivial, trivial, trivial⟩

theorem a33980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33980 ⟨trivial, a33979, trivial⟩

theorem a33981 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33981 ⟨trivial, a33980, trivial⟩

theorem a33982 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0849.g33982 ⟨trivial, trivial, trivial, trivial⟩

theorem a33983 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0849.g33983 ⟨trivial, trivial, trivial, trivial⟩

theorem a33984 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33984 ⟨trivial, a33983, trivial⟩

theorem a33985 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0849.g33985 ⟨trivial, a33984, trivial, trivial, trivial, trivial, trivial, a33982, trivial⟩

theorem a33986 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0849.g33986 ⟨a33985, a33981, trivial, trivial⟩

theorem a33987 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33987 ⟨trivial, a33986, trivial⟩

theorem a33988 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0849.g33988 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33989 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0849.g33989 ⟨trivial, a33988, trivial⟩

theorem a33990 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0849.g33990 ⟨trivial, a33989, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33991 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0849.g33991 ⟨a33990, a33987, trivial, trivial, trivial, trivial, a33978, trivial⟩

theorem a33992 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0849.g33992 ⟨a33991, a33976, trivial, trivial⟩

theorem a33993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0849.g33993 ⟨trivial, trivial, trivial⟩

theorem a33994 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0849.g33994 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33995 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0849.g33995 ⟨a33994, a33993, trivial⟩

theorem a33996 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0849.g33996 ⟨trivial, trivial, trivial, trivial⟩

theorem a33997 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0849.g33997 ⟨trivial, trivial, trivial, trivial, trivial, a33996, trivial⟩

theorem a33998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0849.g33998 ⟨a33997, trivial, a33995, trivial⟩

theorem a33999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0849.g33999 ⟨trivial, trivial, trivial⟩

theorem a34000 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34000 ⟨trivial, a33999, trivial⟩

theorem a34001 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34001 ⟨trivial, a34000, trivial⟩

theorem a34002 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34002 ⟨trivial, a34001, trivial⟩

theorem a34003 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0850.g34003 ⟨trivial, trivial, trivial⟩

theorem a34004 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0850.g34004 ⟨a34003, trivial⟩

theorem a34005 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0850.g34005 ⟨trivial, trivial, trivial, trivial⟩

theorem a34006 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0850.g34006 ⟨trivial, trivial, a34005, trivial⟩

theorem a34007 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0850.g34007 ⟨trivial, trivial, trivial, a34006, trivial⟩

theorem a34008 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0850.g34008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34009 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0850.g34009 ⟨a34008, trivial, trivial, trivial, trivial, trivial, trivial, a34007, trivial⟩

theorem a34010 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0850.g34010 ⟨a34009, a34004, a34002, trivial, trivial, trivial, a33998, trivial⟩

theorem a34011 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0850.g34011 ⟨a34010, trivial, trivial⟩

theorem a34012 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34012 ⟨trivial, a34011, trivial⟩

theorem a34013 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0850.g34013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34014 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0850.g34014 ⟨a34013, trivial, trivial, trivial⟩

theorem a34015 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0850.g34015 ⟨trivial, trivial, trivial, trivial⟩

theorem a34016 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34016 ⟨trivial, a34015, trivial⟩

theorem a34017 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34017 ⟨trivial, a34016, trivial⟩

theorem a34018 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34018 ⟨trivial, a34017, trivial⟩

theorem a34019 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0850.g34019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34020 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0850.g34020 ⟨a34019, trivial, trivial⟩

theorem a34021 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34021 ⟨trivial, a34020, trivial⟩

theorem a34022 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34022 ⟨trivial, a34021, trivial⟩

theorem a34023 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0850.g34023 ⟨trivial, trivial, trivial⟩

theorem a34024 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34024 ⟨trivial, a34023, trivial⟩

theorem a34025 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34025 ⟨trivial, a34024, trivial⟩

theorem a34026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0850.g34026 ⟨trivial, trivial, trivial, trivial⟩

theorem a34027 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0850.g34027 ⟨trivial, trivial, trivial, trivial⟩

theorem a34028 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34028 ⟨trivial, a34027, trivial⟩

theorem a34029 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0850.g34029 ⟨trivial, a34028, trivial, trivial, trivial, trivial, trivial, a34026, trivial⟩

theorem a34030 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0850.g34030 ⟨a34029, a34025, trivial, trivial⟩

theorem a34031 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34031 ⟨trivial, a34030, trivial⟩

theorem a34032 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0850.g34032 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a34033 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34033 ⟨trivial, a34032, trivial⟩

theorem a34034 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0850.g34034 ⟨trivial, a34033, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34035 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0850.g34035 ⟨a34034, a34031, a34022, a34018, trivial, trivial, a34014, trivial⟩

theorem a34036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0850.g34036 ⟨a34035, a34012, trivial, trivial⟩

theorem a34037 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0850.g34037 ⟨trivial, a34036, trivial⟩

theorem a34038 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0850.g34038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34039 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0850.g34039 ⟨a34038, trivial, trivial⟩

theorem a34040 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34040 ⟨trivial, a34039, trivial⟩

theorem a34041 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34042 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0851.g34042 ⟨a34041, a34040, trivial, trivial, trivial⟩

theorem a34043 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34044 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0851.g34044 ⟨a34043, trivial, trivial, trivial⟩

theorem a34045 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34045 ⟨trivial, a34044, trivial⟩

theorem a34046 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34047 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0851.g34047 ⟨a34046, a34045, trivial, trivial, trivial⟩

theorem a34048 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34048 ⟨trivial, a34047, trivial⟩

theorem a34049 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34050 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0851.g34050 ⟨a34049, a34048, trivial, trivial, trivial, a34042, trivial⟩

theorem a34051 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0851.g34051 ⟨a34050, a34037, a33992, trivial⟩

theorem a34052 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0851.g34052 ⟨trivial, trivial, trivial, trivial⟩

theorem a34053 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0851.g34053 ⟨trivial, trivial, trivial, trivial⟩

theorem a34054 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34054 ⟨trivial, a34053, trivial⟩

theorem a34055 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0851.g34055 ⟨trivial, a34054, a34052, trivial⟩

theorem a34056 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34056 ⟨trivial, a34055, trivial⟩

theorem a34057 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0851.g34057 ⟨a34056, a34051, trivial⟩

theorem a34058 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0851.g34058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34059 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0851.g34059 ⟨a34058, trivial, trivial⟩

theorem a34060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34060 ⟨trivial, a34059, trivial⟩

theorem a34061 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34062 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0851.g34062 ⟨a34061, a34060, trivial, trivial⟩

theorem a34063 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0851.g34063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34064 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0851.g34064 ⟨a34063, trivial, trivial⟩

theorem a34065 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34065 ⟨trivial, a34064, trivial⟩

theorem a34066 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34067 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0851.g34067 ⟨a34066, a34065, trivial, trivial⟩

theorem a34068 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34068 ⟨trivial, a34067, trivial⟩

theorem a34069 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34070 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0851.g34070 ⟨a34069, a34068, trivial, a34062, trivial⟩

theorem a34071 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0851.g34071 ⟨trivial, trivial, trivial, trivial⟩

theorem a34072 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0851.g34072 ⟨a34071, trivial, trivial⟩

theorem a34073 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0851.g34073 ⟨trivial, trivial, trivial⟩

theorem a34074 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0851.g34074 ⟨trivial, trivial, a34073, trivial⟩

theorem a34075 : GoodAt (mkPar 12 5) tab12 [7, 1, 0, 2, 0, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34075 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a34076 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0851.g34076 ⟨a34075, trivial, trivial, trivial, trivial, trivial, trivial, a34074, trivial⟩

theorem a34077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0851.g34077 ⟨a34076, trivial, trivial⟩

theorem a34078 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0851.g34078 ⟨trivial, a34077, trivial⟩

theorem a34079 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 4, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0851.g34079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
