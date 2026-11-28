module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1048
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1049
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1050
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1051
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0261

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a41920 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41920 ⟨trivial, a41919, trivial⟩

theorem a41921 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1048.g41921 ⟨trivial, trivial, trivial, trivial⟩

theorem a41922 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1048.g41922 ⟨trivial, trivial, trivial, a41921, trivial⟩

theorem a41923 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41923 ⟨trivial, a41922, trivial⟩

theorem a41924 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1048.g41924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41925 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 63 Block1048.g41925 ⟨a41924, a41923, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41926 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1048.g41926 ⟨a41925, a41920, trivial, trivial, trivial, a41915, trivial⟩

theorem a41927 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1048.g41927 ⟨a41926, a41912, trivial, trivial⟩

theorem a41928 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1048.g41928 ⟨trivial, trivial, trivial, trivial⟩

theorem a41929 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1048.g41929 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41930 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1048.g41930 ⟨a41929, trivial, trivial⟩

theorem a41931 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1048.g41931 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41932 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1048.g41932 ⟨a41931, a41930, trivial⟩

theorem a41933 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41933 ⟨trivial, a41932, trivial⟩

theorem a41934 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1048.g41934 ⟨trivial, trivial, trivial, trivial⟩

theorem a41935 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41935 ⟨trivial, a41934, trivial⟩

theorem a41936 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1048.g41936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41937 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1048.g41937 ⟨a41936, a41935, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41938 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1048.g41938 ⟨a41937, a41933, trivial, trivial, a41928, trivial⟩

theorem a41939 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1048.g41939 ⟨a41938, trivial, trivial⟩

theorem a41940 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41940 ⟨trivial, a41939, trivial⟩

theorem a41941 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1048.g41941 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41942 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1048.g41942 ⟨a41941, trivial, trivial⟩

theorem a41943 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1048.g41943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41944 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1048.g41944 ⟨a41943, trivial, a41942, trivial⟩

theorem a41945 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41945 ⟨trivial, a41944, trivial⟩

theorem a41946 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1048.g41946 ⟨trivial, trivial, trivial, trivial⟩

theorem a41947 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1048.g41947 ⟨trivial, trivial, trivial, a41946, trivial⟩

theorem a41948 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41948 ⟨trivial, a41947, trivial⟩

theorem a41949 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1048.g41949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41950 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1048.g41950 ⟨a41949, a41948, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41951 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1048.g41951 ⟨a41950, a41945, trivial, trivial, trivial⟩

theorem a41952 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1048.g41952 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41953 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1048.g41953 ⟨a41952, trivial, trivial⟩

theorem a41954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41954 ⟨trivial, a41953, trivial⟩

theorem a41955 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41955 ⟨trivial, a41954, trivial⟩

theorem a41956 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1048.g41956 ⟨trivial, trivial, trivial, trivial⟩

theorem a41957 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1048.g41957 ⟨trivial, trivial, a41956, trivial⟩

theorem a41958 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1048.g41958 ⟨trivial, a41957, trivial⟩

theorem a41959 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1048.g41959 ⟨trivial, a41958, trivial, trivial, trivial, trivial, trivial⟩

theorem a41960 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1049.g41960 ⟨a41959, a41955, trivial, trivial⟩

theorem a41961 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1049.g41961 ⟨trivial, a41960, trivial⟩

theorem a41962 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1049.g41962 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41963 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1049.g41963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41964 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1049.g41964 ⟨a41963, trivial, trivial⟩

theorem a41965 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1049.g41965 ⟨trivial, trivial, a41964, trivial⟩

theorem a41966 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1049.g41966 ⟨trivial, a41965, trivial⟩

theorem a41967 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1049.g41967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41968 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1049.g41968 ⟨a41967, a41966, trivial, trivial, trivial⟩

theorem a41969 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1049.g41969 ⟨trivial, a41968, trivial⟩

theorem a41970 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1049.g41970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41971 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1049.g41971 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41972 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1049.g41972 ⟨trivial, a41971, trivial⟩

theorem a41973 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1049.g41973 ⟨trivial, a41972, trivial, trivial, trivial, trivial, trivial, a41970, trivial⟩

theorem a41974 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1049.g41974 ⟨a41973, a41969, trivial, trivial, trivial, trivial, trivial, a41962, trivial⟩

theorem a41975 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1049.g41975 ⟨a41974, a41961, trivial, trivial, trivial, trivial, a41951, trivial⟩

theorem a41976 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1049.g41976 ⟨a41975, a41940, trivial, trivial, a41927, trivial⟩

theorem a41977 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1049.g41977 ⟨a41976, a41902, trivial⟩

theorem a41978 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1049.g41978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1049.g41979 ⟨a41978, trivial, trivial, trivial, trivial⟩

theorem a41980 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1049.g41980 ⟨a41979, trivial, trivial⟩

theorem a41981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1049.g41981 ⟨trivial, trivial, trivial, trivial⟩

theorem a41982 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1049.g41982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41983 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1049.g41983 ⟨a41982, trivial, trivial, trivial, a41981, trivial⟩

theorem a41984 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1049.g41984 ⟨a41983, a41980, trivial⟩

theorem a41985 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1049.g41985 ⟨trivial, a41984, trivial⟩

theorem a41986 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1049.g41986 ⟨a41985, a41977, trivial⟩

theorem a41987 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1049.g41987 ⟨trivial, trivial, trivial⟩

theorem a41988 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1049.g41988 ⟨trivial, a41987, trivial, trivial, trivial⟩

theorem a41989 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1049.g41989 ⟨a41988, trivial⟩

theorem a41990 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1049.g41990 ⟨trivial, a41989, trivial, trivial, trivial, trivial⟩

theorem a41991 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1049.g41991 ⟨a41990, trivial, trivial, trivial⟩

theorem a41992 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1049.g41992 ⟨a41991, trivial, trivial⟩

theorem a41993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1049.g41993 ⟨trivial, a41992, trivial⟩

theorem a41994 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1049.g41994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1049.g41995 ⟨a41994, trivial, trivial, trivial, trivial⟩

theorem a41996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1049.g41996 ⟨a41995, a41993, trivial⟩

theorem a41997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1049.g41997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1049.g41998 ⟨a41997, a41996, trivial⟩

theorem a41999 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1049.g41999 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42000 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1050.g42000 ⟨a41999, trivial⟩

theorem a42001 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1050.g42001 ⟨trivial, a42000, trivial, trivial, trivial, trivial⟩

theorem a42002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1050.g42002 ⟨a42001, trivial, trivial, trivial⟩

theorem a42003 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1050.g42003 ⟨a42002, trivial, trivial⟩

theorem a42004 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1050.g42004 ⟨trivial, trivial, trivial, trivial⟩

theorem a42005 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1050.g42005 ⟨trivial, a42004, trivial⟩

theorem a42006 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1050.g42006 ⟨trivial, a42005, trivial, trivial, trivial, trivial, trivial⟩

theorem a42007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1050.g42007 ⟨a42006, trivial, trivial, trivial⟩

theorem a42008 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1050.g42008 ⟨a42007, a42003, trivial⟩

theorem a42009 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1050.g42009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42010 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1050.g42010 ⟨a42009, trivial, trivial, trivial, trivial⟩

theorem a42011 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1050.g42011 ⟨a42010, a42008, trivial⟩

theorem a42012 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1050.g42012 ⟨trivial, trivial, trivial⟩

theorem a42013 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1050.g42013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42014 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1050.g42014 ⟨a42013, a42012, trivial, trivial, trivial, trivial⟩

theorem a42015 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1050.g42015 ⟨a42014, a42011, trivial⟩

theorem a42016 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1050.g42016 ⟨trivial, a42015, trivial⟩

theorem a42017 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1050.g42017 ⟨trivial, trivial, trivial, trivial⟩

theorem a42018 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1050.g42018 ⟨trivial, trivial, trivial⟩

theorem a42019 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1050.g42019 ⟨trivial, a42018, trivial, trivial, trivial⟩

theorem a42020 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1050.g42020 ⟨trivial, trivial, trivial⟩

theorem a42021 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1050.g42021 ⟨trivial, trivial, trivial⟩

theorem a42022 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1050.g42022 ⟨trivial, a42021, trivial⟩

theorem a42023 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1050.g42023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42024 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1050.g42024 ⟨a42023, a42022, a42020, trivial⟩

theorem a42025 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1050.g42025 ⟨trivial, a42024, trivial⟩

theorem a42026 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1050.g42026 ⟨trivial, trivial, trivial, trivial⟩

theorem a42027 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1050.g42027 ⟨a42026, trivial⟩

theorem a42028 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1050.g42028 ⟨trivial, a42027, trivial, trivial, trivial⟩

theorem a42029 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1050.g42029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42030 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1050.g42030 ⟨trivial, a42029, trivial⟩

theorem a42031 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 351 Block1050.g42031 ⟨trivial, a42030, trivial, a42028, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42032 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1050.g42032 ⟨a42031, a42025, trivial, a42019, trivial, trivial, a42017, trivial⟩

theorem a42033 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1050.g42033 ⟨a42032, a42016, trivial, trivial, a41998, trivial⟩

theorem a42034 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1050.g42034 ⟨a42033, trivial, trivial⟩

theorem a42035 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1050.g42035 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42036 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1050.g42036 ⟨a42035, trivial, trivial⟩

theorem a42037 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1050.g42037 ⟨a42036, trivial, trivial⟩

theorem a42038 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1050.g42038 ⟨trivial, a42037, trivial⟩

theorem a42039 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1050.g42039 ⟨trivial, trivial, a42038, trivial⟩

theorem a42040 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1051.g42040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1051.g42041 ⟨a42040, trivial, trivial, trivial⟩

theorem a42042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1051.g42042 ⟨a42041, trivial, trivial⟩

theorem a42043 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42043 ⟨trivial, a42042, trivial⟩

theorem a42044 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1051.g42044 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42045 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1051.g42045 ⟨a42044, a42043, trivial⟩

theorem a42046 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42046 ⟨trivial, a42045, trivial⟩

theorem a42047 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1051.g42047 ⟨trivial, trivial, trivial, trivial⟩

theorem a42048 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42048 ⟨trivial, a42047, trivial⟩

theorem a42049 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1051.g42049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42050 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 63 Block1051.g42050 ⟨a42049, a42048, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42051 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1051.g42051 ⟨a42050, a42046, trivial, trivial, a42039, trivial⟩

theorem a42052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1051.g42052 ⟨a42051, trivial, trivial⟩

theorem a42053 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42053 ⟨trivial, a42052, trivial⟩

theorem a42054 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1051.g42054 ⟨trivial, trivial, trivial⟩

theorem a42055 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1051.g42055 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42056 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1051.g42056 ⟨a42055, a42054, trivial⟩

theorem a42057 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42057 ⟨trivial, a42056, trivial⟩

theorem a42058 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1051.g42058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42059 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1051.g42059 ⟨a42058, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42060 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1051.g42060 ⟨a42059, a42057, trivial, trivial⟩

theorem a42061 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1051.g42061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42062 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1051.g42062 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42063 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1051.g42063 ⟨a42062, trivial, trivial, trivial⟩

theorem a42064 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1051.g42064 ⟨a42063, trivial, trivial⟩

theorem a42065 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42065 ⟨trivial, a42064, trivial⟩

theorem a42066 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1051.g42066 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42067 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1051.g42067 ⟨a42066, a42065, trivial⟩

theorem a42068 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42068 ⟨trivial, a42067, trivial⟩

theorem a42069 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1051.g42069 ⟨trivial, trivial, trivial, trivial⟩

theorem a42070 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42070 ⟨trivial, a42069, trivial⟩

theorem a42071 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1051.g42071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42072 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1051.g42072 ⟨a42071, a42070, trivial, trivial, trivial, trivial, trivial⟩

theorem a42073 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1051.g42073 ⟨a42072, a42068, trivial, trivial⟩

theorem a42074 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42074 ⟨trivial, a42073, trivial⟩

theorem a42075 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1051.g42075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42076 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1051.g42076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1051.g42077 ⟨trivial, trivial, trivial, trivial⟩

theorem a42078 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1051.g42078 ⟨trivial, a42077, trivial⟩

theorem a42079 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1051.g42079 ⟨trivial, a42078, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
