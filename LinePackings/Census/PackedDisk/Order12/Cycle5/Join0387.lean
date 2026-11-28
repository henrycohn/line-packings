module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1548
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1549
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1550
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1551
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0386

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a61920 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1548.g61920 ⟨a61919, trivial⟩

theorem a61921 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61921 ⟨trivial, a61920, trivial⟩

theorem a61922 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61922 ⟨trivial, a61921, trivial⟩

theorem a61923 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1548.g61923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61924 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1548.g61924 ⟨a61923, trivial, a61922, trivial⟩

theorem a61925 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1548.g61925 ⟨trivial, trivial, trivial, trivial⟩

theorem a61926 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61926 ⟨trivial, a61925, trivial⟩

theorem a61927 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1548.g61927 ⟨trivial, a61926, trivial, trivial⟩

theorem a61928 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1548.g61928 ⟨trivial, trivial, trivial, trivial⟩

theorem a61929 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61929 ⟨trivial, a61928, trivial⟩

theorem a61930 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61930 ⟨trivial, a61929, trivial⟩

theorem a61931 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61931 ⟨trivial, a61930, trivial⟩

theorem a61932 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61932 ⟨trivial, a61931, trivial⟩

theorem a61933 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1548.g61933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61934 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1548.g61934 ⟨a61933, trivial, a61932, trivial⟩

theorem a61935 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61935 ⟨trivial, a61934, trivial⟩

theorem a61936 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1548.g61936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61937 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1548.g61937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61938 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61938 ⟨trivial, a61937, trivial⟩

theorem a61939 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 766 Block1548.g61939 ⟨trivial, a61938, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a61936, trivial⟩

theorem a61940 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block1548.g61940 ⟨a61939, a61935, trivial, a61927, trivial, trivial, trivial, a61924, trivial⟩

theorem a61941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1548.g61941 ⟨a61940, a61917, a61901, trivial, trivial⟩

theorem a61942 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1548.g61942 ⟨trivial, trivial, trivial⟩

theorem a61943 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1548.g61943 ⟨trivial, trivial, trivial, trivial⟩

theorem a61944 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1548.g61944 ⟨a61943, a61942, trivial⟩

theorem a61945 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1548.g61945 ⟨trivial, trivial, trivial⟩

theorem a61946 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1548.g61946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61947 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1548.g61947 ⟨a61946, trivial, trivial, trivial, a61945, trivial⟩

theorem a61948 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1548.g61948 ⟨a61947, a61944, trivial⟩

theorem a61949 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1548.g61949 ⟨trivial, trivial, trivial⟩

theorem a61950 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1548.g61950 ⟨trivial, trivial, a61949, trivial⟩

theorem a61951 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1548.g61951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61952 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1548.g61952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a61951, trivial⟩

theorem a61953 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 30 Block1548.g61953 ⟨a61952, trivial, trivial, trivial, trivial, a61950, trivial⟩

theorem a61954 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1548.g61954 ⟨a61953, trivial, a61948, trivial⟩

theorem a61955 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1548.g61955 ⟨trivial, a61954, trivial⟩

theorem a61956 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1548.g61956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61957 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1548.g61957 ⟨a61956, trivial, trivial, trivial, trivial⟩

theorem a61958 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1548.g61958 ⟨trivial, trivial, trivial⟩

theorem a61959 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1548.g61959 ⟨trivial, trivial, a61958, trivial⟩

theorem a61960 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1549.g61960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61961 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1549.g61961 ⟨a61960, trivial, trivial, a61959, trivial⟩

theorem a61962 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61962 ⟨trivial, a61961, trivial⟩

theorem a61963 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1549.g61963 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61964 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61964 ⟨trivial, a61963, trivial⟩

theorem a61965 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1549.g61965 ⟨trivial, a61964, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61966 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1549.g61966 ⟨a61965, a61962, trivial, trivial, trivial, trivial, a61957, trivial⟩

theorem a61967 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1549.g61967 ⟨a61966, a61955, trivial, trivial, trivial⟩

theorem a61968 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1549.g61968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61969 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61969 ⟨trivial, a61968, trivial⟩

theorem a61970 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1549.g61970 ⟨a61969, a61967, trivial⟩

theorem a61971 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1549.g61971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a61972 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1549.g61972 ⟨trivial, trivial, trivial⟩

theorem a61973 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61973 ⟨trivial, a61972, trivial⟩

theorem a61974 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1549.g61974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61975 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1549.g61975 ⟨a61974, trivial, a61973, trivial⟩

theorem a61976 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61976 ⟨trivial, a61975, trivial⟩

theorem a61977 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1549.g61977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61978 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 5 Block1549.g61978 ⟨a61977, a61976, trivial, a61971, trivial, trivial⟩

theorem a61979 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1549.g61979 ⟨trivial, trivial, trivial⟩

theorem a61980 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1549.g61980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61981 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1549.g61981 ⟨a61980, trivial, trivial, a61979, trivial⟩

theorem a61982 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61982 ⟨trivial, a61981, trivial⟩

theorem a61983 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1549.g61983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61984 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1549.g61984 ⟨a61983, a61982, trivial, trivial, trivial, trivial⟩

theorem a61985 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61985 ⟨trivial, a61984, trivial⟩

theorem a61986 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1549.g61986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61987 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1549.g61987 ⟨trivial, trivial, trivial⟩

theorem a61988 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1549.g61988 ⟨trivial, a61987, trivial, trivial, trivial, trivial, trivial⟩

theorem a61989 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61989 ⟨trivial, a61988, trivial⟩

theorem a61990 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1549.g61990 ⟨trivial, a61989, trivial, trivial, trivial, trivial, trivial, a61986, trivial⟩

theorem a61991 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1549.g61991 ⟨a61990, a61985, trivial, trivial, trivial, trivial, a61978, trivial⟩

theorem a61992 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1549.g61992 ⟨a61991, a61970, trivial, trivial, a61941, trivial⟩

theorem a61993 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1549.g61993 ⟨a61992, a61895, trivial⟩

theorem a61994 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1549.g61994 ⟨trivial, trivial, trivial⟩

theorem a61995 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61995 ⟨trivial, a61994, trivial⟩

theorem a61996 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1549.g61996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a61997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1549.g61997 ⟨a61996, trivial, trivial, trivial, trivial, trivial⟩

theorem a61998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1549.g61998 ⟨a61997, a61995, trivial⟩

theorem a61999 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1549.g61999 ⟨trivial, a61998, trivial⟩

theorem a62000 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1550.g62000 ⟨trivial, trivial, trivial⟩

theorem a62001 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1550.g62001 ⟨trivial, trivial, trivial, trivial⟩

theorem a62002 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1550.g62002 ⟨trivial, a62001, trivial⟩

theorem a62003 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1550.g62003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62004 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1550.g62004 ⟨a62003, a62002, trivial, trivial, trivial, a62000, trivial⟩

theorem a62005 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1550.g62005 ⟨a62004, a61999, trivial, trivial⟩

theorem a62006 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1550.g62006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62007 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1550.g62007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62008 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1550.g62008 ⟨trivial, a62007, trivial⟩

theorem a62009 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1550.g62009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62010 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1550.g62010 ⟨a62009, a62008, trivial, trivial, a62006, trivial⟩

theorem a62011 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1550.g62011 ⟨a62010, a62005, trivial⟩

theorem a62012 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1550.g62012 ⟨trivial, trivial, trivial⟩

theorem a62013 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1550.g62013 ⟨trivial, a62012, trivial⟩

theorem a62014 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1550.g62014 ⟨a62013, a62011, trivial⟩

theorem a62015 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1550.g62015 ⟨a62014, a61993, trivial⟩

theorem a62016 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1550.g62016 ⟨trivial, trivial, trivial⟩

theorem a62017 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1550.g62017 ⟨a62016, trivial⟩

theorem a62018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1550.g62018 ⟨a62017, trivial, trivial, trivial⟩

theorem a62019 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1550.g62019 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62020 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1550.g62020 ⟨a62019, trivial⟩

theorem a62021 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1550.g62021 ⟨trivial, a62020, trivial, trivial, trivial⟩

theorem a62022 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1550.g62022 ⟨a62021, trivial, a62018, trivial⟩

theorem a62023 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1550.g62023 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62024 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1550.g62024 ⟨a62023, trivial⟩

theorem a62025 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1550.g62025 ⟨trivial, a62024, trivial⟩

theorem a62026 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1550.g62026 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62027 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1550.g62027 ⟨a62026, trivial⟩

theorem a62028 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1550.g62028 ⟨trivial, a62027, trivial, trivial, trivial, trivial⟩

theorem a62029 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1550.g62029 ⟨a62028, a62025, trivial, trivial, trivial⟩

theorem a62030 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1550.g62030 ⟨a62029, a62022, trivial⟩

theorem a62031 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1550.g62031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62032 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1550.g62032 ⟨a62031, trivial, trivial, trivial⟩

theorem a62033 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1550.g62033 ⟨a62032, a62030, trivial⟩

theorem a62034 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1550.g62034 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62035 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1550.g62035 ⟨a62034, trivial, trivial, trivial, trivial⟩

theorem a62036 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1550.g62036 ⟨a62035, a62033, trivial⟩

theorem a62037 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1550.g62037 ⟨trivial, trivial, trivial⟩

theorem a62038 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1550.g62038 ⟨trivial, a62037, trivial⟩

theorem a62039 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1550.g62039 ⟨trivial, trivial, a62038, trivial⟩

theorem a62040 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1551.g62040 ⟨trivial, trivial, trivial⟩

theorem a62041 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62041 ⟨trivial, a62040, trivial⟩

theorem a62042 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1551.g62042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62043 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1551.g62043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62044 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 126 Block1551.g62044 ⟨a62043, trivial, trivial, trivial, trivial, trivial, trivial, a62042, trivial⟩

theorem a62045 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1551.g62045 ⟨a62044, a62041, trivial, trivial, a62039, trivial⟩

theorem a62046 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1551.g62046 ⟨a62045, a62036, trivial⟩

theorem a62047 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1551.g62047 ⟨trivial, trivial, trivial⟩

theorem a62048 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62048 ⟨trivial, a62047, trivial⟩

theorem a62049 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1551.g62049 ⟨a62048, a62046, trivial⟩

theorem a62050 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1551.g62050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1551.g62051 ⟨trivial, trivial, a62050, trivial⟩

theorem a62052 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62052 ⟨trivial, a62051, trivial⟩

theorem a62053 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62053 ⟨trivial, a62052, trivial⟩

theorem a62054 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62054 ⟨trivial, a62053, trivial⟩

theorem a62055 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1551.g62055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62056 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1551.g62056 ⟨a62055, a62054, trivial⟩

theorem a62057 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1551.g62057 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62058 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1551.g62058 ⟨trivial, trivial, trivial⟩

theorem a62059 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1551.g62059 ⟨trivial, trivial, a62058, trivial⟩

theorem a62060 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1551.g62060 ⟨trivial, trivial, trivial, trivial⟩

theorem a62061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62061 ⟨trivial, a62060, trivial⟩

theorem a62062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62062 ⟨trivial, a62061, trivial⟩

theorem a62063 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62063 ⟨trivial, a62062, trivial⟩

theorem a62064 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1551.g62064 ⟨trivial, trivial, trivial⟩

theorem a62065 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62065 ⟨trivial, a62064, trivial⟩

theorem a62066 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62066 ⟨trivial, a62065, trivial⟩

theorem a62067 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1551.g62067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62068 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1551.g62068 ⟨a62067, a62066, a62063, trivial⟩

theorem a62069 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62069 ⟨trivial, a62068, trivial⟩

theorem a62070 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1551.g62070 ⟨trivial, trivial, trivial, trivial⟩

theorem a62071 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1551.g62071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62072 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1551.g62072 ⟨trivial, a62071, trivial⟩

theorem a62073 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 382 Block1551.g62073 ⟨trivial, a62072, trivial, trivial, trivial, trivial, trivial, trivial, a62070, trivial⟩

theorem a62074 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 6 Block1551.g62074 ⟨a62073, a62069, a62059, a62057, trivial, trivial, a62056, trivial⟩

theorem a62075 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1551.g62075 ⟨a62074, a62049, trivial, trivial⟩

theorem a62076 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1551.g62076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1551.g62077 ⟨a62076, trivial, trivial⟩

theorem a62078 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1551.g62078 ⟨trivial, trivial, a62077, trivial⟩

theorem a62079 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1551.g62079 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
