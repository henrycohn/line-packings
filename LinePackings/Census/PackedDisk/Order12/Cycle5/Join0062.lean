module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0248
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0249
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0250
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0251
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0061

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a9920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9920 ⟨trivial, trivial, trivial, trivial⟩

theorem a9921 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0248.g9921 ⟨trivial, trivial, trivial⟩

theorem a9922 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9922 ⟨trivial, a9921, trivial⟩

theorem a9923 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0248.g9923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9924 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0248.g9924 ⟨a9923, a9922, trivial, trivial, a9920, trivial⟩

theorem a9925 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0248.g9925 ⟨a9924, a9919, trivial⟩

theorem a9926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9926 ⟨trivial, a9925, trivial⟩

theorem a9927 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0248.g9927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9928 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0248.g9928 ⟨a9927, trivial, trivial⟩

theorem a9929 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9929 ⟨trivial, trivial, trivial, trivial⟩

theorem a9930 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9930 ⟨trivial, a9929, trivial⟩

theorem a9931 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0248.g9931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9932 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0248.g9932 ⟨a9931, a9930, trivial, trivial, trivial, a9928, trivial⟩

theorem a9933 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0248.g9933 ⟨a9932, a9926, trivial, trivial⟩

theorem a9934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0248.g9934 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9935 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0248.g9935 ⟨trivial, trivial, trivial, trivial, a9934, trivial⟩

theorem a9936 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0248.g9936 ⟨a9935, a9933, trivial⟩

theorem a9937 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9937 ⟨trivial, a9936, trivial⟩

theorem a9938 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9938 ⟨trivial, trivial, trivial, trivial⟩

theorem a9939 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0248.g9939 ⟨trivial, trivial, trivial, a9938, trivial⟩

theorem a9940 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0248.g9940 ⟨trivial, trivial, trivial⟩

theorem a9941 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0248.g9941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9942 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0248.g9942 ⟨a9941, a9940, trivial⟩

theorem a9943 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9943 ⟨trivial, a9942, trivial⟩

theorem a9944 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0248.g9944 ⟨trivial, a9943, trivial, trivial, trivial⟩

theorem a9945 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0248.g9945 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9946 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9946 ⟨trivial, a9945, trivial⟩

theorem a9947 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0248.g9947 ⟨trivial, a9946, a9944, trivial⟩

theorem a9948 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9948 ⟨trivial, a9947, trivial⟩

theorem a9949 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0248.g9949 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9950 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0248.g9950 ⟨trivial, trivial, trivial, a9949, trivial⟩

theorem a9951 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9951 ⟨trivial, a9950, trivial⟩

theorem a9952 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0248.g9952 ⟨trivial, a9951, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9953 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0248.g9953 ⟨a9952, a9948, trivial, trivial, trivial, trivial, trivial, a9939, trivial⟩

theorem a9954 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0248.g9954 ⟨a9953, a9937, trivial, trivial, a9915, trivial⟩

theorem a9955 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0248.g9955 ⟨a9954, trivial, trivial⟩

theorem a9956 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0248.g9956 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9957 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0248.g9957 ⟨a9956, trivial, trivial⟩

theorem a9958 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9958 ⟨trivial, a9957, trivial⟩

theorem a9959 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0248.g9959 ⟨a9958, a9955, trivial⟩

theorem a9960 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0249.g9960 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9961 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0249.g9961 ⟨a9960, trivial, trivial⟩

theorem a9962 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9962 ⟨trivial, a9961, trivial⟩

theorem a9963 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9963 ⟨trivial, a9962, trivial⟩

theorem a9964 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0249.g9964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9965 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0249.g9965 ⟨a9964, trivial, trivial, trivial, a9963, trivial⟩

theorem a9966 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0249.g9966 ⟨a9965, trivial, trivial⟩

theorem a9967 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0249.g9967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9968 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0249.g9968 ⟨a9967, trivial, a9966, trivial⟩

theorem a9969 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9969 ⟨trivial, a9968, trivial⟩

theorem a9970 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0249.g9970 ⟨trivial, trivial, trivial⟩

theorem a9971 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9971 ⟨trivial, a9970, trivial⟩

theorem a9972 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0249.g9972 ⟨trivial, a9971, trivial, trivial⟩

theorem a9973 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0249.g9973 ⟨trivial, trivial, trivial, a9972, trivial⟩

theorem a9974 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9974 ⟨trivial, a9973, trivial⟩

theorem a9975 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0249.g9975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9976 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0249.g9976 ⟨a9975, a9974, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9977 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0249.g9977 ⟨a9976, a9969, trivial, trivial, trivial⟩

theorem a9978 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0249.g9978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9979 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0249.g9979 ⟨a9978, trivial, trivial⟩

theorem a9980 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9980 ⟨trivial, a9979, trivial⟩

theorem a9981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9981 ⟨trivial, a9980, trivial⟩

theorem a9982 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0249.g9982 ⟨trivial, trivial, trivial⟩

theorem a9983 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9983 ⟨trivial, a9982, trivial⟩

theorem a9984 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0249.g9984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9985 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0249.g9985 ⟨a9984, a9983, trivial, trivial, trivial, a9981, trivial⟩

theorem a9986 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0249.g9986 ⟨a9985, trivial, trivial⟩

theorem a9987 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0249.g9987 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9988 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0249.g9988 ⟨a9987, a9986, trivial⟩

theorem a9989 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9989 ⟨trivial, a9988, trivial⟩

theorem a9990 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0249.g9990 ⟨trivial, trivial, trivial⟩

theorem a9991 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9991 ⟨trivial, a9990, trivial⟩

theorem a9992 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0249.g9992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9993 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0249.g9993 ⟨a9992, a9991, trivial, trivial⟩

theorem a9994 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0249.g9994 ⟨trivial, trivial, a9993, trivial⟩

theorem a9995 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9995 ⟨trivial, a9994, trivial⟩

theorem a9996 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0249.g9996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9997 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0249.g9997 ⟨a9996, a9995, trivial, trivial, trivial, trivial, trivial⟩

theorem a9998 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0249.g9998 ⟨a9997, a9989, trivial, trivial⟩

theorem a9999 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9999 ⟨trivial, a9998, trivial⟩

theorem a10000 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0250.g10000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10001 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10001 ⟨trivial, a10000, trivial⟩

theorem a10002 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0250.g10002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10003 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0250.g10003 ⟨a10002, a10001, trivial, trivial, trivial, trivial⟩

theorem a10004 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0250.g10004 ⟨trivial, trivial, trivial⟩

theorem a10005 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0250.g10005 ⟨trivial, trivial, trivial⟩

theorem a10006 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10006 ⟨trivial, a10005, trivial⟩

theorem a10007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0250.g10007 ⟨trivial, a10006, a10004, trivial⟩

theorem a10008 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0250.g10008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10009 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0250.g10009 ⟨a10008, a10007, trivial, trivial⟩

theorem a10010 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0250.g10010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10011 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0250.g10011 ⟨a10010, trivial, a10009, trivial⟩

theorem a10012 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10012 ⟨trivial, a10011, trivial⟩

theorem a10013 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0250.g10013 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10014 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0250.g10014 ⟨trivial, trivial, trivial, a10013, trivial⟩

theorem a10015 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10015 ⟨trivial, a10014, trivial⟩

theorem a10016 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0250.g10016 ⟨trivial, a10015, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10017 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0250.g10017 ⟨a10016, a10012, trivial, trivial, trivial⟩

theorem a10018 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10018 ⟨trivial, a10017, trivial⟩

theorem a10019 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0250.g10019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10020 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0250.g10020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10021 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0250.g10021 ⟨trivial, trivial, trivial, a10020, trivial⟩

theorem a10022 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10022 ⟨trivial, a10021, trivial⟩

theorem a10023 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0250.g10023 ⟨trivial, a10022, trivial, trivial, trivial, trivial⟩

theorem a10024 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10024 ⟨trivial, a10023, trivial⟩

theorem a10025 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0250.g10025 ⟨trivial, a10024, trivial, trivial, trivial, trivial, trivial, a10019, trivial⟩

theorem a10026 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0250.g10026 ⟨a10025, a10018, trivial, trivial, trivial, trivial, trivial, a10003, trivial⟩

theorem a10027 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0250.g10027 ⟨a10026, a9999, trivial, trivial, trivial, trivial, a9977, trivial⟩

theorem a10028 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0250.g10028 ⟨a10027, a9959, trivial, trivial, a9911, trivial⟩

theorem a10029 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0250.g10029 ⟨a10028, a9839, trivial⟩

theorem a10030 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0250.g10030 ⟨trivial, trivial, trivial, trivial⟩

theorem a10031 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0250.g10031 ⟨a10030, trivial⟩

theorem a10032 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10032 ⟨trivial, a10031, trivial⟩

theorem a10033 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0250.g10033 ⟨a10032, trivial⟩

theorem a10034 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0250.g10034 ⟨a10033, trivial⟩

theorem a10035 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0250.g10035 ⟨trivial, trivial, trivial, trivial⟩

theorem a10036 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10036 ⟨trivial, a10035, trivial⟩

theorem a10037 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0250.g10037 ⟨trivial, a10036, trivial, trivial, trivial, trivial, trivial⟩

theorem a10038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0250.g10038 ⟨a10037, trivial, trivial, trivial⟩

theorem a10039 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10039 ⟨trivial, a10038, trivial⟩

theorem a10040 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10040 ⟨trivial, a10039, trivial⟩

theorem a10041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0251.g10041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10042 ⟨trivial, a10041, trivial⟩

theorem a10043 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0251.g10043 ⟨trivial, a10042, trivial, trivial⟩

theorem a10044 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10044 ⟨trivial, a10043, trivial⟩

theorem a10045 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10045 ⟨trivial, a10044, trivial⟩

theorem a10046 : GoodAt (mkPar 12 5) tab12 [7, 3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0251.g10046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10047 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 63 Block0251.g10047 ⟨a10046, a10045, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10048 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0251.g10048 ⟨a10047, trivial, trivial, a10040, trivial⟩

theorem a10049 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0251.g10049 ⟨a10048, trivial, trivial⟩

theorem a10050 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0251.g10050 ⟨trivial, trivial, trivial⟩

theorem a10051 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10051 ⟨trivial, a10050, trivial⟩

theorem a10052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0251.g10052 ⟨trivial, a10051, trivial, trivial⟩

theorem a10053 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0251.g10053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10054 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0251.g10054 ⟨a10053, trivial, trivial, trivial, a10052, trivial⟩

theorem a10055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0251.g10055 ⟨a10054, a10049, trivial⟩

theorem a10056 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0251.g10056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10057 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0251.g10057 ⟨a10056, trivial, trivial, trivial⟩

theorem a10058 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10058 ⟨trivial, a10057, trivial⟩

theorem a10059 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10059 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10060 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0251.g10060 ⟨a10059, a10058, trivial⟩

theorem a10061 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0251.g10061 ⟨trivial, trivial, trivial⟩

theorem a10062 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10062 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10063 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0251.g10063 ⟨a10062, a10061, trivial⟩

theorem a10064 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10064 ⟨trivial, a10063, trivial⟩

theorem a10065 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0251.g10065 ⟨trivial, trivial, trivial, trivial⟩

theorem a10066 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10066 ⟨trivial, a10065, trivial⟩

theorem a10067 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0251.g10067 ⟨trivial, a10066, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10068 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0251.g10068 ⟨a10067, a10064, trivial, trivial, a10060, trivial⟩

theorem a10069 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0251.g10069 ⟨a10068, trivial, trivial⟩

theorem a10070 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0251.g10070 ⟨trivial, trivial, trivial⟩

theorem a10071 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10071 ⟨trivial, a10070, trivial⟩

theorem a10072 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10072 ⟨trivial, a10071, trivial⟩

theorem a10073 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0251.g10073 ⟨trivial, a10072, trivial, trivial⟩

theorem a10074 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0251.g10074 ⟨trivial, trivial, trivial⟩

theorem a10075 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10075 ⟨trivial, a10074, trivial⟩

theorem a10076 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0251.g10076 ⟨trivial, a10075, trivial, trivial⟩

theorem a10077 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10077 ⟨trivial, a10076, trivial⟩

theorem a10078 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0251.g10078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10079 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0251.g10079 ⟨a10078, a10077, trivial, trivial, a10073, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
