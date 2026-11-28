module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0248
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0249
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0250
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0251
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0061

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a9920 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9920 ⟨trivial, a9919, trivial⟩

theorem a9921 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0248.g9921 ⟨trivial, a9920, trivial, trivial, trivial, trivial, a9918, trivial⟩

theorem a9922 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0248.g9922 ⟨a9921, a9917, a9913, trivial, trivial, a9910, trivial⟩

theorem a9923 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0248.g9923 ⟨a9922, a9904, trivial⟩

theorem a9924 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0248.g9924 ⟨trivial, trivial, trivial⟩

theorem a9925 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9925 ⟨trivial, a9924, trivial⟩

theorem a9926 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0248.g9926 ⟨a9925, a9923, trivial⟩

theorem a9927 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9927 ⟨trivial, trivial, trivial, trivial⟩

theorem a9928 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9928 ⟨trivial, a9927, trivial⟩

theorem a9929 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9929 ⟨trivial, trivial, trivial, trivial⟩

theorem a9930 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0248.g9930 ⟨trivial, trivial, trivial⟩

theorem a9931 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9931 ⟨trivial, a9930, trivial⟩

theorem a9932 : GoodAt (mkPar 10 4) tab10 [6, 1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0248.g9932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9933 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0248.g9933 ⟨a9932, a9931, trivial, trivial, trivial, trivial, a9929, trivial⟩

theorem a9934 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0248.g9934 ⟨a9933, a9928, trivial⟩

theorem a9935 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9935 ⟨trivial, trivial, trivial, trivial⟩

theorem a9936 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0248.g9936 ⟨trivial, trivial, a9935, trivial⟩

theorem a9937 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0248.g9937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9938 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0248.g9938 ⟨a9937, trivial, trivial⟩

theorem a9939 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9939 ⟨trivial, trivial, trivial, trivial⟩

theorem a9940 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0248.g9940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9941 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0248.g9941 ⟨a9940, a9939, trivial⟩

theorem a9942 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9942 ⟨trivial, a9941, trivial⟩

theorem a9943 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9943 ⟨trivial, trivial, trivial, trivial⟩

theorem a9944 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9944 ⟨trivial, trivial, trivial, trivial⟩

theorem a9945 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9945 ⟨trivial, a9944, trivial⟩

theorem a9946 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0248.g9946 ⟨trivial, a9945, trivial, trivial, trivial, trivial, a9943, trivial⟩

theorem a9947 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0248.g9947 ⟨a9946, a9942, a9938, trivial⟩

theorem a9948 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9948 ⟨trivial, a9947, trivial⟩

theorem a9949 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9949 ⟨trivial, trivial, trivial, trivial⟩

theorem a9950 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9950 ⟨trivial, trivial, trivial, trivial⟩

theorem a9951 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0248.g9951 ⟨trivial, trivial, trivial, trivial⟩

theorem a9952 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9952 ⟨trivial, a9951, trivial⟩

theorem a9953 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0248.g9953 ⟨trivial, a9952, trivial, a9950, trivial⟩

theorem a9954 : GoodAt (mkPar 10 4) tab10 [4, 4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0248.g9954 ⟨trivial, a9953, trivial⟩

theorem a9955 : GoodAt (mkPar 10 4) tab10 [5, 4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0248.g9955 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9956 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0248.g9956 ⟨a9955, a9954, trivial, trivial, trivial, a9949, trivial⟩

theorem a9957 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0248.g9957 ⟨a9956, a9948, a9936, trivial, a9934, trivial⟩

theorem a9958 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0248.g9958 ⟨a9957, a9926, trivial, trivial⟩

theorem a9959 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0248.g9959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9960 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0249.g9960 ⟨a9959, trivial, trivial⟩

theorem a9961 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0249.g9961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9962 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0249.g9962 ⟨a9961, trivial, trivial, trivial⟩

theorem a9963 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0249.g9963 ⟨trivial, trivial, trivial⟩

theorem a9964 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0249.g9964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9965 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0249.g9965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9964, trivial⟩

theorem a9966 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block0249.g9966 ⟨a9965, trivial, a9963, trivial, trivial, a9962, trivial⟩

theorem a9967 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0249.g9967 ⟨a9966, a9960, trivial⟩

theorem a9968 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9968 ⟨trivial, a9967, trivial⟩

theorem a9969 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0249.g9969 ⟨trivial, trivial, trivial⟩

theorem a9970 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0249.g9970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9971 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0249.g9971 ⟨a9970, trivial, a9969, trivial⟩

theorem a9972 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0249.g9972 ⟨trivial, trivial, trivial⟩

theorem a9973 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0249.g9973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9974 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0249.g9974 ⟨a9973, a9972, trivial, trivial⟩

theorem a9975 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9975 ⟨trivial, a9974, trivial⟩

theorem a9976 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9976 ⟨trivial, a9975, trivial⟩

theorem a9977 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0249.g9977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9978 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0249.g9978 ⟨a9977, trivial, trivial⟩

theorem a9979 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0249.g9979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9980 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0249.g9980 ⟨a9979, trivial, a9978, trivial⟩

theorem a9981 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9981 ⟨trivial, a9980, trivial⟩

theorem a9982 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0249.g9982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9983 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9983 ⟨trivial, a9982, trivial⟩

theorem a9984 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9984 ⟨trivial, a9983, trivial⟩

theorem a9985 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0249.g9985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9986 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9986 ⟨trivial, a9985, trivial⟩

theorem a9987 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block0249.g9987 ⟨trivial, a9986, a9984, trivial, trivial, trivial, trivial, trivial⟩

theorem a9988 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0249.g9988 ⟨a9987, a9981, a9976, trivial, trivial, a9971, trivial⟩

theorem a9989 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0249.g9989 ⟨a9988, a9968, trivial, trivial⟩

theorem a9990 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0249.g9990 ⟨trivial, trivial, trivial⟩

theorem a9991 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0249.g9991 ⟨a9990, a9989, trivial⟩

theorem a9992 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0249.g9992 ⟨trivial, trivial, trivial⟩

theorem a9993 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9993 ⟨trivial, a9992, trivial⟩

theorem a9994 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0249.g9994 ⟨trivial, a9993, trivial, trivial, trivial⟩

theorem a9995 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0249.g9995 ⟨trivial, trivial, trivial, trivial⟩

theorem a9996 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9996 ⟨trivial, a9995, trivial⟩

theorem a9997 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0249.g9997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9998 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0249.g9998 ⟨a9997, a9996, trivial⟩

theorem a9999 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0249.g9999 ⟨trivial, a9998, trivial⟩

theorem a10000 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0250.g10000 ⟨trivial, trivial, trivial, trivial⟩

theorem a10001 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10001 ⟨trivial, a10000, trivial⟩

theorem a10002 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0250.g10002 ⟨trivial, a10001, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10003 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0250.g10003 ⟨a10002, a9999, a9994, trivial, trivial⟩

theorem a10004 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0250.g10004 ⟨trivial, trivial, trivial, trivial⟩

theorem a10005 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0250.g10005 ⟨trivial, trivial, a10004, trivial⟩

theorem a10006 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0250.g10006 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10007 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0250.g10007 ⟨a10006, trivial, trivial⟩

theorem a10008 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0250.g10008 ⟨trivial, trivial, trivial, trivial⟩

theorem a10009 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0250.g10009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a10008, trivial⟩

theorem a10010 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0250.g10010 ⟨a10009, trivial, a10007, trivial⟩

theorem a10011 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10011 ⟨trivial, a10010, trivial⟩

theorem a10012 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0250.g10012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10013 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10013 ⟨trivial, a10012, trivial⟩

theorem a10014 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0250.g10014 ⟨trivial, a10013, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10015 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0250.g10015 ⟨a10014, a10011, trivial, trivial, trivial⟩

theorem a10016 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10016 ⟨trivial, a10015, trivial⟩

theorem a10017 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0250.g10017 ⟨trivial, trivial, trivial, trivial⟩

theorem a10018 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10018 ⟨trivial, a10017, trivial⟩

theorem a10019 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0250.g10019 ⟨trivial, a10018, trivial, trivial, trivial, trivial⟩

theorem a10020 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0250.g10020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10021 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10021 ⟨trivial, a10020, trivial⟩

theorem a10022 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0250.g10022 ⟨trivial, a10021, trivial, trivial, trivial, trivial⟩

theorem a10023 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10023 ⟨trivial, a10022, trivial⟩

theorem a10024 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0250.g10024 ⟨trivial, a10023, trivial, trivial, trivial, trivial, a10019, trivial⟩

theorem a10025 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0250.g10025 ⟨a10024, a10016, a10005, trivial, trivial, a10003, trivial⟩

theorem a10026 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0250.g10026 ⟨a10025, a9991, a9958, trivial⟩

theorem a10027 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0250.g10027 ⟨trivial, trivial, trivial⟩

theorem a10028 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0250.g10028 ⟨trivial, a10027, trivial, trivial⟩

theorem a10029 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0250.g10029 ⟨trivial, trivial, a10028, trivial⟩

theorem a10030 : GoodAt (mkPar 10 4) tab10 [1, 4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10030 ⟨trivial, a10029, trivial⟩

theorem a10031 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0250.g10031 ⟨a10030, a10026, trivial⟩

theorem a10032 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0250.g10032 ⟨trivial, trivial, trivial⟩

theorem a10033 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0250.g10033 ⟨trivial, trivial, a10032, trivial⟩

theorem a10034 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0250.g10034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10035 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0250.g10035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10036 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0250.g10036 ⟨a10035, a10034, trivial⟩

theorem a10037 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0250.g10037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10038 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0250.g10038 ⟨a10037, a10036, trivial⟩

theorem a10039 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0250.g10039 ⟨trivial, a10038, trivial⟩

theorem a10040 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0251.g10040 ⟨trivial, trivial, trivial⟩

theorem a10041 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0251.g10041 ⟨trivial, trivial, trivial, trivial⟩

theorem a10042 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10042 ⟨trivial, a10041, trivial⟩

theorem a10043 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0251.g10043 ⟨trivial, a10042, trivial, trivial, trivial, a10040, trivial⟩

theorem a10044 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0251.g10044 ⟨a10043, a10039, a10033, trivial, trivial⟩

theorem a10045 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0251.g10045 ⟨trivial, trivial, trivial, trivial⟩

theorem a10046 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0251.g10046 ⟨trivial, trivial, a10045, trivial⟩

theorem a10047 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0251.g10047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10048 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0251.g10048 ⟨a10047, trivial, trivial⟩

theorem a10049 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10049 ⟨trivial, a10048, trivial⟩

theorem a10050 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10050 ⟨trivial, a10049, trivial⟩

theorem a10051 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0251.g10051 ⟨trivial, a10050, trivial, trivial⟩

theorem a10052 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0251.g10052 ⟨trivial, trivial, trivial, trivial⟩

theorem a10053 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0251.g10053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10054 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0251.g10054 ⟨a10053, a10052, trivial⟩

theorem a10055 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0251.g10055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10056 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0251.g10056 ⟨a10055, a10054, trivial⟩

theorem a10057 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10057 ⟨trivial, a10056, trivial⟩

theorem a10058 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0251.g10058 ⟨trivial, trivial, trivial, trivial⟩

theorem a10059 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10059 ⟨trivial, a10058, trivial⟩

theorem a10060 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0251.g10060 ⟨trivial, a10059, trivial, trivial⟩

theorem a10061 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0251.g10061 ⟨trivial, trivial, a10060, trivial, trivial, trivial, trivial, trivial⟩

theorem a10062 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0251.g10062 ⟨a10061, a10057, a10051, trivial, trivial⟩

theorem a10063 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10063 ⟨trivial, a10062, trivial⟩

theorem a10064 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0251.g10064 ⟨trivial, trivial, trivial⟩

theorem a10065 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10065 ⟨trivial, a10064, trivial⟩

theorem a10066 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0251.g10066 ⟨trivial, a10065, trivial, trivial, trivial, trivial⟩

theorem a10067 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 4, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0251.g10067 ⟨trivial, trivial, trivial, trivial⟩

theorem a10068 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 4, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10068 ⟨trivial, a10067, trivial⟩

theorem a10069 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0251.g10069 ⟨trivial, a10068, trivial, trivial, trivial, trivial⟩

theorem a10070 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0251.g10070 ⟨trivial, a10069, trivial⟩

theorem a10071 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0251.g10071 ⟨trivial, a10070, trivial, trivial, trivial, trivial, trivial, a10066, trivial⟩

theorem a10072 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0251.g10072 ⟨a10071, a10063, a10046, trivial, a10044, trivial⟩

theorem a10073 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 1 Block0251.g10073 ⟨trivial, trivial⟩

theorem a10074 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0251.g10074 ⟨a10073, trivial⟩

theorem a10075 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0251.g10075 ⟨trivial, trivial, trivial, trivial⟩

theorem a10076 : GoodAt (mkPar 10 4) tab10 [3, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0251.g10076 ⟨a10075, a10074, trivial⟩

theorem a10077 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0251.g10077 ⟨trivial, trivial, trivial⟩

theorem a10078 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0251.g10078 ⟨trivial, trivial, a10077, trivial⟩

theorem a10079 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0251.g10079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
