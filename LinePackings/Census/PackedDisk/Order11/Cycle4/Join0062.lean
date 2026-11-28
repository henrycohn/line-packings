module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0248
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0249
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0250
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0251
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0061

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a9920 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0248.g9920 ⟨trivial, trivial, a9919, trivial⟩

theorem a9921 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0248.g9921 ⟨trivial, trivial, a9920, trivial⟩

theorem a9922 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9922 ⟨trivial, trivial, trivial, trivial⟩

theorem a9923 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0248.g9923 ⟨trivial, trivial, a9922, trivial⟩

theorem a9924 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9924 ⟨trivial, a9923, trivial⟩

theorem a9925 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0248.g9925 ⟨trivial, a9924, a9921, a9918, trivial⟩

theorem a9926 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9926 ⟨trivial, trivial, trivial, trivial⟩

theorem a9927 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0248.g9927 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9928 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9928 ⟨trivial, a9927, trivial⟩

theorem a9929 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9929 ⟨trivial, a9928, trivial⟩

theorem a9930 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9930 ⟨trivial, a9929, trivial⟩

theorem a9931 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9931 ⟨trivial, trivial, trivial, trivial⟩

theorem a9932 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 55 Block0248.g9932 ⟨trivial, trivial, a9931, trivial, trivial, trivial, trivial⟩

theorem a9933 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0248.g9933 ⟨a9932, a9930, a9926, trivial, trivial⟩

theorem a9934 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9934 ⟨trivial, trivial, trivial, trivial⟩

theorem a9935 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9935 ⟨trivial, a9934, trivial⟩

theorem a9936 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0248.g9936 ⟨trivial, a9935, trivial, trivial⟩

theorem a9937 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0248.g9937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9938 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9938 ⟨trivial, trivial, trivial, trivial⟩

theorem a9939 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0248.g9939 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9940 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0248.g9940 ⟨a9939, trivial⟩

theorem a9941 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 38 Block0248.g9941 ⟨trivial, a9940, a9938, trivial, trivial, a9937, trivial⟩

theorem a9942 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0248.g9942 ⟨a9941, a9936, a9933, trivial⟩

theorem a9943 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0248.g9943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9944 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9944 ⟨trivial, a9943, trivial⟩

theorem a9945 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0248.g9945 ⟨a9944, trivial⟩

theorem a9946 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0248.g9946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9947 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0248.g9947 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9948 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9948 ⟨trivial, a9947, trivial⟩

theorem a9949 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0248.g9949 ⟨trivial, a9948, a9946, trivial⟩

theorem a9950 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0248.g9950 ⟨a9949, a9945, a9942, trivial⟩

theorem a9951 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0248.g9951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9952 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0248.g9952 ⟨trivial, trivial, trivial, trivial⟩

theorem a9953 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0248.g9953 ⟨trivial, trivial, a9952, a9951, trivial⟩

theorem a9954 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0248.g9954 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9955 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0248.g9955 ⟨a9954, trivial, trivial, trivial⟩

theorem a9956 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0248.g9956 ⟨trivial, trivial, a9955, trivial⟩

theorem a9957 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0248.g9957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9958 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0248.g9958 ⟨a9957, trivial, trivial⟩

theorem a9959 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0248.g9959 ⟨trivial, a9958, trivial⟩

theorem a9960 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0249.g9960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9961 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0249.g9961 ⟨a9960, a9959, a9956, trivial⟩

theorem a9962 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0249.g9962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9963 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0249.g9963 ⟨a9962, trivial, trivial, trivial, trivial, trivial⟩

theorem a9964 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0249.g9964 ⟨trivial, trivial, trivial, trivial⟩

theorem a9965 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0249.g9965 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9966 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0249.g9966 ⟨trivial, trivial, trivial, trivial, trivial, a9965, trivial⟩

theorem a9967 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0249.g9967 ⟨a9966, a9964, a9963, trivial⟩

theorem a9968 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9968 ⟨trivial, a9967, trivial⟩

theorem a9969 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0249.g9969 ⟨trivial, trivial, trivial, trivial⟩

theorem a9970 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0249.g9970 ⟨a9969, a9968, trivial⟩

theorem a9971 : GoodAt (mkPar 11 4) tab11 [2, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0249.g9971 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9972 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0249.g9972 ⟨trivial, trivial, trivial, trivial⟩

theorem a9973 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0249.g9973 ⟨trivial, trivial, a9972, trivial, trivial⟩

theorem a9974 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0249.g9974 ⟨trivial, trivial, trivial, trivial⟩

theorem a9975 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0249.g9975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9976 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9976 ⟨trivial, a9975, trivial⟩

theorem a9977 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0249.g9977 ⟨trivial, a9976, a9974, trivial⟩

theorem a9978 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0249.g9978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9979 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0249.g9979 ⟨trivial, trivial, trivial, a9978, trivial⟩

theorem a9980 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9980 ⟨trivial, a9979, trivial⟩

theorem a9981 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0249.g9981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9982 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 3 Block0249.g9982 ⟨a9981, a9980, a9977, a9973, a9971, trivial, trivial, trivial⟩

theorem a9983 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0249.g9983 ⟨a9982, a9970, a9961, a9953, trivial, trivial⟩

theorem a9984 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0249.g9984 ⟨trivial, trivial, trivial, trivial⟩

theorem a9985 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9985 ⟨trivial, a9984, trivial⟩

theorem a9986 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0249.g9986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9987 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0249.g9987 ⟨a9986, a9985, trivial, trivial⟩

theorem a9988 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0249.g9988 ⟨trivial, trivial, a9987, trivial⟩

theorem a9989 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0249.g9989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9990 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0249.g9990 ⟨a9989, trivial, trivial, trivial⟩

theorem a9991 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9991 ⟨trivial, a9990, trivial⟩

theorem a9992 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0249.g9992 ⟨trivial, a9991, a9988, trivial, trivial⟩

theorem a9993 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0249.g9993 ⟨trivial, trivial, trivial, trivial⟩

theorem a9994 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0249.g9994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9995 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0249.g9995 ⟨a9994, trivial, trivial, trivial⟩

theorem a9996 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0249.g9996 ⟨trivial, a9995, trivial⟩

theorem a9997 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0249.g9997 ⟨trivial, a9996, a9993, trivial⟩

theorem a9998 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0249.g9998 ⟨trivial, trivial, trivial, trivial⟩

theorem a9999 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0249.g9999 ⟨trivial, trivial, a9998, trivial, trivial, trivial, trivial, trivial⟩

theorem a10000 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0250.g10000 ⟨a9999, a9997, trivial, trivial, trivial⟩

theorem a10001 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0250.g10001 ⟨trivial, trivial, trivial, trivial⟩

theorem a10002 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0250.g10002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10003 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0250.g10003 ⟨a10002, trivial, trivial, trivial, trivial⟩

theorem a10004 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10004 ⟨trivial, a10003, trivial⟩

theorem a10005 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0250.g10005 ⟨trivial, a10004, a10001, trivial⟩

theorem a10006 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0250.g10006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10007 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0250.g10007 ⟨trivial, trivial, trivial, trivial⟩

theorem a10008 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0250.g10008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10009 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0250.g10009 ⟨a10008, a10007, a10006, trivial⟩

theorem a10010 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10010 ⟨trivial, a10009, trivial⟩

theorem a10011 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0250.g10011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10012 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0250.g10012 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10013 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10013 ⟨trivial, a10012, trivial⟩

theorem a10014 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0250.g10014 ⟨trivial, a10013, trivial, trivial⟩

theorem a10015 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0250.g10015 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10016 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10016 ⟨trivial, a10015, trivial⟩

theorem a10017 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0250.g10017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10018 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0250.g10018 ⟨a10017, a10016, a10014, trivial, trivial, trivial, a10011, trivial⟩

theorem a10019 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0250.g10019 ⟨a10018, a10010, a10005, trivial, trivial, trivial⟩

theorem a10020 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0250.g10020 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10021 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10021 ⟨trivial, a10020, trivial⟩

theorem a10022 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0250.g10022 ⟨a10021, a10019, trivial⟩

theorem a10023 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0250.g10023 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10024 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0250.g10024 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10025 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10025 ⟨trivial, a10024, trivial⟩

theorem a10026 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0250.g10026 ⟨trivial, a10025, a10023, trivial⟩

theorem a10027 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0250.g10027 ⟨a10026, a10022, a10000, trivial⟩

theorem a10028 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0250.g10028 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10029 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0250.g10029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10030 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0250.g10030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10031 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0250.g10031 ⟨a10030, a10029, a10028, trivial, trivial, trivial⟩

theorem a10032 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0250.g10032 ⟨trivial, trivial, trivial, trivial⟩

theorem a10033 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0250.g10033 ⟨trivial, trivial, a10032, trivial, trivial⟩

theorem a10034 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0250.g10034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10035 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 4, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0250.g10035 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10036 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 4, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10036 ⟨trivial, a10035, trivial⟩

theorem a10037 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0250.g10037 ⟨trivial, a10036, trivial, trivial, trivial, trivial, trivial⟩

theorem a10038 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0250.g10038 ⟨trivial, a10037, trivial⟩

theorem a10039 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0250.g10039 ⟨trivial, a10038, a10034, trivial⟩

theorem a10040 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10040 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10041 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0251.g10041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10042 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0251.g10042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10043 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10043 ⟨trivial, a10042, trivial⟩

theorem a10044 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0251.g10044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10045 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 3 Block0251.g10045 ⟨a10044, a10043, a10041, a10040, trivial, trivial, trivial⟩

theorem a10046 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10046 ⟨trivial, a10045, trivial⟩

theorem a10047 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10047 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10048 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0251.g10048 ⟨trivial, trivial, trivial⟩

theorem a10049 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0251.g10049 ⟨trivial, a10048, trivial, trivial, trivial, trivial, trivial, a10047, trivial⟩

theorem a10050 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0251.g10050 ⟨a10049, a10046, a10039, a10033, trivial, trivial, a10031, trivial⟩

theorem a10051 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0251.g10051 ⟨a10050, a10027, a9992, a9983, trivial⟩

theorem a10052 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10052 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10053 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10054 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10054 ⟨trivial, a10053, trivial⟩

theorem a10055 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0251.g10055 ⟨trivial, a10054, trivial, trivial⟩

theorem a10056 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0251.g10056 ⟨trivial, a10055, trivial, a10052, trivial⟩

theorem a10057 : GoodAt (mkPar 11 4) tab11 [1, 4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10057 ⟨trivial, a10056, trivial⟩

theorem a10058 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0251.g10058 ⟨a10057, a10051, trivial⟩

theorem a10059 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10059 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10060 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0251.g10060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10061 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0251.g10061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10062 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10062 ⟨trivial, a10061, trivial⟩

theorem a10063 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0251.g10063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10064 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0251.g10064 ⟨a10063, a10062, a10060, a10059, trivial, trivial⟩

theorem a10065 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10065 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10066 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0251.g10066 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10067 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10067 ⟨trivial, a10066, trivial⟩

theorem a10068 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0251.g10068 ⟨trivial, a10067, trivial, a10065, trivial⟩

theorem a10069 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0251.g10069 ⟨trivial, trivial, a10068, trivial, trivial⟩

theorem a10070 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0251.g10070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10071 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0251.g10071 ⟨a10070, a10069, trivial, a10064, trivial⟩

theorem a10072 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0251.g10072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10073 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0251.g10073 ⟨trivial, trivial, a10072, trivial⟩

theorem a10074 : GoodAt (mkPar 11 4) tab11 [4, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0251.g10074 ⟨trivial, trivial, a10073, trivial, trivial⟩

theorem a10075 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0251.g10075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10076 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0251.g10076 ⟨trivial, a10075, trivial⟩

theorem a10077 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0251.g10077 ⟨trivial, a10076, trivial, trivial, trivial⟩

theorem a10078 : GoodAt (mkPar 11 4) tab11 [5, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0251.g10078 ⟨trivial, trivial, a10077, trivial⟩

theorem a10079 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 6, 5, 0, 3, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0251.g10079 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
