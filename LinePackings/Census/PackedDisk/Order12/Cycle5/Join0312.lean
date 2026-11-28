module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1248
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1249
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1250
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1251
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0311

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a49920 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1248.g49920 ⟨trivial, trivial, trivial⟩

theorem a49921 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1248.g49921 ⟨trivial, a49920, trivial, trivial⟩

theorem a49922 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1248.g49922 ⟨a49921, trivial⟩

theorem a49923 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1248.g49923 ⟨trivial, a49922, trivial, trivial, trivial, trivial, trivial⟩

theorem a49924 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1248.g49924 ⟨a49923, a49919, trivial, trivial, a49915, trivial⟩

theorem a49925 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1248.g49925 ⟨a49924, trivial, trivial⟩

theorem a49926 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1248.g49926 ⟨a49925, a49914, trivial⟩

theorem a49927 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1248.g49927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49928 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1248.g49928 ⟨a49927, trivial, trivial, trivial, trivial, trivial⟩

theorem a49929 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1248.g49929 ⟨a49928, trivial, trivial⟩

theorem a49930 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1248.g49930 ⟨trivial, trivial, trivial, trivial⟩

theorem a49931 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1248.g49931 ⟨trivial, trivial, trivial⟩

theorem a49932 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49932 ⟨trivial, a49931, trivial⟩

theorem a49933 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1248.g49933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49934 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1248.g49934 ⟨a49933, a49932, trivial, trivial, a49930, trivial⟩

theorem a49935 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1248.g49935 ⟨a49934, a49929, trivial⟩

theorem a49936 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1248.g49936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49937 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1248.g49937 ⟨a49936, trivial, trivial, trivial, trivial, trivial⟩

theorem a49938 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1248.g49938 ⟨a49937, trivial, trivial⟩

theorem a49939 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1248.g49939 ⟨trivial, trivial, trivial, trivial⟩

theorem a49940 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1248.g49940 ⟨trivial, trivial, trivial⟩

theorem a49941 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49941 ⟨trivial, a49940, trivial⟩

theorem a49942 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1248.g49942 ⟨trivial, a49941, trivial, trivial, a49939, trivial⟩

theorem a49943 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1248.g49943 ⟨a49942, a49938, trivial⟩

theorem a49944 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49944 ⟨trivial, a49943, trivial⟩

theorem a49945 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1248.g49945 ⟨trivial, trivial, trivial⟩

theorem a49946 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1248.g49946 ⟨trivial, a49945, trivial, trivial⟩

theorem a49947 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1248.g49947 ⟨trivial, trivial, trivial⟩

theorem a49948 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49948 ⟨trivial, a49947, trivial⟩

theorem a49949 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1248.g49949 ⟨trivial, a49948, trivial, trivial⟩

theorem a49950 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49950 ⟨trivial, a49949, trivial⟩

theorem a49951 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49951 ⟨trivial, a49950, trivial⟩

theorem a49952 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49952 ⟨trivial, a49951, trivial⟩

theorem a49953 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1248.g49953 ⟨trivial, trivial, trivial⟩

theorem a49954 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1248.g49954 ⟨trivial, trivial, a49953, trivial⟩

theorem a49955 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49955 ⟨trivial, a49954, trivial⟩

theorem a49956 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1248.g49956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49957 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1248.g49957 ⟨trivial, a49956, trivial⟩

theorem a49958 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1248.g49958 ⟨trivial, a49957, trivial, trivial⟩

theorem a49959 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1248.g49959 ⟨a49958, trivial⟩

theorem a49960 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49960 ⟨trivial, a49959, trivial⟩

theorem a49961 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1249.g49961 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49962 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49962 ⟨trivial, a49961, trivial⟩

theorem a49963 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1249.g49963 ⟨trivial, a49962, a49960, trivial, trivial, trivial, trivial, trivial⟩

theorem a49964 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1249.g49964 ⟨a49963, a49955, a49952, trivial, trivial, a49946, trivial⟩

theorem a49965 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1249.g49965 ⟨a49964, a49944, trivial, trivial, a49935, trivial⟩

theorem a49966 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1249.g49966 ⟨a49965, a49926, trivial⟩

theorem a49967 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1249.g49967 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49968 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1249.g49968 ⟨a49967, trivial, trivial⟩

theorem a49969 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1249.g49969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49970 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1249.g49970 ⟨a49969, trivial, trivial, trivial, trivial, trivial⟩

theorem a49971 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1249.g49971 ⟨a49970, trivial, trivial⟩

theorem a49972 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1249.g49972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49973 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1249.g49973 ⟨a49972, trivial, trivial, trivial, trivial, trivial⟩

theorem a49974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1249.g49974 ⟨a49973, a49971, trivial⟩

theorem a49975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49975 ⟨trivial, a49974, trivial⟩

theorem a49976 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1249.g49976 ⟨trivial, trivial, trivial, trivial⟩

theorem a49977 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49977 ⟨trivial, a49976, trivial⟩

theorem a49978 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1249.g49978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49979 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1249.g49979 ⟨a49978, a49977, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1249.g49980 ⟨a49979, a49975, a49968, trivial⟩

theorem a49981 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1249.g49981 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49982 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1249.g49982 ⟨a49981, trivial, trivial⟩

theorem a49983 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1249.g49983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49984 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1249.g49984 ⟨a49983, trivial, trivial, trivial, trivial, trivial⟩

theorem a49985 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1249.g49985 ⟨a49984, trivial, trivial⟩

theorem a49986 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1249.g49986 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49987 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1249.g49987 ⟨a49986, a49985, trivial⟩

theorem a49988 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49988 ⟨trivial, a49987, trivial⟩

theorem a49989 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1249.g49989 ⟨trivial, trivial, trivial, trivial⟩

theorem a49990 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49990 ⟨trivial, a49989, trivial⟩

theorem a49991 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1249.g49991 ⟨trivial, a49990, trivial, trivial, trivial, trivial, trivial⟩

theorem a49992 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1249.g49992 ⟨a49991, a49988, a49982, trivial⟩

theorem a49993 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49993 ⟨trivial, a49992, trivial⟩

theorem a49994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1249.g49994 ⟨trivial, trivial, trivial, trivial⟩

theorem a49995 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49995 ⟨trivial, a49994, trivial⟩

theorem a49996 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1249.g49996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49997 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1249.g49997 ⟨a49996, a49995, trivial, trivial, trivial⟩

theorem a49998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1249.g49998 ⟨trivial, trivial, trivial⟩

theorem a49999 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1249.g49999 ⟨trivial, a49998, trivial⟩

theorem a50000 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1250.g50000 ⟨trivial, a49999, trivial, trivial⟩

theorem a50001 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50001 ⟨trivial, a50000, trivial⟩

theorem a50002 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50002 ⟨trivial, a50001, trivial⟩

theorem a50003 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1250.g50003 ⟨trivial, trivial, trivial, trivial⟩

theorem a50004 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50004 ⟨trivial, a50003, trivial⟩

theorem a50005 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1250.g50005 ⟨trivial, a50004, trivial, trivial, trivial⟩

theorem a50006 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50006 ⟨trivial, a50005, trivial⟩

theorem a50007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1250.g50007 ⟨trivial, trivial, trivial, trivial⟩

theorem a50008 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1250.g50008 ⟨a50007, trivial⟩

theorem a50009 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50009 ⟨trivial, a50008, trivial⟩

theorem a50010 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50010 ⟨trivial, a50009, trivial⟩

theorem a50011 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 239 Block1250.g50011 ⟨trivial, trivial, trivial, a50010, trivial, trivial, trivial, trivial, trivial⟩

theorem a50012 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1250.g50012 ⟨a50011, a50006, a50002, trivial, trivial, trivial, a49997, trivial⟩

theorem a50013 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1250.g50013 ⟨a50012, a49993, trivial, trivial, a49980, trivial⟩

theorem a50014 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1250.g50014 ⟨a50013, a49966, trivial⟩

theorem a50015 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1250.g50015 ⟨trivial, trivial, trivial⟩

theorem a50016 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1250.g50016 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50017 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1250.g50017 ⟨a50016, a50015, trivial⟩

theorem a50018 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50018 ⟨trivial, a50017, trivial⟩

theorem a50019 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1250.g50019 ⟨a50018, a50014, trivial⟩

theorem a50020 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1250.g50020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1250.g50021 ⟨a50020, trivial, trivial⟩

theorem a50022 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1250.g50022 ⟨a50021, trivial, trivial⟩

theorem a50023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1250.g50023 ⟨trivial, trivial, trivial⟩

theorem a50024 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1250.g50024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50025 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1250.g50025 ⟨trivial, trivial, trivial⟩

theorem a50026 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50026 ⟨trivial, a50025, trivial⟩

theorem a50027 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50027 ⟨trivial, a50026, trivial⟩

theorem a50028 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1250.g50028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50029 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1250.g50029 ⟨a50028, a50027, a50024, trivial, trivial, a50023, trivial⟩

theorem a50030 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1250.g50030 ⟨a50029, a50022, trivial⟩

theorem a50031 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1250.g50031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50032 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1250.g50032 ⟨a50031, trivial, trivial, trivial⟩

theorem a50033 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1250.g50033 ⟨a50032, trivial, trivial⟩

theorem a50034 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1250.g50034 ⟨trivial, trivial, trivial⟩

theorem a50035 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1250.g50035 ⟨trivial, trivial, a50034, trivial⟩

theorem a50036 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1250.g50036 ⟨trivial, trivial, trivial, trivial⟩

theorem a50037 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1250.g50037 ⟨trivial, trivial, trivial⟩

theorem a50038 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1250.g50038 ⟨trivial, a50037, trivial⟩

theorem a50039 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1250.g50039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50040 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1251.g50040 ⟨a50039, a50038, a50036, trivial, trivial, a50035, trivial⟩

theorem a50041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1251.g50041 ⟨a50040, a50033, trivial⟩

theorem a50042 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1251.g50042 ⟨trivial, a50041, trivial⟩

theorem a50043 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1251.g50043 ⟨trivial, trivial, trivial⟩

theorem a50044 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1251.g50044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1251.g50045 ⟨a50044, a50043, trivial, trivial⟩

theorem a50046 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1251.g50046 ⟨trivial, trivial, trivial, trivial⟩

theorem a50047 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1251.g50047 ⟨trivial, a50046, trivial⟩

theorem a50048 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1251.g50048 ⟨trivial, a50047, trivial, trivial, trivial⟩

theorem a50049 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1251.g50049 ⟨trivial, trivial, trivial⟩

theorem a50050 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1251.g50050 ⟨trivial, a50049, trivial⟩

theorem a50051 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1251.g50051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50052 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1251.g50052 ⟨a50051, a50050, trivial, trivial⟩

theorem a50053 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1251.g50053 ⟨trivial, a50052, trivial⟩

theorem a50054 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1251.g50054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50055 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1251.g50055 ⟨trivial, a50054, trivial⟩

theorem a50056 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1251.g50056 ⟨trivial, a50055, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50057 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1251.g50057 ⟨a50056, a50053, trivial, a50048, trivial, trivial, a50045, trivial⟩

theorem a50058 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1251.g50058 ⟨a50057, a50042, a50030, trivial⟩

theorem a50059 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1251.g50059 ⟨trivial, trivial, trivial⟩

theorem a50060 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1251.g50060 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50061 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1251.g50061 ⟨a50060, a50059, trivial⟩

theorem a50062 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1251.g50062 ⟨trivial, trivial, a50061, trivial⟩

theorem a50063 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1251.g50063 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50064 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1251.g50064 ⟨a50063, trivial, trivial⟩

theorem a50065 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1251.g50065 ⟨a50064, trivial⟩

theorem a50066 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1251.g50066 ⟨trivial, trivial, trivial⟩

theorem a50067 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1251.g50067 ⟨trivial, a50066, trivial⟩

theorem a50068 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1251.g50068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1251.g50069 ⟨a50068, a50067, trivial, trivial⟩

theorem a50070 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1251.g50070 ⟨a50069, a50065, trivial⟩

theorem a50071 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1251.g50071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50072 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1251.g50072 ⟨a50071, trivial, trivial, trivial⟩

theorem a50073 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1251.g50073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50074 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1251.g50074 ⟨a50073, trivial, trivial, trivial, trivial, trivial⟩

theorem a50075 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1251.g50075 ⟨a50074, a50072, trivial⟩

theorem a50076 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1251.g50076 ⟨trivial, trivial, trivial, trivial⟩

theorem a50077 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1251.g50077 ⟨trivial, trivial, trivial⟩

theorem a50078 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1251.g50078 ⟨trivial, a50077, trivial⟩

theorem a50079 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1251.g50079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
