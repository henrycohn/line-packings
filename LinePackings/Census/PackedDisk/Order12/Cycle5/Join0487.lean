module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1948
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1949
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1950
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1951
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0486

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a77920 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1948.g77920 ⟨a77919, a77918, a77916, trivial, trivial, a77915, trivial⟩

theorem a77921 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1948.g77921 ⟨a77920, a77914, trivial⟩

theorem a77922 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1948.g77922 ⟨trivial, trivial, trivial, trivial⟩

theorem a77923 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1948.g77923 ⟨a77922, trivial, a77921, trivial⟩

theorem a77924 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1948.g77924 ⟨trivial, trivial, trivial⟩

theorem a77925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1948.g77925 ⟨a77924, trivial⟩

theorem a77926 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1948.g77926 ⟨trivial, trivial, a77925, trivial⟩

theorem a77927 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1948.g77927 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77928 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1948.g77928 ⟨trivial, trivial, a77927, trivial⟩

theorem a77929 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1948.g77929 ⟨a77928, trivial⟩

theorem a77930 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1948.g77930 ⟨trivial, a77929, trivial, trivial, trivial⟩

theorem a77931 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1948.g77931 ⟨a77930, a77926, trivial⟩

theorem a77932 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1948.g77932 ⟨a77931, trivial⟩

theorem a77933 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1948.g77933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77934 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1948.g77934 ⟨a77933, trivial, trivial⟩

theorem a77935 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1948.g77935 ⟨a77934, a77932, trivial⟩

theorem a77936 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1948.g77936 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77937 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1948.g77937 ⟨a77936, trivial, trivial⟩

theorem a77938 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1948.g77938 ⟨trivial, a77937, trivial⟩

theorem a77939 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1948.g77939 ⟨trivial, trivial, trivial⟩

theorem a77940 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1948.g77940 ⟨trivial, a77939, trivial⟩

theorem a77941 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1948.g77941 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77942 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1948.g77942 ⟨trivial, trivial, trivial⟩

theorem a77943 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1948.g77943 ⟨trivial, a77942, trivial, trivial⟩

theorem a77944 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1948.g77944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77945 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block1948.g77945 ⟨a77944, trivial, a77943, a77941, trivial, trivial, trivial, trivial⟩

theorem a77946 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1948.g77946 ⟨a77945, a77940, trivial, trivial, a77938, trivial⟩

theorem a77947 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1948.g77947 ⟨a77946, a77935, trivial⟩

theorem a77948 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1948.g77948 ⟨trivial, trivial, trivial⟩

theorem a77949 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1948.g77949 ⟨trivial, a77948, trivial⟩

theorem a77950 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1948.g77950 ⟨trivial, a77949, trivial⟩

theorem a77951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1948.g77951 ⟨trivial, a77950, trivial⟩

theorem a77952 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1948.g77952 ⟨a77951, trivial⟩

theorem a77953 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1948.g77953 ⟨a77952, trivial, trivial⟩

theorem a77954 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1948.g77954 ⟨trivial, a77953, trivial⟩

theorem a77955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1948.g77955 ⟨trivial, trivial, trivial, trivial⟩

theorem a77956 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1948.g77956 ⟨a77955, a77954, trivial⟩

theorem a77957 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1948.g77957 ⟨trivial, trivial, trivial, trivial⟩

theorem a77958 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1948.g77958 ⟨trivial, trivial, a77957, trivial⟩

theorem a77959 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1948.g77959 ⟨trivial, trivial, trivial, trivial⟩

theorem a77960 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1949.g77960 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77961 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1949.g77961 ⟨trivial, a77960, trivial⟩

theorem a77962 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1949.g77962 ⟨trivial, a77961, trivial, trivial, trivial⟩

theorem a77963 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1949.g77963 ⟨a77962, trivial⟩

theorem a77964 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1949.g77964 ⟨trivial, a77963, trivial⟩

theorem a77965 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1949.g77965 ⟨trivial, a77964, trivial, trivial, trivial, a77959, trivial⟩

theorem a77966 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1949.g77966 ⟨a77965, a77958, trivial, trivial⟩

theorem a77967 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1949.g77967 ⟨a77966, a77956, trivial⟩

theorem a77968 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1949.g77968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77969 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1949.g77969 ⟨a77968, trivial, trivial, trivial, trivial⟩

theorem a77970 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1949.g77970 ⟨a77969, a77967, trivial⟩

theorem a77971 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1949.g77971 ⟨trivial, trivial, trivial⟩

theorem a77972 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1949.g77972 ⟨trivial, trivial, a77971, trivial⟩

theorem a77973 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1949.g77973 ⟨trivial, trivial, trivial, trivial⟩

theorem a77974 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1949.g77974 ⟨trivial, trivial, trivial, a77973, trivial⟩

theorem a77975 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1949.g77975 ⟨trivial, trivial, trivial⟩

theorem a77976 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1949.g77976 ⟨trivial, a77975, trivial⟩

theorem a77977 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1949.g77977 ⟨trivial, a77976, trivial⟩

theorem a77978 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1949.g77978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77979 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 94 Block1949.g77979 ⟨a77978, trivial, a77977, trivial, trivial, trivial, trivial, a77974, trivial⟩

theorem a77980 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1949.g77980 ⟨a77979, trivial, trivial, trivial, a77972, trivial⟩

theorem a77981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1949.g77981 ⟨a77980, a77970, trivial⟩

theorem a77982 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1949.g77982 ⟨trivial, a77981, trivial⟩

theorem a77983 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1949.g77983 ⟨trivial, trivial, trivial, trivial⟩

theorem a77984 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1949.g77984 ⟨trivial, a77983, trivial, trivial⟩

theorem a77985 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1949.g77985 ⟨a77984, trivial, trivial⟩

theorem a77986 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1949.g77986 ⟨trivial, a77985, trivial⟩

theorem a77987 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1949.g77987 ⟨trivial, trivial, trivial⟩

theorem a77988 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1949.g77988 ⟨trivial, a77987, trivial⟩

theorem a77989 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1949.g77989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77990 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1949.g77990 ⟨a77989, a77988, a77986, trivial⟩

theorem a77991 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1949.g77991 ⟨trivial, trivial, trivial, trivial⟩

theorem a77992 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1949.g77992 ⟨trivial, trivial, trivial, trivial⟩

theorem a77993 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 25 Block1949.g77993 ⟨trivial, trivial, a77992, a77991, trivial, trivial⟩

theorem a77994 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1949.g77994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77995 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1949.g77995 ⟨a77994, trivial, trivial⟩

theorem a77996 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1949.g77996 ⟨trivial, a77995, trivial⟩

theorem a77997 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1949.g77997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77998 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1949.g77998 ⟨a77997, a77996, trivial⟩

theorem a77999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1949.g77999 ⟨trivial, trivial, trivial⟩

theorem a78000 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1950.g78000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78001 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1950.g78001 ⟨a78000, a77999, trivial⟩

theorem a78002 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78002 ⟨trivial, a78001, trivial⟩

theorem a78003 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1950.g78003 ⟨trivial, trivial, trivial⟩

theorem a78004 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78004 ⟨trivial, a78003, trivial⟩

theorem a78005 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1950.g78005 ⟨trivial, a78004, trivial, trivial, trivial, trivial⟩

theorem a78006 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1950.g78006 ⟨a78005, a78002, trivial⟩

theorem a78007 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78007 ⟨trivial, a78006, trivial⟩

theorem a78008 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1950.g78008 ⟨trivial, a78007, a77998, trivial⟩

theorem a78009 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1950.g78009 ⟨trivial, trivial, trivial⟩

theorem a78010 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78010 ⟨trivial, a78009, trivial⟩

theorem a78011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1950.g78011 ⟨trivial, trivial, trivial, trivial⟩

theorem a78012 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1950.g78012 ⟨a78011, a78010, trivial⟩

theorem a78013 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78013 ⟨trivial, a78012, trivial⟩

theorem a78014 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1950.g78014 ⟨trivial, trivial, trivial⟩

theorem a78015 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78015 ⟨trivial, a78014, trivial⟩

theorem a78016 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1950.g78016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78017 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1950.g78017 ⟨a78016, a78015, a78013, trivial⟩

theorem a78018 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78018 ⟨trivial, a78017, trivial⟩

theorem a78019 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1950.g78019 ⟨trivial, trivial, trivial, trivial⟩

theorem a78020 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1950.g78020 ⟨trivial, trivial, trivial, a78019, trivial⟩

theorem a78021 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1950.g78021 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78022 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1950.g78022 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78023 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1950.g78023 ⟨trivial, trivial, trivial, trivial⟩

theorem a78024 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78024 ⟨trivial, a78023, trivial⟩

theorem a78025 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1950.g78025 ⟨trivial, a78024, trivial, trivial⟩

theorem a78026 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1950.g78026 ⟨trivial, trivial, trivial, trivial⟩

theorem a78027 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1950.g78027 ⟨trivial, trivial, trivial, a78026, trivial⟩

theorem a78028 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78028 ⟨trivial, a78027, trivial⟩

theorem a78029 : GoodAt (mkPar 12 5) tab12 [9, 6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1950.g78029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78030 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 78 Block1950.g78030 ⟨a78029, a78028, a78025, trivial, a78022, a78021, trivial, trivial, trivial, a78020, trivial⟩

theorem a78031 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block1950.g78031 ⟨a78030, a78018, a78008, a77993, trivial, trivial, a77990, trivial⟩

theorem a78032 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1950.g78032 ⟨a78031, a77982, a77947, trivial⟩

theorem a78033 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1950.g78033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78034 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1950.g78034 ⟨a78033, trivial, trivial, trivial⟩

theorem a78035 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1950.g78035 ⟨trivial, a78034, trivial⟩

theorem a78036 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1950.g78036 ⟨a78035, a78032, trivial⟩

theorem a78037 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1950.g78037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78038 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1950.g78038 ⟨a78037, trivial, trivial⟩

theorem a78039 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1950.g78039 ⟨trivial, trivial, trivial⟩

theorem a78040 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1951.g78040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1951.g78041 ⟨a78040, trivial, trivial⟩

theorem a78042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78042 ⟨trivial, a78041, trivial⟩

theorem a78043 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78043 ⟨trivial, a78042, trivial⟩

theorem a78044 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78044 ⟨trivial, a78043, trivial⟩

theorem a78045 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78045 ⟨trivial, a78044, trivial⟩

theorem a78046 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1951.g78046 ⟨trivial, a78045, trivial, a78039, trivial⟩

theorem a78047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1951.g78047 ⟨trivial, trivial, trivial, trivial⟩

theorem a78048 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1951.g78048 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78049 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1951.g78049 ⟨a78048, a78047, trivial⟩

theorem a78050 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78050 ⟨trivial, a78049, trivial⟩

theorem a78051 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78051 ⟨trivial, a78050, trivial⟩

theorem a78052 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1951.g78052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78053 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1951.g78053 ⟨a78052, a78051, trivial⟩

theorem a78054 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78054 ⟨trivial, a78053, trivial⟩

theorem a78055 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1951.g78055 ⟨trivial, trivial, trivial, trivial⟩

theorem a78056 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1951.g78056 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78057 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1951.g78057 ⟨trivial, trivial, trivial, trivial⟩

theorem a78058 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78058 ⟨trivial, a78057, trivial⟩

theorem a78059 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block1951.g78059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78060 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block1951.g78060 ⟨a78059, a78058, trivial, a78056, trivial, trivial, trivial, trivial, a78055, trivial⟩

theorem a78061 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1951.g78061 ⟨a78060, a78054, a78046, a78038, trivial⟩

theorem a78062 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1951.g78062 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78063 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1951.g78063 ⟨trivial, trivial, trivial, trivial⟩

theorem a78064 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1951.g78064 ⟨trivial, trivial, trivial, trivial⟩

theorem a78065 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1951.g78065 ⟨trivial, trivial, trivial, trivial⟩

theorem a78066 : GoodAt (mkPar 12 5) tab12 [3, 4, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78066 ⟨trivial, a78065, trivial⟩

theorem a78067 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 17 Block1951.g78067 ⟨trivial, a78066, a78064, a78063, trivial, trivial⟩

theorem a78068 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1951.g78068 ⟨trivial, trivial, trivial⟩

theorem a78069 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78069 ⟨trivial, a78068, trivial⟩

theorem a78070 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1951.g78070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78071 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1951.g78071 ⟨a78070, a78069, trivial, trivial⟩

theorem a78072 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1951.g78072 ⟨trivial, trivial, a78071, trivial⟩

theorem a78073 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1951.g78073 ⟨trivial, trivial, trivial⟩

theorem a78074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1951.g78074 ⟨a78073, trivial⟩

theorem a78075 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1951.g78075 ⟨trivial, a78074, trivial⟩

theorem a78076 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1951.g78076 ⟨trivial, trivial, trivial⟩

theorem a78077 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1951.g78077 ⟨trivial, a78076, trivial, trivial, trivial⟩

theorem a78078 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1951.g78078 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 4, 0, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1951.g78079 ⟨a78078, trivial, a78077, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
