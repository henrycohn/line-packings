module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2248
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2249
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2250
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2251
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0561

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a89920 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2248.g89920 ⟨trivial, a89919, trivial, trivial⟩

theorem a89921 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2248.g89921 ⟨trivial, a89920, trivial, trivial, trivial, trivial⟩

theorem a89922 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2248.g89922 ⟨a89921, trivial, trivial⟩

theorem a89923 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2248.g89923 ⟨a89922, trivial, trivial⟩

theorem a89924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2248.g89924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89925 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2248.g89925 ⟨a89924, a89923, trivial⟩

theorem a89926 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2248.g89926 ⟨trivial, trivial, trivial, trivial⟩

theorem a89927 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2248.g89927 ⟨trivial, trivial, trivial, trivial⟩

theorem a89928 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2248.g89928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89929 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2248.g89929 ⟨a89928, trivial, a89927, trivial, trivial, a89926, trivial⟩

theorem a89930 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2248.g89930 ⟨a89929, a89925, trivial⟩

theorem a89931 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2248.g89931 ⟨trivial, trivial, trivial, trivial⟩

theorem a89932 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2248.g89932 ⟨a89931, trivial, trivial⟩

theorem a89933 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2248.g89933 ⟨trivial, trivial, trivial, trivial⟩

theorem a89934 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2248.g89934 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89935 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2248.g89935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89936 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2248.g89936 ⟨a89935, a89934, trivial⟩

theorem a89937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2248.g89937 ⟨a89936, trivial⟩

theorem a89938 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2248.g89938 ⟨trivial, a89937, trivial⟩

theorem a89939 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2248.g89939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89940 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2248.g89940 ⟨a89939, a89938, a89933, trivial⟩

theorem a89941 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2248.g89941 ⟨a89940, trivial⟩

theorem a89942 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2248.g89942 ⟨trivial, trivial, trivial, trivial⟩

theorem a89943 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2248.g89943 ⟨trivial, a89942, trivial, trivial, trivial, trivial⟩

theorem a89944 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2248.g89944 ⟨a89943, trivial, trivial⟩

theorem a89945 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2248.g89945 ⟨a89944, a89941, trivial⟩

theorem a89946 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2248.g89946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89947 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2248.g89947 ⟨a89946, trivial, trivial, trivial, trivial⟩

theorem a89948 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2248.g89948 ⟨a89947, a89945, trivial⟩

theorem a89949 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2248.g89949 ⟨trivial, trivial, trivial⟩

theorem a89950 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2248.g89950 ⟨trivial, trivial, a89949, trivial⟩

theorem a89951 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2248.g89951 ⟨trivial, trivial, trivial, trivial⟩

theorem a89952 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2248.g89952 ⟨trivial, trivial, trivial⟩

theorem a89953 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2248.g89953 ⟨a89952, trivial⟩

theorem a89954 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2248.g89954 ⟨trivial, trivial, trivial, trivial⟩

theorem a89955 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2248.g89955 ⟨trivial, trivial, a89954, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89956 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2248.g89956 ⟨a89955, a89953, a89951, trivial, trivial, a89950, trivial⟩

theorem a89957 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2248.g89957 ⟨a89956, a89948, trivial⟩

theorem a89958 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2248.g89958 ⟨trivial, a89957, trivial⟩

theorem a89959 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2248.g89959 ⟨trivial, trivial, trivial⟩

theorem a89960 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2249.g89960 ⟨trivial, trivial, trivial⟩

theorem a89961 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2249.g89961 ⟨trivial, a89960, trivial⟩

theorem a89962 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2249.g89962 ⟨trivial, a89961, trivial, a89959, trivial⟩

theorem a89963 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2249.g89963 ⟨a89962, a89958, a89932, a89930, trivial⟩

theorem a89964 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2249.g89964 ⟨trivial, trivial, trivial⟩

theorem a89965 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2249.g89965 ⟨a89964, trivial⟩

theorem a89966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2249.g89966 ⟨trivial, trivial, a89965, trivial⟩

theorem a89967 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2249.g89967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89968 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2249.g89968 ⟨a89967, trivial, trivial, trivial, trivial⟩

theorem a89969 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2249.g89969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89970 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2249.g89970 ⟨a89969, a89968, trivial⟩

theorem a89971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2249.g89971 ⟨a89970, trivial⟩

theorem a89972 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2249.g89972 ⟨trivial, a89971, trivial⟩

theorem a89973 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2249.g89973 ⟨trivial, trivial, trivial⟩

theorem a89974 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2249.g89974 ⟨a89973, trivial⟩

theorem a89975 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2249.g89975 ⟨trivial, a89974, trivial, trivial, trivial⟩

theorem a89976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2249.g89976 ⟨a89975, a89972, a89966, trivial⟩

theorem a89977 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2249.g89977 ⟨a89976, trivial⟩

theorem a89978 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2249.g89978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89979 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2249.g89979 ⟨trivial, a89978, trivial, trivial, trivial, trivial⟩

theorem a89980 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2249.g89980 ⟨a89979, trivial, trivial⟩

theorem a89981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2249.g89981 ⟨a89980, a89977, trivial⟩

theorem a89982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2249.g89982 ⟨trivial, trivial, trivial⟩

theorem a89983 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 3, 1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2249.g89983 ⟨trivial, trivial, trivial, trivial⟩

theorem a89984 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 3, 1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2249.g89984 ⟨a89983, trivial⟩

theorem a89985 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2249.g89985 ⟨trivial, a89984, trivial, trivial, trivial⟩

theorem a89986 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2249.g89986 ⟨trivial, trivial, trivial, a89985, trivial, trivial⟩

theorem a89987 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2249.g89987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89988 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2249.g89988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89989 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 39 Block2249.g89989 ⟨a89988, trivial, a89987, a89986, trivial, trivial, trivial, trivial⟩

theorem a89990 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2249.g89990 ⟨a89989, trivial, trivial, a89982, trivial⟩

theorem a89991 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2249.g89991 ⟨a89990, a89981, trivial⟩

theorem a89992 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2249.g89992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89993 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2249.g89993 ⟨trivial, trivial, a89992, trivial⟩

theorem a89994 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2249.g89994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2249.g89995 ⟨a89994, a89993, trivial, trivial, trivial⟩

theorem a89996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2249.g89996 ⟨a89995, trivial, trivial⟩

theorem a89997 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2249.g89997 ⟨trivial, a89996, trivial⟩

theorem a89998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2249.g89998 ⟨trivial, trivial, trivial⟩

theorem a89999 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2249.g89999 ⟨trivial, a89998, trivial⟩

theorem a90000 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2250.g90000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2250.g90001 ⟨a90000, a89999, a89997, trivial⟩

theorem a90002 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2250.g90002 ⟨trivial, trivial, trivial⟩

theorem a90003 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90003 ⟨trivial, a90002, trivial⟩

theorem a90004 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2250.g90004 ⟨trivial, a90003, trivial, trivial, trivial⟩

theorem a90005 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2250.g90005 ⟨trivial, trivial, trivial, a90004, trivial, trivial⟩

theorem a90006 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2250.g90006 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90007 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2250.g90007 ⟨a90006, trivial, trivial⟩

theorem a90008 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90008 ⟨trivial, a90007, trivial⟩

theorem a90009 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90009 ⟨trivial, a90008, trivial⟩

theorem a90010 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2250.g90010 ⟨trivial, trivial, trivial⟩

theorem a90011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2250.g90011 ⟨trivial, a90010, trivial, trivial, trivial, trivial⟩

theorem a90012 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2250.g90012 ⟨a90011, trivial, trivial⟩

theorem a90013 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90013 ⟨trivial, a90012, trivial⟩

theorem a90014 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2250.g90014 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90015 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2250.g90015 ⟨a90014, a90013, trivial⟩

theorem a90016 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90016 ⟨trivial, a90015, trivial⟩

theorem a90017 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2250.g90017 ⟨trivial, a90016, trivial, a90009, trivial⟩

theorem a90018 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2250.g90018 ⟨trivial, trivial, trivial, trivial⟩

theorem a90019 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2250.g90019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2250.g90020 ⟨a90019, a90018, trivial, trivial, trivial⟩

theorem a90021 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2250.g90021 ⟨a90020, trivial, trivial⟩

theorem a90022 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90022 ⟨trivial, a90021, trivial⟩

theorem a90023 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2250.g90023 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90024 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2250.g90024 ⟨a90023, a90022, trivial⟩

theorem a90025 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90025 ⟨trivial, a90024, trivial⟩

theorem a90026 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2250.g90026 ⟨trivial, trivial, trivial, trivial⟩

theorem a90027 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2250.g90027 ⟨trivial, trivial, trivial, a90026, trivial⟩

theorem a90028 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2250.g90028 ⟨trivial, trivial, trivial, trivial⟩

theorem a90029 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 5, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2250.g90029 ⟨trivial, trivial, trivial, trivial⟩

theorem a90030 : GoodAt (mkPar 12 5) tab12 [2, 1, 5, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90030 ⟨trivial, a90029, trivial⟩

theorem a90031 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2250.g90031 ⟨trivial, a90030, trivial, a90028, trivial⟩

theorem a90032 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2250.g90032 ⟨trivial, trivial, trivial, a90031, trivial, trivial⟩

theorem a90033 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2250.g90033 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90034 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2250.g90034 ⟨trivial, trivial, trivial⟩

theorem a90035 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2250.g90035 ⟨trivial, trivial, a90034, trivial⟩

theorem a90036 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2250.g90036 ⟨trivial, a90035, trivial⟩

theorem a90037 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2250.g90037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90038 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block2250.g90038 ⟨a90037, a90036, trivial, a90033, a90032, trivial, trivial, trivial, trivial, a90027, trivial⟩

theorem a90039 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2250.g90039 ⟨a90038, a90025, a90017, a90005, trivial, trivial, a90001, trivial⟩

theorem a90040 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2251.g90040 ⟨a90039, a89991, trivial⟩

theorem a90041 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2251.g90041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90042 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2251.g90042 ⟨a90041, trivial, trivial⟩

theorem a90043 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90043 ⟨trivial, a90042, trivial⟩

theorem a90044 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2251.g90044 ⟨a90043, a90040, trivial⟩

theorem a90045 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2251.g90045 ⟨trivial, trivial, trivial, trivial⟩

theorem a90046 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2251.g90046 ⟨a90045, trivial⟩

theorem a90047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90047 ⟨trivial, a90046, trivial⟩

theorem a90048 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2251.g90048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90049 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2251.g90049 ⟨a90048, a90047, trivial⟩

theorem a90050 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2251.g90050 ⟨trivial, trivial, trivial, trivial⟩

theorem a90051 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2251.g90051 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90052 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2251.g90052 ⟨a90051, a90050, trivial⟩

theorem a90053 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90053 ⟨trivial, a90052, trivial⟩

theorem a90054 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2251.g90054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2251.g90055 ⟨a90054, a90053, trivial⟩

theorem a90056 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90056 ⟨trivial, a90055, trivial⟩

theorem a90057 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2251.g90057 ⟨trivial, trivial, trivial, trivial⟩

theorem a90058 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2251.g90058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90059 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2251.g90059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a90060 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2251.g90060 ⟨trivial, trivial, trivial, trivial⟩

theorem a90061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90061 ⟨trivial, a90060, trivial⟩

theorem a90062 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90062 ⟨trivial, a90061, trivial⟩

theorem a90063 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2251.g90063 ⟨trivial, trivial, a90062, trivial⟩

theorem a90064 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90064 ⟨trivial, a90063, trivial⟩

theorem a90065 : GoodAt (mkPar 12 5) tab12 [8, 2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block2251.g90065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90066 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2251.g90066 ⟨a90065, a90064, trivial, a90059, a90058, trivial, trivial, trivial, a90057, trivial⟩

theorem a90067 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2251.g90067 ⟨a90066, a90056, a90049, trivial⟩

theorem a90068 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2251.g90068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a90069 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2251.g90069 ⟨trivial, trivial, trivial, trivial⟩

theorem a90070 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2251.g90070 ⟨trivial, trivial, trivial, trivial⟩

theorem a90071 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2251.g90071 ⟨trivial, trivial, trivial, trivial⟩

theorem a90072 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90072 ⟨trivial, a90071, trivial⟩

theorem a90073 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2251.g90073 ⟨trivial, a90072, trivial, a90070, trivial⟩

theorem a90074 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2251.g90074 ⟨trivial, trivial, trivial, trivial⟩

theorem a90075 : GoodAt (mkPar 12 5) tab12 [3, 4, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90075 ⟨trivial, a90074, trivial⟩

theorem a90076 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 20 Block2251.g90076 ⟨trivial, a90075, trivial, a90073, a90069, trivial⟩

theorem a90077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2251.g90077 ⟨trivial, trivial, trivial⟩

theorem a90078 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2251.g90078 ⟨trivial, a90077, trivial⟩

theorem a90079 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2251.g90079 ⟨trivial, a90078, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
