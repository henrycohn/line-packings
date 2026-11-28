module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2148
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2149
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2150
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2151
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0517
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0524
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0528
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0533
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0534
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0536

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a85920 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85920 ⟨trivial, a85919, trivial⟩

theorem a85921 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2148.g85921 ⟨trivial, trivial, trivial, trivial⟩

theorem a85922 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85922 ⟨trivial, a85921, trivial⟩

theorem a85923 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2148.g85923 ⟨trivial, a85922, trivial, trivial⟩

theorem a85924 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2148.g85924 ⟨trivial, trivial, a85923, trivial, trivial, trivial, a85920, trivial⟩

theorem a85925 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2148.g85925 ⟨a85924, a85918, trivial, trivial⟩

theorem a85926 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2148.g85926 ⟨trivial, trivial, trivial, trivial⟩

theorem a85927 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2148.g85927 ⟨trivial, trivial, trivial⟩

theorem a85928 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85928 ⟨trivial, a85927, trivial⟩

theorem a85929 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85929 ⟨trivial, a85928, trivial⟩

theorem a85930 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2148.g85930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85931 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2148.g85931 ⟨a85930, a85929, trivial, trivial⟩

theorem a85932 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85932 ⟨trivial, a85931, trivial⟩

theorem a85933 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2148.g85933 ⟨trivial, a85932, a85926, trivial⟩

theorem a85934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2148.g85934 ⟨trivial, trivial, trivial⟩

theorem a85935 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2148.g85935 ⟨trivial, trivial, trivial⟩

theorem a85936 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2148.g85936 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85937 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2148.g85937 ⟨a85936, a85935, trivial⟩

theorem a85938 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85938 ⟨trivial, a85937, trivial⟩

theorem a85939 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2148.g85939 ⟨trivial, a85938, a85934, trivial⟩

theorem a85940 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2148.g85940 ⟨trivial, trivial, trivial, trivial⟩

theorem a85941 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2148.g85941 ⟨trivial, trivial, a85940, trivial, trivial, trivial, trivial, trivial⟩

theorem a85942 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2148.g85942 ⟨a85941, a85939, trivial, trivial⟩

theorem a85943 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85943 ⟨trivial, a85942, trivial⟩

theorem a85944 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2148.g85944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85945 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2148.g85945 ⟨trivial, trivial, trivial, trivial⟩

theorem a85946 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2148.g85946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85947 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85947 ⟨trivial, a85946, trivial⟩

theorem a85948 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2148.g85948 ⟨trivial, a85947, a85945, trivial, trivial, trivial, a85944, trivial⟩

theorem a85949 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2148.g85949 ⟨a85948, a85943, a85933, a85925, trivial⟩

theorem a85950 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2148.g85950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85951 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85951 ⟨trivial, a85950, trivial⟩

theorem a85952 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2148.g85952 ⟨a85951, a85949, trivial⟩

theorem a85953 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2148.g85953 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85954 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2148.g85954 ⟨trivial, a85953, trivial, trivial⟩

theorem a85955 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2148.g85955 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85956 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2148.g85956 ⟨trivial, trivial, trivial, trivial⟩

theorem a85957 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2148.g85957 ⟨trivial, a85956, trivial⟩

theorem a85958 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block2148.g85958 ⟨trivial, a85957, a85955, trivial, a85954, trivial⟩

theorem a85959 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2148.g85959 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85960 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2149.g85960 ⟨trivial, trivial, trivial, trivial⟩

theorem a85961 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2149.g85961 ⟨trivial, trivial, trivial⟩

theorem a85962 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85962 ⟨trivial, a85961, trivial⟩

theorem a85963 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85963 ⟨trivial, a85962, trivial⟩

theorem a85964 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2149.g85964 ⟨trivial, a85963, trivial, trivial, trivial⟩

theorem a85965 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2149.g85965 ⟨trivial, trivial, trivial⟩

theorem a85966 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85966 ⟨trivial, a85965, trivial⟩

theorem a85967 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2149.g85967 ⟨trivial, a85966, trivial, trivial, trivial⟩

theorem a85968 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85968 ⟨trivial, a85967, trivial⟩

theorem a85969 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2149.g85969 ⟨trivial, a85968, trivial, trivial, a85964, trivial⟩

theorem a85970 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85970 ⟨trivial, a85969, trivial⟩

theorem a85971 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2149.g85971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85972 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2149.g85972 ⟨a85971, a85970, a85960, a85959, trivial, trivial, trivial, a85958, trivial⟩

theorem a85973 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2149.g85973 ⟨a85972, a85952, a85908, trivial, a85906, trivial⟩

theorem a85974 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2149.g85974 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85975 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85975 ⟨trivial, a85974, trivial⟩

theorem a85976 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2149.g85976 ⟨trivial, a85975, trivial, trivial, trivial, trivial⟩

theorem a85977 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85977 ⟨trivial, a85976, trivial⟩

theorem a85978 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2149.g85978 ⟨a85977, a85973, trivial⟩

theorem a85979 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2149.g85979 ⟨trivial, trivial, trivial⟩

theorem a85980 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85980 ⟨trivial, a85979, trivial⟩

theorem a85981 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2149.g85981 ⟨trivial, a85980, trivial, trivial⟩

theorem a85982 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2149.g85982 ⟨trivial, a85981, trivial, trivial⟩

theorem a85983 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85983 ⟨trivial, a85982, trivial⟩

theorem a85984 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2149.g85984 ⟨trivial, a85983, trivial, trivial, trivial, trivial⟩

theorem a85985 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2149.g85985 ⟨trivial, trivial, trivial, trivial⟩

theorem a85986 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2149.g85986 ⟨trivial, a85985, trivial, trivial⟩

theorem a85987 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2149.g85987 ⟨trivial, trivial, trivial, trivial, a85986, trivial⟩

theorem a85988 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85988 ⟨trivial, a85987, trivial⟩

theorem a85989 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2149.g85989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85990 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2149.g85990 ⟨a85989, a85988, trivial, trivial, trivial, a85984, trivial⟩

theorem a85991 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2149.g85991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85992 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2149.g85992 ⟨a85991, trivial⟩

theorem a85993 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2149.g85993 ⟨trivial, trivial, a85992, trivial⟩

theorem a85994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2149.g85994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85995 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85995 ⟨trivial, a85994, trivial⟩

theorem a85996 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2149.g85996 ⟨trivial, a85995, trivial, trivial, trivial⟩

theorem a85997 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2149.g85997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85998 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2149.g85998 ⟨trivial, a85997, trivial⟩

theorem a85999 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2149.g85999 ⟨trivial, a85998, trivial, trivial, a85996, trivial⟩

theorem a86000 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2150.g86000 ⟨trivial, trivial, a85999, trivial⟩

theorem a86001 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2150.g86001 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86002 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2150.g86002 ⟨trivial, trivial, trivial⟩

theorem a86003 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2150.g86003 ⟨trivial, a86002, trivial⟩

theorem a86004 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2150.g86004 ⟨trivial, a86003, trivial⟩

theorem a86005 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2150.g86005 ⟨trivial, a86004, trivial, trivial⟩

theorem a86006 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2150.g86006 ⟨trivial, a86005, trivial, trivial, trivial⟩

theorem a86007 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2150.g86007 ⟨trivial, a86006, trivial⟩

theorem a86008 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2150.g86008 ⟨trivial, a86007, trivial, trivial, a86001, trivial⟩

theorem a86009 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2150.g86009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86010 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2150.g86010 ⟨trivial, trivial, a86009, trivial⟩

theorem a86011 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2150.g86011 ⟨trivial, trivial, trivial⟩

theorem a86012 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2150.g86012 ⟨trivial, a86011, trivial⟩

theorem a86013 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2150.g86013 ⟨trivial, a86012, trivial, trivial⟩

theorem a86014 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2150.g86014 ⟨trivial, a86013, trivial, trivial, trivial⟩

theorem a86015 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2150.g86015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86016 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2150.g86016 ⟨trivial, a86015, trivial⟩

theorem a86017 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2150.g86017 ⟨trivial, a86016, trivial, trivial⟩

theorem a86018 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2150.g86018 ⟨trivial, trivial, trivial, trivial⟩

theorem a86019 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2150.g86019 ⟨trivial, a86018, trivial, trivial, trivial⟩

theorem a86020 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2150.g86020 ⟨trivial, a86019, trivial⟩

theorem a86021 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 18 Block2150.g86021 ⟨trivial, a86020, a86017, trivial, a86014, trivial⟩

theorem a86022 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2150.g86022 ⟨trivial, a86021, trivial⟩

theorem a86023 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2150.g86023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86024 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2150.g86024 ⟨a86023, a86022, a86010, trivial, trivial, a86008, trivial⟩

theorem a86025 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2150.g86025 ⟨trivial, a86024, trivial⟩

theorem a86026 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2150.g86026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86027 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2150.g86027 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86028 : GoodAt (mkPar 12 5) tab12 [6, 8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2150.g86028 ⟨a86027, trivial⟩

theorem a86029 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2150.g86029 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86030 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2150.g86030 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86031 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2150.g86031 ⟨a86030, trivial⟩

theorem a86032 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2150.g86032 ⟨a86031, trivial, trivial, trivial, trivial, a86029, trivial⟩

theorem a86033 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2150.g86033 ⟨a86032, trivial⟩

theorem a86034 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block2150.g86034 ⟨a86033, a86028, trivial, trivial, trivial, trivial, trivial, a86026, trivial⟩

theorem a86035 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2150.g86035 ⟨a86034, a86025, a86000, a85993, trivial, trivial, trivial, trivial, a85990, trivial⟩

theorem a86036 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 14 Block2150.g86036 ⟨a86035, a85978, a85868, a85846, a85843, trivial, trivial, trivial, a85828, trivial⟩

theorem a86037 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2150.g86037 ⟨a86036, a85800, a85574, a85537, a85530, trivial, trivial, a85527, trivial⟩

theorem a86038 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2150.g86038 ⟨a86037, a85361, a84602, trivial, trivial, a84515, trivial⟩

theorem a86039 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2150.g86039 ⟨a86038, a83974, a82765, trivial⟩

theorem a86040 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2151.g86040 ⟨trivial, trivial, trivial, trivial⟩

theorem a86041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86041 ⟨trivial, a86040, trivial⟩

theorem a86042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2151.g86042 ⟨a86041, trivial⟩

theorem a86043 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2151.g86043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86044 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2151.g86044 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a86043, trivial⟩

theorem a86045 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2151.g86045 ⟨a86044, trivial, trivial, trivial, trivial⟩

theorem a86046 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86046 ⟨trivial, a86045, trivial⟩

theorem a86047 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2151.g86047 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86048 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2151.g86048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86049 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86049 ⟨trivial, a86048, trivial⟩

theorem a86050 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2151.g86050 ⟨trivial, a86049, trivial, trivial, trivial, trivial, a86047, trivial⟩

theorem a86051 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2151.g86051 ⟨a86050, a86046, trivial, trivial⟩

theorem a86052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2151.g86052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86053 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2151.g86053 ⟨trivial, trivial, trivial, trivial, a86052, trivial⟩

theorem a86054 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2151.g86054 ⟨a86053, a86051, trivial⟩

theorem a86055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2151.g86055 ⟨a86054, trivial⟩

theorem a86056 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2151.g86056 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86057 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86057 ⟨trivial, a86056, trivial⟩

theorem a86058 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2151.g86058 ⟨trivial, a86057, trivial, trivial⟩

theorem a86059 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86059 ⟨trivial, a86058, trivial⟩

theorem a86060 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2151.g86060 ⟨a86059, trivial⟩

theorem a86061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2151.g86061 ⟨a86060, a86055, a86042, trivial⟩

theorem a86062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2151.g86062 ⟨a86061, trivial⟩

theorem a86063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2151.g86063 ⟨a86062, trivial⟩

theorem a86064 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2151.g86064 ⟨trivial, trivial, trivial⟩

theorem a86065 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86065 ⟨trivial, a86064, trivial⟩

theorem a86066 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2151.g86066 ⟨trivial, a86065, trivial, trivial⟩

theorem a86067 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86067 ⟨trivial, a86066, trivial⟩

theorem a86068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2151.g86068 ⟨trivial, trivial, trivial, trivial⟩

theorem a86069 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86069 ⟨trivial, a86068, trivial⟩

theorem a86070 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2151.g86070 ⟨trivial, a86069, trivial, trivial, trivial⟩

theorem a86071 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2151.g86071 ⟨a86070, trivial⟩

theorem a86072 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2151.g86072 ⟨trivial, a86071, trivial, trivial, trivial, trivial⟩

theorem a86073 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2151.g86073 ⟨a86072, a86067, trivial, trivial, trivial⟩

theorem a86074 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2151.g86074 ⟨a86073, trivial, trivial⟩

theorem a86075 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2151.g86075 ⟨a86074, a86063, trivial⟩

theorem a86076 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2151.g86076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86077 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2151.g86077 ⟨a86076, trivial, trivial⟩

theorem a86078 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2151.g86078 ⟨a86077, trivial⟩

theorem a86079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2151.g86079 ⟨trivial, a86078, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
