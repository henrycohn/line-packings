module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2348
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2349
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2350
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2351

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a93920 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2348.g93920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93921 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2348.g93921 ⟨a93920, trivial, trivial⟩

theorem a93922 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93922 ⟨trivial, a93921, trivial⟩

theorem a93923 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93923 ⟨trivial, trivial, trivial, trivial⟩

theorem a93924 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93924 ⟨trivial, a93923, trivial⟩

theorem a93925 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93925 ⟨trivial, trivial, trivial, trivial⟩

theorem a93926 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2348.g93926 ⟨trivial, trivial, trivial, trivial, trivial, a93925, trivial⟩

theorem a93927 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2348.g93927 ⟨a93926, trivial, trivial, trivial, a93924, trivial⟩

theorem a93928 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2348.g93928 ⟨a93927, a93922, trivial⟩

theorem a93929 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93929 ⟨trivial, trivial, trivial, trivial⟩

theorem a93930 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93930 ⟨trivial, a93929, trivial⟩

theorem a93931 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93931 ⟨trivial, trivial, trivial, trivial⟩

theorem a93932 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93932 ⟨trivial, a93931, trivial⟩

theorem a93933 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93933 ⟨trivial, a93932, trivial⟩

theorem a93934 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93934 ⟨trivial, trivial, trivial, trivial⟩

theorem a93935 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2348.g93935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a93934, trivial⟩

theorem a93936 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2348.g93936 ⟨a93935, a93933, a93930, trivial⟩

theorem a93937 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2348.g93937 ⟨trivial, trivial, trivial⟩

theorem a93938 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93938 ⟨trivial, trivial, trivial, trivial⟩

theorem a93939 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93939 ⟨trivial, a93938, trivial⟩

theorem a93940 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93940 ⟨trivial, trivial, trivial, trivial⟩

theorem a93941 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93941 ⟨trivial, trivial, trivial, trivial⟩

theorem a93942 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93942 ⟨trivial, a93941, trivial⟩

theorem a93943 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2348.g93943 ⟨trivial, a93942, trivial, a93940, trivial⟩

theorem a93944 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2348.g93944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93945 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93945 ⟨trivial, a93944, trivial⟩

theorem a93946 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2348.g93946 ⟨trivial, a93945, trivial, trivial, trivial, trivial, a93943, trivial⟩

theorem a93947 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2348.g93947 ⟨a93946, a93939, a93937, trivial, trivial, a93936, trivial⟩

theorem a93948 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2348.g93948 ⟨a93947, a93928, trivial⟩

theorem a93949 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2348.g93949 ⟨trivial, trivial, trivial⟩

theorem a93950 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2348.g93950 ⟨trivial, a93949, trivial⟩

theorem a93951 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2348.g93951 ⟨a93950, a93948, trivial⟩

theorem a93952 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2348.g93952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93953 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2348.g93953 ⟨a93952, trivial, trivial⟩

theorem a93954 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2348.g93954 ⟨trivial, trivial, trivial, trivial⟩

theorem a93955 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2348.g93955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a93954, trivial⟩

theorem a93956 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2348.g93956 ⟨a93955, trivial, a93953, trivial⟩

theorem a93957 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2348.g93957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93958 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2348.g93958 ⟨a93957, trivial, trivial, trivial⟩

theorem a93959 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2348.g93959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93960 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2349.g93960 ⟨a93959, trivial, trivial, trivial⟩

theorem a93961 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93961 ⟨trivial, a93960, trivial⟩

theorem a93962 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2349.g93962 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93963 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2349.g93963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93964 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93964 ⟨trivial, a93963, trivial⟩

theorem a93965 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2349.g93965 ⟨trivial, a93964, trivial, trivial, trivial, trivial, a93962, trivial⟩

theorem a93966 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2349.g93966 ⟨a93965, a93961, a93958, trivial⟩

theorem a93967 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93967 ⟨trivial, a93966, trivial⟩

theorem a93968 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2349.g93968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93969 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2349.g93969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a93970 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93970 ⟨trivial, a93969, trivial⟩

theorem a93971 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2349.g93971 ⟨trivial, a93970, trivial, trivial, trivial, trivial, trivial, a93968, trivial⟩

theorem a93972 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2349.g93972 ⟨a93971, a93967, trivial, trivial, trivial, trivial, a93956, trivial⟩

theorem a93973 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2349.g93973 ⟨a93972, a93951, trivial, trivial⟩

theorem a93974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2349.g93974 ⟨trivial, trivial, trivial⟩

theorem a93975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93975 ⟨trivial, a93974, trivial⟩

theorem a93976 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2349.g93976 ⟨trivial, a93975, trivial, trivial⟩

theorem a93977 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93977 ⟨trivial, a93976, trivial⟩

theorem a93978 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2349.g93978 ⟨a93977, a93973, trivial⟩

theorem a93979 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2349.g93979 ⟨trivial, trivial, trivial⟩

theorem a93980 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93980 ⟨trivial, a93979, trivial⟩

theorem a93981 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2349.g93981 ⟨trivial, a93980, trivial, trivial⟩

theorem a93982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2349.g93982 ⟨trivial, trivial, trivial⟩

theorem a93983 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93983 ⟨trivial, a93982, trivial⟩

theorem a93984 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2349.g93984 ⟨trivial, a93983, trivial, trivial⟩

theorem a93985 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93985 ⟨trivial, a93984, trivial⟩

theorem a93986 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2349.g93986 ⟨trivial, a93985, a93981, trivial⟩

theorem a93987 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2349.g93987 ⟨a93986, a93978, trivial⟩

theorem a93988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2349.g93988 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93989 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2349.g93989 ⟨a93988, trivial, trivial⟩

theorem a93990 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93990 ⟨trivial, a93989, trivial⟩

theorem a93991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2349.g93991 ⟨trivial, trivial, trivial⟩

theorem a93992 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2349.g93992 ⟨trivial, trivial, trivial, trivial, a93991, trivial⟩

theorem a93993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2349.g93993 ⟨a93992, a93990, trivial⟩

theorem a93994 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2349.g93994 ⟨trivial, trivial, trivial⟩

theorem a93995 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2349.g93995 ⟨trivial, trivial, a93994, trivial⟩

theorem a93996 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2349.g93996 ⟨trivial, trivial, trivial, trivial⟩

theorem a93997 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2349.g93997 ⟨trivial, a93996, trivial⟩

theorem a93998 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2349.g93998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a93999 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2349.g93999 ⟨a93998, a93997, trivial, trivial, trivial, trivial, a93995, trivial⟩

theorem a94000 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2350.g94000 ⟨a93999, trivial, a93993, trivial⟩

theorem a94001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94001 ⟨trivial, trivial, trivial, trivial⟩

theorem a94002 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94002 ⟨trivial, a94001, trivial⟩

theorem a94003 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2350.g94003 ⟨trivial, a94002, trivial, trivial⟩

theorem a94004 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94004 ⟨trivial, a94003, trivial⟩

theorem a94005 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2350.g94005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94006 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2350.g94006 ⟨a94005, trivial, trivial⟩

theorem a94007 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94007 ⟨trivial, a94006, trivial⟩

theorem a94008 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2350.g94008 ⟨trivial, a94007, trivial, trivial⟩

theorem a94009 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94009 ⟨trivial, trivial, trivial, trivial⟩

theorem a94010 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94010 ⟨trivial, a94009, trivial⟩

theorem a94011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2350.g94011 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94012 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2350.g94012 ⟨a94011, a94010, trivial⟩

theorem a94013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94013 ⟨trivial, trivial, trivial, trivial⟩

theorem a94014 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94014 ⟨trivial, trivial, trivial, trivial⟩

theorem a94015 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94015 ⟨trivial, a94014, trivial⟩

theorem a94016 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2350.g94016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94017 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2350.g94017 ⟨a94016, a94015, trivial, trivial, trivial, a94013, trivial⟩

theorem a94018 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2350.g94018 ⟨a94017, a94012, trivial⟩

theorem a94019 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94019 ⟨trivial, a94018, trivial⟩

theorem a94020 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94020 ⟨trivial, trivial, trivial, trivial⟩

theorem a94021 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94021 ⟨trivial, trivial, trivial, trivial⟩

theorem a94022 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94022 ⟨trivial, a94021, trivial⟩

theorem a94023 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2350.g94023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94024 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2350.g94024 ⟨a94023, a94022, trivial, a94020, trivial⟩

theorem a94025 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94025 ⟨trivial, trivial, trivial, trivial⟩

theorem a94026 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94026 ⟨trivial, trivial, trivial, trivial⟩

theorem a94027 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2350.g94027 ⟨trivial, trivial, trivial, trivial⟩

theorem a94028 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94028 ⟨trivial, a94027, trivial⟩

theorem a94029 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2350.g94029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94030 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2350.g94030 ⟨a94029, a94028, a94026, trivial⟩

theorem a94031 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94031 ⟨trivial, a94030, trivial⟩

theorem a94032 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2350.g94032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94033 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 94 Block2350.g94033 ⟨a94032, a94031, trivial, a94025, trivial, trivial, trivial, trivial, a94024, trivial⟩

theorem a94034 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2350.g94034 ⟨a94033, a94019, a94008, a94004, trivial, trivial, a94000, trivial⟩

theorem a94035 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2350.g94035 ⟨a94034, trivial, trivial⟩

theorem a94036 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2350.g94036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94037 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2350.g94037 ⟨a94036, trivial, trivial⟩

theorem a94038 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2350.g94038 ⟨trivial, a94037, trivial⟩

theorem a94039 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2350.g94039 ⟨a94038, a94035, trivial⟩

theorem a94040 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2351.g94040 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2351.g94041 ⟨trivial, trivial, trivial, trivial, trivial, a94040, trivial⟩

theorem a94042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2351.g94042 ⟨a94041, trivial, trivial⟩

theorem a94043 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94043 ⟨trivial, a94042, trivial⟩

theorem a94044 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2351.g94044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94045 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2351.g94045 ⟨a94044, a94043, trivial⟩

theorem a94046 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2351.g94046 ⟨trivial, trivial, trivial, trivial⟩

theorem a94047 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94047 ⟨trivial, a94046, trivial⟩

theorem a94048 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2351.g94048 ⟨trivial, trivial, a94047, trivial⟩

theorem a94049 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2351.g94049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94050 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2351.g94050 ⟨a94049, trivial, trivial, trivial, trivial, a94048, trivial⟩

theorem a94051 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2351.g94051 ⟨a94050, a94045, trivial⟩

theorem a94052 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94052 ⟨trivial, a94051, trivial⟩

theorem a94053 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2351.g94053 ⟨trivial, trivial, trivial, trivial⟩

theorem a94054 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2351.g94054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94055 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2351.g94055 ⟨trivial, trivial, trivial, trivial⟩

theorem a94056 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94056 ⟨trivial, a94055, trivial⟩

theorem a94057 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94057 ⟨trivial, a94056, trivial⟩

theorem a94058 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2351.g94058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94059 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2351.g94059 ⟨a94058, trivial, a94057, trivial⟩

theorem a94060 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94060 ⟨trivial, a94059, trivial⟩

theorem a94061 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2351.g94061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94062 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2351.g94062 ⟨a94061, a94060, trivial, a94054, trivial, trivial, trivial, a94053, trivial⟩

theorem a94063 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2351.g94063 ⟨a94062, a94052, trivial, trivial⟩

theorem a94064 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2351.g94064 ⟨trivial, trivial, trivial⟩

theorem a94065 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2351.g94065 ⟨trivial, trivial, trivial⟩

theorem a94066 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2351.g94066 ⟨trivial, trivial, a94065, trivial⟩

theorem a94067 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2351.g94067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94068 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2351.g94068 ⟨a94067, trivial, trivial⟩

theorem a94069 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2351.g94069 ⟨trivial, trivial, trivial, trivial⟩

theorem a94070 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2351.g94070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a94069, trivial⟩

theorem a94071 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2351.g94071 ⟨a94070, trivial, a94068, trivial⟩

theorem a94072 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94072 ⟨trivial, a94071, trivial⟩

theorem a94073 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2351.g94073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94074 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2351.g94074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94075 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94075 ⟨trivial, a94074, trivial⟩

theorem a94076 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2351.g94076 ⟨trivial, a94075, trivial, trivial, trivial, trivial, trivial, a94073, trivial⟩

theorem a94077 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2351.g94077 ⟨a94076, a94072, a94066, trivial, trivial⟩

theorem a94078 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2351.g94078 ⟨trivial, a94077, trivial⟩

theorem a94079 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2351.g94079 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
