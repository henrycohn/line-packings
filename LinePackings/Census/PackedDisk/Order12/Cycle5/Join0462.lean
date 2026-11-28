module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1848
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1849
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1850
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1851
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0448
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0452
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0454
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0455
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0458
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0459
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0460
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0461

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a73920 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73920 ⟨trivial, a73919, trivial⟩

theorem a73921 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1848.g73921 ⟨trivial, a73920, a73918, trivial⟩

theorem a73922 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1848.g73922 ⟨trivial, a73921, trivial, trivial, trivial⟩

theorem a73923 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73923 ⟨trivial, a73922, trivial⟩

theorem a73924 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1848.g73924 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73925 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1848.g73925 ⟨a73924, a73923, trivial, a73917, trivial⟩

theorem a73926 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1848.g73926 ⟨trivial, trivial, trivial, trivial⟩

theorem a73927 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73927 ⟨trivial, a73926, trivial⟩

theorem a73928 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1848.g73928 ⟨trivial, a73927, trivial, trivial⟩

theorem a73929 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1848.g73929 ⟨trivial, a73928, trivial, trivial, trivial⟩

theorem a73930 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1848.g73930 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73931 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1848.g73931 ⟨trivial, trivial, trivial, trivial⟩

theorem a73932 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73932 ⟨trivial, a73931, trivial⟩

theorem a73933 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1848.g73933 ⟨trivial, a73932, trivial, trivial, trivial⟩

theorem a73934 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73934 ⟨trivial, a73933, trivial⟩

theorem a73935 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1848.g73935 ⟨trivial, a73934, a73930, trivial⟩

theorem a73936 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1848.g73936 ⟨trivial, trivial, trivial, trivial⟩

theorem a73937 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73937 ⟨trivial, a73936, trivial⟩

theorem a73938 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1848.g73938 ⟨trivial, a73937, trivial, trivial⟩

theorem a73939 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1848.g73939 ⟨trivial, a73938, trivial, trivial, trivial⟩

theorem a73940 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73940 ⟨trivial, a73939, trivial⟩

theorem a73941 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1848.g73941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73942 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1848.g73942 ⟨a73941, a73940, a73935, a73929, trivial⟩

theorem a73943 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73943 ⟨trivial, a73942, trivial⟩

theorem a73944 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1848.g73944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73945 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1848.g73945 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73946 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1848.g73946 ⟨a73945, trivial⟩

theorem a73947 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block1848.g73947 ⟨a73946, trivial, trivial, trivial, trivial, trivial, a73944, trivial⟩

theorem a73948 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1848.g73948 ⟨a73947, a73943, trivial, trivial, a73925, trivial⟩

theorem a73949 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1848.g73949 ⟨a73948, trivial⟩

theorem a73950 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1848.g73950 ⟨trivial, a73949, a73916, trivial⟩

theorem a73951 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1848.g73951 ⟨trivial, trivial, trivial, trivial⟩

theorem a73952 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1848.g73952 ⟨trivial, a73951, trivial, trivial⟩

theorem a73953 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73953 ⟨trivial, a73952, trivial⟩

theorem a73954 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1848.g73954 ⟨trivial, a73953, trivial, trivial, trivial, trivial⟩

theorem a73955 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1848.g73955 ⟨trivial, trivial, trivial, trivial⟩

theorem a73956 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1848.g73956 ⟨trivial, trivial, trivial, trivial⟩

theorem a73957 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73957 ⟨trivial, a73956, trivial⟩

theorem a73958 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1848.g73958 ⟨trivial, a73957, trivial, trivial, a73955, trivial⟩

theorem a73959 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1848.g73959 ⟨trivial, a73958, trivial⟩

theorem a73960 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1849.g73960 ⟨trivial, a73959, trivial, trivial, trivial, a73954, trivial⟩

theorem a73961 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1849.g73961 ⟨trivial, a73960, trivial⟩

theorem a73962 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1849.g73962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73963 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1849.g73963 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73964 : GoodAt (mkPar 12 5) tab12 [6, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73964 ⟨a73963, trivial⟩

theorem a73965 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1849.g73965 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73966 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73966 ⟨a73965, trivial⟩

theorem a73967 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1849.g73967 ⟨a73966, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73968 : GoodAt (mkPar 12 5) tab12 [7, 8, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73968 ⟨a73967, trivial⟩

theorem a73969 : GoodAt (mkPar 12 5) tab12 [8, 8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1849.g73969 ⟨a73968, a73964, trivial, trivial, trivial, trivial, trivial, a73962, trivial⟩

theorem a73970 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block1849.g73970 ⟨a73969, a73961, a73950, a73910, trivial, trivial, trivial, trivial, a73903, trivial⟩

theorem a73971 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 14 Block1849.g73971 ⟨a73970, a73895, a73862, a73784, a73779, trivial, trivial, trivial, a73754, trivial⟩

theorem a73972 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1849.g73972 ⟨a73971, a73726, a73593, a73475, trivial, trivial, trivial, a73467, trivial⟩

theorem a73973 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1849.g73973 ⟨a73972, a73301, a72949, trivial, trivial, a72733, trivial⟩

theorem a73974 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1849.g73974 ⟨a73973, a72325, a71736, trivial⟩

theorem a73975 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1849.g73975 ⟨trivial, trivial, trivial, trivial⟩

theorem a73976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1849.g73976 ⟨trivial, a73975, trivial⟩

theorem a73977 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73977 ⟨a73976, trivial⟩

theorem a73978 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1849.g73978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1849.g73979 ⟨trivial, a73978, trivial⟩

theorem a73980 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1849.g73980 ⟨trivial, a73979, trivial, trivial⟩

theorem a73981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1849.g73981 ⟨trivial, a73980, trivial⟩

theorem a73982 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73982 ⟨a73981, trivial⟩

theorem a73983 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1849.g73983 ⟨a73982, a73977, trivial⟩

theorem a73984 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73984 ⟨a73983, trivial⟩

theorem a73985 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73985 ⟨a73984, trivial⟩

theorem a73986 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1849.g73986 ⟨trivial, trivial, trivial, trivial⟩

theorem a73987 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73987 ⟨a73986, trivial⟩

theorem a73988 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1849.g73988 ⟨trivial, a73987, trivial, trivial, trivial, trivial⟩

theorem a73989 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1849.g73989 ⟨a73988, trivial, trivial, trivial, trivial⟩

theorem a73990 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1849.g73990 ⟨a73989, trivial, trivial⟩

theorem a73991 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1849.g73991 ⟨a73990, a73985, trivial⟩

theorem a73992 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1849.g73992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73993 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1849.g73993 ⟨a73992, trivial, trivial⟩

theorem a73994 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1849.g73994 ⟨a73993, trivial⟩

theorem a73995 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1849.g73995 ⟨trivial, a73994, trivial⟩

theorem a73996 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1849.g73996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73997 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1849.g73997 ⟨a73996, trivial, trivial, trivial, trivial⟩

theorem a73998 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1849.g73998 ⟨a73997, a73995, trivial⟩

theorem a73999 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1849.g73999 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74000 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1850.g74000 ⟨a73999, a73998, trivial⟩

theorem a74001 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1850.g74001 ⟨trivial, trivial, trivial⟩

theorem a74002 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1850.g74002 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74003 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1850.g74003 ⟨a74002, a74001, trivial⟩

theorem a74004 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1850.g74004 ⟨a74003, trivial⟩

theorem a74005 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1850.g74005 ⟨trivial, trivial, trivial, trivial⟩

theorem a74006 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1850.g74006 ⟨trivial, trivial, trivial⟩

theorem a74007 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1850.g74007 ⟨trivial, a74006, trivial⟩

theorem a74008 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1850.g74008 ⟨trivial, a74007, trivial, trivial⟩

theorem a74009 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1850.g74009 ⟨trivial, trivial, trivial, trivial⟩

theorem a74010 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1850.g74010 ⟨a74009, trivial⟩

theorem a74011 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1850.g74011 ⟨trivial, trivial, trivial, trivial⟩

theorem a74012 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1850.g74012 ⟨a74011, trivial⟩

theorem a74013 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1850.g74013 ⟨trivial, a74012, trivial, trivial⟩

theorem a74014 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1850.g74014 ⟨trivial, trivial, a74013, trivial, trivial, trivial, trivial, trivial⟩

theorem a74015 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1850.g74015 ⟨a74014, a74010, a74008, trivial, trivial, a74005, trivial⟩

theorem a74016 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1850.g74016 ⟨a74015, a74004, trivial, trivial, a74000, trivial⟩

theorem a74017 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1850.g74017 ⟨a74016, a73991, trivial⟩

theorem a74018 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1850.g74018 ⟨trivial, trivial, trivial, trivial⟩

theorem a74019 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1850.g74019 ⟨trivial, a74018, trivial⟩

theorem a74020 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1850.g74020 ⟨trivial, a74019, trivial, trivial⟩

theorem a74021 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1850.g74021 ⟨a74020, trivial⟩

theorem a74022 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1850.g74022 ⟨trivial, a74021, trivial⟩

theorem a74023 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1850.g74023 ⟨trivial, a74022, trivial, trivial, trivial⟩

theorem a74024 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1850.g74024 ⟨a74023, trivial, trivial⟩

theorem a74025 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1850.g74025 ⟨a74024, trivial, trivial⟩

theorem a74026 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1850.g74026 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74027 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1850.g74027 ⟨a74026, trivial⟩

theorem a74028 : GoodAt (mkPar 12 5) tab12 [3, 3, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1850.g74028 ⟨trivial, a74027, trivial⟩

theorem a74029 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1850.g74029 ⟨trivial, a74028, trivial, trivial, trivial, trivial⟩

theorem a74030 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1850.g74030 ⟨a74029, trivial, trivial, trivial, trivial⟩

theorem a74031 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1850.g74031 ⟨a74030, trivial, trivial, trivial, trivial⟩

theorem a74032 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1850.g74032 ⟨a74031, a74025, trivial⟩

theorem a74033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1850.g74033 ⟨trivial, trivial, trivial, trivial⟩

theorem a74034 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1850.g74034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a74035 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1850.g74035 ⟨trivial, trivial, trivial⟩

theorem a74036 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1850.g74036 ⟨a74035, trivial⟩

theorem a74037 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1850.g74037 ⟨trivial, a74036, trivial⟩

theorem a74038 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1850.g74038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74039 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1850.g74039 ⟨a74038, a74037, trivial, trivial, trivial, a74034, trivial⟩

theorem a74040 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1851.g74040 ⟨a74039, trivial, trivial, a74033, trivial⟩

theorem a74041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1851.g74041 ⟨a74040, a74032, trivial⟩

theorem a74042 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1851.g74042 ⟨a74041, trivial⟩

theorem a74043 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1851.g74043 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74044 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1851.g74044 ⟨a74043, trivial, trivial⟩

theorem a74045 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1851.g74045 ⟨a74044, trivial, trivial⟩

theorem a74046 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1851.g74046 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74047 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1851.g74047 ⟨a74046, a74045, trivial⟩

theorem a74048 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1851.g74048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74049 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1851.g74049 ⟨a74048, trivial, trivial⟩

theorem a74050 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1851.g74050 ⟨trivial, a74049, trivial⟩

theorem a74051 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1851.g74051 ⟨trivial, trivial, trivial, trivial⟩

theorem a74052 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1851.g74052 ⟨trivial, a74051, trivial⟩

theorem a74053 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1851.g74053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74054 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1851.g74054 ⟨a74053, a74052, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74055 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1851.g74055 ⟨a74054, a74050, a74047, trivial⟩

theorem a74056 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1851.g74056 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74057 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1851.g74057 ⟨a74056, trivial, trivial⟩

theorem a74058 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1851.g74058 ⟨trivial, trivial, trivial⟩

theorem a74059 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1851.g74059 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74060 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1851.g74060 ⟨a74059, a74058, trivial⟩

theorem a74061 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1851.g74061 ⟨trivial, a74060, trivial⟩

theorem a74062 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1851.g74062 ⟨trivial, a74061, a74057, trivial⟩

theorem a74063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1851.g74063 ⟨trivial, trivial, trivial⟩

theorem a74064 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1851.g74064 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74065 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1851.g74065 ⟨a74064, a74063, trivial⟩

theorem a74066 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1851.g74066 ⟨trivial, trivial, trivial⟩

theorem a74067 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1851.g74067 ⟨trivial, a74066, trivial⟩

theorem a74068 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1851.g74068 ⟨trivial, a74067, trivial⟩

theorem a74069 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1851.g74069 ⟨trivial, trivial, trivial, trivial⟩

theorem a74070 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1851.g74070 ⟨trivial, a74069, trivial⟩

theorem a74071 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1851.g74071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74072 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1851.g74072 ⟨a74071, a74070, trivial, trivial, trivial, trivial⟩

theorem a74073 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1851.g74073 ⟨a74072, a74068, a74065, trivial⟩

theorem a74074 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1851.g74074 ⟨a74073, trivial⟩

theorem a74075 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1851.g74075 ⟨trivial, trivial, trivial, trivial⟩

theorem a74076 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1851.g74076 ⟨trivial, trivial, trivial⟩

theorem a74077 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1851.g74077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a74078 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1851.g74078 ⟨a74077, a74076, trivial, a74075, trivial⟩

theorem a74079 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1851.g74079 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
