module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0224
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0225
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0226
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0227
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0055

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a8960 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0224.g8960 ⟨trivial, trivial, trivial, trivial, a8959, trivial⟩

theorem a8961 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0224.g8961 ⟨a8960, a8958, trivial⟩

theorem a8962 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8962 ⟨trivial, a8961, trivial⟩

theorem a8963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0224.g8963 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8964 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8964 ⟨trivial, a8963, trivial⟩

theorem a8965 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0224.g8965 ⟨trivial, trivial, a8964, trivial⟩

theorem a8966 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0224.g8966 ⟨trivial, trivial, trivial, trivial⟩

theorem a8967 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0224.g8967 ⟨trivial, trivial, a8966, trivial⟩

theorem a8968 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8968 ⟨trivial, a8967, trivial⟩

theorem a8969 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0224.g8969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8970 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0224.g8970 ⟨a8969, a8968, trivial, trivial, trivial, trivial, trivial, a8965, trivial⟩

theorem a8971 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0224.g8971 ⟨a8970, a8962, a8954, trivial, trivial⟩

theorem a8972 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0224.g8972 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8973 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8973 ⟨trivial, a8972, trivial⟩

theorem a8974 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0224.g8974 ⟨a8973, a8971, trivial⟩

theorem a8975 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0224.g8975 ⟨trivial, trivial, trivial, trivial⟩

theorem a8976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0224.g8976 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a8977 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8977 ⟨trivial, a8976, trivial⟩

theorem a8978 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0224.g8978 ⟨trivial, trivial, a8977, trivial⟩

theorem a8979 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8979 ⟨trivial, a8978, trivial⟩

theorem a8980 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0224.g8980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8981 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0224.g8981 ⟨a8980, a8979, trivial, a8975, trivial, trivial⟩

theorem a8982 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0224.g8982 ⟨trivial, trivial, trivial, trivial⟩

theorem a8983 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0224.g8983 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8984 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8984 ⟨trivial, a8983, trivial⟩

theorem a8985 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0224.g8985 ⟨trivial, trivial, a8984, trivial⟩

theorem a8986 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8986 ⟨trivial, a8985, trivial⟩

theorem a8987 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0224.g8987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8988 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0224.g8988 ⟨a8987, a8986, trivial, trivial, trivial, trivial⟩

theorem a8989 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8989 ⟨trivial, a8988, trivial⟩

theorem a8990 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0224.g8990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a8991 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 94 Block0224.g8991 ⟨a8990, a8989, trivial, a8982, trivial, trivial, trivial, trivial, a8981, trivial⟩

theorem a8992 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0224.g8992 ⟨a8991, a8974, trivial, a8952, a8946, trivial, trivial, a8942, trivial⟩

theorem a8993 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0224.g8993 ⟨a8992, a8925, a8864, trivial, trivial⟩

theorem a8994 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0224.g8994 ⟨trivial, trivial, trivial, trivial⟩

theorem a8995 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0224.g8995 ⟨a8994, trivial, trivial⟩

theorem a8996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0224.g8996 ⟨trivial, trivial, trivial⟩

theorem a8997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0224.g8997 ⟨trivial, trivial, trivial⟩

theorem a8998 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0224.g8998 ⟨trivial, a8997, trivial⟩

theorem a8999 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0224.g8999 ⟨trivial, a8998, a8996, trivial⟩

theorem a9000 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0225.g9000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9001 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0225.g9001 ⟨a9000, a8999, trivial⟩

theorem a9002 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0225.g9002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9003 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0225.g9003 ⟨trivial, trivial, trivial, a9002, trivial⟩

theorem a9004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0225.g9004 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9005 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0225.g9005 ⟨a9004, a9003, trivial⟩

theorem a9006 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0225.g9006 ⟨trivial, trivial, trivial, trivial⟩

theorem a9007 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0225.g9007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9006, trivial⟩

theorem a9008 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0225.g9008 ⟨a9007, trivial, a9005, trivial⟩

theorem a9009 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0225.g9009 ⟨trivial, trivial, trivial, trivial⟩

theorem a9010 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0225.g9010 ⟨trivial, a9009, trivial⟩

theorem a9011 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0225.g9011 ⟨trivial, trivial, trivial⟩

theorem a9012 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0225.g9012 ⟨trivial, a9011, trivial⟩

theorem a9013 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0225.g9013 ⟨trivial, a9012, trivial, trivial⟩

theorem a9014 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0225.g9014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9015 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0225.g9015 ⟨trivial, a9014, trivial⟩

theorem a9016 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0225.g9016 ⟨trivial, trivial, trivial, trivial⟩

theorem a9017 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0225.g9017 ⟨trivial, trivial, trivial, trivial, trivial, a9016, trivial⟩

theorem a9018 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0225.g9018 ⟨a9017, trivial, a9015, trivial⟩

theorem a9019 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0225.g9019 ⟨trivial, a9018, trivial⟩

theorem a9020 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0225.g9020 ⟨trivial, trivial, trivial, trivial⟩

theorem a9021 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0225.g9021 ⟨trivial, trivial, trivial, a9020, trivial⟩

theorem a9022 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0225.g9022 ⟨trivial, trivial, trivial, trivial⟩

theorem a9023 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0225.g9023 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9024 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0225.g9024 ⟨trivial, a9023, trivial⟩

theorem a9025 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0225.g9025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9026 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0225.g9026 ⟨a9025, a9024, a9022, trivial, trivial, trivial, a9021, trivial⟩

theorem a9027 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0225.g9027 ⟨a9026, a9019, a9013, a9010, trivial, trivial, a9008, trivial⟩

theorem a9028 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0225.g9028 ⟨a9027, trivial, a9001, trivial, trivial⟩

theorem a9029 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0225.g9029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9030 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0225.g9030 ⟨a9029, trivial, trivial, trivial, trivial⟩

theorem a9031 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0225.g9031 ⟨trivial, a9030, trivial⟩

theorem a9032 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0225.g9032 ⟨a9031, a9028, trivial⟩

theorem a9033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0225.g9033 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9034 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0225.g9034 ⟨trivial, a9033, trivial⟩

theorem a9035 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0225.g9035 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9036 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0225.g9036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9037 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0225.g9037 ⟨trivial, a9036, trivial⟩

theorem a9038 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0225.g9038 ⟨trivial, trivial, a9037, trivial⟩

theorem a9039 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0225.g9039 ⟨trivial, trivial, trivial, trivial⟩

theorem a9040 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9040 ⟨trivial, a9039, trivial⟩

theorem a9041 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0226.g9041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9042 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0226.g9042 ⟨a9041, a9040, trivial, trivial, trivial, trivial, trivial, a9038, trivial⟩

theorem a9043 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 9 Block0226.g9043 ⟨a9042, trivial, a9035, a9034, trivial, trivial⟩

theorem a9044 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0226.g9044 ⟨trivial, trivial, trivial, trivial⟩

theorem a9045 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0226.g9045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9046 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9046 ⟨trivial, a9045, trivial⟩

theorem a9047 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0226.g9047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9048 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0226.g9048 ⟨a9047, trivial, a9046, trivial⟩

theorem a9049 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9049 ⟨trivial, a9048, trivial⟩

theorem a9050 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0226.g9050 ⟨trivial, trivial, trivial⟩

theorem a9051 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0226.g9051 ⟨trivial, trivial, trivial, a9050, trivial⟩

theorem a9052 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0226.g9052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9053 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9053 ⟨trivial, a9052, trivial⟩

theorem a9054 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0226.g9054 ⟨trivial, a9053, trivial, trivial, trivial, trivial, trivial, a9051, trivial⟩

theorem a9055 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0226.g9055 ⟨a9054, a9049, trivial, a9044, trivial, trivial⟩

theorem a9056 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9056 ⟨trivial, a9055, trivial⟩

theorem a9057 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0226.g9057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9058 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0226.g9058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9059 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9059 ⟨trivial, a9058, trivial⟩

theorem a9060 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0226.g9060 ⟨trivial, a9059, trivial, trivial, trivial, trivial, trivial⟩

theorem a9061 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9061 ⟨trivial, a9060, trivial⟩

theorem a9062 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0226.g9062 ⟨trivial, a9061, trivial, trivial, trivial, trivial, trivial, a9057, trivial⟩

theorem a9063 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0226.g9063 ⟨a9062, a9056, trivial, trivial, trivial, trivial, a9043, trivial⟩

theorem a9064 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0226.g9064 ⟨a9063, a9032, a8995, trivial, trivial⟩

theorem a9065 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0226.g9065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9066 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0226.g9066 ⟨a9065, trivial, trivial, trivial, trivial⟩

theorem a9067 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9067 ⟨trivial, a9066, trivial⟩

theorem a9068 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0226.g9068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9069 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0226.g9069 ⟨a9068, a9067, trivial, trivial, trivial⟩

theorem a9070 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0226.g9070 ⟨trivial, a9069, trivial⟩

theorem a9071 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0226.g9071 ⟨a9070, a9064, trivial⟩

theorem a9072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0226.g9072 ⟨trivial, trivial, trivial, trivial⟩

theorem a9073 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0226.g9073 ⟨trivial, trivial, trivial, a9072, trivial⟩

theorem a9074 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0226.g9074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9075 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0226.g9075 ⟨a9074, trivial, trivial, trivial⟩

theorem a9076 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0226.g9076 ⟨trivial, trivial, a9075, trivial⟩

theorem a9077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0226.g9077 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9078 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0226.g9078 ⟨trivial, trivial, a9077, trivial⟩

theorem a9079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0226.g9079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9080 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0227.g9080 ⟨trivial, a9079, trivial⟩

theorem a9081 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0227.g9081 ⟨trivial, trivial, a9080, trivial⟩

theorem a9082 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0227.g9082 ⟨trivial, trivial, trivial, trivial⟩

theorem a9083 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0227.g9083 ⟨trivial, trivial, trivial, trivial⟩

theorem a9084 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0227.g9084 ⟨trivial, a9083, trivial⟩

theorem a9085 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0227.g9085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9086 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0227.g9086 ⟨a9085, a9084, a9082, trivial, trivial, trivial, trivial, a9081, trivial⟩

theorem a9087 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0227.g9087 ⟨a9086, trivial, a9078, trivial, trivial⟩

theorem a9088 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0227.g9088 ⟨trivial, a9087, trivial⟩

theorem a9089 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0227.g9089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9090 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0227.g9090 ⟨a9089, trivial, trivial, trivial, trivial, trivial⟩

theorem a9091 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0227.g9091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9092 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0227.g9092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9093 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0227.g9093 ⟨trivial, trivial, a9092, trivial⟩

theorem a9094 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0227.g9094 ⟨trivial, trivial, trivial, trivial⟩

theorem a9095 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0227.g9095 ⟨trivial, a9094, trivial⟩

theorem a9096 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0227.g9096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9097 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0227.g9097 ⟨a9096, a9095, trivial, trivial, trivial, trivial⟩

theorem a9098 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0227.g9098 ⟨trivial, a9097, trivial⟩

theorem a9099 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0227.g9099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9100 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0227.g9100 ⟨a9099, a9098, a9093, trivial, a9091, trivial, trivial, trivial, a9090, trivial⟩

theorem a9101 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0227.g9101 ⟨a9100, a9088, a9076, a9073, trivial, trivial⟩

theorem a9102 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0227.g9102 ⟨trivial, trivial, trivial⟩

theorem a9103 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0227.g9103 ⟨trivial, trivial, trivial, trivial⟩

theorem a9104 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0227.g9104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9105 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0227.g9105 ⟨a9104, trivial, trivial, trivial, trivial⟩

theorem a9106 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0227.g9106 ⟨trivial, trivial, a9105, trivial⟩

theorem a9107 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0227.g9107 ⟨trivial, trivial, trivial, trivial⟩

theorem a9108 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0227.g9108 ⟨trivial, trivial, trivial⟩

theorem a9109 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0227.g9109 ⟨trivial, trivial, trivial⟩

theorem a9110 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0227.g9110 ⟨trivial, a9109, trivial⟩

theorem a9111 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0227.g9111 ⟨trivial, a9110, a9108, trivial⟩

theorem a9112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0227.g9112 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9113 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0227.g9113 ⟨trivial, a9112, trivial⟩

theorem a9114 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0227.g9114 ⟨trivial, trivial, a9113, trivial⟩

theorem a9115 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0227.g9115 ⟨trivial, trivial, trivial, trivial⟩

theorem a9116 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0227.g9116 ⟨trivial, trivial, trivial, trivial⟩

theorem a9117 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0227.g9117 ⟨trivial, a9116, trivial⟩

theorem a9118 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0227.g9118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9119 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0227.g9119 ⟨a9118, a9117, a9115, trivial, trivial, trivial, trivial, a9114, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
