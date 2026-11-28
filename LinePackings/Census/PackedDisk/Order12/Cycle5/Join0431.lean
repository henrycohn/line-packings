module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1724
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1725
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1726
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1727
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0430

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a68960 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1724.g68960 ⟨a68959, a68948, trivial⟩

theorem a68961 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1724.g68961 ⟨a68960, trivial⟩

theorem a68962 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1724.g68962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1724.g68963 ⟨trivial, trivial, trivial, a68962, trivial⟩

theorem a68964 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1724.g68964 ⟨trivial, a68963, trivial⟩

theorem a68965 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1724.g68965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68966 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1724.g68966 ⟨a68965, a68964, trivial, trivial, trivial⟩

theorem a68967 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1724.g68967 ⟨trivial, a68966, trivial⟩

theorem a68968 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1724.g68968 ⟨a68967, trivial⟩

theorem a68969 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1724.g68969 ⟨a68968, a68961, a68932, trivial, trivial⟩

theorem a68970 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1724.g68970 ⟨a68969, a68927, trivial⟩

theorem a68971 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1724.g68971 ⟨a68970, trivial⟩

theorem a68972 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1724.g68972 ⟨trivial, trivial, trivial, trivial⟩

theorem a68973 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1724.g68973 ⟨trivial, a68972, trivial⟩

theorem a68974 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1724.g68974 ⟨trivial, a68973, trivial, trivial, trivial⟩

theorem a68975 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1724.g68975 ⟨trivial, a68974, trivial⟩

theorem a68976 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1724.g68976 ⟨trivial, a68975, trivial⟩

theorem a68977 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1724.g68977 ⟨trivial, a68976, trivial, trivial, trivial, trivial, trivial⟩

theorem a68978 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1724.g68978 ⟨a68977, trivial, trivial⟩

theorem a68979 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1724.g68979 ⟨trivial, trivial, trivial, trivial⟩

theorem a68980 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1724.g68980 ⟨trivial, trivial, a68979, trivial⟩

theorem a68981 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1724.g68981 ⟨trivial, a68980, trivial⟩

theorem a68982 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1724.g68982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68983 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1724.g68983 ⟨a68982, a68981, trivial, trivial, trivial⟩

theorem a68984 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1724.g68984 ⟨a68983, trivial⟩

theorem a68985 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1724.g68985 ⟨trivial, trivial, trivial, trivial⟩

theorem a68986 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1724.g68986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1724.g68987 ⟨a68986, trivial, a68985, trivial⟩

theorem a68988 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1724.g68988 ⟨trivial, a68987, trivial⟩

theorem a68989 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1724.g68989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68990 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1724.g68990 ⟨a68989, a68988, trivial, trivial, trivial⟩

theorem a68991 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1724.g68991 ⟨a68990, trivial⟩

theorem a68992 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1724.g68992 ⟨trivial, a68991, a68984, trivial⟩

theorem a68993 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1724.g68993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a68994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1724.g68994 ⟨trivial, trivial, a68993, trivial⟩

theorem a68995 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1724.g68995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a68994, trivial⟩

theorem a68996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1724.g68996 ⟨a68995, trivial, trivial, trivial⟩

theorem a68997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1724.g68997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a68998 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1724.g68998 ⟨trivial, trivial, trivial, trivial, trivial, a68997, trivial⟩

theorem a68999 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1724.g68999 ⟨a68998, a68996, trivial⟩

theorem a69000 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69000 ⟨trivial, a68999, trivial⟩

theorem a69001 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1725.g69001 ⟨trivial, trivial, trivial, trivial⟩

theorem a69002 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1725.g69002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69003 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1725.g69003 ⟨trivial, trivial, a69002, trivial⟩

theorem a69004 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69004 ⟨trivial, a69003, trivial⟩

theorem a69005 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1725.g69005 ⟨trivial, a69004, trivial, trivial, trivial, trivial, a69001, trivial⟩

theorem a69006 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1725.g69006 ⟨a69005, a69000, trivial, trivial⟩

theorem a69007 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69007 ⟨trivial, a69006, trivial⟩

theorem a69008 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1725.g69008 ⟨trivial, trivial, trivial⟩

theorem a69009 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69009 ⟨trivial, a69008, trivial⟩

theorem a69010 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1725.g69010 ⟨trivial, a69009, trivial, trivial⟩

theorem a69011 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1725.g69011 ⟨trivial, trivial, trivial, trivial⟩

theorem a69012 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1725.g69012 ⟨trivial, a69011, trivial, trivial, trivial⟩

theorem a69013 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1725.g69013 ⟨trivial, trivial, a69012, trivial⟩

theorem a69014 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69014 ⟨trivial, a69013, trivial⟩

theorem a69015 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1725.g69015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69016 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1725.g69016 ⟨a69015, a69014, trivial, trivial, trivial⟩

theorem a69017 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1725.g69017 ⟨a69016, trivial⟩

theorem a69018 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1725.g69018 ⟨trivial, a69017, trivial, trivial, trivial, a69010, trivial⟩

theorem a69019 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1725.g69019 ⟨a69018, a69007, a68992, trivial, a68978, trivial⟩

theorem a69020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1725.g69020 ⟨a69019, trivial, trivial⟩

theorem a69021 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1725.g69021 ⟨a69020, a68971, trivial⟩

theorem a69022 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1725.g69022 ⟨trivial, trivial, trivial⟩

theorem a69023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1725.g69023 ⟨trivial, trivial, trivial, trivial⟩

theorem a69024 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1725.g69024 ⟨a69023, trivial⟩

theorem a69025 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1725.g69025 ⟨trivial, a69024, trivial, trivial⟩

theorem a69026 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1725.g69026 ⟨trivial, trivial, a69025, trivial⟩

theorem a69027 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1725.g69027 ⟨trivial, trivial, a69026, trivial⟩

theorem a69028 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1725.g69028 ⟨trivial, trivial, trivial⟩

theorem a69029 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69029 ⟨trivial, a69028, trivial⟩

theorem a69030 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1725.g69030 ⟨trivial, a69029, trivial, trivial⟩

theorem a69031 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1725.g69031 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69032 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1725.g69032 ⟨trivial, trivial, a69031, trivial⟩

theorem a69033 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69033 ⟨trivial, a69032, trivial⟩

theorem a69034 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1725.g69034 ⟨trivial, a69033, trivial, trivial, trivial⟩

theorem a69035 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69035 ⟨trivial, a69034, trivial⟩

theorem a69036 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1725.g69036 ⟨trivial, a69035, trivial⟩

theorem a69037 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1725.g69037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69038 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 31 Block1725.g69038 ⟨a69037, a69036, a69030, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69039 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1725.g69039 ⟨a69038, a69027, trivial, trivial, a69022, trivial⟩

theorem a69040 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1726.g69040 ⟨a69039, trivial, trivial⟩

theorem a69041 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1726.g69041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69042 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1726.g69042 ⟨a69041, trivial, trivial, trivial⟩

theorem a69043 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1726.g69043 ⟨trivial, trivial, trivial⟩

theorem a69044 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69044 ⟨trivial, a69043, trivial⟩

theorem a69045 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1726.g69045 ⟨trivial, a69044, trivial, trivial, trivial, trivial, trivial⟩

theorem a69046 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1726.g69046 ⟨a69045, trivial, trivial⟩

theorem a69047 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69047 ⟨trivial, a69046, trivial⟩

theorem a69048 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1726.g69048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69049 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1726.g69049 ⟨a69048, a69047, trivial, trivial, a69042, trivial⟩

theorem a69050 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1726.g69050 ⟨a69049, a69040, trivial⟩

theorem a69051 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1726.g69051 ⟨trivial, trivial, trivial, trivial⟩

theorem a69052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69052 ⟨trivial, a69051, trivial⟩

theorem a69053 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1726.g69053 ⟨trivial, trivial, trivial, trivial⟩

theorem a69054 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1726.g69054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69055 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1726.g69055 ⟨a69054, a69053, trivial⟩

theorem a69056 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69056 ⟨trivial, a69055, trivial⟩

theorem a69057 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1726.g69057 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69058 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1726.g69058 ⟨trivial, trivial, a69057, trivial⟩

theorem a69059 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69059 ⟨trivial, a69058, trivial⟩

theorem a69060 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1726.g69060 ⟨trivial, a69059, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69061 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1726.g69061 ⟨a69060, a69056, trivial, trivial, trivial, a69052, trivial⟩

theorem a69062 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1726.g69062 ⟨a69061, trivial, trivial⟩

theorem a69063 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1726.g69063 ⟨trivial, trivial, trivial⟩

theorem a69064 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69064 ⟨trivial, a69063, trivial⟩

theorem a69065 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1726.g69065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1726.g69066 ⟨a69065, a69064, trivial, trivial⟩

theorem a69067 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1726.g69067 ⟨trivial, trivial, trivial, trivial⟩

theorem a69068 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1726.g69068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1726.g69069 ⟨a69068, a69067, trivial⟩

theorem a69070 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69070 ⟨trivial, a69069, trivial⟩

theorem a69071 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1726.g69071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69072 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1726.g69072 ⟨a69071, a69070, trivial, trivial⟩

theorem a69073 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69073 ⟨trivial, a69072, trivial⟩

theorem a69074 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1726.g69074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69075 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1726.g69075 ⟨a69074, a69073, trivial, trivial, a69066, trivial⟩

theorem a69076 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1726.g69076 ⟨a69075, a69062, trivial⟩

theorem a69077 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1726.g69077 ⟨trivial, a69076, trivial⟩

theorem a69078 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1726.g69078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69079 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1726.g69079 ⟨a69078, trivial, trivial⟩

theorem a69080 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1727.g69080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69081 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1727.g69081 ⟨a69080, trivial, trivial⟩

theorem a69082 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69082 ⟨trivial, a69081, trivial⟩

theorem a69083 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1727.g69083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69084 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1727.g69084 ⟨a69083, a69082, a69079, trivial⟩

theorem a69085 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1727.g69085 ⟨trivial, trivial, trivial, trivial⟩

theorem a69086 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1727.g69086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69087 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1727.g69087 ⟨a69086, trivial, trivial, trivial⟩

theorem a69088 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1727.g69088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69089 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1727.g69089 ⟨a69088, a69087, trivial⟩

theorem a69090 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69090 ⟨trivial, a69089, trivial⟩

theorem a69091 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1727.g69091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69092 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1727.g69092 ⟨a69091, a69090, trivial, trivial⟩

theorem a69093 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1727.g69093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69094 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1727.g69094 ⟨a69093, trivial, trivial, trivial⟩

theorem a69095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69095 ⟨trivial, a69094, trivial⟩

theorem a69096 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69096 ⟨trivial, a69095, trivial⟩

theorem a69097 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1727.g69097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69098 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1727.g69098 ⟨a69097, a69096, trivial, trivial⟩

theorem a69099 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69099 ⟨trivial, a69098, trivial⟩

theorem a69100 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1727.g69100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69101 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69101 ⟨trivial, a69100, trivial⟩

theorem a69102 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1727.g69102 ⟨trivial, a69101, trivial, trivial, trivial, trivial, trivial⟩

theorem a69103 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1727.g69103 ⟨a69102, a69099, a69092, trivial⟩

theorem a69104 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69104 ⟨trivial, a69103, trivial⟩

theorem a69105 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1727.g69105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69106 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1727.g69106 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69107 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1727.g69107 ⟨a69106, trivial⟩

theorem a69108 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1727.g69108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69109 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69109 ⟨trivial, a69108, trivial⟩

theorem a69110 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1727.g69110 ⟨trivial, a69109, trivial, trivial, trivial⟩

theorem a69111 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1727.g69111 ⟨a69110, trivial⟩

theorem a69112 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1727.g69112 ⟨trivial, a69111, a69107, trivial⟩

theorem a69113 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1727.g69113 ⟨trivial, trivial, trivial⟩

theorem a69114 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69114 ⟨trivial, a69113, trivial⟩

theorem a69115 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1727.g69115 ⟨trivial, a69114, trivial, trivial, trivial⟩

theorem a69116 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1727.g69116 ⟨trivial, trivial, trivial⟩

theorem a69117 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69117 ⟨trivial, a69116, trivial⟩

theorem a69118 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1727.g69118 ⟨trivial, a69117, trivial, trivial, trivial⟩

theorem a69119 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1727.g69119 ⟨trivial, a69118, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
