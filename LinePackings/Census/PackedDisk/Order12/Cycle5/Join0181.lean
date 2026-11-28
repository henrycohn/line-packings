module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0724
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0725
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0726
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0727
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0180

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a28960 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0724.g28960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28961 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0724.g28961 ⟨a28960, trivial, trivial, trivial, trivial, a28959, trivial⟩

theorem a28962 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0724.g28962 ⟨a28961, a28956, trivial⟩

theorem a28963 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0724.g28963 ⟨trivial, a28962, trivial⟩

theorem a28964 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0724.g28964 ⟨trivial, trivial, trivial, trivial⟩

theorem a28965 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0724.g28965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0724.g28966 ⟨trivial, trivial, trivial, trivial⟩

theorem a28967 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0724.g28967 ⟨trivial, a28966, trivial⟩

theorem a28968 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0724.g28968 ⟨trivial, a28967, trivial⟩

theorem a28969 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0724.g28969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28970 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0724.g28970 ⟨a28969, trivial, a28968, trivial⟩

theorem a28971 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0724.g28971 ⟨trivial, a28970, trivial⟩

theorem a28972 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0724.g28972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28973 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0724.g28973 ⟨a28972, a28971, trivial, a28965, trivial, trivial, trivial, a28964, trivial⟩

theorem a28974 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0724.g28974 ⟨a28973, a28963, trivial, trivial⟩

theorem a28975 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0724.g28975 ⟨trivial, trivial, trivial⟩

theorem a28976 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0724.g28976 ⟨trivial, trivial, trivial⟩

theorem a28977 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0724.g28977 ⟨trivial, trivial, a28976, trivial⟩

theorem a28978 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0724.g28978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28979 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0724.g28979 ⟨a28978, trivial, trivial⟩

theorem a28980 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0724.g28980 ⟨trivial, trivial, trivial, trivial⟩

theorem a28981 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0724.g28981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a28980, trivial⟩

theorem a28982 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0724.g28982 ⟨a28981, trivial, a28979, trivial⟩

theorem a28983 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0724.g28983 ⟨trivial, a28982, trivial⟩

theorem a28984 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0724.g28984 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28985 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0724.g28985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28986 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0724.g28986 ⟨trivial, a28985, trivial⟩

theorem a28987 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0724.g28987 ⟨trivial, a28986, trivial, trivial, trivial, trivial, trivial, a28984, trivial⟩

theorem a28988 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0724.g28988 ⟨a28987, a28983, a28977, trivial, trivial⟩

theorem a28989 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0724.g28989 ⟨trivial, a28988, trivial⟩

theorem a28990 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0724.g28990 ⟨trivial, trivial, trivial, trivial⟩

theorem a28991 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0724.g28991 ⟨a28990, a28989, trivial⟩

theorem a28992 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0724.g28992 ⟨trivial, trivial, trivial⟩

theorem a28993 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0724.g28993 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28994 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0724.g28994 ⟨a28993, a28992, trivial⟩

theorem a28995 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0724.g28995 ⟨trivial, trivial, trivial, trivial⟩

theorem a28996 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0724.g28996 ⟨trivial, trivial, trivial, trivial, trivial, a28995, trivial⟩

theorem a28997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0724.g28997 ⟨a28996, a28994, trivial⟩

theorem a28998 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0724.g28998 ⟨trivial, a28997, trivial⟩

theorem a28999 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0724.g28999 ⟨trivial, trivial, trivial, trivial⟩

theorem a29000 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29000 ⟨trivial, a28999, trivial⟩

theorem a29001 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0725.g29001 ⟨trivial, a29000, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29002 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0725.g29002 ⟨a29001, a28998, trivial, trivial⟩

theorem a29003 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29003 ⟨trivial, a29002, trivial⟩

theorem a29004 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0725.g29004 ⟨trivial, trivial, trivial, trivial⟩

theorem a29005 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29005 ⟨trivial, a29004, trivial⟩

theorem a29006 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0725.g29006 ⟨trivial, a29005, trivial, trivial, trivial⟩

theorem a29007 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0725.g29007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29008 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29008 ⟨trivial, a29007, trivial⟩

theorem a29009 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0725.g29009 ⟨trivial, a29008, trivial, trivial, trivial, trivial⟩

theorem a29010 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0725.g29010 ⟨a29009, trivial⟩

theorem a29011 : GoodAt (mkPar 12 5) tab12 [4, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29011 ⟨trivial, a29010, trivial⟩

theorem a29012 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0725.g29012 ⟨trivial, trivial, trivial, trivial⟩

theorem a29013 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29013 ⟨trivial, a29012, trivial⟩

theorem a29014 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0725.g29014 ⟨trivial, a29013, trivial, trivial, trivial⟩

theorem a29015 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29015 ⟨trivial, a29014, trivial⟩

theorem a29016 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 78 Block0725.g29016 ⟨trivial, a29015, a29011, trivial, trivial, trivial, a29006, trivial⟩

theorem a29017 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0725.g29017 ⟨a29016, a29003, a28991, a28975, trivial, trivial, a28974, trivial⟩

theorem a29018 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0725.g29018 ⟨a29017, a28950, a28898, trivial, trivial, a28830, trivial⟩

theorem a29019 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0725.g29019 ⟨a29018, trivial, trivial⟩

theorem a29020 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0725.g29020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0725.g29021 ⟨trivial, trivial, trivial, trivial, a29020, trivial⟩

theorem a29022 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0725.g29022 ⟨a29021, trivial, trivial⟩

theorem a29023 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29023 ⟨trivial, a29022, trivial⟩

theorem a29024 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0725.g29024 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29025 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0725.g29025 ⟨a29024, a29023, trivial⟩

theorem a29026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0725.g29026 ⟨trivial, trivial, trivial, trivial⟩

theorem a29027 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0725.g29027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a29026, trivial⟩

theorem a29028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0725.g29028 ⟨a29027, trivial, a29025, trivial⟩

theorem a29029 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0725.g29029 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29030 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0725.g29030 ⟨a29029, trivial, trivial⟩

theorem a29031 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29031 ⟨trivial, a29030, trivial⟩

theorem a29032 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0725.g29032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0725.g29033 ⟨a29032, trivial, trivial⟩

theorem a29034 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29034 ⟨trivial, a29033, trivial⟩

theorem a29035 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0725.g29035 ⟨trivial, a29034, trivial, trivial⟩

theorem a29036 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0725.g29036 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29037 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0725.g29037 ⟨a29036, a29035, trivial⟩

theorem a29038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0725.g29038 ⟨trivial, trivial, trivial⟩

theorem a29039 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0725.g29039 ⟨trivial, a29038, trivial⟩

theorem a29040 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0726.g29040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29041 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0726.g29041 ⟨a29040, a29039, trivial⟩

theorem a29042 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29042 ⟨trivial, a29041, trivial⟩

theorem a29043 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0726.g29043 ⟨trivial, trivial, trivial, trivial⟩

theorem a29044 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29044 ⟨trivial, a29043, trivial⟩

theorem a29045 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0726.g29045 ⟨trivial, trivial, a29044, trivial⟩

theorem a29046 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0726.g29046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29047 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0726.g29047 ⟨a29046, trivial, trivial, a29045, trivial⟩

theorem a29048 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0726.g29048 ⟨trivial, trivial, trivial⟩

theorem a29049 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0726.g29049 ⟨trivial, trivial, trivial⟩

theorem a29050 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0726.g29050 ⟨trivial, trivial, a29049, trivial⟩

theorem a29051 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29051 ⟨trivial, a29050, trivial⟩

theorem a29052 : GoodAt (mkPar 12 5) tab12 [9, 6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0726.g29052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29053 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 222 Block0726.g29053 ⟨a29052, a29051, trivial, trivial, a29048, trivial, trivial, trivial, trivial, a29047, trivial⟩

theorem a29054 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0726.g29054 ⟨a29053, a29042, a29037, a29031, trivial, trivial, a29028, trivial⟩

theorem a29055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0726.g29055 ⟨a29054, trivial, trivial⟩

theorem a29056 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29056 ⟨trivial, a29055, trivial⟩

theorem a29057 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0726.g29057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29058 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0726.g29058 ⟨a29057, trivial, trivial, trivial⟩

theorem a29059 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0726.g29059 ⟨trivial, trivial, trivial⟩

theorem a29060 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29060 ⟨trivial, a29059, trivial⟩

theorem a29061 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0726.g29061 ⟨trivial, a29060, trivial, trivial⟩

theorem a29062 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29062 ⟨trivial, a29061, trivial⟩

theorem a29063 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0726.g29063 ⟨trivial, a29062, trivial, trivial⟩

theorem a29064 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29064 ⟨trivial, a29063, trivial⟩

theorem a29065 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0726.g29065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29066 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0726.g29066 ⟨a29065, trivial, trivial⟩

theorem a29067 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29067 ⟨trivial, a29066, trivial⟩

theorem a29068 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0726.g29068 ⟨trivial, a29067, trivial, trivial⟩

theorem a29069 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0726.g29069 ⟨trivial, trivial, trivial⟩

theorem a29070 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29070 ⟨trivial, a29069, trivial⟩

theorem a29071 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0726.g29071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0726.g29072 ⟨a29071, a29070, trivial⟩

theorem a29073 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29073 ⟨trivial, a29072, trivial⟩

theorem a29074 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0726.g29074 ⟨trivial, trivial, trivial, trivial⟩

theorem a29075 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29075 ⟨trivial, a29074, trivial⟩

theorem a29076 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0726.g29076 ⟨trivial, a29075, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29077 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0726.g29077 ⟨a29076, a29073, trivial, trivial⟩

theorem a29078 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0726.g29078 ⟨trivial, a29077, trivial⟩

theorem a29079 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0726.g29079 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29080 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29080 ⟨trivial, a29079, trivial⟩

theorem a29081 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 767 Block0727.g29081 ⟨trivial, a29080, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29082 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0727.g29082 ⟨a29081, a29078, trivial, a29068, a29064, trivial, trivial, a29058, trivial⟩

theorem a29083 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0727.g29083 ⟨a29082, a29056, trivial, trivial⟩

theorem a29084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0727.g29084 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29085 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0727.g29085 ⟨a29084, trivial, trivial⟩

theorem a29086 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0727.g29086 ⟨trivial, trivial, trivial, trivial⟩

theorem a29087 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0727.g29087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a29086, trivial⟩

theorem a29088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0727.g29088 ⟨a29087, trivial, a29085, trivial⟩

theorem a29089 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0727.g29089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29090 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0727.g29090 ⟨a29089, trivial, trivial⟩

theorem a29091 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29091 ⟨trivial, a29090, trivial⟩

theorem a29092 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29092 ⟨trivial, a29091, trivial⟩

theorem a29093 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29093 ⟨trivial, a29092, trivial⟩

theorem a29094 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0727.g29094 ⟨trivial, trivial, trivial⟩

theorem a29095 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0727.g29095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29096 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0727.g29096 ⟨a29095, a29094, trivial⟩

theorem a29097 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29097 ⟨trivial, a29096, trivial⟩

theorem a29098 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0727.g29098 ⟨trivial, trivial, trivial, trivial⟩

theorem a29099 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0727.g29099 ⟨trivial, trivial, trivial, a29098, trivial⟩

theorem a29100 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0727.g29100 ⟨trivial, trivial, trivial, trivial⟩

theorem a29101 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29101 ⟨trivial, a29100, trivial⟩

theorem a29102 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0727.g29102 ⟨trivial, a29101, trivial, trivial, trivial, trivial, trivial, trivial, a29099, trivial⟩

theorem a29103 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0727.g29103 ⟨a29102, a29097, a29093, trivial, trivial, trivial, a29088, trivial⟩

theorem a29104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0727.g29104 ⟨a29103, trivial, trivial⟩

theorem a29105 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29105 ⟨trivial, a29104, trivial⟩

theorem a29106 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0727.g29106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29107 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0727.g29107 ⟨a29106, trivial, trivial, trivial⟩

theorem a29108 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0727.g29108 ⟨trivial, trivial, trivial⟩

theorem a29109 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0727.g29109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29110 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0727.g29110 ⟨a29109, a29108, trivial⟩

theorem a29111 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29111 ⟨trivial, a29110, trivial⟩

theorem a29112 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0727.g29112 ⟨trivial, trivial, trivial, trivial⟩

theorem a29113 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29113 ⟨trivial, a29112, trivial⟩

theorem a29114 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0727.g29114 ⟨trivial, a29113, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29115 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0727.g29115 ⟨a29114, a29111, trivial, trivial⟩

theorem a29116 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0727.g29116 ⟨trivial, a29115, trivial⟩

theorem a29117 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0727.g29117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29118 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0727.g29118 ⟨a29117, a29116, trivial, trivial, trivial, trivial, a29107, trivial⟩

theorem a29119 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0727.g29119 ⟨a29118, a29105, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
