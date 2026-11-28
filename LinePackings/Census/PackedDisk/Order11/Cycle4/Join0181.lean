module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0724
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0725
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0726
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0727
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0180

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a28960 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28960 ⟨trivial, a28959, trivial⟩

theorem a28961 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0724.g28961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28962 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0724.g28962 ⟨a28961, a28960, a28956, trivial⟩

theorem a28963 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28963 ⟨trivial, a28962, trivial⟩

theorem a28964 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0724.g28964 ⟨a28963, a28952, trivial⟩

theorem a28965 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0724.g28965 ⟨trivial, trivial, trivial, trivial⟩

theorem a28966 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0724.g28966 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28967 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0724.g28967 ⟨trivial, trivial, trivial, a28966, trivial⟩

theorem a28968 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28968 ⟨trivial, a28967, trivial⟩

theorem a28969 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0724.g28969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28970 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0724.g28970 ⟨a28969, a28968, trivial, trivial, trivial, trivial, trivial⟩

theorem a28971 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0724.g28971 ⟨a28970, a28965, trivial⟩

theorem a28972 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0724.g28972 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28973 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28973 ⟨trivial, a28972, trivial⟩

theorem a28974 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0724.g28974 ⟨trivial, a28973, trivial, trivial, trivial⟩

theorem a28975 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28975 ⟨trivial, a28974, trivial⟩

theorem a28976 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0724.g28976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28977 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0724.g28977 ⟨a28976, a28975, trivial, trivial, trivial, trivial⟩

theorem a28978 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0724.g28978 ⟨a28977, a28971, trivial⟩

theorem a28979 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0724.g28979 ⟨trivial, trivial, trivial, trivial⟩

theorem a28980 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0724.g28980 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28981 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28981 ⟨trivial, a28980, trivial⟩

theorem a28982 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28982 ⟨trivial, a28981, trivial⟩

theorem a28983 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0724.g28983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a28984 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28984 ⟨trivial, a28983, trivial⟩

theorem a28985 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0724.g28985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28986 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 15 Block0724.g28986 ⟨a28985, a28984, a28982, trivial, trivial, trivial, trivial, trivial⟩

theorem a28987 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0724.g28987 ⟨a28986, a28979, trivial, trivial⟩

theorem a28988 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0724.g28988 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a28989 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0724.g28989 ⟨a28988, a28987, trivial⟩

theorem a28990 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28990 ⟨trivial, a28989, trivial⟩

theorem a28991 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0724.g28991 ⟨trivial, trivial, trivial, trivial⟩

theorem a28992 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28992 ⟨trivial, a28991, trivial⟩

theorem a28993 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0724.g28993 ⟨trivial, trivial, trivial, trivial⟩

theorem a28994 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0724.g28994 ⟨trivial, trivial, a28993, trivial⟩

theorem a28995 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0724.g28995 ⟨trivial, a28994, trivial⟩

theorem a28996 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0724.g28996 ⟨trivial, a28995, trivial, trivial, trivial, trivial, a28992, trivial⟩

theorem a28997 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0724.g28997 ⟨a28996, a28990, a28978, trivial⟩

theorem a28998 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0724.g28998 ⟨trivial, trivial, trivial, trivial⟩

theorem a28999 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0724.g28999 ⟨trivial, trivial, trivial, trivial⟩

theorem a29000 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0725.g29000 ⟨trivial, trivial, a28999, trivial⟩

theorem a29001 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0725.g29001 ⟨trivial, trivial, trivial, trivial⟩

theorem a29002 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0725.g29002 ⟨trivial, a29001, trivial⟩

theorem a29003 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 8 Block0725.g29003 ⟨trivial, a29002, a29000, a28998, trivial⟩

theorem a29004 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0725.g29004 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29005 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0725.g29005 ⟨a29004, trivial, trivial⟩

theorem a29006 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0725.g29006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29007 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0725.g29007 ⟨a29006, a29005, trivial⟩

theorem a29008 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0725.g29008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29009 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0725.g29009 ⟨a29008, trivial, trivial, trivial⟩

theorem a29010 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0725.g29010 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29011 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0725.g29011 ⟨a29010, a29009, trivial⟩

theorem a29012 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0725.g29012 ⟨trivial, a29011, trivial⟩

theorem a29013 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0725.g29013 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29014 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0725.g29014 ⟨a29013, a29012, a29007, trivial⟩

theorem a29015 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0725.g29015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29016 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0725.g29016 ⟨a29015, trivial⟩

theorem a29017 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0725.g29017 ⟨a29016, trivial⟩

theorem a29018 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0725.g29018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29019 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0725.g29019 ⟨a29018, trivial⟩

theorem a29020 : GoodAt (mkPar 11 4) tab11 [2, 4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0725.g29020 ⟨trivial, a29019, trivial, trivial⟩

theorem a29021 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0725.g29021 ⟨a29020, a29017, a29014, trivial⟩

theorem a29022 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0725.g29022 ⟨trivial, trivial, trivial, trivial⟩

theorem a29023 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0725.g29023 ⟨trivial, trivial, trivial, a29022, trivial⟩

theorem a29024 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0725.g29024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29025 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0725.g29025 ⟨trivial, a29024, trivial⟩

theorem a29026 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0725.g29026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29027 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0725.g29027 ⟨a29026, a29025, trivial, trivial, trivial, trivial, trivial⟩

theorem a29028 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0725.g29028 ⟨a29027, trivial, a29023, trivial⟩

theorem a29029 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0725.g29029 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29030 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0725.g29030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29031 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0725.g29031 ⟨trivial, a29030, trivial⟩

theorem a29032 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0725.g29032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29033 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0725.g29033 ⟨a29032, a29031, trivial, trivial, trivial, trivial⟩

theorem a29034 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0725.g29034 ⟨trivial, a29033, trivial⟩

theorem a29035 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0725.g29035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29036 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 11 Block0725.g29036 ⟨a29035, a29034, trivial, a29029, trivial, trivial, trivial⟩

theorem a29037 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0725.g29037 ⟨a29036, a29028, trivial⟩

theorem a29038 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0725.g29038 ⟨trivial, trivial, trivial, trivial⟩

theorem a29039 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0725.g29039 ⟨trivial, a29038, trivial⟩

theorem a29040 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0726.g29040 ⟨trivial, trivial, a29039, trivial⟩

theorem a29041 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0726.g29041 ⟨trivial, trivial, trivial, trivial⟩

theorem a29042 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0726.g29042 ⟨trivial, trivial, trivial, a29041, trivial⟩

theorem a29043 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0726.g29043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29044 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0726.g29044 ⟨a29043, trivial, trivial, trivial, trivial⟩

theorem a29045 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29045 ⟨trivial, a29044, trivial⟩

theorem a29046 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29046 ⟨trivial, a29045, trivial⟩

theorem a29047 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0726.g29047 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29048 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0726.g29048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29049 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29049 ⟨trivial, a29048, trivial⟩

theorem a29050 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0726.g29050 ⟨trivial, a29049, trivial, trivial⟩

theorem a29051 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0726.g29051 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29052 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29052 ⟨trivial, a29051, trivial⟩

theorem a29053 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0726.g29053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29054 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 11 Block0726.g29054 ⟨a29053, a29052, a29050, trivial, a29047, trivial, trivial, trivial⟩

theorem a29055 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0726.g29055 ⟨a29054, a29046, a29042, trivial, trivial⟩

theorem a29056 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0726.g29056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29057 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0726.g29057 ⟨a29056, trivial, trivial, trivial, trivial⟩

theorem a29058 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0726.g29058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29059 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0726.g29059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29060 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29060 ⟨trivial, a29059, trivial⟩

theorem a29061 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29061 ⟨trivial, a29060, trivial⟩

theorem a29062 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0726.g29062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29063 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29063 ⟨trivial, a29062, trivial⟩

theorem a29064 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0726.g29064 ⟨trivial, a29063, trivial, trivial, trivial, trivial⟩

theorem a29065 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29065 ⟨trivial, a29064, trivial⟩

theorem a29066 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0726.g29066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29067 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0726.g29067 ⟨a29066, a29065, a29061, a29058, trivial, trivial, a29057, trivial⟩

theorem a29068 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0726.g29068 ⟨a29067, a29055, trivial⟩

theorem a29069 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29069 ⟨trivial, a29068, trivial⟩

theorem a29070 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0726.g29070 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29071 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29071 ⟨trivial, a29070, trivial⟩

theorem a29072 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0726.g29072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29073 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0726.g29073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29074 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29074 ⟨trivial, a29073, trivial⟩

theorem a29075 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0726.g29075 ⟨trivial, a29074, a29072, trivial⟩

theorem a29076 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0726.g29076 ⟨trivial, a29075, trivial⟩

theorem a29077 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0726.g29077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29078 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0726.g29078 ⟨a29077, a29076, trivial, trivial, trivial, trivial, a29071, trivial⟩

theorem a29079 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0726.g29079 ⟨a29078, a29069, a29040, a29037, trivial⟩

theorem a29080 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0727.g29080 ⟨trivial, trivial, trivial⟩

theorem a29081 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29081 ⟨trivial, a29080, trivial⟩

theorem a29082 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0727.g29082 ⟨trivial, a29081, trivial, trivial, trivial⟩

theorem a29083 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29083 ⟨trivial, a29082, trivial⟩

theorem a29084 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0727.g29084 ⟨a29083, a29079, trivial⟩

theorem a29085 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0727.g29085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29086 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0727.g29086 ⟨a29085, trivial, trivial, trivial⟩

theorem a29087 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29087 ⟨trivial, a29086, trivial⟩

theorem a29088 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0727.g29088 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29089 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29089 ⟨trivial, a29088, trivial⟩

theorem a29090 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29090 ⟨trivial, a29089, trivial⟩

theorem a29091 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0727.g29091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29092 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0727.g29092 ⟨a29091, a29090, trivial, trivial, trivial⟩

theorem a29093 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29093 ⟨trivial, a29092, trivial⟩

theorem a29094 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29094 ⟨trivial, a29093, trivial⟩

theorem a29095 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0727.g29095 ⟨trivial, a29094, trivial, a29087, trivial⟩

theorem a29096 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0727.g29096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29097 : GoodAt (mkPar 11 4) tab11 [1, 3, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0727.g29097 ⟨a29096, trivial⟩

theorem a29098 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0727.g29098 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29099 : GoodAt (mkPar 11 4) tab11 [2, 3, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0727.g29099 ⟨a29098, trivial⟩

theorem a29100 : GoodAt (mkPar 11 4) tab11 [3, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0727.g29100 ⟨trivial, a29099, a29097, trivial, trivial⟩

theorem a29101 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0727.g29101 ⟨trivial, trivial, trivial, trivial⟩

theorem a29102 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29102 ⟨trivial, a29101, trivial⟩

theorem a29103 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0727.g29103 ⟨trivial, a29102, trivial, trivial, trivial⟩

theorem a29104 : GoodAt (mkPar 11 4) tab11 [4, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0727.g29104 ⟨trivial, trivial, a29103, trivial⟩

theorem a29105 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0727.g29105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29106 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0727.g29106 ⟨trivial, trivial, a29105, trivial⟩

theorem a29107 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0727.g29107 ⟨trivial, trivial, trivial, trivial⟩

theorem a29108 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0727.g29108 ⟨trivial, trivial, trivial⟩

theorem a29109 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29109 ⟨trivial, a29108, trivial⟩

theorem a29110 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0727.g29110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29111 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0727.g29111 ⟨a29110, a29109, trivial, trivial, trivial, trivial⟩

theorem a29112 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0727.g29112 ⟨trivial, trivial, trivial⟩

theorem a29113 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0727.g29113 ⟨trivial, a29112, trivial, trivial⟩

theorem a29114 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0727.g29114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29115 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0727.g29115 ⟨a29114, a29113, a29111, trivial⟩

theorem a29116 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29116 ⟨trivial, a29115, trivial⟩

theorem a29117 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0727.g29117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29118 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0727.g29118 ⟨a29117, a29116, a29107, trivial, a29106, trivial⟩

theorem a29119 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0727.g29119 ⟨trivial, a29118, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
