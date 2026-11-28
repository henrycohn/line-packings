module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1124
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1125
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1126
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1127
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0280

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a44960 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1124.g44960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44961 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1124.g44961 ⟨a44960, trivial, trivial, trivial, trivial⟩

theorem a44962 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1124.g44962 ⟨a44961, trivial, trivial⟩

theorem a44963 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1124.g44963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44964 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1124.g44964 ⟨a44963, a44962, trivial⟩

theorem a44965 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1124.g44965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44966 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1124.g44966 ⟨a44965, trivial, trivial⟩

theorem a44967 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1124.g44967 ⟨trivial, a44966, trivial⟩

theorem a44968 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1124.g44968 ⟨trivial, a44967, trivial, trivial⟩

theorem a44969 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1124.g44969 ⟨trivial, trivial, trivial⟩

theorem a44970 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1124.g44970 ⟨trivial, trivial, a44969, trivial⟩

theorem a44971 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1124.g44971 ⟨trivial, a44970, trivial⟩

theorem a44972 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1124.g44972 ⟨trivial, a44971, trivial, trivial⟩

theorem a44973 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1124.g44973 ⟨trivial, trivial, trivial⟩

theorem a44974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1124.g44974 ⟨trivial, trivial, a44973, trivial⟩

theorem a44975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1124.g44975 ⟨trivial, a44974, trivial⟩

theorem a44976 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1124.g44976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44977 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1124.g44977 ⟨a44976, a44975, trivial, trivial⟩

theorem a44978 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1124.g44978 ⟨trivial, a44977, trivial⟩

theorem a44979 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1124.g44979 ⟨trivial, a44978, a44972, trivial⟩

theorem a44980 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1124.g44980 ⟨trivial, a44979, trivial⟩

theorem a44981 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1124.g44981 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44982 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1124.g44982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44983 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1124.g44983 ⟨trivial, a44982, trivial⟩

theorem a44984 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1124.g44984 ⟨trivial, a44983, trivial, a44981, trivial⟩

theorem a44985 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1124.g44985 ⟨trivial, a44984, trivial⟩

theorem a44986 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1124.g44986 ⟨trivial, a44985, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44987 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1124.g44987 ⟨a44986, a44980, trivial, trivial, a44968, trivial⟩

theorem a44988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1124.g44988 ⟨a44987, trivial, trivial, a44964, trivial⟩

theorem a44989 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1124.g44989 ⟨a44988, a44959, trivial⟩

theorem a44990 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1124.g44990 ⟨trivial, trivial, trivial, trivial⟩

theorem a44991 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1124.g44991 ⟨a44990, trivial⟩

theorem a44992 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1124.g44992 ⟨trivial, a44991, trivial, trivial⟩

theorem a44993 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1124.g44993 ⟨trivial, trivial, trivial⟩

theorem a44994 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1124.g44994 ⟨trivial, trivial, a44993, trivial⟩

theorem a44995 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1124.g44995 ⟨trivial, a44994, trivial⟩

theorem a44996 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1124.g44996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44997 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 15 Block1124.g44997 ⟨a44996, a44995, a44992, trivial, trivial, trivial, trivial, trivial⟩

theorem a44998 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1124.g44998 ⟨a44997, trivial, trivial, trivial⟩

theorem a44999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1124.g44999 ⟨a44998, trivial, trivial⟩

theorem a45000 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1125.g45000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45001 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1125.g45001 ⟨a45000, trivial, trivial⟩

theorem a45002 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45002 ⟨trivial, a45001, trivial⟩

theorem a45003 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1125.g45003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45004 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1125.g45004 ⟨a45003, a45002, trivial, trivial, trivial, trivial⟩

theorem a45005 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1125.g45005 ⟨a45004, a44999, trivial⟩

theorem a45006 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1125.g45006 ⟨trivial, trivial, trivial⟩

theorem a45007 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45007 ⟨trivial, a45006, trivial⟩

theorem a45008 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1125.g45008 ⟨trivial, trivial, trivial, trivial⟩

theorem a45009 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1125.g45009 ⟨trivial, trivial, trivial, trivial⟩

theorem a45010 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45010 ⟨trivial, a45009, trivial⟩

theorem a45011 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1125.g45011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45012 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1125.g45012 ⟨a45011, a45010, trivial, trivial, trivial, a45008, trivial⟩

theorem a45013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1125.g45013 ⟨a45012, a45007, a45005, trivial⟩

theorem a45014 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1125.g45014 ⟨trivial, trivial, trivial⟩

theorem a45015 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1125.g45015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45016 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1125.g45016 ⟨a45015, trivial, a45014, trivial⟩

theorem a45017 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45017 ⟨trivial, a45016, trivial⟩

theorem a45018 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1125.g45018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45019 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45019 ⟨trivial, a45018, trivial⟩

theorem a45020 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1125.g45020 ⟨trivial, a45019, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1125.g45021 ⟨a45020, a45017, trivial, trivial, trivial⟩

theorem a45022 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1125.g45022 ⟨a45021, trivial, trivial⟩

theorem a45023 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1125.g45023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45024 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1125.g45024 ⟨a45023, trivial, trivial, trivial⟩

theorem a45025 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45025 ⟨trivial, a45024, trivial⟩

theorem a45026 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1125.g45026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45027 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1125.g45027 ⟨a45026, a45025, trivial, trivial⟩

theorem a45028 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45028 ⟨trivial, a45027, trivial⟩

theorem a45029 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1125.g45029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45030 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1125.g45030 ⟨a45029, a45028, trivial, trivial, trivial, trivial⟩

theorem a45031 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1125.g45031 ⟨a45030, a45022, trivial⟩

theorem a45032 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1125.g45032 ⟨trivial, trivial, trivial, trivial⟩

theorem a45033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1125.g45033 ⟨trivial, trivial, trivial, trivial⟩

theorem a45034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45034 ⟨trivial, a45033, trivial⟩

theorem a45035 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1125.g45035 ⟨trivial, a45034, trivial, trivial⟩

theorem a45036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1125.g45036 ⟨trivial, trivial, trivial, trivial⟩

theorem a45037 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1125.g45037 ⟨trivial, a45036, trivial⟩

theorem a45038 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1125.g45038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45039 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1125.g45039 ⟨a45038, a45037, trivial, trivial⟩

theorem a45040 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45040 ⟨trivial, a45039, trivial⟩

theorem a45041 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1126.g45041 ⟨trivial, a45040, a45035, trivial⟩

theorem a45042 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45042 ⟨trivial, a45041, trivial⟩

theorem a45043 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1126.g45043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45044 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45044 ⟨trivial, a45043, trivial⟩

theorem a45045 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1126.g45045 ⟨trivial, a45044, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45046 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1126.g45046 ⟨a45045, a45042, trivial, trivial, a45032, trivial⟩

theorem a45047 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1126.g45047 ⟨a45046, a45031, trivial⟩

theorem a45048 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45048 ⟨trivial, a45047, trivial⟩

theorem a45049 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1126.g45049 ⟨trivial, trivial, trivial, trivial⟩

theorem a45050 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1126.g45050 ⟨trivial, trivial, trivial, trivial⟩

theorem a45051 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45051 ⟨trivial, a45050, trivial⟩

theorem a45052 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1126.g45052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45053 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1126.g45053 ⟨a45052, a45051, trivial, a45049, trivial⟩

theorem a45054 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1126.g45054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1126.g45055 ⟨a45054, trivial, trivial⟩

theorem a45056 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45056 ⟨trivial, a45055, trivial⟩

theorem a45057 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1126.g45057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45058 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1126.g45058 ⟨a45057, a45056, trivial, trivial⟩

theorem a45059 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1126.g45059 ⟨trivial, trivial, trivial, trivial⟩

theorem a45060 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45060 ⟨trivial, a45059, trivial⟩

theorem a45061 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1126.g45061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45062 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1126.g45062 ⟨a45061, a45060, a45058, trivial⟩

theorem a45063 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45063 ⟨trivial, a45062, trivial⟩

theorem a45064 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1126.g45064 ⟨trivial, trivial, trivial, trivial⟩

theorem a45065 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45065 ⟨trivial, a45064, trivial⟩

theorem a45066 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1126.g45066 ⟨trivial, a45065, trivial, trivial, trivial⟩

theorem a45067 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1126.g45067 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45068 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45068 ⟨trivial, a45067, trivial⟩

theorem a45069 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1126.g45069 ⟨trivial, a45068, trivial, a45066, trivial⟩

theorem a45070 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45070 ⟨trivial, a45069, trivial⟩

theorem a45071 : GoodAt (mkPar 12 5) tab12 [8, 6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1126.g45071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45072 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 127 Block1126.g45072 ⟨a45071, a45070, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45073 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1126.g45073 ⟨a45072, a45063, trivial, trivial, trivial, trivial, a45053, trivial⟩

theorem a45074 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1126.g45074 ⟨a45073, a45048, trivial, trivial, a45013, trivial⟩

theorem a45075 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1126.g45075 ⟨a45074, a44989, trivial⟩

theorem a45076 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1126.g45076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45077 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1126.g45077 ⟨a45076, trivial, trivial⟩

theorem a45078 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1126.g45078 ⟨a45077, trivial⟩

theorem a45079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1126.g45079 ⟨trivial, a45078, trivial⟩

theorem a45080 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45080 ⟨trivial, a45079, trivial⟩

theorem a45081 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1127.g45081 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45082 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1127.g45082 ⟨a45081, a45080, trivial⟩

theorem a45083 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45083 ⟨trivial, a45082, trivial⟩

theorem a45084 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1127.g45084 ⟨a45083, a45075, trivial⟩

theorem a45085 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1127.g45085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45086 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1127.g45086 ⟨trivial, trivial, a45085, trivial⟩

theorem a45087 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1127.g45087 ⟨a45086, trivial⟩

theorem a45088 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1127.g45088 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45089 : GoodAt (mkPar 12 5) tab12 [5, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45089 ⟨trivial, a45088, trivial⟩

theorem a45090 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1127.g45090 ⟨trivial, a45089, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45091 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1127.g45091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45092 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45092 ⟨trivial, a45091, trivial⟩

theorem a45093 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1127.g45093 ⟨trivial, a45092, trivial, a45090, trivial⟩

theorem a45094 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1127.g45094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45095 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1127.g45095 ⟨a45094, trivial, a45093, trivial⟩

theorem a45096 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1127.g45096 ⟨a45095, trivial⟩

theorem a45097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1127.g45097 ⟨trivial, a45096, a45087, trivial, trivial, trivial⟩

theorem a45098 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1127.g45098 ⟨a45097, trivial, trivial⟩

theorem a45099 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1127.g45099 ⟨a45098, trivial⟩

theorem a45100 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1127.g45100 ⟨trivial, trivial, trivial, trivial⟩

theorem a45101 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45101 ⟨trivial, a45100, trivial⟩

theorem a45102 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1127.g45102 ⟨trivial, a45101, trivial, trivial, trivial, trivial⟩

theorem a45103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1127.g45103 ⟨a45102, trivial, trivial⟩

theorem a45104 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1127.g45104 ⟨a45103, a45099, trivial⟩

theorem a45105 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1127.g45105 ⟨trivial, trivial, trivial⟩

theorem a45106 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45106 ⟨trivial, a45105, trivial⟩

theorem a45107 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1127.g45107 ⟨trivial, trivial, trivial, trivial⟩

theorem a45108 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45108 ⟨trivial, a45107, trivial⟩

theorem a45109 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1127.g45109 ⟨trivial, a45108, trivial, trivial, trivial, trivial, trivial⟩

theorem a45110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1127.g45110 ⟨a45109, a45106, trivial, trivial, trivial, trivial⟩

theorem a45111 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1127.g45111 ⟨a45110, a45104, trivial⟩

theorem a45112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1127.g45112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45113 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1127.g45113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45114 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1127.g45114 ⟨trivial, trivial, trivial, a45113, trivial⟩

theorem a45115 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45115 ⟨trivial, a45114, trivial⟩

theorem a45116 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1127.g45116 ⟨trivial, a45115, trivial, a45112, trivial⟩

theorem a45117 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1127.g45117 ⟨a45116, trivial⟩

theorem a45118 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1127.g45118 ⟨trivial, a45117, trivial⟩

theorem a45119 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1127.g45119 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
