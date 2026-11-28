module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0124
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0125
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0126
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0127
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0030

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a4960 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0124.g4960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4961 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4961 ⟨trivial, a4960, trivial⟩

theorem a4962 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0124.g4962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4963 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0124.g4963 ⟨a4962, a4961, trivial, trivial, a4959, trivial⟩

theorem a4964 : GoodAt (mkPar 10 4) tab10 [3, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0124.g4964 ⟨trivial, trivial, trivial⟩

theorem a4965 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0124.g4965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4966 : GoodAt (mkPar 10 4) tab10 [4, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4966 ⟨trivial, a4965, trivial⟩

theorem a4967 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0124.g4967 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4968 : GoodAt (mkPar 10 4) tab10 [5, 5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0124.g4968 ⟨trivial, trivial, trivial, trivial, a4967, trivial⟩

theorem a4969 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0124.g4969 ⟨a4968, a4966, a4964, trivial, trivial, a4963, trivial⟩

theorem a4970 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0124.g4970 ⟨a4969, a4957, a4950, trivial, trivial, a4946, trivial⟩

theorem a4971 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0124.g4971 ⟨a4970, a4924, a4906, trivial, trivial, a4896, trivial⟩

theorem a4972 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0124.g4972 ⟨a4971, a4849, trivial, trivial⟩

theorem a4973 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0124.g4973 ⟨trivial, trivial, trivial⟩

theorem a4974 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0124.g4974 ⟨trivial, trivial, trivial⟩

theorem a4975 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0124.g4975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4976 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0124.g4976 ⟨a4975, trivial, a4974, trivial⟩

theorem a4977 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0124.g4977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4978 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0124.g4978 ⟨trivial, trivial, trivial, trivial, trivial, a4977, trivial⟩

theorem a4979 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0124.g4979 ⟨a4978, trivial, trivial, trivial, trivial, a4976, trivial⟩

theorem a4980 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0124.g4980 ⟨a4979, a4973, trivial, trivial⟩

theorem a4981 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4981 ⟨trivial, a4980, trivial⟩

theorem a4982 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0124.g4982 ⟨a4981, a4972, trivial⟩

theorem a4983 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0124.g4983 ⟨trivial, trivial, trivial⟩

theorem a4984 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0124.g4984 ⟨trivial, trivial, trivial⟩

theorem a4985 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0124.g4985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4986 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0124.g4986 ⟨a4985, a4984, trivial, a4983, trivial⟩

theorem a4987 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0124.g4987 ⟨trivial, trivial, trivial⟩

theorem a4988 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4988 ⟨trivial, a4987, trivial⟩

theorem a4989 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0124.g4989 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4990 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4990 ⟨trivial, a4989, trivial⟩

theorem a4991 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4991 ⟨trivial, a4990, trivial⟩

theorem a4992 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4992 ⟨trivial, a4991, trivial⟩

theorem a4993 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0124.g4993 ⟨trivial, trivial, trivial, trivial, a4992, trivial⟩

theorem a4994 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0124.g4994 ⟨a4993, a4988, a4986, trivial⟩

theorem a4995 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0124.g4995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4996 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0124.g4996 ⟨a4995, trivial, trivial, trivial, trivial, trivial⟩

theorem a4997 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0124.g4997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4998 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4998 ⟨trivial, a4997, trivial⟩

theorem a4999 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0124.g4999 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5000 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0125.g5000 ⟨trivial, trivial, trivial, trivial, trivial, a4999, trivial⟩

theorem a5001 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0125.g5001 ⟨a5000, a4998, trivial, trivial, a4996, trivial⟩

theorem a5002 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5003 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0125.g5003 ⟨trivial, trivial, trivial, trivial, trivial, a5002, trivial⟩

theorem a5004 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0125.g5004 ⟨a5003, a5001, trivial⟩

theorem a5005 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5006 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5006 ⟨trivial, a5005, trivial⟩

theorem a5007 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0125.g5007 ⟨trivial, a5006, trivial, trivial⟩

theorem a5008 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0125.g5008 ⟨trivial, trivial, trivial, trivial⟩

theorem a5009 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5009 ⟨trivial, a5008, trivial⟩

theorem a5010 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0125.g5010 ⟨trivial, a5009, trivial, trivial, trivial, a5007, trivial⟩

theorem a5011 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0125.g5011 ⟨a5010, trivial, a5004, trivial⟩

theorem a5012 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5013 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0125.g5013 ⟨trivial, trivial, a5012, trivial⟩

theorem a5014 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0125.g5014 ⟨trivial, trivial, trivial⟩

theorem a5015 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0125.g5015 ⟨trivial, trivial, trivial⟩

theorem a5016 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5016 ⟨trivial, a5015, trivial⟩

theorem a5017 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0125.g5017 ⟨trivial, a5016, trivial, a5014, trivial⟩

theorem a5018 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5019 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0125.g5019 ⟨trivial, trivial, trivial, trivial, a5018, trivial⟩

theorem a5020 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5021 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5021 ⟨trivial, a5020, trivial⟩

theorem a5022 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5023 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0125.g5023 ⟨a5022, a5021, a5019, trivial⟩

theorem a5024 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5025 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0125.g5025 ⟨trivial, trivial, trivial, trivial, a5024, trivial⟩

theorem a5026 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0125.g5026 ⟨a5025, a5023, trivial⟩

theorem a5027 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5027 ⟨trivial, a5026, trivial⟩

theorem a5028 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5029 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0125.g5029 ⟨trivial, trivial, trivial, trivial, trivial, a5028, trivial⟩

theorem a5030 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0125.g5030 ⟨trivial, trivial, a5029, trivial⟩

theorem a5031 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0125.g5031 ⟨trivial, trivial, trivial, trivial⟩

theorem a5032 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5032 ⟨trivial, a5031, trivial⟩

theorem a5033 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0125.g5033 ⟨trivial, a5032, trivial, a5030, trivial⟩

theorem a5034 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5035 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5036 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0125.g5036 ⟨trivial, trivial, trivial, a5035, trivial⟩

theorem a5037 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0125.g5037 ⟨trivial, trivial, a5036, trivial⟩

theorem a5038 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5038 ⟨trivial, a5037, trivial⟩

theorem a5039 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5039 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5040 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0126.g5040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5039, trivial⟩

theorem a5041 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0126.g5041 ⟨a5040, a5038, trivial, a5034, trivial, trivial, trivial, a5033, trivial⟩

theorem a5042 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0126.g5042 ⟨a5041, a5027, a5017, a5013, trivial, trivial, a5011, trivial⟩

theorem a5043 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0126.g5043 ⟨a5042, a4994, trivial, trivial⟩

theorem a5044 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5045 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5045 ⟨trivial, a5044, trivial⟩

theorem a5046 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0126.g5046 ⟨a5045, trivial⟩

theorem a5047 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5047 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5048 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 2, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5048 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5049 : GoodAt (mkPar 10 4) tab10 [1, 1, 2, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5049 ⟨trivial, a5048, trivial⟩

theorem a5050 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0126.g5050 ⟨trivial, a5049, a5047, trivial⟩

theorem a5051 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0126.g5051 ⟨a5050, a5046, trivial⟩

theorem a5052 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0126.g5052 ⟨trivial, trivial, trivial⟩

theorem a5053 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0126.g5053 ⟨trivial, trivial, a5052, trivial⟩

theorem a5054 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0126.g5054 ⟨trivial, trivial, trivial⟩

theorem a5055 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5055 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5056 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0126.g5056 ⟨a5055, a5054, a5053, trivial⟩

theorem a5057 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5057 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5058 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0126.g5058 ⟨a5057, trivial, trivial, trivial, trivial⟩

theorem a5059 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0126.g5059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5060 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0126.g5060 ⟨a5059, trivial, trivial, trivial, trivial, trivial⟩

theorem a5061 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0126.g5061 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5062 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0126.g5062 ⟨a5061, trivial, trivial, trivial, a5060, trivial⟩

theorem a5063 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0126.g5063 ⟨a5062, a5058, trivial⟩

theorem a5064 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0126.g5064 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5065 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0126.g5065 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5066 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5066 ⟨trivial, a5065, trivial⟩

theorem a5067 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0126.g5067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5068 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0126.g5068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5067, trivial⟩

theorem a5069 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0126.g5069 ⟨a5068, a5066, a5064, trivial⟩

theorem a5070 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0126.g5070 ⟨trivial, trivial, trivial, trivial⟩

theorem a5071 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5071 ⟨trivial, a5070, trivial⟩

theorem a5072 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5073 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0126.g5073 ⟨trivial, trivial, trivial, trivial, trivial, a5072, trivial⟩

theorem a5074 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0126.g5074 ⟨a5073, a5071, trivial, trivial, a5069, trivial⟩

theorem a5075 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0126.g5075 ⟨a5074, a5063, trivial⟩

theorem a5076 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0126.g5076 ⟨trivial, trivial, trivial⟩

theorem a5077 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5077 ⟨trivial, a5076, trivial⟩

theorem a5078 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0126.g5078 ⟨a5077, a5075, trivial⟩

theorem a5079 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5079 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5080 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5081 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0127.g5081 ⟨a5080, trivial, trivial, trivial, a5079, trivial⟩

theorem a5082 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5083 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0127.g5083 ⟨trivial, trivial, trivial, trivial, trivial, a5082, trivial⟩

theorem a5084 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0127.g5084 ⟨a5083, a5081, trivial⟩

theorem a5085 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5086 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0127.g5086 ⟨trivial, trivial, a5085, trivial⟩

theorem a5087 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5087 ⟨trivial, trivial, trivial, trivial⟩

theorem a5088 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5088 ⟨trivial, a5087, trivial⟩

theorem a5089 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0127.g5089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5090 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0127.g5090 ⟨a5089, a5088, trivial, trivial, trivial, trivial, a5086, trivial⟩

theorem a5091 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0127.g5091 ⟨a5090, trivial, a5084, trivial⟩

theorem a5092 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5092 ⟨trivial, trivial, trivial, trivial⟩

theorem a5093 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0127.g5093 ⟨trivial, trivial, a5092, trivial⟩

theorem a5094 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5094 ⟨trivial, trivial, trivial, trivial⟩

theorem a5095 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0127.g5095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5096 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5097 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0127.g5097 ⟨a5096, trivial, a5095, trivial⟩

theorem a5098 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5098 ⟨trivial, trivial, trivial, trivial⟩

theorem a5099 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5099 ⟨trivial, a5098, trivial⟩

theorem a5100 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0127.g5100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5101 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0127.g5101 ⟨trivial, trivial, trivial, trivial, trivial, a5100, trivial⟩

theorem a5102 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0127.g5102 ⟨a5101, a5099, a5097, trivial⟩

theorem a5103 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5103 ⟨trivial, a5102, trivial⟩

theorem a5104 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5105 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0127.g5105 ⟨trivial, trivial, a5104, trivial⟩

theorem a5106 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5106 ⟨trivial, trivial, trivial, trivial⟩

theorem a5107 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5107 ⟨trivial, a5106, trivial⟩

theorem a5108 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0127.g5108 ⟨trivial, a5107, trivial, a5105, trivial⟩

theorem a5109 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0127.g5109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5110 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0127.g5110 ⟨trivial, trivial, trivial, a5109, trivial⟩

theorem a5111 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5111 ⟨trivial, a5110, trivial⟩

theorem a5112 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5113 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0127.g5113 ⟨a5112, a5111, trivial, trivial, trivial, trivial, a5108, trivial⟩

theorem a5114 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0127.g5114 ⟨a5113, a5103, a5094, a5093, trivial, trivial, a5091, trivial⟩

theorem a5115 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0127.g5115 ⟨a5114, a5078, a5056, trivial, trivial⟩

theorem a5116 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0127.g5116 ⟨trivial, trivial, trivial⟩

theorem a5117 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5117 ⟨trivial, a5116, trivial⟩

theorem a5118 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0127.g5118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5119 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 2, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0127.g5119 ⟨a5118, a5117, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
