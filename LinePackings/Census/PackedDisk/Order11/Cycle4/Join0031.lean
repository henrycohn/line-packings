module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0124
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0125
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0126
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0127
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0030

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a4960 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0124.g4960 ⟨a4959, a4958, trivial, trivial⟩

theorem a4961 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0124.g4961 ⟨trivial, trivial, a4960, trivial⟩

theorem a4962 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0124.g4962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4963 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0124.g4963 ⟨a4962, trivial, trivial, trivial⟩

theorem a4964 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4964 ⟨trivial, a4963, trivial⟩

theorem a4965 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0124.g4965 ⟨trivial, trivial, trivial, trivial⟩

theorem a4966 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0124.g4966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4967 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0124.g4967 ⟨a4966, a4965, trivial⟩

theorem a4968 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0124.g4968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a4969 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0124.g4969 ⟨a4968, a4967, a4964, trivial⟩

theorem a4970 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0124.g4970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4971 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0124.g4971 ⟨a4970, a4969, trivial⟩

theorem a4972 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4972 ⟨trivial, a4971, trivial⟩

theorem a4973 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0124.g4973 ⟨trivial, trivial, trivial, trivial⟩

theorem a4974 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4974 ⟨trivial, a4973, trivial⟩

theorem a4975 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0124.g4975 ⟨trivial, trivial, trivial, trivial⟩

theorem a4976 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0124.g4976 ⟨trivial, trivial, a4975, trivial⟩

theorem a4977 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4977 ⟨trivial, a4976, trivial⟩

theorem a4978 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0124.g4978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4979 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0124.g4979 ⟨a4978, a4977, trivial, trivial, trivial, trivial, trivial, a4974, trivial⟩

theorem a4980 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0124.g4980 ⟨a4979, a4972, trivial, trivial⟩

theorem a4981 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4981 ⟨trivial, a4980, trivial⟩

theorem a4982 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0124.g4982 ⟨trivial, trivial, trivial, trivial⟩

theorem a4983 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4983 ⟨trivial, a4982, trivial⟩

theorem a4984 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4984 ⟨trivial, a4983, trivial⟩

theorem a4985 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0124.g4985 ⟨trivial, a4984, trivial, trivial⟩

theorem a4986 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0124.g4986 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4987 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0124.g4987 ⟨trivial, trivial, trivial, trivial⟩

theorem a4988 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0124.g4988 ⟨trivial, trivial, trivial, trivial⟩

theorem a4989 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4989 ⟨trivial, a4988, trivial⟩

theorem a4990 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4990 ⟨trivial, a4989, trivial⟩

theorem a4991 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0124.g4991 ⟨trivial, a4990, trivial, trivial, trivial⟩

theorem a4992 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0124.g4992 ⟨trivial, a4991, trivial⟩

theorem a4993 : GoodAt (mkPar 11 4) tab11 [8, 5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0124.g4993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4994 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0124.g4994 ⟨a4993, a4992, a4987, trivial, a4986, trivial, trivial, trivial, a4985, trivial⟩

theorem a4995 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0124.g4995 ⟨a4994, a4981, a4961, a4956, trivial, a4954, trivial⟩

theorem a4996 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0124.g4996 ⟨a4995, a4944, a4894, trivial⟩

theorem a4997 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0124.g4997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a4998 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0124.g4998 ⟨a4997, trivial, trivial, trivial⟩

theorem a4999 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0124.g4999 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5000 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0125.g5000 ⟨a4999, trivial, a4998, trivial⟩

theorem a5001 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5001 ⟨trivial, a5000, trivial⟩

theorem a5002 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0125.g5002 ⟨a5001, trivial⟩

theorem a5003 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0125.g5003 ⟨trivial, trivial, trivial, trivial⟩

theorem a5004 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0125.g5004 ⟨trivial, trivial, trivial, trivial⟩

theorem a5005 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0125.g5005 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5006 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0125.g5006 ⟨a5005, trivial, a5004, trivial⟩

theorem a5007 : GoodAt (mkPar 11 4) tab11 [1, 1, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5007 ⟨trivial, a5006, trivial⟩

theorem a5008 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0125.g5008 ⟨trivial, a5007, a5003, trivial⟩

theorem a5009 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0125.g5009 ⟨a5008, a5002, trivial⟩

theorem a5010 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0125.g5010 ⟨trivial, trivial, trivial⟩

theorem a5011 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0125.g5011 ⟨a5010, trivial⟩

theorem a5012 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0125.g5012 ⟨trivial, trivial, trivial⟩

theorem a5013 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0125.g5013 ⟨trivial, a5012, trivial, trivial⟩

theorem a5014 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0125.g5014 ⟨a5013, a5011, trivial⟩

theorem a5015 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5016 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0125.g5016 ⟨trivial, trivial, trivial, a5015, trivial⟩

theorem a5017 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5018 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0125.g5018 ⟨trivial, trivial, trivial⟩

theorem a5019 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0125.g5019 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5020 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0125.g5020 ⟨a5019, a5018, trivial⟩

theorem a5021 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0125.g5021 ⟨trivial, trivial, trivial, trivial⟩

theorem a5022 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0125.g5022 ⟨a5021, trivial, a5020, trivial⟩

theorem a5023 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5024 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0125.g5024 ⟨a5023, trivial, trivial, trivial, trivial, trivial⟩

theorem a5025 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5026 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0125.g5026 ⟨a5025, trivial, a5024, trivial⟩

theorem a5027 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5028 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0125.g5028 ⟨a5027, trivial, trivial, trivial, trivial⟩

theorem a5029 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0125.g5029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5030 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5030 ⟨trivial, a5029, trivial⟩

theorem a5031 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0125.g5031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5032 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0125.g5032 ⟨a5031, a5030, trivial, trivial, trivial, trivial, trivial⟩

theorem a5033 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0125.g5033 ⟨a5032, a5028, a5026, trivial⟩

theorem a5034 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0125.g5034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5035 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5036 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0125.g5036 ⟨a5035, trivial, a5034, trivial⟩

theorem a5037 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0125.g5037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5038 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0125.g5038 ⟨a5037, trivial, a5036, trivial⟩

theorem a5039 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0125.g5039 ⟨trivial, a5038, trivial⟩

theorem a5040 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0126.g5040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5041 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0126.g5041 ⟨trivial, trivial, a5040, trivial⟩

theorem a5042 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0126.g5042 ⟨trivial, trivial, a5041, trivial⟩

theorem a5043 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5044 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5044 ⟨trivial, a5043, trivial⟩

theorem a5045 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0126.g5045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5046 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0126.g5046 ⟨a5045, a5044, trivial, trivial, trivial, trivial, a5042, trivial⟩

theorem a5047 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0126.g5047 ⟨a5046, a5039, a5033, trivial⟩

theorem a5048 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0126.g5048 ⟨trivial, trivial, trivial, trivial⟩

theorem a5049 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5049 ⟨trivial, a5048, trivial⟩

theorem a5050 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0126.g5050 ⟨a5049, a5047, trivial⟩

theorem a5051 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0126.g5051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5052 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0126.g5052 ⟨trivial, trivial, a5051, trivial⟩

theorem a5053 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0126.g5053 ⟨trivial, trivial, a5052, trivial⟩

theorem a5054 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0126.g5054 ⟨trivial, trivial, trivial, trivial⟩

theorem a5055 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5055 ⟨trivial, a5054, trivial⟩

theorem a5056 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0126.g5056 ⟨trivial, a5055, a5053, trivial⟩

theorem a5057 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5057 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5058 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0126.g5058 ⟨trivial, trivial, trivial, trivial⟩

theorem a5059 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0126.g5059 ⟨trivial, trivial, a5058, trivial⟩

theorem a5060 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5061 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0126.g5061 ⟨trivial, trivial, a5060, trivial⟩

theorem a5062 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5063 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0126.g5063 ⟨trivial, trivial, a5062, trivial⟩

theorem a5064 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5064 ⟨trivial, a5063, trivial⟩

theorem a5065 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0126.g5065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5066 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0126.g5066 ⟨a5065, a5064, trivial, a5061, trivial⟩

theorem a5067 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0126.g5067 ⟨trivial, a5066, trivial⟩

theorem a5068 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0126.g5068 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5069 : GoodAt (mkPar 11 4) tab11 [5, 6, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0126.g5069 ⟨a5068, trivial⟩

theorem a5070 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0126.g5070 ⟨a5069, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5071 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 10 Block0126.g5071 ⟨a5070, a5067, a5059, trivial, a5057, trivial, a5056, trivial⟩

theorem a5072 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 1 Block0126.g5072 ⟨a5071, a5050, a5022, a5017, a5016, trivial, trivial⟩

theorem a5073 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0126.g5073 ⟨a5072, a5014, trivial, trivial⟩

theorem a5074 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0126.g5074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5075 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 31 Block0126.g5075 ⟨a5074, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5076 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0126.g5076 ⟨a5075, trivial, trivial⟩

theorem a5077 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0126.g5077 ⟨trivial, trivial, trivial⟩

theorem a5078 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0126.g5078 ⟨a5077, trivial⟩

theorem a5079 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0126.g5079 ⟨trivial, trivial, trivial, trivial⟩

theorem a5080 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0127.g5080 ⟨a5079, a5078, a5076, trivial⟩

theorem a5081 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5081 ⟨trivial, trivial, trivial, trivial⟩

theorem a5082 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5083 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0127.g5083 ⟨a5082, trivial, trivial, trivial, trivial⟩

theorem a5084 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0127.g5084 ⟨a5083, a5081, trivial⟩

theorem a5085 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0127.g5085 ⟨trivial, trivial, trivial⟩

theorem a5086 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0127.g5086 ⟨trivial, trivial, trivial⟩

theorem a5087 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0127.g5087 ⟨trivial, trivial, trivial⟩

theorem a5088 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5088 ⟨trivial, a5087, trivial⟩

theorem a5089 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5090 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0127.g5090 ⟨a5089, a5088, trivial, trivial, trivial, trivial⟩

theorem a5091 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0127.g5091 ⟨a5090, a5086, a5085, trivial⟩

theorem a5092 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0127.g5092 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5093 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0127.g5093 ⟨a5092, trivial, trivial, trivial⟩

theorem a5094 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0127.g5094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5095 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0127.g5095 ⟨a5094, trivial, trivial, a5093, trivial⟩

theorem a5096 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0127.g5096 ⟨a5095, a5091, trivial⟩

theorem a5097 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5097 ⟨trivial, a5096, trivial⟩

theorem a5098 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5098 ⟨trivial, trivial, trivial, trivial⟩

theorem a5099 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0127.g5099 ⟨a5098, a5097, a5084, trivial⟩

theorem a5100 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5101 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0127.g5101 ⟨a5100, trivial, trivial, trivial⟩

theorem a5102 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0127.g5102 ⟨a5101, trivial⟩

theorem a5103 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5103 ⟨trivial, trivial, trivial, trivial⟩

theorem a5104 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0127.g5104 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5105 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0127.g5105 ⟨a5104, a5103, trivial⟩

theorem a5106 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0127.g5106 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5107 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0127.g5107 ⟨a5106, a5105, a5102, trivial⟩

theorem a5108 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5108 ⟨trivial, trivial, trivial, trivial⟩

theorem a5109 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0127.g5109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5110 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0127.g5110 ⟨trivial, a5109, trivial⟩

theorem a5111 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0127.g5111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5112 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0127.g5112 ⟨a5111, a5110, trivial, trivial, trivial, trivial, a5108, trivial⟩

theorem a5113 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0127.g5113 ⟨a5112, a5107, trivial⟩

theorem a5114 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5114 ⟨trivial, trivial, trivial, trivial⟩

theorem a5115 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0127.g5115 ⟨trivial, trivial, a5114, trivial⟩

theorem a5116 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5116 ⟨trivial, trivial, trivial, trivial⟩

theorem a5117 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0127.g5117 ⟨trivial, trivial, trivial, trivial⟩

theorem a5118 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0127.g5118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5119 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 0, 2, 0, 5, 4, 2, 0, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0127.g5119 ⟨a5118, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
