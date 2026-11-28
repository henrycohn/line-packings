module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0424
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0425
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0426
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0427
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0105

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a16960 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0424.g16960 ⟨trivial, a16959, a16955, trivial⟩

theorem a16961 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0424.g16961 ⟨trivial, a16960, trivial⟩

theorem a16962 : GoodAt (mkPar 10 4) tab10 [0, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0424.g16962 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16963 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0424.g16963 ⟨trivial, trivial, trivial, trivial⟩

theorem a16964 : GoodAt (mkPar 10 4) tab10 [6, 7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0424.g16964 ⟨a16963, trivial⟩

theorem a16965 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block0424.g16965 ⟨a16964, trivial, trivial, trivial, trivial, trivial, a16962, trivial⟩

theorem a16966 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block0424.g16966 ⟨a16965, a16961, trivial, a16950, a16945, trivial, trivial, a16943, trivial⟩

theorem a16967 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0424.g16967 ⟨a16966, a16929, a16897, trivial, trivial, a16887, trivial⟩

theorem a16968 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0424.g16968 ⟨a16967, a16857, trivial⟩

theorem a16969 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0424.g16969 ⟨trivial, trivial, trivial⟩

theorem a16970 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0424.g16970 ⟨trivial, a16969, trivial⟩

theorem a16971 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0424.g16971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16972 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0424.g16972 ⟨a16971, a16970, trivial, trivial⟩

theorem a16973 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0424.g16973 ⟨a16972, trivial⟩

theorem a16974 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0424.g16974 ⟨trivial, trivial, trivial, trivial⟩

theorem a16975 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0424.g16975 ⟨trivial, a16974, trivial⟩

theorem a16976 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0424.g16976 ⟨trivial, a16975, trivial, trivial, trivial⟩

theorem a16977 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0424.g16977 ⟨a16976, a16973, trivial⟩

theorem a16978 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0424.g16978 ⟨trivial, trivial, trivial, trivial⟩

theorem a16979 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0424.g16979 ⟨trivial, trivial, trivial, trivial⟩

theorem a16980 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0424.g16980 ⟨trivial, trivial, a16979, trivial⟩

theorem a16981 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0424.g16981 ⟨trivial, a16980, trivial⟩

theorem a16982 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0424.g16982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16983 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0424.g16983 ⟨a16982, a16981, trivial, trivial, a16978, trivial⟩

theorem a16984 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0424.g16984 ⟨a16983, a16977, trivial⟩

theorem a16985 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0424.g16985 ⟨trivial, trivial, trivial, trivial⟩

theorem a16986 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0424.g16986 ⟨trivial, a16985, trivial⟩

theorem a16987 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0424.g16987 ⟨trivial, a16986, trivial⟩

theorem a16988 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0424.g16988 ⟨a16987, trivial⟩

theorem a16989 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0424.g16989 ⟨trivial, trivial, trivial⟩

theorem a16990 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0424.g16990 ⟨trivial, trivial, trivial, trivial⟩

theorem a16991 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0424.g16991 ⟨trivial, a16990, trivial⟩

theorem a16992 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0424.g16992 ⟨trivial, a16991, trivial⟩

theorem a16993 : GoodAt (mkPar 10 4) tab10 [2, 2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0424.g16993 ⟨trivial, a16992, a16989, trivial⟩

theorem a16994 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0424.g16994 ⟨a16993, a16988, a16984, trivial⟩

theorem a16995 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0424.g16995 ⟨trivial, trivial, trivial, trivial⟩

theorem a16996 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0424.g16996 ⟨trivial, trivial, trivial⟩

theorem a16997 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0424.g16997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16998 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0424.g16998 ⟨a16997, a16996, a16995, trivial⟩

theorem a16999 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0424.g16999 ⟨trivial, trivial, trivial, trivial⟩

theorem a17000 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0425.g17000 ⟨trivial, trivial, trivial, trivial⟩

theorem a17001 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0425.g17001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17002 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0425.g17002 ⟨trivial, trivial, trivial, a17001, trivial⟩

theorem a17003 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17004 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0425.g17004 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17005 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0425.g17005 ⟨trivial, trivial, trivial, trivial, trivial, a17004, trivial⟩

theorem a17006 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0425.g17006 ⟨a17005, a17003, a17002, trivial⟩

theorem a17007 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0425.g17007 ⟨trivial, a17006, trivial⟩

theorem a17008 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17009 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0425.g17009 ⟨trivial, trivial, a17008, trivial⟩

theorem a17010 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17011 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0425.g17011 ⟨trivial, a17010, trivial⟩

theorem a17012 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17013 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0425.g17013 ⟨a17012, a17011, trivial, trivial, a17009, trivial⟩

theorem a17014 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0425.g17014 ⟨a17013, a17007, a17000, a16999, trivial⟩

theorem a17015 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0425.g17015 ⟨a17014, a16998, trivial⟩

theorem a17016 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17017 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0425.g17017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17018 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0425.g17018 ⟨trivial, trivial, a17017, trivial⟩

theorem a17019 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0425.g17019 ⟨trivial, trivial, trivial, a17018, trivial⟩

theorem a17020 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0425.g17020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17021 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0425.g17021 ⟨trivial, trivial, trivial, a17020, trivial⟩

theorem a17022 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0425.g17022 ⟨trivial, trivial, a17021, trivial⟩

theorem a17023 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0425.g17023 ⟨trivial, a17022, trivial⟩

theorem a17024 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0425.g17024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17025 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0425.g17025 ⟨a17024, a17023, trivial, trivial, trivial, trivial, trivial, a17019, trivial⟩

theorem a17026 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0425.g17026 ⟨a17025, a17016, trivial, trivial⟩

theorem a17027 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17027 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17028 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0425.g17028 ⟨trivial, trivial, a17027, trivial⟩

theorem a17029 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17030 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0425.g17030 ⟨trivial, a17029, trivial⟩

theorem a17031 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0425.g17031 ⟨trivial, a17030, a17028, trivial⟩

theorem a17032 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0425.g17032 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17033 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0425.g17033 ⟨trivial, trivial, a17032, trivial⟩

theorem a17034 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17035 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17035 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17036 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0425.g17036 ⟨trivial, trivial, trivial, trivial, trivial, a17035, trivial⟩

theorem a17037 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0425.g17037 ⟨a17036, a17034, a17033, trivial⟩

theorem a17038 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0425.g17038 ⟨trivial, a17037, trivial⟩

theorem a17039 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0425.g17039 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17040 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0426.g17040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17041 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17041 ⟨trivial, a17040, trivial⟩

theorem a17042 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0426.g17042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17043 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0426.g17043 ⟨a17042, a17041, trivial, trivial, trivial, trivial, trivial, a17039, trivial⟩

theorem a17044 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0426.g17044 ⟨a17043, a17038, trivial, trivial, trivial⟩

theorem a17045 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17045 ⟨trivial, a17044, trivial⟩

theorem a17046 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0426.g17046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17047 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0426.g17047 ⟨trivial, trivial, a17046, trivial⟩

theorem a17048 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0426.g17048 ⟨trivial, trivial, a17047, trivial⟩

theorem a17049 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17049 ⟨trivial, a17048, trivial⟩

theorem a17050 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0426.g17050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17051 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0426.g17051 ⟨a17050, a17049, trivial, trivial, trivial⟩

theorem a17052 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0426.g17052 ⟨trivial, trivial, trivial, trivial⟩

theorem a17053 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0426.g17053 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17054 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17054 ⟨trivial, a17053, trivial⟩

theorem a17055 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0426.g17055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17056 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0426.g17056 ⟨a17055, a17054, trivial, trivial, trivial, trivial⟩

theorem a17057 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17057 ⟨trivial, a17056, trivial⟩

theorem a17058 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0426.g17058 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17059 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 10 Block0426.g17059 ⟨a17058, a17057, trivial, a17052, trivial, a17051, trivial⟩

theorem a17060 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0426.g17060 ⟨a17059, a17045, a17031, trivial, a17026, trivial⟩

theorem a17061 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0426.g17061 ⟨a17060, a17015, trivial⟩

theorem a17062 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0426.g17062 ⟨trivial, trivial, trivial⟩

theorem a17063 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17063 ⟨trivial, a17062, trivial⟩

theorem a17064 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17064 ⟨trivial, a17063, trivial⟩

theorem a17065 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0426.g17065 ⟨trivial, trivial, trivial, trivial⟩

theorem a17066 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0426.g17066 ⟨a17065, trivial⟩

theorem a17067 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0426.g17067 ⟨trivial, trivial, trivial, trivial⟩

theorem a17068 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0426.g17068 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17069 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0426.g17069 ⟨a17068, trivial⟩

theorem a17070 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0426.g17070 ⟨trivial, trivial, trivial, trivial, a17069, trivial⟩

theorem a17071 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0426.g17071 ⟨a17070, a17067, a17066, trivial⟩

theorem a17072 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0426.g17072 ⟨trivial, trivial, trivial⟩

theorem a17073 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0426.g17073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17074 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17074 ⟨trivial, a17073, trivial⟩

theorem a17075 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17075 ⟨trivial, a17074, trivial⟩

theorem a17076 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0426.g17076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17077 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0426.g17077 ⟨trivial, a17076, trivial⟩

theorem a17078 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0426.g17078 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17079 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0426.g17079 ⟨trivial, trivial, trivial, trivial⟩

theorem a17080 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0427.g17080 ⟨trivial, trivial, trivial, trivial, trivial, a17079, trivial⟩

theorem a17081 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0427.g17081 ⟨a17080, a17078, a17077, trivial⟩

theorem a17082 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17082 ⟨trivial, a17081, trivial⟩

theorem a17083 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0427.g17083 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17084 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0427.g17084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17085 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17085 ⟨trivial, a17084, trivial⟩

theorem a17086 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0427.g17086 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17087 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0427.g17087 ⟨a17086, a17085, trivial, trivial, trivial, a17083, trivial⟩

theorem a17088 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0427.g17088 ⟨a17087, a17082, a17075, a17072, trivial, a17071, trivial⟩

theorem a17089 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0427.g17089 ⟨a17088, a17064, trivial, trivial⟩

theorem a17090 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0427.g17090 ⟨trivial, trivial, trivial, trivial⟩

theorem a17091 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0427.g17091 ⟨a17090, trivial⟩

theorem a17092 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0427.g17092 ⟨trivial, trivial, trivial, trivial⟩

theorem a17093 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0427.g17093 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17094 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0427.g17094 ⟨a17093, a17092, a17091, trivial⟩

theorem a17095 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17095 ⟨trivial, a17094, trivial⟩

theorem a17096 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0427.g17096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17097 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0427.g17097 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17098 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17098 ⟨trivial, a17097, trivial⟩

theorem a17099 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0427.g17099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17100 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0427.g17100 ⟨a17099, a17098, trivial, trivial, trivial, trivial, a17096, trivial⟩

theorem a17101 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0427.g17101 ⟨a17100, a17095, trivial, trivial, trivial⟩

theorem a17102 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0427.g17102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17103 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17103 ⟨trivial, a17102, trivial⟩

theorem a17104 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17104 ⟨trivial, a17103, trivial⟩

theorem a17105 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17105 ⟨trivial, a17104, trivial⟩

theorem a17106 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0427.g17106 ⟨trivial, trivial, trivial⟩

theorem a17107 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0427.g17107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17108 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0427.g17108 ⟨a17107, trivial, a17106, trivial⟩

theorem a17109 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17109 ⟨trivial, a17108, trivial⟩

theorem a17110 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0427.g17110 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17111 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0427.g17111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17112 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17112 ⟨trivial, a17111, trivial⟩

theorem a17113 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block0427.g17113 ⟨trivial, a17112, trivial, trivial, trivial, trivial, trivial, a17110, trivial⟩

theorem a17114 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0427.g17114 ⟨a17113, a17109, trivial, trivial, trivial⟩

theorem a17115 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17115 ⟨trivial, a17114, trivial⟩

theorem a17116 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0427.g17116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17117 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0427.g17117 ⟨trivial, a17116, trivial⟩

theorem a17118 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0427.g17118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17119 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 3, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0427.g17119 ⟨a17118, a17117, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
