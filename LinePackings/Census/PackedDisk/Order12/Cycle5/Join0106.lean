module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0424
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0425
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0426
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0427
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0105

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a16960 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0424.g16960 ⟨trivial, trivial, trivial⟩

theorem a16961 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0424.g16961 ⟨a16960, trivial⟩

theorem a16962 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0424.g16962 ⟨trivial, a16961, a16959, trivial, trivial⟩

theorem a16963 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0424.g16963 ⟨trivial, trivial, trivial⟩

theorem a16964 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16964 ⟨trivial, a16963, trivial⟩

theorem a16965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16965 ⟨trivial, a16964, trivial⟩

theorem a16966 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16966 ⟨trivial, a16965, trivial⟩

theorem a16967 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0424.g16967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16968 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0424.g16968 ⟨a16967, trivial, trivial⟩

theorem a16969 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0424.g16969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16970 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0424.g16970 ⟨a16969, a16968, trivial⟩

theorem a16971 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16971 ⟨trivial, a16970, trivial⟩

theorem a16972 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0424.g16972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16973 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0424.g16973 ⟨a16972, a16971, a16966, trivial, trivial⟩

theorem a16974 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16974 ⟨trivial, a16973, trivial⟩

theorem a16975 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0424.g16975 ⟨trivial, a16974, a16962, trivial⟩

theorem a16976 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0424.g16976 ⟨trivial, trivial, trivial⟩

theorem a16977 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0424.g16977 ⟨trivial, trivial, a16976, trivial⟩

theorem a16978 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0424.g16978 ⟨trivial, trivial, a16977, trivial⟩

theorem a16979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0424.g16979 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16980 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0424.g16980 ⟨a16979, trivial, trivial⟩

theorem a16981 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0424.g16981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16982 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0424.g16982 ⟨a16981, a16980, trivial⟩

theorem a16983 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0424.g16983 ⟨trivial, trivial, trivial, trivial⟩

theorem a16984 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0424.g16984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16985 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0424.g16985 ⟨a16984, a16983, trivial⟩

theorem a16986 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0424.g16986 ⟨trivial, trivial, trivial, trivial⟩

theorem a16987 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0424.g16987 ⟨trivial, trivial, trivial, trivial, trivial, a16986, trivial⟩

theorem a16988 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0424.g16988 ⟨a16987, a16985, trivial⟩

theorem a16989 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16989 ⟨trivial, a16988, trivial⟩

theorem a16990 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0424.g16990 ⟨trivial, a16989, a16982, trivial⟩

theorem a16991 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0424.g16991 ⟨trivial, trivial, trivial, trivial⟩

theorem a16992 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16992 ⟨trivial, a16991, trivial⟩

theorem a16993 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0424.g16993 ⟨trivial, a16992, trivial, trivial⟩

theorem a16994 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 223 Block0424.g16994 ⟨trivial, trivial, a16993, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16995 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0424.g16995 ⟨a16994, a16990, a16978, trivial, trivial⟩

theorem a16996 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16996 ⟨trivial, a16995, trivial⟩

theorem a16997 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0424.g16997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16998 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0424.g16998 ⟨trivial, trivial, trivial⟩

theorem a16999 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0424.g16999 ⟨trivial, a16998, trivial⟩

theorem a17000 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0425.g17000 ⟨trivial, a16999, a16997, trivial, trivial, trivial⟩

theorem a17001 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0425.g17001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17002 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17002 ⟨trivial, a17001, trivial⟩

theorem a17003 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0425.g17003 ⟨trivial, a17002, trivial, trivial⟩

theorem a17004 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0425.g17004 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17005 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17005 ⟨trivial, a17004, trivial⟩

theorem a17006 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 78 Block0425.g17006 ⟨trivial, a17005, a17003, trivial, trivial, trivial, a17000, trivial⟩

theorem a17007 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0425.g17007 ⟨a17006, a16996, a16975, a16958, trivial⟩

theorem a17008 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0425.g17008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17009 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17009 ⟨trivial, a17008, trivial⟩

theorem a17010 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0425.g17010 ⟨a17009, a17007, trivial⟩

theorem a17011 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0425.g17011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17012 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0425.g17012 ⟨trivial, a17011, trivial, trivial, trivial⟩

theorem a17013 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0425.g17013 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17014 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0425.g17014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17015 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17015 ⟨trivial, a17014, trivial⟩

theorem a17016 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0425.g17016 ⟨trivial, a17015, trivial, trivial, trivial⟩

theorem a17017 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0425.g17017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17018 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0425.g17018 ⟨trivial, a17017, trivial, trivial, trivial⟩

theorem a17019 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17019 ⟨trivial, a17018, trivial⟩

theorem a17020 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 16 Block0425.g17020 ⟨trivial, a17019, a17016, a17013, a17012, trivial⟩

theorem a17021 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0425.g17021 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17022 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0425.g17022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17023 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0425.g17023 ⟨trivial, trivial, a17022, trivial⟩

theorem a17024 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0425.g17024 ⟨trivial, trivial, trivial⟩

theorem a17025 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17025 ⟨trivial, a17024, trivial⟩

theorem a17026 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17026 ⟨trivial, a17025, trivial⟩

theorem a17027 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0425.g17027 ⟨trivial, a17026, trivial, trivial, trivial, trivial⟩

theorem a17028 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0425.g17028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17029 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0425.g17029 ⟨trivial, trivial, trivial⟩

theorem a17030 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17030 ⟨trivial, a17029, trivial⟩

theorem a17031 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0425.g17031 ⟨trivial, a17030, a17028, trivial, trivial, trivial⟩

theorem a17032 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17032 ⟨trivial, a17031, trivial⟩

theorem a17033 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0425.g17033 ⟨trivial, a17032, trivial, trivial, a17027, trivial⟩

theorem a17034 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17034 ⟨trivial, a17033, trivial⟩

theorem a17035 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0425.g17035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17036 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0425.g17036 ⟨a17035, a17034, a17023, a17021, trivial, trivial, trivial, a17020, trivial⟩

theorem a17037 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0425.g17037 ⟨a17036, a17010, a16931, a16926, a16923, trivial⟩

theorem a17038 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0425.g17038 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17039 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0425.g17039 ⟨trivial, a17038, trivial⟩

theorem a17040 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0426.g17040 ⟨trivial, a17039, trivial, trivial, trivial⟩

theorem a17041 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0426.g17041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17042 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17042 ⟨trivial, a17041, trivial⟩

theorem a17043 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0426.g17043 ⟨trivial, a17042, trivial, trivial, a17040, trivial⟩

theorem a17044 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0426.g17044 ⟨a17043, trivial⟩

theorem a17045 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0426.g17045 ⟨a17044, a17037, trivial⟩

theorem a17046 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0426.g17046 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17047 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0426.g17047 ⟨trivial, trivial, trivial⟩

theorem a17048 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17048 ⟨trivial, a17047, trivial⟩

theorem a17049 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17049 ⟨trivial, a17048, trivial⟩

theorem a17050 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0426.g17050 ⟨trivial, a17049, trivial, trivial⟩

theorem a17051 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0426.g17051 ⟨trivial, a17050, trivial, trivial, trivial⟩

theorem a17052 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17052 ⟨trivial, a17051, trivial⟩

theorem a17053 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0426.g17053 ⟨trivial, a17052, trivial, trivial, trivial, a17046, trivial⟩

theorem a17054 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0426.g17054 ⟨trivial, trivial, trivial⟩

theorem a17055 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17055 ⟨trivial, a17054, trivial⟩

theorem a17056 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0426.g17056 ⟨trivial, a17055, trivial, trivial⟩

theorem a17057 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0426.g17057 ⟨trivial, a17056, trivial, trivial, trivial⟩

theorem a17058 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0426.g17058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17059 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17059 ⟨trivial, a17058, trivial⟩

theorem a17060 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0426.g17060 ⟨trivial, a17059, trivial, trivial⟩

theorem a17061 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0426.g17061 ⟨trivial, trivial, trivial, trivial⟩

theorem a17062 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0426.g17062 ⟨trivial, a17061, trivial, trivial, trivial⟩

theorem a17063 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17063 ⟨trivial, a17062, trivial⟩

theorem a17064 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 38 Block0426.g17064 ⟨trivial, a17063, a17060, trivial, trivial, a17057, trivial⟩

theorem a17065 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17065 ⟨trivial, a17064, trivial⟩

theorem a17066 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0426.g17066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17067 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0426.g17067 ⟨a17066, a17065, trivial, trivial, trivial, trivial, a17053, trivial⟩

theorem a17068 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0426.g17068 ⟨trivial, trivial, trivial, trivial⟩

theorem a17069 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 27 Block0426.g17069 ⟨trivial, trivial, a17068, trivial, trivial, trivial⟩

theorem a17070 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0426.g17070 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17071 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0426.g17071 ⟨trivial, trivial, a17070, trivial⟩

theorem a17072 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0426.g17072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17073 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0426.g17073 ⟨trivial, trivial, trivial, trivial⟩

theorem a17074 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0426.g17074 ⟨trivial, trivial, trivial, trivial⟩

theorem a17075 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0426.g17075 ⟨trivial, trivial, trivial, trivial⟩

theorem a17076 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0426.g17076 ⟨trivial, a17075, a17074, trivial⟩

theorem a17077 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0426.g17077 ⟨trivial, a17076, trivial⟩

theorem a17078 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0426.g17078 ⟨trivial, a17077, a17073, trivial⟩

theorem a17079 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0426.g17079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17080 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0427.g17080 ⟨a17079, a17078, a17072, trivial, trivial, trivial⟩

theorem a17081 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0427.g17081 ⟨trivial, a17080, trivial⟩

theorem a17082 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0427.g17082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17083 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0427.g17083 ⟨a17082, a17081, a17071, trivial, a17069, trivial⟩

theorem a17084 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0427.g17084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17085 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0427.g17085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17086 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0427.g17086 ⟨trivial, trivial, a17085, trivial⟩

theorem a17087 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0427.g17087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17088 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0427.g17088 ⟨trivial, trivial, trivial, trivial⟩

theorem a17089 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0427.g17089 ⟨trivial, trivial, trivial, trivial⟩

theorem a17090 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0427.g17090 ⟨trivial, trivial, trivial, trivial⟩

theorem a17091 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0427.g17091 ⟨trivial, a17090, a17089, trivial⟩

theorem a17092 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0427.g17092 ⟨trivial, a17091, trivial⟩

theorem a17093 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0427.g17093 ⟨trivial, a17092, a17088, trivial⟩

theorem a17094 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0427.g17094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17095 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0427.g17095 ⟨a17094, a17093, a17087, trivial, trivial, trivial⟩

theorem a17096 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0427.g17096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17097 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0427.g17097 ⟨trivial, trivial, trivial, trivial⟩

theorem a17098 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0427.g17098 ⟨a17097, trivial⟩

theorem a17099 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0427.g17099 ⟨trivial, a17098, trivial, trivial, trivial, trivial⟩

theorem a17100 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0427.g17100 ⟨trivial, trivial, trivial, trivial⟩

theorem a17101 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0427.g17101 ⟨trivial, a17100, trivial⟩

theorem a17102 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0427.g17102 ⟨trivial, a17101, trivial, trivial⟩

theorem a17103 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0427.g17103 ⟨trivial, trivial, trivial, trivial⟩

theorem a17104 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0427.g17104 ⟨trivial, trivial, a17103, trivial⟩

theorem a17105 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0427.g17105 ⟨trivial, a17104, trivial⟩

theorem a17106 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0427.g17106 ⟨trivial, a17105, a17102, trivial, trivial, trivial⟩

theorem a17107 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0427.g17107 ⟨trivial, a17106, trivial⟩

theorem a17108 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0427.g17108 ⟨trivial, a17107, a17099, trivial⟩

theorem a17109 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0427.g17109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17110 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0427.g17110 ⟨trivial, trivial, trivial, trivial⟩

theorem a17111 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0427.g17111 ⟨trivial, trivial, trivial, trivial⟩

theorem a17112 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0427.g17112 ⟨trivial, trivial, a17111, trivial⟩

theorem a17113 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0427.g17113 ⟨trivial, a17112, trivial⟩

theorem a17114 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0427.g17114 ⟨trivial, a17113, a17110, trivial⟩

theorem a17115 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0427.g17115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17116 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 3 Block0427.g17116 ⟨a17115, a17114, a17109, trivial, trivial, trivial⟩

theorem a17117 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0427.g17117 ⟨trivial, a17116, trivial⟩

theorem a17118 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0427.g17118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17119 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0427.g17119 ⟨a17118, a17117, a17108, a17096, a17095, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
