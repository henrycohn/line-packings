module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2524
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2525
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2526
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2527
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0629
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0630

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a100960 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100960 ⟨trivial, a100959, trivial⟩

theorem a100961 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2524.g100961 ⟨trivial, trivial, trivial, trivial⟩

theorem a100962 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2524.g100962 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100963 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100963 ⟨trivial, a100962, trivial⟩

theorem a100964 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2524.g100964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100965 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2524.g100965 ⟨a100964, a100963, a100961, a100960, trivial, trivial, trivial, a100958, trivial⟩

theorem a100966 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2524.g100966 ⟨a100965, trivial, a100956, trivial, trivial⟩

theorem a100967 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100967 ⟨trivial, a100966, trivial⟩

theorem a100968 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2524.g100968 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100969 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2524.g100969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a100970 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100970 ⟨trivial, a100969, trivial⟩

theorem a100971 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2524.g100971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100972 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2524.g100972 ⟨a100971, a100970, trivial, trivial, trivial, trivial⟩

theorem a100973 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100973 ⟨trivial, a100972, trivial⟩

theorem a100974 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2524.g100974 ⟨trivial, a100973, trivial, trivial, trivial, trivial, a100968, trivial⟩

theorem a100975 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2524.g100975 ⟨a100974, a100967, trivial, trivial, trivial⟩

theorem a100976 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100976 ⟨trivial, a100975, trivial⟩

theorem a100977 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2524.g100977 ⟨trivial, trivial, trivial, trivial⟩

theorem a100978 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2524.g100978 ⟨a100977, a100976, a100951, trivial⟩

theorem a100979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2524.g100979 ⟨trivial, trivial, trivial⟩

theorem a100980 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2524.g100980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100981 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2524.g100981 ⟨a100980, a100979, trivial, trivial⟩

theorem a100982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2524.g100982 ⟨trivial, trivial, a100981, trivial⟩

theorem a100983 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2524.g100983 ⟨trivial, trivial, trivial, trivial⟩

theorem a100984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100984 ⟨trivial, a100983, trivial⟩

theorem a100985 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100985 ⟨trivial, a100984, trivial⟩

theorem a100986 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2524.g100986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100987 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2524.g100987 ⟨a100986, a100985, trivial, trivial⟩

theorem a100988 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100988 ⟨trivial, a100987, trivial⟩

theorem a100989 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2524.g100989 ⟨trivial, a100988, a100982, trivial⟩

theorem a100990 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2524.g100990 ⟨trivial, trivial, trivial, trivial⟩

theorem a100991 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2524.g100991 ⟨trivial, trivial, trivial, trivial⟩

theorem a100992 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2524.g100992 ⟨trivial, a100991, trivial⟩

theorem a100993 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2524.g100993 ⟨trivial, a100992, trivial, a100990, trivial⟩

theorem a100994 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2524.g100994 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100995 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2524.g100995 ⟨a100994, a100993, trivial⟩

theorem a100996 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2524.g100996 ⟨trivial, trivial, trivial, trivial⟩

theorem a100997 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2524.g100997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a100998 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2524.g100998 ⟨a100997, trivial, trivial, a100996, trivial⟩

theorem a100999 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2524.g100999 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101000 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2525.g101000 ⟨trivial, trivial, a100999, trivial⟩

theorem a101001 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2525.g101001 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101002 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2525.g101002 ⟨trivial, trivial, trivial, trivial⟩

theorem a101003 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2525.g101003 ⟨trivial, a101002, trivial⟩

theorem a101004 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2525.g101004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101005 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2525.g101005 ⟨a101004, a101003, a101001, a101000, trivial, trivial, trivial, a100998, trivial⟩

theorem a101006 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2525.g101006 ⟨a101005, a100995, trivial, trivial⟩

theorem a101007 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2525.g101007 ⟨trivial, a101006, trivial⟩

theorem a101008 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2525.g101008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101009 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2525.g101009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101010 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2525.g101010 ⟨trivial, a101009, trivial⟩

theorem a101011 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2525.g101011 ⟨trivial, a101010, trivial, trivial⟩

theorem a101012 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2525.g101012 ⟨trivial, trivial, trivial, trivial⟩

theorem a101013 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2525.g101013 ⟨trivial, a101012, trivial⟩

theorem a101014 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2525.g101014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101015 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2525.g101015 ⟨a101014, a101013, trivial, trivial, trivial⟩

theorem a101016 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2525.g101016 ⟨trivial, a101015, trivial⟩

theorem a101017 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 174 Block2525.g101017 ⟨trivial, a101016, trivial, a101011, trivial, trivial, trivial, a101008, trivial⟩

theorem a101018 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2525.g101018 ⟨a101017, a101007, a100989, trivial, trivial⟩

theorem a101019 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2525.g101019 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101020 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2525.g101020 ⟨trivial, a101019, trivial⟩

theorem a101021 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2525.g101021 ⟨a101020, a101018, trivial⟩

theorem a101022 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2525.g101022 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101023 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2525.g101023 ⟨trivial, trivial, trivial, trivial, a101022, trivial⟩

theorem a101024 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2525.g101024 ⟨trivial, trivial, trivial, trivial⟩

theorem a101025 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2525.g101025 ⟨trivial, trivial, a101024, trivial⟩

theorem a101026 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2525.g101026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101027 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2525.g101027 ⟨trivial, trivial, a101026, trivial⟩

theorem a101028 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2525.g101028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101029 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2525.g101029 ⟨a101028, trivial, a101027, trivial, trivial⟩

theorem a101030 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2525.g101030 ⟨trivial, a101029, trivial⟩

theorem a101031 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2525.g101031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101032 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2525.g101032 ⟨a101031, a101030, a101025, a101023, trivial, trivial⟩

theorem a101033 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2525.g101033 ⟨trivial, trivial, trivial, trivial⟩

theorem a101034 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2525.g101034 ⟨trivial, trivial, a101033, trivial⟩

theorem a101035 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2525.g101035 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101036 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2525.g101036 ⟨trivial, a101035, trivial⟩

theorem a101037 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2525.g101037 ⟨trivial, a101036, trivial, trivial, trivial, trivial⟩

theorem a101038 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2525.g101038 ⟨trivial, trivial, trivial, trivial⟩

theorem a101039 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2525.g101039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101040 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 11 Block2526.g101040 ⟨a101039, trivial, a101038, trivial, trivial, trivial⟩

theorem a101041 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101041 ⟨trivial, a101040, trivial⟩

theorem a101042 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2526.g101042 ⟨trivial, a101041, trivial, trivial, trivial, trivial⟩

theorem a101043 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101043 ⟨trivial, a101042, trivial⟩

theorem a101044 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2526.g101044 ⟨trivial, a101043, a101037, trivial⟩

theorem a101045 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2526.g101045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101046 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2526.g101046 ⟨trivial, trivial, trivial, trivial⟩

theorem a101047 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2526.g101047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101048 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block2526.g101048 ⟨a101047, trivial, a101046, trivial, trivial⟩

theorem a101049 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101049 ⟨trivial, a101048, trivial⟩

theorem a101050 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2526.g101050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101051 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block2526.g101051 ⟨a101050, a101049, trivial, a101045, trivial, trivial⟩

theorem a101052 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101052 ⟨trivial, a101051, trivial⟩

theorem a101053 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2526.g101053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101054 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2526.g101054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a101053, trivial⟩

theorem a101055 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2526.g101055 ⟨a101054, a101052, a101044, a101034, trivial, trivial, trivial, a101032, trivial⟩

theorem a101056 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2526.g101056 ⟨a101055, a101021, a100978, trivial, trivial, a100942, trivial⟩

theorem a101057 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2526.g101057 ⟨a101056, a100867, a100734, trivial⟩

theorem a101058 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2526.g101058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101059 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2526.g101059 ⟨a101058, trivial, trivial, trivial⟩

theorem a101060 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2526.g101060 ⟨trivial, trivial, trivial, trivial⟩

theorem a101061 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101061 ⟨trivial, a101060, trivial⟩

theorem a101062 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101062 ⟨trivial, a101061, trivial⟩

theorem a101063 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2526.g101063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101064 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2526.g101064 ⟨a101063, a101062, trivial, trivial⟩

theorem a101065 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101065 ⟨trivial, a101064, trivial⟩

theorem a101066 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2526.g101066 ⟨trivial, a101065, a101059, trivial⟩

theorem a101067 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2526.g101067 ⟨trivial, trivial, trivial, trivial⟩

theorem a101068 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2526.g101068 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101069 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101069 ⟨trivial, a101068, trivial⟩

theorem a101070 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2526.g101070 ⟨trivial, a101069, trivial, trivial⟩

theorem a101071 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2526.g101071 ⟨trivial, trivial, a101070, trivial, trivial, trivial, a101067, trivial⟩

theorem a101072 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2526.g101072 ⟨a101071, a101066, trivial, trivial⟩

theorem a101073 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2526.g101073 ⟨trivial, trivial, trivial⟩

theorem a101074 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101074 ⟨trivial, a101073, trivial⟩

theorem a101075 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2526.g101075 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101076 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2526.g101076 ⟨a101075, a101074, trivial, trivial⟩

theorem a101077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2526.g101077 ⟨a101076, trivial⟩

theorem a101078 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2526.g101078 ⟨trivial, a101077, trivial⟩

theorem a101079 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2526.g101079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2527.g101080 ⟨a101079, a101078, trivial, trivial⟩

theorem a101081 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2527.g101081 ⟨a101080, trivial⟩

theorem a101082 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2527.g101082 ⟨trivial, trivial, trivial, trivial⟩

theorem a101083 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101083 ⟨trivial, a101082, trivial⟩

theorem a101084 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2527.g101084 ⟨trivial, a101083, trivial, trivial, trivial⟩

theorem a101085 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2527.g101085 ⟨trivial, trivial, trivial, trivial⟩

theorem a101086 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2527.g101086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101087 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2527.g101087 ⟨a101086, trivial⟩

theorem a101088 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block2527.g101088 ⟨trivial, a101087, a101085, trivial, trivial, a101084, trivial⟩

theorem a101089 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2527.g101089 ⟨a101088, a101081, a101072, trivial⟩

theorem a101090 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2527.g101090 ⟨trivial, trivial, trivial, trivial⟩

theorem a101091 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101091 ⟨trivial, a101090, trivial⟩

theorem a101092 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2527.g101092 ⟨a101091, a101089, trivial⟩

theorem a101093 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2527.g101093 ⟨a101092, a101057, trivial⟩

theorem a101094 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2527.g101094 ⟨trivial, trivial, trivial⟩

theorem a101095 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2527.g101095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2527.g101096 ⟨a101095, a101094, trivial, trivial⟩

theorem a101097 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2527.g101097 ⟨trivial, trivial, trivial⟩

theorem a101098 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101098 ⟨trivial, a101097, trivial⟩

theorem a101099 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2527.g101099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101100 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2527.g101100 ⟨a101099, a101098, trivial, trivial⟩

theorem a101101 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2527.g101101 ⟨trivial, trivial, trivial, trivial⟩

theorem a101102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101102 ⟨trivial, a101101, trivial⟩

theorem a101103 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101103 ⟨trivial, a101102, trivial⟩

theorem a101104 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2527.g101104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101105 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2527.g101105 ⟨a101104, a101103, trivial, trivial⟩

theorem a101106 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101106 ⟨trivial, a101105, trivial⟩

theorem a101107 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2527.g101107 ⟨trivial, a101106, trivial, a101100, trivial⟩

theorem a101108 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2527.g101108 ⟨trivial, trivial, trivial, trivial⟩

theorem a101109 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101109 ⟨trivial, a101108, trivial⟩

theorem a101110 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101110 ⟨trivial, a101109, trivial⟩

theorem a101111 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2527.g101111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101112 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2527.g101112 ⟨a101111, a101110, trivial, trivial⟩

theorem a101113 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2527.g101113 ⟨trivial, a101112, trivial⟩

theorem a101114 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2527.g101114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101115 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2527.g101115 ⟨a101114, a101113, a101107, a101096, trivial⟩

theorem a101116 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2527.g101116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101117 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2527.g101117 ⟨trivial, trivial, a101116, trivial⟩

theorem a101118 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2527.g101118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101119 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 0, 5, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2527.g101119 ⟨a101118, a101117, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
