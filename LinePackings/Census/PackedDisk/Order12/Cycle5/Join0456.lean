module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1824
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1825
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1826
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1827
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0455

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a72960 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1824.g72960 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72961 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1824.g72961 ⟨trivial, a72960, trivial⟩

theorem a72962 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1824.g72962 ⟨trivial, a72961, trivial, trivial, trivial, a72959, trivial⟩

theorem a72963 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1824.g72963 ⟨a72962, a72958, trivial⟩

theorem a72964 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1824.g72964 ⟨a72963, trivial⟩

theorem a72965 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1824.g72965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72966 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1824.g72966 ⟨trivial, a72965, trivial⟩

theorem a72967 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1824.g72967 ⟨trivial, a72966, trivial, trivial, trivial⟩

theorem a72968 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1824.g72968 ⟨trivial, a72967, trivial⟩

theorem a72969 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1824.g72969 ⟨a72968, trivial⟩

theorem a72970 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1824.g72970 ⟨a72969, a72964, trivial, trivial⟩

theorem a72971 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1824.g72971 ⟨a72970, trivial⟩

theorem a72972 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1824.g72972 ⟨a72971, trivial⟩

theorem a72973 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1824.g72973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72974 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1824.g72974 ⟨a72973, trivial, trivial, trivial⟩

theorem a72975 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1824.g72975 ⟨trivial, a72974, trivial⟩

theorem a72976 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1824.g72976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72977 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1824.g72977 ⟨a72976, a72975, trivial⟩

theorem a72978 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1824.g72978 ⟨trivial, trivial, trivial, trivial⟩

theorem a72979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1824.g72979 ⟨trivial, a72978, trivial⟩

theorem a72980 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1824.g72980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72981 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1824.g72981 ⟨a72980, a72979, trivial, trivial⟩

theorem a72982 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1824.g72982 ⟨a72981, trivial⟩

theorem a72983 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1824.g72983 ⟨trivial, trivial, trivial, trivial⟩

theorem a72984 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1824.g72984 ⟨trivial, a72983, trivial⟩

theorem a72985 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1824.g72985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72986 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1824.g72986 ⟨a72985, a72984, trivial, trivial⟩

theorem a72987 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1824.g72987 ⟨a72986, trivial⟩

theorem a72988 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1824.g72988 ⟨trivial, a72987, a72982, trivial⟩

theorem a72989 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1824.g72989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72990 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1824.g72990 ⟨a72989, trivial, trivial, trivial⟩

theorem a72991 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1824.g72991 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72992 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1824.g72992 ⟨a72991, a72990, trivial⟩

theorem a72993 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1824.g72993 ⟨trivial, trivial, trivial, trivial⟩

theorem a72994 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1824.g72994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a72993, trivial⟩

theorem a72995 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1824.g72995 ⟨a72994, trivial, trivial, trivial⟩

theorem a72996 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1824.g72996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1824.g72997 ⟨trivial, trivial, trivial, trivial, trivial, a72996, trivial⟩

theorem a72998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1824.g72998 ⟨a72997, a72995, trivial⟩

theorem a72999 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1824.g72999 ⟨trivial, a72998, trivial⟩

theorem a73000 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1825.g73000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73001 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1825.g73001 ⟨trivial, trivial, a73000, trivial⟩

theorem a73002 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1825.g73002 ⟨trivial, a73001, trivial⟩

theorem a73003 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1825.g73003 ⟨trivial, a73002, trivial, trivial, trivial, trivial, trivial⟩

theorem a73004 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1825.g73004 ⟨a73003, a72999, a72992, trivial⟩

theorem a73005 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1825.g73005 ⟨trivial, a73004, trivial⟩

theorem a73006 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1825.g73006 ⟨trivial, trivial, trivial, trivial⟩

theorem a73007 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1825.g73007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73008 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1825.g73008 ⟨trivial, trivial, a73007, trivial⟩

theorem a73009 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1825.g73009 ⟨trivial, a73008, trivial⟩

theorem a73010 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1825.g73010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73011 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1825.g73011 ⟨a73010, a73009, trivial, trivial, trivial⟩

theorem a73012 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1825.g73012 ⟨a73011, trivial⟩

theorem a73013 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1825.g73013 ⟨trivial, a73012, trivial, trivial, trivial, a73006, trivial⟩

theorem a73014 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1825.g73014 ⟨a73013, a73005, a72988, trivial, a72977, trivial⟩

theorem a73015 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1825.g73015 ⟨a73014, trivial, trivial⟩

theorem a73016 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1825.g73016 ⟨a73015, a72972, trivial⟩

theorem a73017 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1825.g73017 ⟨trivial, trivial, trivial, trivial⟩

theorem a73018 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1825.g73018 ⟨a73017, trivial⟩

theorem a73019 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1825.g73019 ⟨trivial, a73018, trivial, trivial, trivial, trivial⟩

theorem a73020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1825.g73020 ⟨a73019, trivial, trivial, trivial⟩

theorem a73021 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1825.g73021 ⟨a73020, trivial, trivial⟩

theorem a73022 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1825.g73022 ⟨trivial, a73021, trivial⟩

theorem a73023 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1825.g73023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73024 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1825.g73024 ⟨a73023, trivial, trivial, trivial⟩

theorem a73025 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1825.g73025 ⟨a73024, a73022, trivial⟩

theorem a73026 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1825.g73026 ⟨trivial, trivial, trivial, trivial⟩

theorem a73027 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1825.g73027 ⟨trivial, trivial, trivial⟩

theorem a73028 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1825.g73028 ⟨trivial, a73027, trivial⟩

theorem a73029 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1825.g73029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73030 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1825.g73030 ⟨a73029, a73028, trivial, trivial, a73026, trivial⟩

theorem a73031 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1825.g73031 ⟨a73030, a73025, trivial⟩

theorem a73032 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1825.g73032 ⟨trivial, trivial, trivial⟩

theorem a73033 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1825.g73033 ⟨trivial, trivial, trivial⟩

theorem a73034 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1825.g73034 ⟨trivial, a73033, trivial⟩

theorem a73035 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1825.g73035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73036 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1825.g73036 ⟨a73035, a73034, trivial, trivial, trivial⟩

theorem a73037 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1825.g73037 ⟨a73036, a73032, trivial⟩

theorem a73038 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1825.g73038 ⟨trivial, trivial, trivial, trivial⟩

theorem a73039 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1825.g73039 ⟨trivial, trivial, trivial⟩

theorem a73040 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73040 ⟨trivial, a73039, trivial⟩

theorem a73041 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1826.g73041 ⟨trivial, a73040, trivial, trivial⟩

theorem a73042 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73042 ⟨trivial, a73041, trivial⟩

theorem a73043 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1826.g73043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73044 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1826.g73044 ⟨a73043, a73042, trivial, trivial, a73038, trivial⟩

theorem a73045 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1826.g73045 ⟨a73044, a73037, trivial⟩

theorem a73046 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73046 ⟨trivial, a73045, trivial⟩

theorem a73047 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1826.g73047 ⟨trivial, trivial, trivial⟩

theorem a73048 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73048 ⟨trivial, a73047, trivial⟩

theorem a73049 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1826.g73049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73050 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1826.g73050 ⟨a73049, a73048, trivial, trivial⟩

theorem a73051 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1826.g73051 ⟨trivial, trivial, trivial, trivial⟩

theorem a73052 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1826.g73052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73053 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1826.g73053 ⟨a73052, trivial, trivial, trivial⟩

theorem a73054 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73054 ⟨trivial, a73053, trivial⟩

theorem a73055 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1826.g73055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73056 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1826.g73056 ⟨a73055, a73054, a73051, trivial⟩

theorem a73057 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73057 ⟨trivial, a73056, trivial⟩

theorem a73058 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1826.g73058 ⟨trivial, trivial, trivial, trivial⟩

theorem a73059 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1826.g73059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73060 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73060 ⟨trivial, a73059, trivial⟩

theorem a73061 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1826.g73061 ⟨trivial, a73060, trivial, trivial, trivial⟩

theorem a73062 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73062 ⟨trivial, a73061, trivial⟩

theorem a73063 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 87 Block1826.g73063 ⟨trivial, a73062, trivial, a73058, trivial, trivial, trivial, trivial⟩

theorem a73064 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1826.g73064 ⟨a73063, a73057, trivial, trivial, trivial, a73050, trivial⟩

theorem a73065 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1826.g73065 ⟨a73064, a73046, trivial, trivial, a73031, trivial⟩

theorem a73066 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1826.g73066 ⟨a73065, a73016, trivial⟩

theorem a73067 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1826.g73067 ⟨trivial, trivial, trivial⟩

theorem a73068 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1826.g73068 ⟨a73067, trivial⟩

theorem a73069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1826.g73069 ⟨a73068, trivial, trivial, trivial⟩

theorem a73070 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1826.g73070 ⟨a73069, trivial, trivial⟩

theorem a73071 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1826.g73071 ⟨a73070, trivial⟩

theorem a73072 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1826.g73072 ⟨trivial, trivial, trivial⟩

theorem a73073 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1826.g73073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73074 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1826.g73074 ⟨a73073, trivial, trivial⟩

theorem a73075 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1826.g73075 ⟨trivial, a73074, trivial⟩

theorem a73076 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1826.g73076 ⟨trivial, trivial, trivial, trivial⟩

theorem a73077 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1826.g73077 ⟨a73076, trivial⟩

theorem a73078 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1826.g73078 ⟨trivial, a73077, trivial, trivial, trivial, trivial, trivial⟩

theorem a73079 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1826.g73079 ⟨a73078, a73075, trivial, trivial, a73072, trivial⟩

theorem a73080 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1827.g73080 ⟨a73079, trivial, trivial⟩

theorem a73081 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1827.g73081 ⟨a73080, a73071, trivial⟩

theorem a73082 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1827.g73082 ⟨trivial, trivial, trivial⟩

theorem a73083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1827.g73083 ⟨trivial, a73082, trivial⟩

theorem a73084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1827.g73084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73085 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1827.g73085 ⟨a73084, a73083, trivial⟩

theorem a73086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1827.g73086 ⟨trivial, trivial, trivial, trivial⟩

theorem a73087 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1827.g73087 ⟨trivial, trivial, trivial, trivial, a73086, trivial⟩

theorem a73088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1827.g73088 ⟨a73087, a73085, trivial⟩

theorem a73089 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1827.g73089 ⟨trivial, trivial, trivial⟩

theorem a73090 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1827.g73090 ⟨trivial, a73089, trivial⟩

theorem a73091 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1827.g73091 ⟨trivial, a73090, trivial, trivial⟩

theorem a73092 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1827.g73092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73093 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1827.g73093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73094 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1827.g73094 ⟨a73093, trivial, trivial, trivial, trivial⟩

theorem a73095 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1827.g73095 ⟨trivial, a73094, trivial⟩

theorem a73096 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1827.g73096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73097 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1827.g73097 ⟨a73096, a73095, a73092, trivial⟩

theorem a73098 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1827.g73098 ⟨a73097, trivial⟩

theorem a73099 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1827.g73099 ⟨trivial, a73098, trivial⟩

theorem a73100 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1827.g73100 ⟨trivial, a73099, trivial⟩

theorem a73101 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1827.g73101 ⟨trivial, trivial, trivial⟩

theorem a73102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1827.g73102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1827.g73103 ⟨a73102, trivial, trivial⟩

theorem a73104 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1827.g73104 ⟨trivial, a73103, trivial⟩

theorem a73105 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1827.g73105 ⟨trivial, a73104, a73101, trivial⟩

theorem a73106 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1827.g73106 ⟨trivial, a73105, trivial⟩

theorem a73107 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1827.g73107 ⟨trivial, trivial, trivial, trivial⟩

theorem a73108 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1827.g73108 ⟨a73107, trivial⟩

theorem a73109 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1827.g73109 ⟨a73108, trivial⟩

theorem a73110 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1827.g73110 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73111 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1827.g73111 ⟨trivial, a73110, trivial⟩

theorem a73112 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 79 Block1827.g73112 ⟨trivial, a73111, a73109, trivial, trivial, trivial, trivial, trivial⟩

theorem a73113 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1827.g73113 ⟨a73112, a73106, a73100, trivial, trivial, a73091, trivial⟩

theorem a73114 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1827.g73114 ⟨a73113, trivial, trivial, a73088, trivial⟩

theorem a73115 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1827.g73115 ⟨a73114, a73081, trivial⟩

theorem a73116 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1827.g73116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73117 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1827.g73117 ⟨a73116, trivial, trivial⟩

theorem a73118 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1827.g73118 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73119 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1827.g73119 ⟨a73118, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
