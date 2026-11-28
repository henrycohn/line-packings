module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1624
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1625
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1626
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1627
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0405

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a64960 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1624.g64960 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64961 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1624.g64961 ⟨trivial, a64960, trivial⟩

theorem a64962 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1624.g64962 ⟨trivial, a64961, trivial, trivial, trivial, trivial, trivial⟩

theorem a64963 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1624.g64963 ⟨a64962, a64959, trivial, trivial⟩

theorem a64964 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1624.g64964 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1624.g64965 ⟨a64964, a64963, trivial⟩

theorem a64966 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1624.g64966 ⟨a64965, trivial⟩

theorem a64967 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1624.g64967 ⟨a64966, a64953, trivial⟩

theorem a64968 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1624.g64968 ⟨a64967, trivial⟩

theorem a64969 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1624.g64969 ⟨a64968, trivial⟩

theorem a64970 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1624.g64970 ⟨trivial, trivial, trivial⟩

theorem a64971 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1624.g64971 ⟨trivial, trivial, trivial, trivial⟩

theorem a64972 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1624.g64972 ⟨trivial, trivial, trivial, trivial⟩

theorem a64973 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1624.g64973 ⟨trivial, a64972, trivial⟩

theorem a64974 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1624.g64974 ⟨trivial, a64973, trivial, trivial⟩

theorem a64975 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1624.g64975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64976 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1624.g64976 ⟨a64975, trivial, trivial, trivial⟩

theorem a64977 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1624.g64977 ⟨trivial, trivial, trivial, trivial⟩

theorem a64978 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1624.g64978 ⟨trivial, a64977, trivial⟩

theorem a64979 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1624.g64979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64980 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1624.g64980 ⟨a64979, a64978, a64976, trivial⟩

theorem a64981 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1624.g64981 ⟨trivial, a64980, trivial⟩

theorem a64982 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1624.g64982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64983 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1624.g64983 ⟨trivial, a64982, trivial⟩

theorem a64984 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1624.g64984 ⟨trivial, a64983, trivial, trivial, trivial, trivial, trivial⟩

theorem a64985 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1624.g64985 ⟨a64984, a64981, trivial, a64974, trivial⟩

theorem a64986 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1624.g64986 ⟨a64985, trivial⟩

theorem a64987 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1624.g64987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64988 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1624.g64988 ⟨a64987, trivial⟩

theorem a64989 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1624.g64989 ⟨a64988, a64986, trivial, a64971, trivial⟩

theorem a64990 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1624.g64990 ⟨a64989, trivial, a64970, trivial⟩

theorem a64991 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1624.g64991 ⟨a64990, trivial, trivial⟩

theorem a64992 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1624.g64992 ⟨a64991, a64969, trivial⟩

theorem a64993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1624.g64993 ⟨trivial, trivial, trivial, trivial⟩

theorem a64994 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1624.g64994 ⟨trivial, a64993, trivial⟩

theorem a64995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1624.g64995 ⟨a64994, trivial⟩

theorem a64996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1624.g64996 ⟨trivial, a64995, trivial, trivial⟩

theorem a64997 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1624.g64997 ⟨a64996, trivial⟩

theorem a64998 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1624.g64998 ⟨a64997, trivial⟩

theorem a64999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1624.g64999 ⟨trivial, a64998, trivial⟩

theorem a65000 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1625.g65000 ⟨trivial, trivial, trivial⟩

theorem a65001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1625.g65001 ⟨trivial, trivial, trivial⟩

theorem a65002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65002 ⟨trivial, a65001, trivial⟩

theorem a65003 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1625.g65003 ⟨trivial, a65002, trivial, trivial⟩

theorem a65004 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65004 ⟨trivial, a65003, trivial⟩

theorem a65005 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65005 ⟨trivial, a65004, trivial⟩

theorem a65006 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1625.g65006 ⟨trivial, trivial, trivial, trivial⟩

theorem a65007 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65007 ⟨trivial, a65006, trivial⟩

theorem a65008 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1625.g65008 ⟨trivial, a65007, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65009 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1625.g65009 ⟨a65008, a65005, trivial, trivial, trivial, trivial, trivial⟩

theorem a65010 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1625.g65010 ⟨a65009, trivial, trivial, a65000, trivial⟩

theorem a65011 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1625.g65011 ⟨a65010, a64999, trivial⟩

theorem a65012 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1625.g65012 ⟨trivial, trivial, trivial, trivial⟩

theorem a65013 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1625.g65013 ⟨trivial, trivial, trivial⟩

theorem a65014 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65014 ⟨trivial, a65013, trivial⟩

theorem a65015 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1625.g65015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65016 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1625.g65016 ⟨a65015, a65014, trivial, trivial, a65012, trivial⟩

theorem a65017 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1625.g65017 ⟨a65016, a65011, trivial⟩

theorem a65018 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1625.g65018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65019 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1625.g65019 ⟨a65018, trivial, trivial, trivial, trivial, trivial⟩

theorem a65020 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1625.g65020 ⟨a65019, trivial, trivial⟩

theorem a65021 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1625.g65021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65022 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1625.g65022 ⟨a65021, trivial, a65020, trivial⟩

theorem a65023 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1625.g65023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65024 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1625.g65024 ⟨a65023, trivial, trivial, trivial, trivial, trivial⟩

theorem a65025 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1625.g65025 ⟨a65024, trivial, trivial⟩

theorem a65026 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1625.g65026 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65027 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1625.g65027 ⟨a65026, a65025, trivial⟩

theorem a65028 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65028 ⟨trivial, a65027, trivial⟩

theorem a65029 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1625.g65029 ⟨trivial, trivial, trivial, trivial⟩

theorem a65030 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65030 ⟨trivial, a65029, trivial⟩

theorem a65031 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1625.g65031 ⟨trivial, a65030, trivial, trivial, trivial, trivial, trivial⟩

theorem a65032 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1625.g65032 ⟨a65031, a65028, trivial, trivial⟩

theorem a65033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1625.g65033 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65034 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1625.g65034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65035 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65035 ⟨trivial, a65034, trivial⟩

theorem a65036 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1625.g65036 ⟨trivial, a65035, trivial, trivial, a65033, trivial⟩

theorem a65037 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1625.g65037 ⟨a65036, a65032, trivial⟩

theorem a65038 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1625.g65038 ⟨trivial, a65037, trivial⟩

theorem a65039 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1625.g65039 ⟨trivial, trivial, trivial, trivial⟩

theorem a65040 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1626.g65040 ⟨trivial, trivial, trivial, a65039, trivial⟩

theorem a65041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1626.g65041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65042 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1626.g65042 ⟨a65041, trivial, trivial⟩

theorem a65043 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65043 ⟨trivial, a65042, trivial⟩

theorem a65044 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65044 ⟨trivial, a65043, trivial⟩

theorem a65045 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1626.g65045 ⟨trivial, a65044, trivial, trivial, trivial⟩

theorem a65046 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1626.g65046 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65047 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65047 ⟨trivial, a65046, trivial⟩

theorem a65048 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1626.g65048 ⟨trivial, a65047, a65045, trivial⟩

theorem a65049 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65049 ⟨trivial, a65048, trivial⟩

theorem a65050 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1626.g65050 ⟨trivial, trivial, trivial, trivial⟩

theorem a65051 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65051 ⟨trivial, a65050, trivial⟩

theorem a65052 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1626.g65052 ⟨trivial, a65051, trivial, trivial, trivial, trivial⟩

theorem a65053 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1626.g65053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65054 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65054 ⟨trivial, a65053, trivial⟩

theorem a65055 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1626.g65055 ⟨trivial, a65054, trivial, a65052, trivial⟩

theorem a65056 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1626.g65056 ⟨a65055, trivial⟩

theorem a65057 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1626.g65057 ⟨trivial, a65056, trivial, trivial, trivial, trivial, trivial⟩

theorem a65058 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1626.g65058 ⟨a65057, a65049, trivial, trivial, trivial, a65040, trivial⟩

theorem a65059 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1626.g65059 ⟨a65058, a65038, trivial, trivial, a65022, trivial⟩

theorem a65060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1626.g65060 ⟨a65059, trivial, trivial, a65017, trivial⟩

theorem a65061 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1626.g65061 ⟨a65060, a64992, trivial⟩

theorem a65062 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1626.g65062 ⟨trivial, trivial, trivial⟩

theorem a65063 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1626.g65063 ⟨trivial, trivial, trivial, trivial⟩

theorem a65064 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65064 ⟨trivial, a65063, trivial⟩

theorem a65065 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1626.g65065 ⟨a65064, trivial⟩

theorem a65066 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1626.g65066 ⟨trivial, a65065, trivial, trivial⟩

theorem a65067 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1626.g65067 ⟨trivial, trivial, trivial⟩

theorem a65068 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65068 ⟨trivial, a65067, trivial⟩

theorem a65069 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1626.g65069 ⟨trivial, a65068, trivial⟩

theorem a65070 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1626.g65070 ⟨trivial, trivial, trivial, trivial⟩

theorem a65071 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1626.g65071 ⟨trivial, trivial, a65070, trivial⟩

theorem a65072 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1626.g65072 ⟨a65071, trivial⟩

theorem a65073 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1626.g65073 ⟨trivial, a65072, trivial, trivial, trivial, trivial, trivial⟩

theorem a65074 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1626.g65074 ⟨a65073, a65069, a65066, trivial, a65062, trivial⟩

theorem a65075 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1626.g65075 ⟨a65074, trivial, trivial⟩

theorem a65076 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1626.g65076 ⟨a65075, trivial, trivial⟩

theorem a65077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1626.g65077 ⟨trivial, trivial, trivial⟩

theorem a65078 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1626.g65078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65079 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 31 Block1626.g65079 ⟨a65078, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65080 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1627.g65080 ⟨a65079, trivial, trivial, trivial, a65077, trivial⟩

theorem a65081 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1627.g65081 ⟨a65080, a65076, trivial⟩

theorem a65082 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1627.g65082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65083 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 31 Block1627.g65083 ⟨a65082, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1627.g65084 ⟨a65083, trivial, trivial, trivial, trivial⟩

theorem a65085 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1627.g65085 ⟨a65084, trivial, trivial⟩

theorem a65086 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1627.g65086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65087 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1627.g65087 ⟨a65086, trivial, trivial, trivial, trivial, trivial⟩

theorem a65088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1627.g65088 ⟨a65087, a65085, trivial⟩

theorem a65089 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65089 ⟨trivial, a65088, trivial⟩

theorem a65090 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1627.g65090 ⟨trivial, trivial, trivial⟩

theorem a65091 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1627.g65091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65092 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1627.g65092 ⟨a65091, trivial, trivial, trivial, a65090, trivial⟩

theorem a65093 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1627.g65093 ⟨a65092, trivial, trivial⟩

theorem a65094 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1627.g65094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65095 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1627.g65095 ⟨a65094, trivial, a65093, trivial⟩

theorem a65096 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1627.g65096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1627.g65097 ⟨a65096, trivial, trivial, trivial, trivial, trivial⟩

theorem a65098 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1627.g65098 ⟨a65097, trivial, trivial⟩

theorem a65099 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1627.g65099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65100 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1627.g65100 ⟨a65099, trivial, a65098, trivial⟩

theorem a65101 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65101 ⟨trivial, a65100, trivial⟩

theorem a65102 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1627.g65102 ⟨trivial, trivial, trivial⟩

theorem a65103 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65103 ⟨trivial, a65102, trivial⟩

theorem a65104 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65104 ⟨trivial, a65103, trivial⟩

theorem a65105 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65105 ⟨trivial, a65104, trivial⟩

theorem a65106 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65106 ⟨trivial, a65105, trivial⟩

theorem a65107 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1627.g65107 ⟨trivial, a65106, trivial, trivial⟩

theorem a65108 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1627.g65108 ⟨trivial, trivial, trivial, a65107, trivial⟩

theorem a65109 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1627.g65109 ⟨trivial, trivial, trivial⟩

theorem a65110 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1627.g65110 ⟨trivial, a65109, trivial, trivial⟩

theorem a65111 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1627.g65111 ⟨trivial, trivial, trivial⟩

theorem a65112 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65112 ⟨trivial, a65111, trivial⟩

theorem a65113 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1627.g65113 ⟨trivial, a65112, trivial, trivial⟩

theorem a65114 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1627.g65114 ⟨trivial, trivial, trivial, a65113, trivial⟩

theorem a65115 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65115 ⟨trivial, a65114, trivial⟩

theorem a65116 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1627.g65116 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65117 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1627.g65117 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65118 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1627.g65118 ⟨trivial, a65117, trivial⟩

theorem a65119 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 9 382 Block1627.g65119 ⟨trivial, a65118, trivial, trivial, trivial, trivial, trivial, trivial, a65116, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
