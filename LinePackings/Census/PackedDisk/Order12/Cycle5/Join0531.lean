module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2124
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2125
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2126
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2127
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0530

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a84960 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2124.g84960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84961 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2124.g84961 ⟨a84960, trivial, trivial, trivial, a84959, trivial⟩

theorem a84962 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2124.g84962 ⟨a84961, a84958, trivial⟩

theorem a84963 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84963 ⟨trivial, a84962, trivial⟩

theorem a84964 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2124.g84964 ⟨trivial, trivial, trivial, trivial⟩

theorem a84965 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84965 ⟨trivial, a84964, trivial⟩

theorem a84966 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2124.g84966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84967 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block2124.g84967 ⟨a84966, a84965, trivial, trivial, trivial, trivial, trivial⟩

theorem a84968 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2124.g84968 ⟨a84967, a84963, trivial, trivial⟩

theorem a84969 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84969 ⟨trivial, a84968, trivial⟩

theorem a84970 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2124.g84970 ⟨trivial, trivial, trivial⟩

theorem a84971 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2124.g84971 ⟨trivial, trivial, a84970, trivial⟩

theorem a84972 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84972 ⟨trivial, a84971, trivial⟩

theorem a84973 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2124.g84973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84974 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2124.g84974 ⟨a84973, a84972, trivial, trivial, trivial⟩

theorem a84975 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2124.g84975 ⟨trivial, trivial, trivial⟩

theorem a84976 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2124.g84976 ⟨trivial, a84975, trivial, trivial⟩

theorem a84977 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84977 ⟨trivial, a84976, trivial⟩

theorem a84978 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84978 ⟨trivial, a84977, trivial⟩

theorem a84979 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2124.g84979 ⟨trivial, trivial, trivial⟩

theorem a84980 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2124.g84980 ⟨trivial, trivial, a84979, trivial⟩

theorem a84981 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84981 ⟨trivial, a84980, trivial⟩

theorem a84982 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2124.g84982 ⟨trivial, a84981, trivial, trivial, trivial⟩

theorem a84983 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84983 ⟨trivial, a84982, trivial⟩

theorem a84984 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2124.g84984 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a84985 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84985 ⟨trivial, a84984, trivial⟩

theorem a84986 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2124.g84986 ⟨trivial, a84985, trivial, trivial, trivial⟩

theorem a84987 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2124.g84987 ⟨a84986, trivial⟩

theorem a84988 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84988 ⟨trivial, a84987, trivial⟩

theorem a84989 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84989 ⟨trivial, a84988, trivial⟩

theorem a84990 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 239 Block2124.g84990 ⟨trivial, trivial, trivial, a84989, trivial, trivial, trivial, trivial, trivial⟩

theorem a84991 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2124.g84991 ⟨a84990, a84983, a84978, trivial, trivial, trivial, a84974, trivial⟩

theorem a84992 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2124.g84992 ⟨a84991, a84969, trivial, trivial, a84955, trivial⟩

theorem a84993 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2124.g84993 ⟨a84992, a84938, trivial⟩

theorem a84994 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2124.g84994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2124.g84995 ⟨a84994, trivial, trivial, trivial, trivial, trivial⟩

theorem a84996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2124.g84996 ⟨a84995, trivial, trivial⟩

theorem a84997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2124.g84997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a84998 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2124.g84998 ⟨a84997, a84996, trivial⟩

theorem a84999 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2124.g84999 ⟨trivial, a84998, trivial⟩

theorem a85000 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2125.g85000 ⟨a84999, a84993, trivial⟩

theorem a85001 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2125.g85001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85002 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2125.g85002 ⟨a85001, trivial⟩

theorem a85003 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2125.g85003 ⟨trivial, a85002, trivial, trivial, trivial, trivial⟩

theorem a85004 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2125.g85004 ⟨a85003, trivial, trivial, trivial⟩

theorem a85005 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2125.g85005 ⟨trivial, trivial, a85004, trivial⟩

theorem a85006 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2125.g85006 ⟨trivial, trivial, a85005, trivial⟩

theorem a85007 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2125.g85007 ⟨trivial, a85006, trivial⟩

theorem a85008 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2125.g85008 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85009 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2125.g85009 ⟨a85008, a85007, trivial⟩

theorem a85010 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2125.g85010 ⟨trivial, trivial, trivial⟩

theorem a85011 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2125.g85011 ⟨trivial, a85010, trivial⟩

theorem a85012 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2125.g85012 ⟨trivial, a85011, trivial, trivial, trivial⟩

theorem a85013 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2125.g85013 ⟨trivial, trivial, trivial, trivial⟩

theorem a85014 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2125.g85014 ⟨trivial, trivial, a85013, trivial⟩

theorem a85015 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2125.g85015 ⟨trivial, trivial, trivial⟩

theorem a85016 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2125.g85016 ⟨trivial, a85015, a85014, trivial⟩

theorem a85017 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2125.g85017 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85018 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2125.g85018 ⟨a85017, a85016, trivial⟩

theorem a85019 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2125.g85019 ⟨trivial, trivial, trivial, trivial⟩

theorem a85020 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2125.g85020 ⟨trivial, trivial, trivial, trivial, a85019, trivial⟩

theorem a85021 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2125.g85021 ⟨a85020, a85018, trivial⟩

theorem a85022 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2125.g85022 ⟨trivial, a85021, trivial⟩

theorem a85023 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2125.g85023 ⟨trivial, trivial, trivial, trivial⟩

theorem a85024 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2125.g85024 ⟨trivial, trivial, trivial, trivial⟩

theorem a85025 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2125.g85025 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85026 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2125.g85026 ⟨trivial, trivial, trivial⟩

theorem a85027 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2125.g85027 ⟨trivial, trivial, a85026, trivial⟩

theorem a85028 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2125.g85028 ⟨trivial, a85027, trivial⟩

theorem a85029 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2125.g85029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85030 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 86 Block2125.g85030 ⟨a85029, a85028, trivial, a85025, trivial, a85024, trivial, trivial, a85023, trivial⟩

theorem a85031 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2125.g85031 ⟨a85030, a85022, a85012, trivial, trivial, a85009, trivial⟩

theorem a85032 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2125.g85032 ⟨a85031, trivial, trivial⟩

theorem a85033 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2125.g85033 ⟨trivial, trivial, trivial, trivial⟩

theorem a85034 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2125.g85034 ⟨trivial, a85033, trivial⟩

theorem a85035 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2125.g85035 ⟨trivial, trivial, a85034, trivial⟩

theorem a85036 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2125.g85036 ⟨trivial, trivial, trivial⟩

theorem a85037 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2125.g85037 ⟨trivial, a85036, trivial⟩

theorem a85038 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2125.g85038 ⟨trivial, a85037, trivial, trivial⟩

theorem a85039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2125.g85039 ⟨trivial, trivial, trivial, trivial⟩

theorem a85040 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85040 ⟨trivial, a85039, trivial⟩

theorem a85041 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2126.g85041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85042 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2126.g85042 ⟨a85041, a85040, trivial⟩

theorem a85043 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85043 ⟨trivial, a85042, trivial⟩

theorem a85044 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2126.g85044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85045 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2126.g85045 ⟨trivial, trivial, trivial, trivial⟩

theorem a85046 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85046 ⟨trivial, a85045, trivial⟩

theorem a85047 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 766 Block2126.g85047 ⟨trivial, a85046, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a85044, trivial⟩

theorem a85048 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2126.g85048 ⟨a85047, a85043, a85038, trivial, trivial, a85035, trivial⟩

theorem a85049 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2126.g85049 ⟨a85048, trivial, trivial⟩

theorem a85050 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85050 ⟨trivial, a85049, trivial⟩

theorem a85051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2126.g85051 ⟨trivial, trivial, trivial, trivial⟩

theorem a85052 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85052 ⟨trivial, a85051, trivial⟩

theorem a85053 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2126.g85053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85054 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2126.g85054 ⟨a85053, a85052, trivial⟩

theorem a85055 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85055 ⟨trivial, a85054, trivial⟩

theorem a85056 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2126.g85056 ⟨trivial, trivial, trivial, trivial⟩

theorem a85057 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85057 ⟨trivial, a85056, trivial⟩

theorem a85058 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2126.g85058 ⟨trivial, a85057, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85059 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2126.g85059 ⟨a85058, a85055, trivial, trivial⟩

theorem a85060 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2126.g85060 ⟨trivial, trivial, trivial, trivial⟩

theorem a85061 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85061 ⟨trivial, a85060, trivial⟩

theorem a85062 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2126.g85062 ⟨trivial, a85061, trivial, trivial, trivial⟩

theorem a85063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2126.g85063 ⟨trivial, trivial, trivial, trivial⟩

theorem a85064 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85064 ⟨trivial, a85063, trivial⟩

theorem a85065 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2126.g85065 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2126.g85066 ⟨a85065, a85064, trivial⟩

theorem a85067 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85067 ⟨trivial, a85066, trivial⟩

theorem a85068 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2126.g85068 ⟨trivial, trivial, trivial, trivial⟩

theorem a85069 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85069 ⟨trivial, a85068, trivial⟩

theorem a85070 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2126.g85070 ⟨trivial, a85069, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85071 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2126.g85071 ⟨a85070, a85067, trivial, trivial⟩

theorem a85072 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85072 ⟨trivial, a85071, trivial⟩

theorem a85073 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2126.g85073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85074 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2126.g85074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85075 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2126.g85075 ⟨trivial, a85074, trivial⟩

theorem a85076 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2126.g85076 ⟨trivial, a85075, trivial, trivial, trivial, trivial, trivial, trivial, a85073, trivial⟩

theorem a85077 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2126.g85077 ⟨a85076, a85072, trivial, a85062, trivial, trivial, a85059, trivial⟩

theorem a85078 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2126.g85078 ⟨a85077, a85050, a85032, trivial⟩

theorem a85079 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2126.g85079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85080 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2127.g85080 ⟨a85079, trivial, trivial⟩

theorem a85081 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2127.g85081 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85082 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2127.g85082 ⟨a85081, a85080, trivial⟩

theorem a85083 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2127.g85083 ⟨trivial, trivial, a85082, trivial⟩

theorem a85084 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2127.g85084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85085 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2127.g85085 ⟨a85084, trivial, trivial, trivial⟩

theorem a85086 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2127.g85086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85087 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2127.g85087 ⟨a85086, trivial, a85085, trivial⟩

theorem a85088 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2127.g85088 ⟨trivial, trivial, trivial⟩

theorem a85089 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2127.g85089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85090 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2127.g85090 ⟨a85089, trivial, trivial, trivial, trivial⟩

theorem a85091 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2127.g85091 ⟨a85090, a85088, a85087, trivial⟩

theorem a85092 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2127.g85092 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85093 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2127.g85093 ⟨a85092, trivial, trivial, trivial⟩

theorem a85094 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2127.g85094 ⟨trivial, trivial, trivial⟩

theorem a85095 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2127.g85095 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85096 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2127.g85096 ⟨trivial, trivial, trivial⟩

theorem a85097 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2127.g85097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85098 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2127.g85098 ⟨a85097, a85096, trivial, trivial, trivial, trivial, a85095, trivial⟩

theorem a85099 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2127.g85099 ⟨a85098, a85094, trivial, trivial, a85093, trivial⟩

theorem a85100 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2127.g85100 ⟨a85099, a85091, trivial⟩

theorem a85101 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2127.g85101 ⟨trivial, trivial, trivial, trivial⟩

theorem a85102 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2127.g85102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85103 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2127.g85103 ⟨a85102, trivial, a85101, trivial⟩

theorem a85104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2127.g85104 ⟨trivial, trivial, trivial, trivial⟩

theorem a85105 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2127.g85105 ⟨trivial, a85104, trivial⟩

theorem a85106 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2127.g85106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2127.g85107 ⟨a85106, a85105, a85103, trivial⟩

theorem a85108 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2127.g85108 ⟨trivial, trivial, trivial, trivial⟩

theorem a85109 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2127.g85109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85110 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2127.g85110 ⟨a85109, a85108, trivial⟩

theorem a85111 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2127.g85111 ⟨trivial, a85110, trivial⟩

theorem a85112 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2127.g85112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85113 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2127.g85113 ⟨trivial, trivial, trivial, trivial⟩

theorem a85114 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2127.g85114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85115 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 110 Block2127.g85115 ⟨a85114, trivial, trivial, a85113, trivial, trivial, trivial, a85112, trivial⟩

theorem a85116 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2127.g85116 ⟨a85115, a85111, trivial, trivial, a85107, trivial⟩

theorem a85117 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2127.g85117 ⟨a85116, a85100, trivial⟩

theorem a85118 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2127.g85118 ⟨trivial, trivial, trivial⟩

theorem a85119 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2127.g85119 ⟨trivial, a85118, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
