module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0400
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0401
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0402
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0403
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0097
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0098
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0099

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a16000 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16000 ⟨trivial, a15999, trivial⟩

theorem a16001 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0400.g16001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16002 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0400.g16002 ⟨a16001, a16000, a15994, trivial, trivial⟩

theorem a16003 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0400.g16003 ⟨trivial, trivial, trivial⟩

theorem a16004 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0400.g16004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16005 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0400.g16005 ⟨a16004, trivial, a16003, trivial⟩

theorem a16006 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16006 ⟨trivial, a16005, trivial⟩

theorem a16007 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0400.g16007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16008 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0400.g16008 ⟨a16007, a16006, trivial, trivial, trivial⟩

theorem a16009 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16009 ⟨trivial, a16008, trivial⟩

theorem a16010 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0400.g16010 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16011 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0400.g16011 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16012 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16012 ⟨trivial, a16011, trivial⟩

theorem a16013 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0400.g16013 ⟨trivial, a16012, trivial, trivial, trivial, trivial, trivial, a16010, trivial⟩

theorem a16014 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0400.g16014 ⟨a16013, a16009, trivial, trivial, trivial, a16002, trivial⟩

theorem a16015 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0400.g16015 ⟨a16014, a15991, a15963, trivial⟩

theorem a16016 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0400.g16016 ⟨trivial, trivial, trivial⟩

theorem a16017 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16017 ⟨trivial, a16016, trivial⟩

theorem a16018 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0400.g16018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16019 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0400.g16019 ⟨a16018, a16017, trivial, trivial⟩

theorem a16020 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0400.g16020 ⟨trivial, trivial, a16019, trivial⟩

theorem a16021 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16021 ⟨trivial, a16020, trivial⟩

theorem a16022 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0400.g16022 ⟨a16021, a16015, trivial⟩

theorem a16023 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0400.g16023 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16024 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0400.g16024 ⟨trivial, trivial, a16023, trivial⟩

theorem a16025 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16025 ⟨trivial, a16024, trivial⟩

theorem a16026 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16026 ⟨trivial, a16025, trivial⟩

theorem a16027 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0400.g16027 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0400.g16028 ⟨a16027, a16026, trivial⟩

theorem a16029 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16029 ⟨trivial, a16028, trivial⟩

theorem a16030 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0400.g16030 ⟨trivial, trivial, trivial, trivial⟩

theorem a16031 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16031 ⟨trivial, a16030, trivial⟩

theorem a16032 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16032 ⟨trivial, a16031, trivial⟩

theorem a16033 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16033 ⟨trivial, a16032, trivial⟩

theorem a16034 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0400.g16034 ⟨trivial, trivial, trivial, trivial⟩

theorem a16035 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16035 ⟨trivial, a16034, trivial⟩

theorem a16036 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0400.g16036 ⟨trivial, a16035, trivial, trivial, trivial, trivial, trivial, a16033, trivial⟩

theorem a16037 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0400.g16037 ⟨a16036, a16029, trivial, trivial⟩

theorem a16038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0400.g16038 ⟨trivial, trivial, trivial⟩

theorem a16039 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0400.g16039 ⟨trivial, a16038, trivial⟩

theorem a16040 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16040 ⟨trivial, a16039, trivial⟩

theorem a16041 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16041 ⟨trivial, a16040, trivial⟩

theorem a16042 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0401.g16042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16043 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0401.g16043 ⟨a16042, a16041, trivial, trivial⟩

theorem a16044 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16044 ⟨trivial, a16043, trivial⟩

theorem a16045 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0401.g16045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16046 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0401.g16046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a16045, trivial⟩

theorem a16047 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0401.g16047 ⟨a16046, a16044, trivial, a16037, trivial⟩

theorem a16048 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0401.g16048 ⟨trivial, trivial, trivial, trivial⟩

theorem a16049 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0401.g16049 ⟨trivial, trivial, a16048, trivial⟩

theorem a16050 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0401.g16050 ⟨trivial, trivial, trivial⟩

theorem a16051 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16051 ⟨trivial, a16050, trivial⟩

theorem a16052 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0401.g16052 ⟨trivial, a16051, trivial, trivial, trivial⟩

theorem a16053 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0401.g16053 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16054 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16054 ⟨trivial, a16053, trivial⟩

theorem a16055 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0401.g16055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16056 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0401.g16056 ⟨a16055, a16054, a16052, trivial⟩

theorem a16057 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0401.g16057 ⟨trivial, trivial, trivial, trivial⟩

theorem a16058 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0401.g16058 ⟨a16057, trivial, a16056, trivial⟩

theorem a16059 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0401.g16059 ⟨trivial, trivial, trivial⟩

theorem a16060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0401.g16060 ⟨trivial, trivial, a16059, trivial⟩

theorem a16061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0401.g16061 ⟨trivial, trivial, trivial, trivial⟩

theorem a16062 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0401.g16062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0401.g16063 ⟨a16062, a16061, trivial⟩

theorem a16064 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0401.g16064 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16065 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0401.g16065 ⟨a16064, a16063, trivial⟩

theorem a16066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0401.g16066 ⟨trivial, trivial, trivial, trivial⟩

theorem a16067 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0401.g16067 ⟨trivial, trivial, trivial, trivial, trivial, a16066, trivial⟩

theorem a16068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0401.g16068 ⟨a16067, a16065, trivial⟩

theorem a16069 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16069 ⟨trivial, a16068, trivial⟩

theorem a16070 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0401.g16070 ⟨trivial, trivial, trivial⟩

theorem a16071 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0401.g16071 ⟨trivial, trivial, trivial, trivial⟩

theorem a16072 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16072 ⟨trivial, a16071, trivial⟩

theorem a16073 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0401.g16073 ⟨trivial, a16072, trivial, trivial, trivial, trivial, trivial, a16070, trivial⟩

theorem a16074 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0401.g16074 ⟨a16073, a16069, a16060, trivial, trivial⟩

theorem a16075 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0401.g16075 ⟨trivial, trivial, trivial⟩

theorem a16076 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16076 ⟨trivial, a16075, trivial⟩

theorem a16077 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0401.g16077 ⟨trivial, a16076, trivial⟩

theorem a16078 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0401.g16078 ⟨trivial, a16077, trivial, trivial⟩

theorem a16079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0401.g16079 ⟨trivial, trivial, trivial⟩

theorem a16080 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16080 ⟨trivial, a16079, trivial⟩

theorem a16081 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0402.g16081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16082 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0402.g16082 ⟨a16081, a16080, trivial⟩

theorem a16083 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16083 ⟨trivial, a16082, trivial⟩

theorem a16084 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0402.g16084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16085 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0402.g16085 ⟨a16084, a16083, a16078, trivial, trivial⟩

theorem a16086 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16086 ⟨trivial, a16085, trivial⟩

theorem a16087 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0402.g16087 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16088 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0402.g16088 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16089 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16089 ⟨trivial, a16088, trivial⟩

theorem a16090 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0402.g16090 ⟨trivial, a16089, trivial, trivial, trivial, trivial, a16087, trivial⟩

theorem a16091 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0402.g16091 ⟨a16090, a16086, trivial, a16074, trivial⟩

theorem a16092 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0402.g16092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16093 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16093 ⟨trivial, a16092, trivial⟩

theorem a16094 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0402.g16094 ⟨a16093, a16091, trivial⟩

theorem a16095 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0402.g16095 ⟨trivial, trivial, trivial, trivial⟩

theorem a16096 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16096 ⟨trivial, a16095, trivial⟩

theorem a16097 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16097 ⟨trivial, a16096, trivial⟩

theorem a16098 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16098 ⟨trivial, a16097, trivial⟩

theorem a16099 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16099 ⟨trivial, a16098, trivial⟩

theorem a16100 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0402.g16100 ⟨trivial, a16099, trivial, trivial, trivial⟩

theorem a16101 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0402.g16101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16102 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16102 ⟨trivial, a16101, trivial⟩

theorem a16103 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0402.g16103 ⟨trivial, a16102, trivial, trivial, a16100, trivial⟩

theorem a16104 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0402.g16104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16105 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0402.g16105 ⟨trivial, trivial, a16104, trivial⟩

theorem a16106 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0402.g16106 ⟨trivial, trivial, trivial, trivial⟩

theorem a16107 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16107 ⟨trivial, a16106, trivial⟩

theorem a16108 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0402.g16108 ⟨trivial, a16107, trivial, trivial, trivial, trivial⟩

theorem a16109 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0402.g16109 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16110 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16110 ⟨trivial, a16109, trivial⟩

theorem a16111 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0402.g16111 ⟨trivial, a16110, trivial, trivial, a16108, trivial⟩

theorem a16112 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16112 ⟨trivial, a16111, trivial⟩

theorem a16113 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0402.g16113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16114 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 62 Block0402.g16114 ⟨a16113, a16112, a16105, trivial, trivial, trivial, trivial, trivial, a16103, trivial⟩

theorem a16115 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0402.g16115 ⟨a16114, a16094, a16058, a16049, trivial, trivial, trivial, a16047, trivial⟩

theorem a16116 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0402.g16116 ⟨a16115, a16022, a15900, trivial, trivial, a15875, trivial⟩

theorem a16117 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0402.g16117 ⟨a16116, a15801, a15573, trivial⟩

theorem a16118 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0402.g16118 ⟨trivial, trivial, trivial⟩

theorem a16119 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0402.g16119 ⟨trivial, a16118, trivial⟩

theorem a16120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0403.g16120 ⟨trivial, a16119, trivial, trivial, trivial⟩

theorem a16121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0403.g16121 ⟨a16120, trivial, trivial⟩

theorem a16122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0403.g16122 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16123 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0403.g16123 ⟨a16122, a16121, trivial⟩

theorem a16124 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0403.g16124 ⟨trivial, trivial, trivial⟩

theorem a16125 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0403.g16125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16126 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0403.g16126 ⟨a16125, trivial, trivial, trivial, trivial, a16124, trivial⟩

theorem a16127 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0403.g16127 ⟨a16126, trivial, trivial⟩

theorem a16128 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0403.g16128 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0403.g16129 ⟨a16128, a16127, trivial⟩

theorem a16130 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0403.g16130 ⟨trivial, a16129, trivial⟩

theorem a16131 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0403.g16131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16132 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0403.g16132 ⟨a16131, trivial, trivial⟩

theorem a16133 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0403.g16133 ⟨trivial, trivial, a16132, trivial⟩

theorem a16134 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0403.g16134 ⟨trivial, trivial, trivial, trivial⟩

theorem a16135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0403.g16135 ⟨trivial, trivial, trivial⟩

theorem a16136 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0403.g16136 ⟨trivial, a16135, trivial⟩

theorem a16137 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0403.g16137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16138 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0403.g16138 ⟨a16137, a16136, trivial, trivial⟩

theorem a16139 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0403.g16139 ⟨trivial, trivial, a16138, trivial⟩

theorem a16140 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0403.g16140 ⟨trivial, a16139, trivial⟩

theorem a16141 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0403.g16141 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16142 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0403.g16142 ⟨trivial, a16141, trivial⟩

theorem a16143 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0403.g16143 ⟨trivial, a16142, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16144 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0403.g16144 ⟨a16143, a16140, a16134, trivial, trivial, a16133, trivial⟩

theorem a16145 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0403.g16145 ⟨a16144, a16130, a16123, trivial⟩

theorem a16146 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0403.g16146 ⟨trivial, trivial, trivial, trivial⟩

theorem a16147 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0403.g16147 ⟨trivial, a16146, trivial⟩

theorem a16148 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0403.g16148 ⟨a16147, a16145, trivial⟩

theorem a16149 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0403.g16149 ⟨a16148, a16117, trivial⟩

theorem a16150 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0403.g16150 ⟨trivial, trivial, trivial⟩

theorem a16151 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0403.g16151 ⟨trivial, trivial, a16150, trivial⟩

theorem a16152 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0403.g16152 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16153 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0403.g16153 ⟨trivial, a16152, trivial⟩

theorem a16154 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0403.g16154 ⟨trivial, a16153, trivial, trivial, trivial, trivial, trivial⟩

theorem a16155 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0403.g16155 ⟨a16154, trivial, trivial⟩

theorem a16156 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0403.g16156 ⟨trivial, a16155, trivial⟩

theorem a16157 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0403.g16157 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16158 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0403.g16158 ⟨a16157, a16156, trivial⟩

theorem a16159 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0403.g16159 ⟨trivial, a16158, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
