module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0400
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0401
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0402
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0403
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0090
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0093
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0096
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0097
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0098
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0099

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a16000 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0400.g16000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16001 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16001 ⟨trivial, a16000, trivial⟩

theorem a16002 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block0400.g16002 ⟨trivial, a16001, trivial, trivial⟩

theorem a16003 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0400.g16003 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16004 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16004 ⟨trivial, a16003, trivial⟩

theorem a16005 : GoodAt (mkPar 10 4) tab10 [5, 0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0400.g16005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16006 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 7 Block0400.g16006 ⟨a16005, a16004, a16002, trivial, trivial, trivial, trivial⟩

theorem a16007 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16007 ⟨trivial, a16006, trivial⟩

theorem a16008 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0400.g16008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16009 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block0400.g16009 ⟨a16008, a16007, a15999, trivial, a15997, trivial⟩

theorem a16010 : GoodAt (mkPar 10 4) tab10 [4, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16010 ⟨trivial, a16009, trivial⟩

theorem a16011 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0400.g16011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16012 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0400.g16012 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16013 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 5, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0400.g16013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16014 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0400.g16014 ⟨a16013, trivial⟩

theorem a16015 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0400.g16015 ⟨a16014, trivial, trivial, trivial, a16012, trivial⟩

theorem a16016 : GoodAt (mkPar 10 4) tab10 [4, 5, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0400.g16016 ⟨a16015, trivial⟩

theorem a16017 : GoodAt (mkPar 10 4) tab10 [5, 5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0400.g16017 ⟨a16016, trivial, trivial, trivial, a16011, trivial⟩

theorem a16018 : GoodAt (mkPar 10 4) tab10 [5, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0400.g16018 ⟨a16017, a16010, trivial, trivial, trivial, a15988, trivial⟩

theorem a16019 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0400.g16019 ⟨a16018, a15972, a15896, trivial, trivial, a15891, trivial⟩

theorem a16020 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0400.g16020 ⟨a16019, a15828, a15594, trivial, trivial, a15585, trivial⟩

theorem a16021 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block0400.g16021 ⟨a16020, a15367, a14929, trivial, a14925, trivial⟩

theorem a16022 : GoodAt (mkPar 10 4) tab10 [0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0400.g16022 ⟨a16021, a14437, trivial⟩

theorem a16023 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0400.g16023 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16024 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0400.g16024 ⟨a16023, trivial, trivial, trivial⟩

theorem a16025 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0400.g16025 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16026 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0400.g16026 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16027 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16027 ⟨trivial, a16026, trivial⟩

theorem a16028 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0400.g16028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16029 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0400.g16029 ⟨a16028, a16027, trivial, trivial, a16025, trivial⟩

theorem a16030 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0400.g16030 ⟨a16029, a16024, trivial⟩

theorem a16031 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16031 ⟨trivial, a16030, trivial⟩

theorem a16032 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0400.g16032 ⟨trivial, trivial, trivial, trivial⟩

theorem a16033 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16033 ⟨trivial, a16032, trivial⟩

theorem a16034 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0400.g16034 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16035 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0400.g16035 ⟨a16034, a16033, trivial, trivial⟩

theorem a16036 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16036 ⟨trivial, a16035, trivial⟩

theorem a16037 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0400.g16037 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16038 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0400.g16038 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16039 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0400.g16039 ⟨trivial, a16038, trivial⟩

theorem a16040 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0401.g16040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16041 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0401.g16041 ⟨a16040, a16039, a16037, trivial⟩

theorem a16042 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16042 ⟨trivial, a16041, trivial⟩

theorem a16043 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0401.g16043 ⟨trivial, trivial, trivial, trivial⟩

theorem a16044 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0401.g16044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16045 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0401.g16045 ⟨a16044, trivial⟩

theorem a16046 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block0401.g16046 ⟨trivial, a16045, a16043, trivial⟩

theorem a16047 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0401.g16047 ⟨a16046, a16042, a16036, trivial⟩

theorem a16048 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0401.g16048 ⟨a16047, a16031, trivial⟩

theorem a16049 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0401.g16049 ⟨a16048, trivial⟩

theorem a16050 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0401.g16050 ⟨trivial, trivial, trivial⟩

theorem a16051 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16051 ⟨trivial, a16050, trivial⟩

theorem a16052 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block0401.g16052 ⟨trivial, a16051, trivial, trivial, trivial, trivial⟩

theorem a16053 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0401.g16053 ⟨a16052, trivial, trivial⟩

theorem a16054 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0401.g16054 ⟨trivial, trivial, trivial, trivial⟩

theorem a16055 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 2, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0401.g16055 ⟨trivial, trivial, trivial, trivial⟩

theorem a16056 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16056 ⟨trivial, a16055, trivial⟩

theorem a16057 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0401.g16057 ⟨trivial, a16056, trivial, trivial, trivial⟩

theorem a16058 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16058 ⟨trivial, a16057, trivial⟩

theorem a16059 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0401.g16059 ⟨trivial, trivial, trivial⟩

theorem a16060 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block0401.g16060 ⟨trivial, a16059, trivial, trivial, trivial⟩

theorem a16061 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0401.g16061 ⟨a16060, a16058, trivial, a16054, trivial⟩

theorem a16062 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0401.g16062 ⟨a16061, trivial, a16053, trivial⟩

theorem a16063 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0401.g16063 ⟨a16062, a16049, trivial⟩

theorem a16064 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0401.g16064 ⟨trivial, trivial, trivial, trivial⟩

theorem a16065 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16065 ⟨trivial, a16064, trivial⟩

theorem a16066 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16066 ⟨trivial, a16065, trivial⟩

theorem a16067 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16067 ⟨trivial, a16066, trivial⟩

theorem a16068 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0401.g16068 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16069 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0401.g16069 ⟨a16068, trivial, trivial⟩

theorem a16070 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0401.g16070 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16071 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0401.g16071 ⟨a16070, a16069, trivial⟩

theorem a16072 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16072 ⟨trivial, a16071, trivial⟩

theorem a16073 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0401.g16073 ⟨trivial, trivial, trivial, trivial⟩

theorem a16074 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0401.g16074 ⟨trivial, a16073, trivial⟩

theorem a16075 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0401.g16075 ⟨trivial, a16074, trivial, trivial, trivial, trivial, trivial⟩

theorem a16076 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0401.g16076 ⟨a16075, a16072, trivial, trivial, a16067, trivial⟩

theorem a16077 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0401.g16077 ⟨a16076, trivial, trivial⟩

theorem a16078 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0401.g16078 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16079 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0401.g16079 ⟨a16078, trivial, trivial⟩

theorem a16080 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16080 ⟨trivial, a16079, trivial⟩

theorem a16081 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0402.g16081 ⟨trivial, trivial, trivial, trivial⟩

theorem a16082 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0402.g16082 ⟨trivial, trivial, trivial, trivial⟩

theorem a16083 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16083 ⟨trivial, a16082, trivial⟩

theorem a16084 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0402.g16084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16085 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0402.g16085 ⟨a16084, a16083, trivial, trivial, trivial, a16081, trivial⟩

theorem a16086 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0402.g16086 ⟨a16085, a16080, a16077, trivial⟩

theorem a16087 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0402.g16087 ⟨trivial, trivial, trivial⟩

theorem a16088 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0402.g16088 ⟨a16087, trivial⟩

theorem a16089 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0402.g16089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16090 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0402.g16090 ⟨a16089, trivial, trivial⟩

theorem a16091 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0402.g16091 ⟨trivial, trivial, trivial, trivial⟩

theorem a16092 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0402.g16092 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16093 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0402.g16093 ⟨a16092, trivial, trivial, trivial, a16091, trivial⟩

theorem a16094 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0402.g16094 ⟨a16093, a16090, trivial⟩

theorem a16095 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16095 ⟨trivial, a16094, trivial⟩

theorem a16096 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0402.g16096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16097 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0402.g16097 ⟨a16096, trivial, trivial⟩

theorem a16098 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0402.g16098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16099 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0402.g16099 ⟨a16098, trivial, trivial, trivial⟩

theorem a16100 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16100 ⟨trivial, a16099, trivial⟩

theorem a16101 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0402.g16101 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16102 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0402.g16102 ⟨a16101, a16100, trivial, trivial, a16097, trivial⟩

theorem a16103 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0402.g16103 ⟨a16102, a16095, a16088, trivial⟩

theorem a16104 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0402.g16104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16105 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0402.g16105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16106 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16106 ⟨trivial, a16105, trivial⟩

theorem a16107 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0402.g16107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16108 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0402.g16108 ⟨a16107, a16106, trivial, trivial, a16104, trivial⟩

theorem a16109 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0402.g16109 ⟨a16108, a16103, trivial⟩

theorem a16110 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0402.g16110 ⟨trivial, trivial, trivial⟩

theorem a16111 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16111 ⟨trivial, a16110, trivial⟩

theorem a16112 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0402.g16112 ⟨a16111, a16109, trivial⟩

theorem a16113 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0402.g16113 ⟨trivial, trivial, trivial⟩

theorem a16114 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16114 ⟨trivial, a16113, trivial⟩

theorem a16115 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16115 ⟨trivial, a16114, trivial⟩

theorem a16116 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0402.g16116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16117 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0402.g16117 ⟨a16116, a16115, trivial, trivial⟩

theorem a16118 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0402.g16118 ⟨trivial, trivial, trivial, trivial⟩

theorem a16119 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0402.g16119 ⟨trivial, a16118, trivial⟩

theorem a16120 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0403.g16120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16121 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0403.g16121 ⟨a16120, a16119, trivial, a16117, trivial⟩

theorem a16122 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0403.g16122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16123 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0403.g16123 ⟨a16122, trivial, trivial⟩

theorem a16124 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0403.g16124 ⟨trivial, a16123, trivial⟩

theorem a16125 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0403.g16125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16126 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0403.g16126 ⟨a16125, a16124, trivial, trivial, trivial⟩

theorem a16127 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0403.g16127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16128 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0403.g16128 ⟨trivial, a16127, trivial⟩

theorem a16129 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0403.g16129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16130 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0403.g16130 ⟨a16129, a16128, a16126, trivial⟩

theorem a16131 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0403.g16131 ⟨trivial, a16130, trivial⟩

theorem a16132 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0403.g16132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16133 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0403.g16133 ⟨trivial, trivial, trivial, trivial, a16132, trivial⟩

theorem a16134 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0403.g16134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16135 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0403.g16135 ⟨trivial, trivial, trivial, a16134, trivial⟩

theorem a16136 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0403.g16136 ⟨trivial, a16135, trivial⟩

theorem a16137 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block0403.g16137 ⟨trivial, a16136, trivial, trivial, trivial, a16133, trivial⟩

theorem a16138 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0403.g16138 ⟨a16137, a16131, trivial, trivial, trivial, a16121, trivial⟩

theorem a16139 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0403.g16139 ⟨a16138, a16112, trivial, trivial, a16086, trivial⟩

theorem a16140 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0403.g16140 ⟨a16139, a16063, trivial⟩

theorem a16141 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0403.g16141 ⟨trivial, trivial, trivial⟩

theorem a16142 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block0403.g16142 ⟨a16141, trivial⟩

theorem a16143 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0403.g16143 ⟨trivial, a16142, trivial⟩

theorem a16144 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0403.g16144 ⟨trivial, trivial, trivial, trivial⟩

theorem a16145 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0403.g16145 ⟨trivial, trivial, trivial, trivial⟩

theorem a16146 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0403.g16146 ⟨trivial, a16145, trivial⟩

theorem a16147 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0403.g16147 ⟨trivial, a16146, trivial⟩

theorem a16148 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0403.g16148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16149 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0403.g16149 ⟨a16148, a16147, trivial, trivial, a16144, trivial⟩

theorem a16150 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0403.g16150 ⟨a16149, a16143, trivial⟩

theorem a16151 : GoodAt (mkPar 10 4) tab10 [1, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0403.g16151 ⟨trivial, a16150, trivial⟩

theorem a16152 : GoodAt (mkPar 10 4) tab10 [1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0403.g16152 ⟨a16151, a16140, trivial⟩

theorem a16153 : GoodAt (mkPar 10 4) tab10 [3, 1] :=
  good_split _ _ 300 _ 2 0 Block0403.g16153 ⟨a16152, a16022, trivial⟩

theorem a16154 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0403.g16154 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16155 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0403.g16155 ⟨a16154, trivial, trivial, trivial⟩

theorem a16156 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0403.g16156 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16157 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0403.g16157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16158 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0403.g16158 ⟨a16157, trivial, trivial, trivial, a16156, trivial⟩

theorem a16159 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0403.g16159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
