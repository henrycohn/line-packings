module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0376
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0377
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0378
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0379
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0093

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a15040 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0376.g15040 ⟨trivial, trivial, trivial⟩

theorem a15041 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0376.g15041 ⟨trivial, trivial, trivial, trivial⟩

theorem a15042 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0376.g15042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15043 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block0376.g15043 ⟨a15042, trivial, trivial, trivial, a15041, trivial⟩

theorem a15044 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0376.g15044 ⟨a15043, a15040, trivial⟩

theorem a15045 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15045 ⟨trivial, a15044, trivial⟩

theorem a15046 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0376.g15046 ⟨a15045, a15039, trivial⟩

theorem a15047 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0376.g15047 ⟨trivial, trivial, trivial, trivial⟩

theorem a15048 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0376.g15048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15049 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block0376.g15049 ⟨trivial, trivial, trivial, a15048, trivial⟩

theorem a15050 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block0376.g15050 ⟨a15049, trivial, a15047, trivial⟩

theorem a15051 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0376.g15051 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15052 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15052 ⟨trivial, a15051, trivial⟩

theorem a15053 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0376.g15053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15054 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block0376.g15054 ⟨trivial, trivial, trivial, trivial, a15053, trivial⟩

theorem a15055 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block0376.g15055 ⟨a15054, a15052, trivial, trivial, trivial⟩

theorem a15056 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0376.g15056 ⟨a15055, a15050, trivial⟩

theorem a15057 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0376.g15057 ⟨trivial, trivial, trivial⟩

theorem a15058 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0376.g15058 ⟨trivial, trivial, trivial, trivial⟩

theorem a15059 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0376.g15059 ⟨trivial, trivial, trivial, trivial, trivial, a15058, trivial⟩

theorem a15060 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block0376.g15060 ⟨a15059, trivial, trivial, a15057, trivial⟩

theorem a15061 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0376.g15061 ⟨a15060, a15056, trivial⟩

theorem a15062 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0376.g15062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15063 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0376.g15063 ⟨trivial, trivial, a15062, trivial⟩

theorem a15064 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0376.g15064 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15065 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15065 ⟨trivial, a15064, trivial⟩

theorem a15066 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0376.g15066 ⟨trivial, a15065, trivial, trivial, trivial, trivial, trivial⟩

theorem a15067 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0376.g15067 ⟨a15066, a15063, trivial⟩

theorem a15068 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0376.g15068 ⟨trivial, trivial, trivial⟩

theorem a15069 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15069 ⟨trivial, a15068, trivial⟩

theorem a15070 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0376.g15070 ⟨trivial, trivial, trivial, trivial⟩

theorem a15071 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15071 ⟨trivial, a15070, trivial⟩

theorem a15072 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block0376.g15072 ⟨trivial, a15071, trivial, trivial, trivial, trivial, trivial⟩

theorem a15073 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0376.g15073 ⟨a15072, a15069, a15067, trivial⟩

theorem a15074 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0376.g15074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15075 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0376.g15075 ⟨trivial, trivial, trivial, trivial⟩

theorem a15076 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15076 ⟨trivial, a15075, trivial⟩

theorem a15077 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0376.g15077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15078 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0376.g15078 ⟨a15077, a15076, trivial, trivial⟩

theorem a15079 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0376.g15079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15080 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0377.g15080 ⟨a15079, a15078, trivial⟩

theorem a15081 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15081 ⟨trivial, a15080, trivial⟩

theorem a15082 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15082 ⟨trivial, trivial, trivial, trivial⟩

theorem a15083 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0377.g15083 ⟨trivial, trivial, trivial⟩

theorem a15084 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0377.g15084 ⟨trivial, a15083, trivial, a15082, trivial⟩

theorem a15085 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0377.g15085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15086 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0377.g15086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15087 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block0377.g15087 ⟨trivial, trivial, a15086, trivial⟩

theorem a15088 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15088 ⟨trivial, a15087, trivial⟩

theorem a15089 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0377.g15089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15090 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 46 Block0377.g15090 ⟨a15089, a15088, trivial, a15085, trivial, trivial, trivial, a15084, trivial⟩

theorem a15091 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block0377.g15091 ⟨a15090, a15081, a15074, trivial, trivial, a15073, trivial⟩

theorem a15092 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0377.g15092 ⟨a15091, a15061, trivial⟩

theorem a15093 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15093 ⟨trivial, trivial, trivial, trivial⟩

theorem a15094 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0377.g15094 ⟨a15093, trivial, trivial⟩

theorem a15095 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15095 ⟨trivial, trivial, trivial, trivial⟩

theorem a15096 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0377.g15096 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15097 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block0377.g15097 ⟨a15096, trivial, trivial, trivial, trivial⟩

theorem a15098 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0377.g15098 ⟨a15097, a15095, trivial⟩

theorem a15099 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0377.g15099 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15100 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0377.g15100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15101 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0377.g15101 ⟨a15100, a15099, trivial⟩

theorem a15102 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15102 ⟨trivial, trivial, trivial, trivial⟩

theorem a15103 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15103 ⟨trivial, a15102, trivial⟩

theorem a15104 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15104 ⟨trivial, trivial, trivial, trivial⟩

theorem a15105 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block0377.g15105 ⟨trivial, trivial, trivial, trivial, trivial, a15104, trivial⟩

theorem a15106 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0377.g15106 ⟨a15105, a15103, trivial, trivial, a15101, trivial⟩

theorem a15107 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0377.g15107 ⟨a15106, a15098, trivial⟩

theorem a15108 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0377.g15108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15109 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0377.g15109 ⟨a15108, trivial, trivial⟩

theorem a15110 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0377.g15110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15111 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0377.g15111 ⟨a15110, trivial, trivial, trivial⟩

theorem a15112 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15112 ⟨trivial, trivial, trivial, trivial⟩

theorem a15113 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15113 ⟨trivial, a15112, trivial⟩

theorem a15114 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0377.g15114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15115 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0377.g15115 ⟨a15114, a15113, trivial, trivial, a15111, trivial⟩

theorem a15116 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0377.g15116 ⟨a15115, a15109, trivial⟩

theorem a15117 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15117 ⟨trivial, a15116, trivial⟩

theorem a15118 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15118 ⟨trivial, trivial, trivial, trivial⟩

theorem a15119 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0377.g15119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15120 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0378.g15120 ⟨a15119, a15118, trivial⟩

theorem a15121 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0378.g15121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15122 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0378.g15122 ⟨a15121, trivial, trivial⟩

theorem a15123 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15123 ⟨trivial, a15122, trivial⟩

theorem a15124 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15124 ⟨trivial, trivial, trivial, trivial⟩

theorem a15125 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15125 ⟨trivial, trivial, trivial, trivial⟩

theorem a15126 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15126 ⟨trivial, a15125, trivial⟩

theorem a15127 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block0378.g15127 ⟨trivial, a15126, trivial, trivial, trivial, trivial, a15124, trivial⟩

theorem a15128 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0378.g15128 ⟨a15127, a15123, a15120, trivial⟩

theorem a15129 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15129 ⟨trivial, trivial, trivial, trivial⟩

theorem a15130 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15130 ⟨trivial, trivial, trivial, trivial⟩

theorem a15131 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15131 ⟨trivial, a15130, trivial⟩

theorem a15132 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0378.g15132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15133 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0378.g15133 ⟨a15132, a15131, a15129, trivial⟩

theorem a15134 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15134 ⟨trivial, a15133, trivial⟩

theorem a15135 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15135 ⟨trivial, trivial, trivial, trivial⟩

theorem a15136 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15136 ⟨trivial, trivial, trivial, trivial⟩

theorem a15137 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15137 ⟨trivial, a15136, trivial⟩

theorem a15138 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0378.g15138 ⟨trivial, a15137, trivial, a15135, trivial⟩

theorem a15139 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0378.g15139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15140 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15140 ⟨trivial, a15139, trivial⟩

theorem a15141 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0378.g15141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15142 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0378.g15142 ⟨a15141, a15140, trivial, trivial, trivial, trivial, a15138, trivial⟩

theorem a15143 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block0378.g15143 ⟨a15142, a15134, trivial, trivial, trivial, a15128, trivial⟩

theorem a15144 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0378.g15144 ⟨a15143, a15117, a15107, trivial⟩

theorem a15145 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0378.g15145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15146 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0378.g15146 ⟨a15145, trivial, trivial, trivial⟩

theorem a15147 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15147 ⟨trivial, a15146, trivial⟩

theorem a15148 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0378.g15148 ⟨a15147, a15144, trivial⟩

theorem a15149 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0378.g15149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15150 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0378.g15150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15151 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0378.g15151 ⟨a15150, a15149, trivial⟩

theorem a15152 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0378.g15152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15153 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0378.g15153 ⟨a15152, a15151, trivial⟩

theorem a15154 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0378.g15154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15155 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block0378.g15155 ⟨a15154, trivial, trivial⟩

theorem a15156 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block0378.g15156 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15157 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block0378.g15157 ⟨a15156, a15155, trivial⟩

theorem a15158 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15158 ⟨trivial, a15157, trivial⟩

theorem a15159 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15159 ⟨trivial, trivial, trivial, trivial⟩

theorem a15160 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15160 ⟨trivial, trivial, trivial, trivial⟩

theorem a15161 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15161 ⟨trivial, a15160, trivial⟩

theorem a15162 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block0379.g15162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15163 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0379.g15163 ⟨a15162, a15161, trivial, trivial, trivial, trivial, a15159, trivial⟩

theorem a15164 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0379.g15164 ⟨a15163, a15158, a15153, trivial⟩

theorem a15165 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0379.g15165 ⟨trivial, trivial, trivial⟩

theorem a15166 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15166 ⟨trivial, trivial, trivial, trivial⟩

theorem a15167 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15167 ⟨trivial, trivial, trivial, trivial⟩

theorem a15168 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15168 ⟨trivial, a15167, trivial⟩

theorem a15169 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0379.g15169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15170 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0379.g15170 ⟨a15169, a15168, a15166, trivial⟩

theorem a15171 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0379.g15171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15172 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block0379.g15172 ⟨a15171, trivial, trivial, trivial⟩

theorem a15173 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15173 ⟨trivial, trivial, trivial, trivial⟩

theorem a15174 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15174 ⟨trivial, a15173, trivial⟩

theorem a15175 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block0379.g15175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15176 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block0379.g15176 ⟨a15175, a15174, a15172, trivial⟩

theorem a15177 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15177 ⟨trivial, a15176, trivial⟩

theorem a15178 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0379.g15178 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15179 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0379.g15179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15180 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15180 ⟨trivial, a15179, trivial⟩

theorem a15181 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block0379.g15181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15182 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block0379.g15182 ⟨a15181, a15180, trivial, trivial, trivial, trivial, a15178, trivial⟩

theorem a15183 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block0379.g15183 ⟨a15182, a15177, trivial, a15170, trivial⟩

theorem a15184 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15184 ⟨trivial, a15183, trivial⟩

theorem a15185 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15185 ⟨trivial, trivial, trivial, trivial⟩

theorem a15186 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15186 ⟨trivial, trivial, trivial, trivial⟩

theorem a15187 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15187 ⟨trivial, a15186, trivial⟩

theorem a15188 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block0379.g15188 ⟨trivial, a15187, trivial, a15185, trivial⟩

theorem a15189 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0379.g15189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15190 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0379.g15190 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15191 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15191 ⟨trivial, a15190, trivial⟩

theorem a15192 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block0379.g15192 ⟨trivial, a15191, trivial, trivial, a15189, trivial⟩

theorem a15193 : GoodAt (mkPar 10 4) tab10 [3, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15193 ⟨trivial, a15192, trivial⟩

theorem a15194 : GoodAt (mkPar 10 4) tab10 [4, 4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block0379.g15194 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15195 : GoodAt (mkPar 10 4) tab10 [4, 4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block0379.g15195 ⟨a15194, a15193, trivial, trivial, a15188, trivial⟩

theorem a15196 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block0379.g15196 ⟨a15195, a15184, a15165, trivial, a15164, trivial⟩

theorem a15197 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block0379.g15197 ⟨a15196, a15148, a15094, trivial, a15092, trivial⟩

theorem a15198 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block0379.g15198 ⟨a15197, a15046, trivial, trivial⟩

theorem a15199 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 1, 0, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block0379.g15199 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
