module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0376
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0377
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0378
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0379
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0093

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a15040 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0376.g15040 ⟨a15039, a15032, trivial⟩

theorem a15041 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0376.g15041 ⟨trivial, trivial, trivial, trivial⟩

theorem a15042 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15042 ⟨trivial, a15041, trivial⟩

theorem a15043 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15043 ⟨trivial, a15042, trivial⟩

theorem a15044 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0376.g15044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15045 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0376.g15045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15046 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0376.g15046 ⟨a15045, a15044, trivial⟩

theorem a15047 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15047 ⟨trivial, a15046, trivial⟩

theorem a15048 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15048 ⟨trivial, a15047, trivial⟩

theorem a15049 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0376.g15049 ⟨trivial, trivial, trivial, trivial⟩

theorem a15050 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0376.g15050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15051 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15051 ⟨trivial, a15050, trivial⟩

theorem a15052 : GoodAt (mkPar 11 4) tab11 [4, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15052 ⟨trivial, a15051, trivial⟩

theorem a15053 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0376.g15053 ⟨trivial, trivial, trivial, trivial⟩

theorem a15054 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0376.g15054 ⟨trivial, trivial, a15053, trivial⟩

theorem a15055 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15055 ⟨trivial, a15054, trivial⟩

theorem a15056 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block0376.g15056 ⟨trivial, a15055, a15052, trivial, trivial, trivial, a15049, trivial⟩

theorem a15057 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block0376.g15057 ⟨a15056, a15048, a15043, trivial, trivial, trivial, trivial⟩

theorem a15058 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0376.g15058 ⟨a15057, trivial, trivial⟩

theorem a15059 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0376.g15059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15060 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0376.g15060 ⟨a15059, trivial, trivial, trivial⟩

theorem a15061 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0376.g15061 ⟨a15060, a15058, trivial⟩

theorem a15062 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15062 ⟨trivial, a15061, trivial⟩

theorem a15063 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0376.g15063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15064 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0376.g15064 ⟨a15063, trivial, trivial⟩

theorem a15065 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15065 ⟨trivial, a15064, trivial⟩

theorem a15066 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0376.g15066 ⟨trivial, trivial, trivial⟩

theorem a15067 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15067 ⟨trivial, a15066, trivial⟩

theorem a15068 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0376.g15068 ⟨trivial, a15067, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15069 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0376.g15069 ⟨a15068, trivial, trivial⟩

theorem a15070 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0376.g15070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15071 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0376.g15071 ⟨a15070, trivial, trivial⟩

theorem a15072 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15072 ⟨trivial, a15071, trivial⟩

theorem a15073 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0376.g15073 ⟨trivial, a15072, a15069, trivial⟩

theorem a15074 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15074 ⟨trivial, a15073, trivial⟩

theorem a15075 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0376.g15075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15076 : GoodAt (mkPar 11 4) tab11 [7, 4, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0376.g15076 ⟨trivial, a15075, trivial⟩

theorem a15077 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0376.g15077 ⟨trivial, a15076, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15078 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0376.g15078 ⟨a15077, a15074, trivial, trivial, a15065, trivial⟩

theorem a15079 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0376.g15079 ⟨a15078, a15062, a15040, trivial⟩

theorem a15080 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15080 ⟨trivial, trivial, trivial, trivial⟩

theorem a15081 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15081 ⟨trivial, a15080, trivial⟩

theorem a15082 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15082 ⟨trivial, a15081, trivial⟩

theorem a15083 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15083 ⟨trivial, trivial, trivial, trivial⟩

theorem a15084 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15084 ⟨trivial, a15083, trivial⟩

theorem a15085 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0377.g15085 ⟨trivial, a15084, trivial, trivial, trivial, trivial, trivial⟩

theorem a15086 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0377.g15086 ⟨a15085, a15082, trivial, trivial, trivial, trivial⟩

theorem a15087 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0377.g15087 ⟨a15086, trivial, trivial⟩

theorem a15088 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15088 ⟨trivial, trivial, trivial, trivial⟩

theorem a15089 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15089 ⟨trivial, a15088, trivial⟩

theorem a15090 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15090 ⟨trivial, a15089, trivial⟩

theorem a15091 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15091 ⟨trivial, trivial, trivial, trivial⟩

theorem a15092 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15092 ⟨trivial, a15091, trivial⟩

theorem a15093 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0377.g15093 ⟨trivial, a15092, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15094 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0377.g15094 ⟨a15093, a15090, trivial, trivial, trivial⟩

theorem a15095 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15095 ⟨trivial, a15094, trivial⟩

theorem a15096 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0377.g15096 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15097 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15097 ⟨trivial, a15096, trivial⟩

theorem a15098 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0377.g15098 ⟨trivial, a15097, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15099 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0377.g15099 ⟨a15098, a15095, trivial, trivial, trivial⟩

theorem a15100 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0377.g15100 ⟨a15099, a15087, trivial⟩

theorem a15101 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0377.g15101 ⟨trivial, trivial, trivial⟩

theorem a15102 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15102 ⟨trivial, a15101, trivial⟩

theorem a15103 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15103 ⟨trivial, a15102, trivial⟩

theorem a15104 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15104 ⟨trivial, trivial, trivial, trivial⟩

theorem a15105 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15105 ⟨trivial, a15104, trivial⟩

theorem a15106 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15106 ⟨trivial, a15105, trivial⟩

theorem a15107 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0377.g15107 ⟨trivial, trivial, trivial⟩

theorem a15108 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15108 ⟨trivial, a15107, trivial⟩

theorem a15109 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15109 ⟨trivial, a15108, trivial⟩

theorem a15110 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15110 ⟨trivial, trivial, trivial, trivial⟩

theorem a15111 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0377.g15111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a15110, trivial⟩

theorem a15112 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 7 Block0377.g15112 ⟨a15111, a15109, a15106, trivial, trivial, trivial, trivial⟩

theorem a15113 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0377.g15113 ⟨a15112, a15103, trivial, trivial⟩

theorem a15114 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0377.g15114 ⟨trivial, trivial, trivial⟩

theorem a15115 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0377.g15115 ⟨trivial, a15114, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15116 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0377.g15116 ⟨a15115, trivial, trivial, trivial⟩

theorem a15117 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0377.g15117 ⟨trivial, trivial, trivial, trivial⟩

theorem a15118 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15118 ⟨trivial, a15117, trivial⟩

theorem a15119 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0377.g15119 ⟨trivial, a15118, trivial⟩

theorem a15120 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0378.g15120 ⟨trivial, trivial, trivial⟩

theorem a15121 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15121 ⟨trivial, a15120, trivial⟩

theorem a15122 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0378.g15122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15123 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0378.g15123 ⟨a15122, a15121, trivial, trivial, trivial⟩

theorem a15124 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15124 ⟨trivial, a15123, trivial⟩

theorem a15125 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0378.g15125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15126 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block0378.g15126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a15125, trivial⟩

theorem a15127 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0378.g15127 ⟨a15126, a15124, a15119, trivial, a15116, trivial⟩

theorem a15128 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0378.g15128 ⟨a15127, a15113, trivial⟩

theorem a15129 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15129 ⟨trivial, a15128, trivial⟩

theorem a15130 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0378.g15130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15131 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0378.g15131 ⟨a15130, trivial, trivial, trivial⟩

theorem a15132 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0378.g15132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15133 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0378.g15133 ⟨a15132, a15131, trivial⟩

theorem a15134 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15134 ⟨trivial, trivial, trivial, trivial⟩

theorem a15135 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0378.g15135 ⟨trivial, trivial, trivial⟩

theorem a15136 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0378.g15136 ⟨trivial, a15135, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15137 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0378.g15137 ⟨a15136, trivial, trivial, trivial⟩

theorem a15138 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0378.g15138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15139 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0378.g15139 ⟨a15138, trivial, trivial, trivial⟩

theorem a15140 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15140 ⟨trivial, a15139, trivial⟩

theorem a15141 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0378.g15141 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15142 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15142 ⟨trivial, a15141, trivial⟩

theorem a15143 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0378.g15143 ⟨trivial, a15142, trivial, trivial, trivial, trivial, trivial⟩

theorem a15144 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0378.g15144 ⟨a15143, a15140, a15137, trivial⟩

theorem a15145 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15145 ⟨trivial, a15144, trivial⟩

theorem a15146 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0378.g15146 ⟨trivial, trivial, trivial, trivial⟩

theorem a15147 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0378.g15147 ⟨trivial, trivial, trivial⟩

theorem a15148 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0378.g15148 ⟨trivial, a15147, trivial, trivial, trivial⟩

theorem a15149 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15149 ⟨trivial, a15148, trivial⟩

theorem a15150 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0378.g15150 ⟨trivial, a15149, trivial, trivial, trivial, trivial, trivial, a15146, trivial⟩

theorem a15151 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0378.g15151 ⟨a15150, a15145, a15134, trivial, a15133, trivial⟩

theorem a15152 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0378.g15152 ⟨a15151, a15129, a15100, trivial⟩

theorem a15153 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0378.g15153 ⟨trivial, trivial, trivial⟩

theorem a15154 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15154 ⟨trivial, a15153, trivial⟩

theorem a15155 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0378.g15155 ⟨trivial, a15154, trivial, trivial⟩

theorem a15156 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0378.g15156 ⟨trivial, a15155, trivial⟩

theorem a15157 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0378.g15157 ⟨a15156, a15152, trivial⟩

theorem a15158 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0378.g15158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15159 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0378.g15159 ⟨a15158, trivial, trivial⟩

theorem a15160 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0379.g15160 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15161 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0379.g15161 ⟨a15160, a15159, trivial⟩

theorem a15162 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0379.g15162 ⟨trivial, trivial, trivial⟩

theorem a15163 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15163 ⟨trivial, a15162, trivial⟩

theorem a15164 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15164 ⟨trivial, a15163, trivial⟩

theorem a15165 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15165 ⟨trivial, trivial, trivial, trivial⟩

theorem a15166 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0379.g15166 ⟨trivial, trivial, a15165, trivial, trivial, trivial, trivial, trivial⟩

theorem a15167 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0379.g15167 ⟨a15166, a15164, trivial, trivial⟩

theorem a15168 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0379.g15168 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15169 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0379.g15169 ⟨a15168, a15167, trivial⟩

theorem a15170 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15170 ⟨trivial, a15169, trivial⟩

theorem a15171 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15171 ⟨trivial, trivial, trivial, trivial⟩

theorem a15172 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15172 ⟨trivial, a15171, trivial⟩

theorem a15173 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0379.g15173 ⟨trivial, a15172, trivial, trivial, trivial, trivial, trivial⟩

theorem a15174 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0379.g15174 ⟨a15173, a15170, trivial, a15161, trivial⟩

theorem a15175 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0379.g15175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15176 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0379.g15176 ⟨a15175, trivial, trivial, trivial⟩

theorem a15177 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0379.g15177 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15178 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15178 ⟨trivial, a15177, trivial⟩

theorem a15179 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0379.g15179 ⟨trivial, a15178, trivial, trivial, trivial, trivial⟩

theorem a15180 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0379.g15180 ⟨a15179, trivial, a15176, trivial⟩

theorem a15181 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15181 ⟨trivial, trivial, trivial, trivial⟩

theorem a15182 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0379.g15182 ⟨trivial, trivial, trivial⟩

theorem a15183 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15183 ⟨trivial, a15182, trivial⟩

theorem a15184 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15184 ⟨trivial, a15183, trivial⟩

theorem a15185 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15185 ⟨trivial, trivial, trivial, trivial⟩

theorem a15186 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0379.g15186 ⟨trivial, trivial, a15185, trivial, trivial, trivial, trivial, trivial⟩

theorem a15187 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0379.g15187 ⟨a15186, a15184, trivial, trivial, trivial⟩

theorem a15188 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0379.g15188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15189 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0379.g15189 ⟨a15188, trivial, trivial, trivial⟩

theorem a15190 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15190 ⟨trivial, a15189, trivial⟩

theorem a15191 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0379.g15191 ⟨trivial, a15190, trivial, trivial⟩

theorem a15192 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0379.g15192 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a15193 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15193 ⟨trivial, trivial, trivial, trivial⟩

theorem a15194 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0379.g15194 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a15195 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15195 ⟨trivial, a15194, trivial⟩

theorem a15196 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block0379.g15196 ⟨trivial, a15195, a15193, trivial, trivial, a15192, trivial⟩

theorem a15197 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0379.g15197 ⟨a15196, a15191, a15187, trivial⟩

theorem a15198 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0379.g15198 ⟨trivial, a15197, trivial⟩

theorem a15199 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 4, 2, 1, 0, 0, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0379.g15199 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
