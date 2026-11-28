module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1976
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1977
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1978
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1979
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0493

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a79040 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1976.g79040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79041 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1976.g79041 ⟨a79040, trivial, trivial⟩

theorem a79042 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79042 ⟨trivial, a79041, trivial⟩

theorem a79043 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1976.g79043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79044 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79044 ⟨trivial, a79043, trivial⟩

theorem a79045 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79045 ⟨trivial, a79044, trivial⟩

theorem a79046 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1976.g79046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1976.g79047 ⟨a79046, a79045, trivial, trivial, trivial⟩

theorem a79048 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1976.g79048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79049 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1976.g79049 ⟨a79048, a79047, trivial⟩

theorem a79050 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1976.g79050 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79051 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1976.g79051 ⟨a79050, a79049, trivial⟩

theorem a79052 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79052 ⟨trivial, a79051, trivial⟩

theorem a79053 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1976.g79053 ⟨trivial, a79052, a79042, trivial⟩

theorem a79054 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1976.g79054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79055 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79055 ⟨trivial, a79054, trivial⟩

theorem a79056 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1976.g79056 ⟨trivial, trivial, a79055, trivial⟩

theorem a79057 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1976.g79057 ⟨trivial, trivial, trivial⟩

theorem a79058 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1976.g79058 ⟨trivial, trivial, trivial⟩

theorem a79059 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79059 ⟨trivial, a79058, trivial⟩

theorem a79060 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1976.g79060 ⟨trivial, a79059, a79057, trivial⟩

theorem a79061 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79061 ⟨trivial, a79060, trivial⟩

theorem a79062 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1976.g79062 ⟨trivial, a79061, trivial, trivial⟩

theorem a79063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1976.g79063 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79064 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79064 ⟨trivial, a79063, trivial⟩

theorem a79065 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79065 ⟨trivial, a79064, trivial⟩

theorem a79066 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79066 ⟨trivial, a79065, trivial⟩

theorem a79067 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1976.g79067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79068 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1976.g79068 ⟨a79067, a79066, a79062, trivial, trivial, trivial, a79056, trivial⟩

theorem a79069 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1976.g79069 ⟨a79068, a79053, a79039, trivial⟩

theorem a79070 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1976.g79070 ⟨trivial, trivial, trivial, trivial⟩

theorem a79071 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79071 ⟨trivial, a79070, trivial⟩

theorem a79072 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1976.g79072 ⟨a79071, a79069, trivial⟩

theorem a79073 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1976.g79073 ⟨trivial, trivial, trivial, trivial⟩

theorem a79074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79074 ⟨trivial, a79073, trivial⟩

theorem a79075 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1976.g79075 ⟨trivial, a79074, trivial⟩

theorem a79076 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1976.g79076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79077 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1976.g79077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79078 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1976.g79078 ⟨a79077, a79076, a79075, trivial⟩

theorem a79079 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1976.g79079 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79080 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1977.g79080 ⟨trivial, trivial, trivial, trivial⟩

theorem a79081 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1977.g79081 ⟨trivial, trivial, trivial, trivial⟩

theorem a79082 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79082 ⟨trivial, a79081, trivial⟩

theorem a79083 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79083 ⟨trivial, a79082, trivial⟩

theorem a79084 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1977.g79084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79085 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79085 ⟨trivial, a79084, trivial⟩

theorem a79086 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79086 ⟨trivial, a79085, trivial⟩

theorem a79087 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79087 ⟨trivial, a79086, trivial⟩

theorem a79088 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1977.g79088 ⟨trivial, a79087, trivial, a79083, trivial⟩

theorem a79089 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79089 ⟨trivial, a79088, trivial⟩

theorem a79090 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1977.g79090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79091 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1977.g79091 ⟨a79090, a79089, a79080, a79079, trivial, trivial, trivial, a79078, trivial⟩

theorem a79092 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1977.g79092 ⟨a79091, a79072, a79021, a79015, a79012, trivial⟩

theorem a79093 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1977.g79093 ⟨trivial, trivial, trivial, trivial⟩

theorem a79094 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block1977.g79094 ⟨trivial, trivial, a79093, trivial, trivial⟩

theorem a79095 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1977.g79095 ⟨trivial, trivial, trivial, trivial⟩

theorem a79096 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1977.g79096 ⟨trivial, trivial, trivial⟩

theorem a79097 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1977.g79097 ⟨a79096, trivial⟩

theorem a79098 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1977.g79098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79099 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1977.g79099 ⟨a79098, a79097, a79095, trivial, trivial⟩

theorem a79100 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1977.g79100 ⟨trivial, trivial, a79099, trivial⟩

theorem a79101 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1977.g79101 ⟨trivial, trivial, trivial, trivial⟩

theorem a79102 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1977.g79102 ⟨a79101, trivial⟩

theorem a79103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1977.g79103 ⟨trivial, trivial, trivial, trivial⟩

theorem a79104 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1977.g79104 ⟨a79103, a79102, trivial⟩

theorem a79105 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1977.g79105 ⟨trivial, trivial, trivial⟩

theorem a79106 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79106 ⟨trivial, a79105, trivial⟩

theorem a79107 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1977.g79107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79108 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1977.g79108 ⟨a79107, trivial, trivial⟩

theorem a79109 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79109 ⟨trivial, a79108, trivial⟩

theorem a79110 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79110 ⟨trivial, a79109, trivial⟩

theorem a79111 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1977.g79111 ⟨trivial, a79110, a79106, trivial⟩

theorem a79112 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1977.g79112 ⟨trivial, trivial, trivial, trivial⟩

theorem a79113 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1977.g79113 ⟨trivial, a79112, trivial⟩

theorem a79114 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1977.g79114 ⟨trivial, a79113, trivial, trivial⟩

theorem a79115 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block1977.g79115 ⟨trivial, trivial, a79114, trivial, trivial, trivial, trivial, trivial⟩

theorem a79116 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1977.g79116 ⟨a79115, a79111, a79104, trivial⟩

theorem a79117 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1977.g79117 ⟨trivial, trivial, trivial⟩

theorem a79118 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1977.g79118 ⟨trivial, trivial, a79117, trivial⟩

theorem a79119 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block1977.g79119 ⟨trivial, trivial, a79118, trivial, trivial⟩

theorem a79120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1978.g79120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1978.g79121 ⟨a79120, trivial, trivial⟩

theorem a79122 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79122 ⟨trivial, a79121, trivial⟩

theorem a79123 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1978.g79123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79124 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1978.g79124 ⟨a79123, trivial, a79122, trivial⟩

theorem a79125 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1978.g79125 ⟨trivial, trivial, trivial⟩

theorem a79126 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1978.g79126 ⟨trivial, trivial, trivial, trivial⟩

theorem a79127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1978.g79127 ⟨trivial, a79126, trivial, trivial, trivial⟩

theorem a79128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1978.g79128 ⟨a79127, a79125, trivial⟩

theorem a79129 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1978.g79129 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79130 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1978.g79130 ⟨a79129, a79128, trivial⟩

theorem a79131 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1978.g79131 ⟨trivial, trivial, trivial⟩

theorem a79132 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79132 ⟨trivial, a79131, trivial⟩

theorem a79133 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79133 ⟨trivial, a79132, trivial⟩

theorem a79134 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1978.g79134 ⟨trivial, trivial, trivial, trivial⟩

theorem a79135 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1978.g79135 ⟨trivial, trivial, trivial, trivial, trivial, a79134, trivial⟩

theorem a79136 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1978.g79136 ⟨a79135, a79133, a79130, trivial⟩

theorem a79137 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79137 ⟨trivial, a79136, trivial⟩

theorem a79138 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1978.g79138 ⟨trivial, a79137, a79124, trivial⟩

theorem a79139 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1978.g79139 ⟨trivial, trivial, trivial⟩

theorem a79140 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1978.g79140 ⟨trivial, trivial, trivial, trivial⟩

theorem a79141 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1978.g79141 ⟨trivial, a79140, trivial, trivial, trivial⟩

theorem a79142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1978.g79142 ⟨a79141, a79139, trivial⟩

theorem a79143 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1978.g79143 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79144 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1978.g79144 ⟨a79143, a79142, trivial⟩

theorem a79145 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1978.g79145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79146 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1978.g79146 ⟨a79145, trivial, trivial⟩

theorem a79147 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79147 ⟨trivial, a79146, trivial⟩

theorem a79148 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1978.g79148 ⟨trivial, trivial, trivial⟩

theorem a79149 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79149 ⟨trivial, a79148, trivial⟩

theorem a79150 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79150 ⟨trivial, a79149, trivial⟩

theorem a79151 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1978.g79151 ⟨trivial, a79150, a79147, trivial⟩

theorem a79152 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1978.g79152 ⟨trivial, trivial, trivial, trivial⟩

theorem a79153 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1978.g79153 ⟨trivial, trivial, trivial, trivial⟩

theorem a79154 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79154 ⟨trivial, a79153, trivial⟩

theorem a79155 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1978.g79155 ⟨trivial, a79154, trivial, trivial⟩

theorem a79156 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block1978.g79156 ⟨trivial, trivial, a79155, trivial, trivial, trivial, a79152, trivial⟩

theorem a79157 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1978.g79157 ⟨a79156, a79151, a79144, trivial⟩

theorem a79158 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1978.g79158 ⟨trivial, a79157, trivial⟩

theorem a79159 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1978.g79159 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79160 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1979.g79160 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79161 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1979.g79161 ⟨trivial, trivial, trivial, trivial⟩

theorem a79162 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1979.g79162 ⟨trivial, trivial, trivial, trivial⟩

theorem a79163 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79163 ⟨trivial, a79162, trivial⟩

theorem a79164 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1979.g79164 ⟨trivial, a79163, trivial, a79161, trivial⟩

theorem a79165 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79165 ⟨trivial, a79164, trivial⟩

theorem a79166 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1979.g79166 ⟨trivial, a79165, a79160, trivial⟩

theorem a79167 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1979.g79167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79168 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79168 ⟨trivial, a79167, trivial⟩

theorem a79169 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1979.g79169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79170 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1979.g79170 ⟨a79169, a79168, a79166, trivial, trivial, trivial, trivial, a79159, trivial⟩

theorem a79171 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block1979.g79171 ⟨a79170, a79158, a79138, a79119, a79116, trivial⟩

theorem a79172 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1979.g79172 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79173 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79173 ⟨trivial, a79172, trivial⟩

theorem a79174 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1979.g79174 ⟨a79173, a79171, trivial⟩

theorem a79175 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1979.g79175 ⟨trivial, trivial, trivial, trivial⟩

theorem a79176 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1979.g79176 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79177 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1979.g79177 ⟨trivial, trivial, trivial, trivial⟩

theorem a79178 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79178 ⟨trivial, a79177, trivial⟩

theorem a79179 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1979.g79179 ⟨trivial, a79178, trivial, trivial, trivial⟩

theorem a79180 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1979.g79180 ⟨trivial, trivial, trivial⟩

theorem a79181 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1979.g79181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79182 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1979.g79182 ⟨trivial, a79181, a79180, trivial⟩

theorem a79183 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79183 ⟨trivial, a79182, trivial⟩

theorem a79184 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1979.g79184 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79185 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block1979.g79185 ⟨a79184, a79183, a79179, a79176, trivial, a79175, trivial⟩

theorem a79186 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1979.g79186 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79187 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1979.g79187 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79188 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1979.g79188 ⟨trivial, trivial, a79187, trivial⟩

theorem a79189 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1979.g79189 ⟨trivial, trivial, trivial⟩

theorem a79190 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79190 ⟨trivial, a79189, trivial⟩

theorem a79191 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79191 ⟨trivial, a79190, trivial⟩

theorem a79192 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1979.g79192 ⟨trivial, a79191, trivial, trivial, trivial⟩

theorem a79193 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1979.g79193 ⟨trivial, trivial, trivial⟩

theorem a79194 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1979.g79194 ⟨trivial, trivial, trivial, a79193, trivial⟩

theorem a79195 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79195 ⟨trivial, a79194, trivial⟩

theorem a79196 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1979.g79196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79197 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1979.g79197 ⟨a79196, a79195, trivial, trivial, trivial, a79192, trivial⟩

theorem a79198 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1979.g79198 ⟨trivial, a79197, trivial⟩

theorem a79199 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1979.g79199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
