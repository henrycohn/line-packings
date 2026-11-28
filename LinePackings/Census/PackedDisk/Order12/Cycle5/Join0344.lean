module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1376
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1377
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1378
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1379
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0343

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a55040 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1376.g55040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1376.g55041 ⟨a55040, a55039, trivial⟩

theorem a55042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1376.g55042 ⟨trivial, a55041, trivial⟩

theorem a55043 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1376.g55043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55044 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1376.g55044 ⟨trivial, a55043, trivial, trivial, trivial, trivial⟩

theorem a55045 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1376.g55045 ⟨a55044, a55042, trivial⟩

theorem a55046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1376.g55046 ⟨trivial, trivial, trivial⟩

theorem a55047 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1376.g55047 ⟨trivial, trivial, a55046, trivial⟩

theorem a55048 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1376.g55048 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55049 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1376.g55049 ⟨trivial, trivial, trivial, a55048, trivial, trivial⟩

theorem a55050 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1376.g55050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1376.g55051 ⟨trivial, trivial, trivial, trivial⟩

theorem a55052 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1376.g55052 ⟨trivial, a55051, trivial⟩

theorem a55053 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1376.g55053 ⟨trivial, a55052, trivial⟩

theorem a55054 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1376.g55054 ⟨trivial, a55053, trivial⟩

theorem a55055 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1376.g55055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55056 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1376.g55056 ⟨a55055, a55054, a55050, a55049, trivial, trivial, a55047, trivial⟩

theorem a55057 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1376.g55057 ⟨a55056, a55045, trivial⟩

theorem a55058 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1376.g55058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55059 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1376.g55059 ⟨trivial, trivial, trivial, trivial⟩

theorem a55060 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1376.g55060 ⟨trivial, trivial, trivial, trivial⟩

theorem a55061 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1376.g55061 ⟨a55060, trivial, a55059, trivial⟩

theorem a55062 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1376.g55062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1376.g55063 ⟨a55062, trivial, trivial⟩

theorem a55064 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1376.g55064 ⟨trivial, a55063, trivial⟩

theorem a55065 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1376.g55065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55066 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1376.g55066 ⟨a55065, a55064, trivial⟩

theorem a55067 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1376.g55067 ⟨trivial, trivial, trivial⟩

theorem a55068 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1376.g55068 ⟨trivial, trivial, trivial, trivial⟩

theorem a55069 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1376.g55069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55070 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1376.g55070 ⟨a55069, a55068, trivial, trivial, trivial, trivial⟩

theorem a55071 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1376.g55071 ⟨a55070, a55067, trivial, trivial⟩

theorem a55072 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1376.g55072 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55073 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1376.g55073 ⟨a55072, a55071, trivial⟩

theorem a55074 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1376.g55074 ⟨trivial, trivial, trivial, trivial⟩

theorem a55075 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1376.g55075 ⟨trivial, trivial, a55074, trivial⟩

theorem a55076 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1376.g55076 ⟨trivial, trivial, trivial, trivial⟩

theorem a55077 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1376.g55077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55078 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block1376.g55078 ⟨a55077, trivial, a55076, trivial, trivial, a55075, trivial⟩

theorem a55079 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1376.g55079 ⟨a55078, a55073, trivial⟩

theorem a55080 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1377.g55080 ⟨trivial, a55079, trivial⟩

theorem a55081 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1377.g55081 ⟨trivial, trivial, trivial, trivial⟩

theorem a55082 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1377.g55082 ⟨trivial, trivial, trivial⟩

theorem a55083 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1377.g55083 ⟨trivial, trivial, a55082, trivial⟩

theorem a55084 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1377.g55084 ⟨trivial, a55083, trivial⟩

theorem a55085 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1377.g55085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55086 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1377.g55086 ⟨a55085, a55084, trivial, trivial, trivial, trivial, a55081, trivial⟩

theorem a55087 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1377.g55087 ⟨a55086, a55080, a55066, trivial⟩

theorem a55088 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1377.g55088 ⟨trivial, a55087, trivial⟩

theorem a55089 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1377.g55089 ⟨trivial, trivial, trivial⟩

theorem a55090 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1377.g55090 ⟨trivial, a55089, trivial⟩

theorem a55091 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1377.g55091 ⟨trivial, a55090, trivial, trivial⟩

theorem a55092 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1377.g55092 ⟨trivial, trivial, trivial, trivial⟩

theorem a55093 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1377.g55093 ⟨trivial, trivial, trivial, trivial⟩

theorem a55094 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1377.g55094 ⟨trivial, trivial, trivial, trivial⟩

theorem a55095 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1377.g55095 ⟨trivial, a55094, trivial⟩

theorem a55096 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1377.g55096 ⟨trivial, trivial, a55095, trivial⟩

theorem a55097 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1377.g55097 ⟨trivial, a55096, trivial⟩

theorem a55098 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1377.g55098 ⟨trivial, a55097, trivial, a55093, trivial⟩

theorem a55099 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1377.g55099 ⟨trivial, a55098, trivial⟩

theorem a55100 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1377.g55100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55101 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1377.g55101 ⟨a55100, a55099, a55092, trivial, trivial, trivial, trivial, a55091, trivial⟩

theorem a55102 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1377.g55102 ⟨a55101, a55088, a55061, a55058, trivial, trivial, a55057, trivial⟩

theorem a55103 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1377.g55103 ⟨a55102, a55038, a54906, a54893, trivial⟩

theorem a55104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1377.g55104 ⟨trivial, trivial, trivial⟩

theorem a55105 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1377.g55105 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55106 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1377.g55106 ⟨a55105, trivial, trivial⟩

theorem a55107 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1377.g55107 ⟨trivial, trivial, a55106, trivial⟩

theorem a55108 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1377.g55108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55109 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1377.g55109 ⟨a55108, trivial, trivial⟩

theorem a55110 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1377.g55110 ⟨trivial, a55109, trivial⟩

theorem a55111 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1377.g55111 ⟨trivial, a55110, a55107, a55104, trivial⟩

theorem a55112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1377.g55112 ⟨trivial, trivial, trivial⟩

theorem a55113 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1377.g55113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55114 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1377.g55114 ⟨a55113, trivial, trivial, trivial, trivial, trivial⟩

theorem a55115 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1377.g55115 ⟨a55114, a55112, trivial⟩

theorem a55116 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1377.g55116 ⟨trivial, trivial, trivial⟩

theorem a55117 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1377.g55117 ⟨a55116, trivial⟩

theorem a55118 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1377.g55118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55119 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1377.g55119 ⟨a55118, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55120 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1378.g55120 ⟨a55119, a55117, a55115, trivial⟩

theorem a55121 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1378.g55121 ⟨trivial, trivial, trivial, trivial⟩

theorem a55122 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1378.g55122 ⟨trivial, a55121, trivial⟩

theorem a55123 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1378.g55123 ⟨a55122, trivial⟩

theorem a55124 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1378.g55124 ⟨trivial, trivial, trivial, trivial⟩

theorem a55125 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1378.g55125 ⟨trivial, trivial, trivial, trivial⟩

theorem a55126 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1378.g55126 ⟨trivial, a55125, trivial⟩

theorem a55127 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1378.g55127 ⟨trivial, a55126, a55124, trivial⟩

theorem a55128 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1378.g55128 ⟨a55127, a55123, a55120, trivial⟩

theorem a55129 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1378.g55129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55130 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1378.g55130 ⟨trivial, a55129, trivial⟩

theorem a55131 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1378.g55131 ⟨a55130, trivial⟩

theorem a55132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1378.g55132 ⟨trivial, a55131, trivial⟩

theorem a55133 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1378.g55133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55134 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1378.g55134 ⟨a55133, a55132, trivial⟩

theorem a55135 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1378.g55135 ⟨a55134, trivial⟩

theorem a55136 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1378.g55136 ⟨trivial, trivial, trivial⟩

theorem a55137 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1378.g55137 ⟨trivial, trivial, trivial, trivial⟩

theorem a55138 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1378.g55138 ⟨trivial, a55137, trivial⟩

theorem a55139 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1378.g55139 ⟨trivial, a55138, trivial, trivial, trivial, trivial, trivial⟩

theorem a55140 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1378.g55140 ⟨a55139, a55136, trivial⟩

theorem a55141 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1378.g55141 ⟨trivial, a55140, trivial⟩

theorem a55142 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1378.g55142 ⟨trivial, a55141, trivial, trivial⟩

theorem a55143 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1378.g55143 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55144 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1378.g55144 ⟨trivial, trivial, trivial, trivial⟩

theorem a55145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1378.g55145 ⟨trivial, trivial, trivial, trivial⟩

theorem a55146 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1378.g55146 ⟨trivial, a55145, trivial⟩

theorem a55147 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1378.g55147 ⟨trivial, a55146, a55144, trivial⟩

theorem a55148 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1378.g55148 ⟨a55147, trivial⟩

theorem a55149 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1378.g55149 ⟨trivial, a55148, trivial, trivial⟩

theorem a55150 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 51 Block1378.g55150 ⟨trivial, trivial, a55149, a55143, trivial, trivial, trivial⟩

theorem a55151 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1378.g55151 ⟨a55150, a55142, trivial, trivial⟩

theorem a55152 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1378.g55152 ⟨a55151, a55135, trivial⟩

theorem a55153 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1378.g55153 ⟨trivial, trivial, trivial⟩

theorem a55154 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1378.g55154 ⟨trivial, a55153, trivial, trivial⟩

theorem a55155 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1378.g55155 ⟨trivial, a55154, trivial⟩

theorem a55156 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1378.g55156 ⟨trivial, trivial, trivial⟩

theorem a55157 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1378.g55157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55158 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1378.g55158 ⟨a55157, a55156, trivial, trivial, trivial, trivial⟩

theorem a55159 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1378.g55159 ⟨a55158, a55155, trivial⟩

theorem a55160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1379.g55160 ⟨trivial, trivial, trivial, trivial⟩

theorem a55161 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1379.g55161 ⟨trivial, trivial, trivial⟩

theorem a55162 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55162 ⟨trivial, a55161, trivial⟩

theorem a55163 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1379.g55163 ⟨trivial, a55162, trivial, trivial, trivial, a55160, trivial⟩

theorem a55164 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1379.g55164 ⟨a55163, a55159, trivial⟩

theorem a55165 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1379.g55165 ⟨trivial, trivial, trivial⟩

theorem a55166 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1379.g55166 ⟨trivial, a55165, trivial, trivial⟩

theorem a55167 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1379.g55167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55168 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1379.g55168 ⟨a55167, trivial, trivial⟩

theorem a55169 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1379.g55169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55170 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1379.g55170 ⟨a55169, trivial, trivial⟩

theorem a55171 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1379.g55171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1379.g55172 ⟨a55171, a55170, trivial⟩

theorem a55173 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55173 ⟨trivial, a55172, trivial⟩

theorem a55174 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1379.g55174 ⟨trivial, trivial, trivial, trivial⟩

theorem a55175 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55175 ⟨trivial, a55174, trivial⟩

theorem a55176 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1379.g55176 ⟨trivial, a55175, trivial, trivial, trivial, trivial, trivial⟩

theorem a55177 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1379.g55177 ⟨a55176, a55173, a55168, trivial⟩

theorem a55178 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55178 ⟨trivial, a55177, trivial⟩

theorem a55179 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1379.g55179 ⟨trivial, a55178, a55166, trivial⟩

theorem a55180 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1379.g55180 ⟨trivial, trivial, trivial⟩

theorem a55181 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1379.g55181 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55182 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1379.g55182 ⟨a55181, a55180, trivial⟩

theorem a55183 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1379.g55183 ⟨trivial, trivial, trivial, trivial⟩

theorem a55184 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1379.g55184 ⟨trivial, trivial, trivial, trivial, trivial, a55183, trivial⟩

theorem a55185 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1379.g55185 ⟨a55184, a55182, trivial⟩

theorem a55186 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55186 ⟨trivial, a55185, trivial⟩

theorem a55187 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1379.g55187 ⟨trivial, trivial, trivial⟩

theorem a55188 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55188 ⟨trivial, a55187, trivial⟩

theorem a55189 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1379.g55189 ⟨trivial, a55188, trivial, trivial⟩

theorem a55190 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1379.g55190 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55191 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1379.g55191 ⟨trivial, trivial, trivial, trivial⟩

theorem a55192 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1379.g55192 ⟨trivial, trivial, trivial, trivial⟩

theorem a55193 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55193 ⟨trivial, a55192, trivial⟩

theorem a55194 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1379.g55194 ⟨trivial, a55193, trivial, a55191, trivial⟩

theorem a55195 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55195 ⟨trivial, a55194, trivial⟩

theorem a55196 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1379.g55196 ⟨trivial, a55195, trivial, trivial⟩

theorem a55197 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1379.g55197 ⟨trivial, trivial, trivial, trivial⟩

theorem a55198 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1379.g55198 ⟨trivial, a55197, trivial⟩

theorem a55199 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1379.g55199 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
