module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1476
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1477
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1478
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1479
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0358
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0361
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0362
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0365
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0366
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0367
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0368

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a59040 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1476.g59040 ⟨trivial, trivial, trivial, trivial⟩

theorem a59041 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1476.g59041 ⟨trivial, trivial, trivial, a59040, trivial⟩

theorem a59042 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1476.g59042 ⟨trivial, a59041, trivial⟩

theorem a59043 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1476.g59043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59044 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1476.g59044 ⟨a59043, a59042, a59039, a59033, trivial, trivial, trivial, a59032, trivial⟩

theorem a59045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 1 Block1476.g59045 ⟨a59044, a59030, a59003, a58982, trivial, trivial⟩

theorem a59046 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1476.g59046 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59047 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1476.g59047 ⟨trivial, a59046, trivial⟩

theorem a59048 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1476.g59048 ⟨a59047, a59045, trivial⟩

theorem a59049 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1476.g59049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59050 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 29 Block1476.g59050 ⟨trivial, trivial, trivial, a59049, trivial, trivial⟩

theorem a59051 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1476.g59051 ⟨trivial, trivial, trivial, trivial⟩

theorem a59052 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1476.g59052 ⟨trivial, a59051, trivial⟩

theorem a59053 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1476.g59053 ⟨trivial, a59052, trivial, trivial, trivial⟩

theorem a59054 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1476.g59054 ⟨trivial, trivial, trivial, trivial⟩

theorem a59055 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1476.g59055 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59056 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1476.g59056 ⟨trivial, a59055, a59054, trivial⟩

theorem a59057 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1476.g59057 ⟨trivial, a59056, trivial⟩

theorem a59058 : GoodAt (mkPar 12 5) tab12 [5, 0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1476.g59058 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59059 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 3 Block1476.g59059 ⟨a59058, a59057, a59053, a59050, trivial, trivial, trivial⟩

theorem a59060 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1476.g59060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59061 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1476.g59061 ⟨trivial, trivial, trivial, trivial⟩

theorem a59062 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1476.g59062 ⟨trivial, trivial, trivial, a59061, trivial⟩

theorem a59063 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1476.g59063 ⟨trivial, a59062, trivial⟩

theorem a59064 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 43 Block1476.g59064 ⟨trivial, a59063, trivial, a59060, trivial, trivial, trivial⟩

theorem a59065 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1476.g59065 ⟨trivial, a59064, trivial⟩

theorem a59066 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1476.g59066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59067 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1476.g59067 ⟨a59066, a59065, trivial, trivial, trivial, trivial, a59059, trivial⟩

theorem a59068 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1476.g59068 ⟨a59067, a59048, a58978, a58973, trivial⟩

theorem a59069 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1476.g59069 ⟨a59068, trivial⟩

theorem a59070 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1476.g59070 ⟨trivial, trivial, trivial, trivial⟩

theorem a59071 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1476.g59071 ⟨trivial, trivial, trivial, trivial⟩

theorem a59072 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1476.g59072 ⟨trivial, a59071, a59070, trivial⟩

theorem a59073 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1476.g59073 ⟨trivial, a59072, trivial⟩

theorem a59074 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1476.g59074 ⟨trivial, a59073, trivial, trivial, trivial, trivial⟩

theorem a59075 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1476.g59075 ⟨trivial, trivial, trivial, trivial⟩

theorem a59076 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1476.g59076 ⟨trivial, trivial, a59075, trivial⟩

theorem a59077 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1476.g59077 ⟨trivial, a59076, trivial⟩

theorem a59078 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1476.g59078 ⟨trivial, a59077, trivial, trivial⟩

theorem a59079 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1476.g59079 ⟨trivial, trivial, trivial, trivial⟩

theorem a59080 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1477.g59080 ⟨trivial, trivial, a59079, trivial⟩

theorem a59081 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1477.g59081 ⟨trivial, a59080, trivial⟩

theorem a59082 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 19 Block1477.g59082 ⟨trivial, a59081, a59078, trivial, trivial, trivial⟩

theorem a59083 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1477.g59083 ⟨trivial, a59082, trivial⟩

theorem a59084 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1477.g59084 ⟨trivial, a59083, trivial, trivial, trivial, a59074, trivial⟩

theorem a59085 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1477.g59085 ⟨a59084, trivial⟩

theorem a59086 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1477.g59086 ⟨a59085, a59069, trivial, trivial, trivial, a58906, trivial⟩

theorem a59087 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1477.g59087 ⟨a59086, a58874, a58590, trivial, trivial, a58583, trivial⟩

theorem a59088 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1477.g59088 ⟨a59087, a58477, trivial, trivial, a58021, trivial⟩

theorem a59089 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1477.g59089 ⟨a59088, a57811, trivial, a57806, trivial⟩

theorem a59090 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1477.g59090 ⟨a59089, a57383, trivial⟩

theorem a59091 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1477.g59091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59092 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1477.g59092 ⟨trivial, a59091, trivial⟩

theorem a59093 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1477.g59093 ⟨trivial, a59092, trivial⟩

theorem a59094 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1477.g59094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59095 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1477.g59095 ⟨a59094, a59093, trivial, trivial, trivial, trivial⟩

theorem a59096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1477.g59096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59097 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1477.g59097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a59096, trivial⟩

theorem a59098 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1477.g59098 ⟨a59097, a59095, trivial⟩

theorem a59099 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1477.g59099 ⟨trivial, a59098, trivial⟩

theorem a59100 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1477.g59100 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59101 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1477.g59101 ⟨trivial, a59100, trivial⟩

theorem a59102 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1477.g59102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1477.g59103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59104 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1477.g59104 ⟨trivial, a59103, trivial⟩

theorem a59105 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1477.g59105 ⟨trivial, a59104, a59102, trivial⟩

theorem a59106 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1477.g59106 ⟨trivial, a59105, trivial⟩

theorem a59107 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1477.g59107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59108 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1477.g59108 ⟨a59107, a59106, trivial, trivial, trivial, trivial, a59101, trivial⟩

theorem a59109 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1477.g59109 ⟨a59108, a59099, trivial, trivial, trivial⟩

theorem a59110 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1477.g59110 ⟨a59109, trivial, trivial⟩

theorem a59111 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1477.g59111 ⟨trivial, trivial, trivial⟩

theorem a59112 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1477.g59112 ⟨trivial, a59111, trivial, trivial, trivial, trivial, trivial⟩

theorem a59113 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1477.g59113 ⟨a59112, trivial, trivial, trivial, trivial⟩

theorem a59114 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1477.g59114 ⟨a59113, a59110, trivial⟩

theorem a59115 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1477.g59115 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59116 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1477.g59116 ⟨a59115, trivial, trivial⟩

theorem a59117 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1477.g59117 ⟨trivial, trivial, a59116, trivial⟩

theorem a59118 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1477.g59118 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59119 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1477.g59119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59120 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1478.g59120 ⟨a59119, a59118, trivial⟩

theorem a59121 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59121 ⟨trivial, a59120, trivial⟩

theorem a59122 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1478.g59122 ⟨trivial, a59121, trivial, trivial⟩

theorem a59123 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59123 ⟨trivial, a59122, trivial⟩

theorem a59124 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59124 ⟨trivial, a59123, trivial⟩

theorem a59125 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1478.g59125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59126 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1478.g59126 ⟨trivial, trivial, trivial, trivial⟩

theorem a59127 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59127 ⟨trivial, a59126, trivial⟩

theorem a59128 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1478.g59128 ⟨trivial, a59127, trivial, trivial, trivial, trivial, a59125, trivial⟩

theorem a59129 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1478.g59129 ⟨a59128, a59124, trivial, trivial, a59117, trivial⟩

theorem a59130 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1478.g59130 ⟨a59129, a59114, trivial⟩

theorem a59131 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1478.g59131 ⟨trivial, trivial, trivial⟩

theorem a59132 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59132 ⟨trivial, a59131, trivial⟩

theorem a59133 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1478.g59133 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59134 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1478.g59134 ⟨a59133, a59132, trivial, trivial, trivial, trivial⟩

theorem a59135 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1478.g59135 ⟨a59134, trivial, trivial, trivial⟩

theorem a59136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1478.g59136 ⟨trivial, trivial, trivial⟩

theorem a59137 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59137 ⟨trivial, a59136, trivial⟩

theorem a59138 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1478.g59138 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59139 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1478.g59139 ⟨a59138, trivial, trivial, trivial⟩

theorem a59140 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1478.g59140 ⟨trivial, trivial, trivial⟩

theorem a59141 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59141 ⟨trivial, a59140, trivial⟩

theorem a59142 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1478.g59142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59143 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1478.g59143 ⟨a59142, a59141, trivial, trivial, trivial, a59139, trivial⟩

theorem a59144 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1478.g59144 ⟨a59143, a59137, trivial, trivial⟩

theorem a59145 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59145 ⟨trivial, a59144, trivial⟩

theorem a59146 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1478.g59146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59147 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1478.g59147 ⟨a59146, trivial, trivial, trivial⟩

theorem a59148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1478.g59148 ⟨trivial, trivial, trivial⟩

theorem a59149 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59149 ⟨trivial, a59148, trivial⟩

theorem a59150 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1478.g59150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59151 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1478.g59151 ⟨a59150, a59149, trivial, trivial, trivial⟩

theorem a59152 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1478.g59152 ⟨trivial, a59151, trivial⟩

theorem a59153 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1478.g59153 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59154 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1478.g59154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a59153, trivial⟩

theorem a59155 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1478.g59155 ⟨a59154, a59152, trivial, trivial, trivial, a59147, trivial⟩

theorem a59156 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1478.g59156 ⟨a59155, a59145, a59135, trivial⟩

theorem a59157 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1478.g59157 ⟨trivial, trivial, trivial, trivial⟩

theorem a59158 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1478.g59158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59159 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1478.g59159 ⟨a59158, trivial, trivial, trivial⟩

theorem a59160 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59160 ⟨trivial, a59159, trivial⟩

theorem a59161 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1479.g59161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1479.g59162 ⟨a59161, a59160, trivial, a59157, trivial⟩

theorem a59163 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1479.g59163 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59164 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1479.g59164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59165 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1479.g59165 ⟨a59164, trivial, trivial, trivial, trivial⟩

theorem a59166 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59166 ⟨trivial, a59165, trivial⟩

theorem a59167 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1479.g59167 ⟨trivial, a59166, trivial, a59163, trivial⟩

theorem a59168 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59168 ⟨trivial, a59167, trivial⟩

theorem a59169 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1479.g59169 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59170 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1479.g59170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59171 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59171 ⟨trivial, a59170, trivial⟩

theorem a59172 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1479.g59172 ⟨trivial, a59171, trivial, trivial, trivial, trivial, a59169, trivial⟩

theorem a59173 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1479.g59173 ⟨a59172, a59168, trivial, trivial, a59162, trivial⟩

theorem a59174 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1479.g59174 ⟨a59173, a59156, trivial⟩

theorem a59175 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1479.g59175 ⟨a59174, trivial⟩

theorem a59176 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1479.g59176 ⟨trivial, trivial, trivial, trivial⟩

theorem a59177 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59177 ⟨trivial, a59176, trivial⟩

theorem a59178 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1479.g59178 ⟨a59177, trivial⟩

theorem a59179 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1479.g59179 ⟨a59178, a59175, trivial, trivial⟩

theorem a59180 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1479.g59180 ⟨trivial, trivial, trivial⟩

theorem a59181 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1479.g59181 ⟨trivial, trivial, trivial, trivial⟩

theorem a59182 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59182 ⟨trivial, a59181, trivial⟩

theorem a59183 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59183 ⟨trivial, a59182, trivial⟩

theorem a59184 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1479.g59184 ⟨trivial, trivial, trivial⟩

theorem a59185 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1479.g59185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a59184, trivial⟩

theorem a59186 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1479.g59186 ⟨a59185, a59183, trivial, trivial, trivial, trivial⟩

theorem a59187 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1479.g59187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59188 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1479.g59188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59189 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59189 ⟨trivial, a59188, trivial⟩

theorem a59190 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1479.g59190 ⟨trivial, a59189, trivial, trivial, trivial, trivial, a59187, trivial⟩

theorem a59191 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1479.g59191 ⟨a59190, a59186, trivial⟩

theorem a59192 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59192 ⟨trivial, a59191, trivial⟩

theorem a59193 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1479.g59193 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59194 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59194 ⟨trivial, a59193, trivial⟩

theorem a59195 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1479.g59195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59196 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1479.g59196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59197 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59197 ⟨trivial, a59196, trivial⟩

theorem a59198 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1479.g59198 ⟨trivial, a59197, a59195, trivial⟩

theorem a59199 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1479.g59199 ⟨trivial, a59198, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
