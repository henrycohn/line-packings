module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0676
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0677
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0678
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0679
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0168

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a27040 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0676.g27040 ⟨a27039, a27034, trivial, trivial, a27029, trivial⟩

theorem a27041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0676.g27041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27042 ⟨trivial, a27041, trivial⟩

theorem a27043 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27043 ⟨trivial, a27042, trivial⟩

theorem a27044 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27044 ⟨trivial, a27043, trivial⟩

theorem a27045 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0676.g27045 ⟨trivial, trivial, trivial, trivial, trivial, a27044, trivial⟩

theorem a27046 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0676.g27046 ⟨a27045, a27040, trivial⟩

theorem a27047 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0676.g27047 ⟨trivial, trivial, trivial, trivial⟩

theorem a27048 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0676.g27048 ⟨trivial, a27047, trivial, trivial, trivial, trivial, trivial⟩

theorem a27049 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0676.g27049 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27050 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27050 ⟨trivial, a27049, trivial⟩

theorem a27051 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0676.g27051 ⟨trivial, a27050, trivial, a27048, trivial⟩

theorem a27052 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27052 ⟨trivial, a27051, trivial⟩

theorem a27053 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0676.g27053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27054 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0676.g27054 ⟨a27053, trivial, a27052, trivial⟩

theorem a27055 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0676.g27055 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27056 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27056 ⟨trivial, a27055, trivial⟩

theorem a27057 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0676.g27057 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27058 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0676.g27058 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27059 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0676.g27059 ⟨trivial, trivial, trivial, a27058, trivial⟩

theorem a27060 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27060 ⟨trivial, a27059, trivial⟩

theorem a27061 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0676.g27061 ⟨trivial, trivial, a27060, trivial⟩

theorem a27062 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27062 ⟨trivial, a27061, trivial⟩

theorem a27063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0676.g27063 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27064 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27064 ⟨trivial, a27063, trivial⟩

theorem a27065 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0676.g27065 ⟨trivial, trivial, a27064, trivial⟩

theorem a27066 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0676.g27066 ⟨trivial, trivial, trivial, trivial⟩

theorem a27067 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0676.g27067 ⟨a27066, trivial⟩

theorem a27068 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 254 Block0676.g27068 ⟨a27067, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27065, trivial⟩

theorem a27069 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0676.g27069 ⟨a27068, a27062, trivial, a27057, a27056, trivial, trivial, a27054, trivial⟩

theorem a27070 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0676.g27070 ⟨a27069, trivial, a27046, trivial, trivial⟩

theorem a27071 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0676.g27071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27072 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27072 ⟨trivial, a27071, trivial⟩

theorem a27073 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0676.g27073 ⟨trivial, a27072, trivial, trivial⟩

theorem a27074 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27074 ⟨trivial, a27073, trivial⟩

theorem a27075 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0676.g27075 ⟨trivial, trivial, trivial⟩

theorem a27076 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0676.g27076 ⟨trivial, a27075, trivial⟩

theorem a27077 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0676.g27077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27078 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0676.g27078 ⟨a27077, a27076, trivial, trivial, trivial⟩

theorem a27079 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0676.g27079 ⟨trivial, trivial, trivial⟩

theorem a27080 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27080 ⟨trivial, a27079, trivial⟩

theorem a27081 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0677.g27081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27082 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0677.g27082 ⟨a27081, a27080, trivial, trivial, trivial⟩

theorem a27083 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27083 ⟨trivial, a27082, trivial⟩

theorem a27084 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0677.g27084 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27085 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0677.g27085 ⟨a27084, a27083, trivial, a27078, trivial⟩

theorem a27086 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0677.g27086 ⟨trivial, trivial, trivial⟩

theorem a27087 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27087 ⟨trivial, a27086, trivial⟩

theorem a27088 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0677.g27088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27089 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0677.g27089 ⟨a27088, a27087, trivial, trivial, trivial⟩

theorem a27090 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27090 ⟨trivial, a27089, trivial⟩

theorem a27091 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0677.g27091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27092 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0677.g27092 ⟨trivial, trivial, trivial, trivial, a27091, trivial⟩

theorem a27093 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0677.g27093 ⟨a27092, a27090, a27085, trivial⟩

theorem a27094 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0677.g27094 ⟨trivial, trivial, trivial, trivial⟩

theorem a27095 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0677.g27095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27096 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0677.g27096 ⟨a27095, a27094, trivial, trivial⟩

theorem a27097 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0677.g27097 ⟨trivial, trivial, trivial, trivial⟩

theorem a27098 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0677.g27098 ⟨trivial, trivial, trivial, trivial⟩

theorem a27099 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0677.g27099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a27098, trivial⟩

theorem a27100 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0677.g27100 ⟨a27099, a27097, trivial, trivial⟩

theorem a27101 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27101 ⟨trivial, a27100, trivial⟩

theorem a27102 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0677.g27102 ⟨trivial, a27101, trivial, a27096, trivial⟩

theorem a27103 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0677.g27103 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27104 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27104 ⟨trivial, a27103, trivial⟩

theorem a27105 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27105 ⟨trivial, a27104, trivial⟩

theorem a27106 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27106 ⟨trivial, a27105, trivial⟩

theorem a27107 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0677.g27107 ⟨trivial, trivial, trivial, trivial, a27106, trivial⟩

theorem a27108 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0677.g27108 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27109 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27109 ⟨trivial, a27108, trivial⟩

theorem a27110 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27110 ⟨trivial, a27109, trivial⟩

theorem a27111 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27111 ⟨trivial, a27110, trivial⟩

theorem a27112 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27112 ⟨trivial, a27111, trivial⟩

theorem a27113 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0677.g27113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27114 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0677.g27114 ⟨a27113, a27112, a27107, trivial⟩

theorem a27115 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0677.g27115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27116 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0677.g27116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27117 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27117 ⟨trivial, a27116, trivial⟩

theorem a27118 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0677.g27118 ⟨trivial, a27117, trivial, trivial, a27115, trivial⟩

theorem a27119 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0677.g27119 ⟨trivial, a27118, trivial⟩

theorem a27120 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0678.g27120 ⟨trivial, trivial, a27119, trivial⟩

theorem a27121 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0678.g27121 ⟨trivial, trivial, trivial, trivial⟩

theorem a27122 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0678.g27122 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27123 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0678.g27123 ⟨trivial, trivial, a27122, trivial⟩

theorem a27124 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27124 ⟨trivial, a27123, trivial⟩

theorem a27125 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27125 ⟨trivial, a27124, trivial⟩

theorem a27126 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0678.g27126 ⟨trivial, trivial, trivial, trivial⟩

theorem a27127 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0678.g27127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27126, trivial⟩

theorem a27128 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0678.g27128 ⟨a27127, a27125, trivial, a27121, trivial, trivial, a27120, trivial⟩

theorem a27129 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0678.g27129 ⟨a27128, a27114, trivial, trivial⟩

theorem a27130 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27130 ⟨trivial, a27129, trivial⟩

theorem a27131 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0678.g27131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27132 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27132 ⟨trivial, a27131, trivial⟩

theorem a27133 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27133 ⟨trivial, a27132, trivial⟩

theorem a27134 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27134 ⟨trivial, a27133, trivial⟩

theorem a27135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0678.g27135 ⟨trivial, trivial, trivial, trivial, trivial, a27134, trivial⟩

theorem a27136 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0678.g27136 ⟨trivial, trivial, a27135, trivial⟩

theorem a27137 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0678.g27137 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27138 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0678.g27138 ⟨trivial, trivial, trivial, a27137, trivial⟩

theorem a27139 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27139 ⟨trivial, a27138, trivial⟩

theorem a27140 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0678.g27140 ⟨trivial, trivial, a27139, trivial⟩

theorem a27141 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27141 ⟨trivial, a27140, trivial⟩

theorem a27142 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0678.g27142 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27143 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0678.g27143 ⟨a27142, trivial⟩

theorem a27144 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0678.g27144 ⟨trivial, trivial, a27143, trivial⟩

theorem a27145 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0678.g27145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27144, trivial⟩

theorem a27146 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0678.g27146 ⟨a27145, a27141, trivial, a27136, trivial, trivial⟩

theorem a27147 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0678.g27147 ⟨trivial, trivial, trivial⟩

theorem a27148 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0678.g27148 ⟨trivial, a27147, trivial, trivial, trivial⟩

theorem a27149 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0678.g27149 ⟨trivial, trivial, a27148, trivial⟩

theorem a27150 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0678.g27150 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27151 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0678.g27151 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27152 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27152 ⟨trivial, a27151, trivial⟩

theorem a27153 : GoodAt (mkPar 12 5) tab12 [6, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0678.g27153 ⟨trivial, a27152, trivial, a27150, trivial⟩

theorem a27154 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0678.g27154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27155 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0678.g27155 ⟨trivial, trivial, trivial, a27154, trivial⟩

theorem a27156 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0678.g27156 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27157 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27157 ⟨trivial, a27156, trivial⟩

theorem a27158 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27158 ⟨trivial, a27157, trivial⟩

theorem a27159 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0678.g27159 ⟨trivial, a27158, trivial⟩

theorem a27160 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0679.g27160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27161 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0679.g27161 ⟨a27160, a27159, a27155, trivial, trivial⟩

theorem a27162 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27162 ⟨trivial, a27161, trivial⟩

theorem a27163 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0679.g27163 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27164 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0679.g27164 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27165 : GoodAt (mkPar 12 5) tab12 [8, 9, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0679.g27165 ⟨a27164, trivial⟩

theorem a27166 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 254 Block0679.g27166 ⟨a27165, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27163, trivial⟩

theorem a27167 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 158 Block0679.g27167 ⟨a27166, a27162, trivial, a27153, a27149, trivial, trivial, trivial, trivial, a27146, trivial⟩

theorem a27168 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0679.g27168 ⟨a27167, a27130, a27102, a27093, a27074, trivial, trivial, a27070, trivial⟩

theorem a27169 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0679.g27169 ⟨a27168, a27024, trivial, trivial⟩

theorem a27170 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0679.g27170 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27171 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0679.g27171 ⟨a27170, trivial, trivial, trivial, trivial⟩

theorem a27172 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27172 ⟨trivial, a27171, trivial⟩

theorem a27173 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0679.g27173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27174 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0679.g27174 ⟨a27173, a27172, trivial, trivial, trivial⟩

theorem a27175 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27175 ⟨trivial, a27174, trivial⟩

theorem a27176 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0679.g27176 ⟨a27175, trivial⟩

theorem a27177 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0679.g27177 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27178 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0679.g27178 ⟨a27177, trivial, trivial, trivial, trivial⟩

theorem a27179 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27179 ⟨trivial, a27178, trivial⟩

theorem a27180 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0679.g27180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27181 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0679.g27181 ⟨a27180, a27179, trivial, trivial, trivial⟩

theorem a27182 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0679.g27182 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27183 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0679.g27183 ⟨a27182, trivial, trivial, trivial, trivial⟩

theorem a27184 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27184 ⟨trivial, a27183, trivial⟩

theorem a27185 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0679.g27185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27186 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0679.g27186 ⟨a27185, a27184, trivial, trivial, trivial⟩

theorem a27187 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27187 ⟨trivial, a27186, trivial⟩

theorem a27188 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0679.g27188 ⟨trivial, a27187, a27181, trivial⟩

theorem a27189 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0679.g27189 ⟨a27188, a27176, trivial⟩

theorem a27190 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0679.g27190 ⟨trivial, trivial, trivial⟩

theorem a27191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27191 ⟨trivial, a27190, trivial⟩

theorem a27192 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27192 ⟨trivial, a27191, trivial⟩

theorem a27193 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0679.g27193 ⟨trivial, trivial, trivial⟩

theorem a27194 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0679.g27194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27195 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0679.g27195 ⟨a27194, trivial, a27193, trivial⟩

theorem a27196 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0679.g27196 ⟨trivial, trivial, trivial⟩

theorem a27197 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0679.g27197 ⟨trivial, trivial, trivial⟩

theorem a27198 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0679.g27198 ⟨trivial, a27197, trivial⟩

theorem a27199 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0679.g27199 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
