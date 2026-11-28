module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0676
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0677
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0678
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0679
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0167
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0168

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a27040 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0676.g27040 ⟨trivial, a27039, trivial, trivial, trivial⟩

theorem a27041 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0676.g27041 ⟨trivial, a27040, trivial⟩

theorem a27042 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0676.g27042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27043 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0676.g27043 ⟨a27042, a27041, trivial, trivial, trivial, a27037, trivial⟩

theorem a27044 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0676.g27044 ⟨a27043, a27034, a27027, trivial⟩

theorem a27045 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0676.g27045 ⟨trivial, trivial, trivial, trivial⟩

theorem a27046 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0676.g27046 ⟨trivial, a27045, trivial⟩

theorem a27047 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0676.g27047 ⟨a27046, a27044, trivial⟩

theorem a27048 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0676.g27048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27049 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0676.g27049 ⟨trivial, a27048, trivial⟩

theorem a27050 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0676.g27050 ⟨trivial, a27049, trivial, trivial, trivial, trivial, trivial⟩

theorem a27051 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0676.g27051 ⟨trivial, trivial, a27050, trivial⟩

theorem a27052 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0676.g27052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27053 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0676.g27053 ⟨trivial, a27052, a27051, trivial⟩

theorem a27054 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0676.g27054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27055 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0676.g27055 ⟨trivial, trivial, a27054, trivial⟩

theorem a27056 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0676.g27056 ⟨trivial, trivial, a27055, trivial⟩

theorem a27057 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0676.g27057 ⟨trivial, a27056, trivial⟩

theorem a27058 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0676.g27058 ⟨trivial, a27057, trivial, a27053, trivial⟩

theorem a27059 : GoodAt (mkPar 11 4) tab11 [2, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0676.g27059 ⟨trivial, trivial, trivial, trivial⟩

theorem a27060 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0676.g27060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27061 : GoodAt (mkPar 11 4) tab11 [2, 3, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0676.g27061 ⟨a27060, trivial⟩

theorem a27062 : GoodAt (mkPar 11 4) tab11 [3, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0676.g27062 ⟨trivial, a27061, trivial, trivial, trivial⟩

theorem a27063 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0676.g27063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27064 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0676.g27064 ⟨trivial, trivial, trivial, a27063, trivial⟩

theorem a27065 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0676.g27065 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27066 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 12 Block0676.g27066 ⟨trivial, trivial, a27065, a27064, trivial⟩

theorem a27067 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0676.g27067 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27068 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0676.g27068 ⟨trivial, trivial, trivial, a27067, trivial⟩

theorem a27069 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0676.g27069 ⟨trivial, a27068, trivial⟩

theorem a27070 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0676.g27070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27071 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0676.g27071 ⟨a27070, a27069, trivial, a27066, trivial⟩

theorem a27072 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0676.g27072 ⟨trivial, a27071, trivial⟩

theorem a27073 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0676.g27073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27074 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0676.g27074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27075 : GoodAt (mkPar 11 4) tab11 [5, 6, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0676.g27075 ⟨a27074, trivial⟩

theorem a27076 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0676.g27076 ⟨a27075, trivial, trivial, trivial, trivial, a27073, trivial⟩

theorem a27077 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 18 Block0676.g27077 ⟨a27076, a27072, trivial, a27062, a27059, trivial, a27058, trivial⟩

theorem a27078 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 18 Block0676.g27078 ⟨a27077, a27047, trivial, a27002, a26991, trivial, a26983, trivial⟩

theorem a27079 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0676.g27079 ⟨a27078, a26949, a26867, a26842, trivial, trivial⟩

theorem a27080 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0677.g27080 ⟨a27079, trivial, trivial⟩

theorem a27081 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0677.g27081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27082 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0677.g27082 ⟨a27081, trivial, trivial, trivial⟩

theorem a27083 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0677.g27083 ⟨a27082, trivial⟩

theorem a27084 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0677.g27084 ⟨trivial, trivial, trivial⟩

theorem a27085 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0677.g27085 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27086 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0677.g27086 ⟨a27085, a27084, trivial⟩

theorem a27087 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0677.g27087 ⟨trivial, a27086, a27083, trivial⟩

theorem a27088 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0677.g27088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27089 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0677.g27089 ⟨a27088, a27087, trivial⟩

theorem a27090 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0677.g27090 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27091 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0677.g27091 ⟨trivial, trivial, a27090, trivial⟩

theorem a27092 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0677.g27092 ⟨trivial, trivial, trivial, trivial⟩

theorem a27093 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0677.g27093 ⟨trivial, a27092, trivial⟩

theorem a27094 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0677.g27094 ⟨trivial, trivial, trivial⟩

theorem a27095 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0677.g27095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27096 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0677.g27096 ⟨a27095, a27094, trivial, trivial, a27093, trivial⟩

theorem a27097 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0677.g27097 ⟨trivial, trivial, trivial, trivial⟩

theorem a27098 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0677.g27098 ⟨trivial, a27097, trivial⟩

theorem a27099 : GoodAt (mkPar 11 4) tab11 [1, 4, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0677.g27099 ⟨trivial, a27098, trivial⟩

theorem a27100 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0677.g27100 ⟨trivial, a27099, trivial, trivial⟩

theorem a27101 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0677.g27101 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27102 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0677.g27102 ⟨trivial, trivial, trivial, trivial, trivial, a27101, trivial⟩

theorem a27103 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0677.g27103 ⟨a27102, trivial, trivial, trivial⟩

theorem a27104 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0677.g27104 ⟨trivial, a27103, trivial⟩

theorem a27105 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0677.g27105 ⟨trivial, trivial, trivial⟩

theorem a27106 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0677.g27106 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27107 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0677.g27107 ⟨a27106, a27105, a27104, trivial⟩

theorem a27108 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0677.g27108 ⟨trivial, trivial, trivial⟩

theorem a27109 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0677.g27109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27110 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0677.g27110 ⟨a27109, a27108, a27107, trivial⟩

theorem a27111 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0677.g27111 ⟨trivial, a27110, trivial⟩

theorem a27112 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0677.g27112 ⟨trivial, trivial, trivial, trivial⟩

theorem a27113 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0677.g27113 ⟨trivial, trivial, a27112, trivial⟩

theorem a27114 : GoodAt (mkPar 11 4) tab11 [4, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0677.g27114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27115 : GoodAt (mkPar 11 4) tab11 [0, 1, 6, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0677.g27115 ⟨trivial, trivial, trivial, trivial⟩

theorem a27116 : GoodAt (mkPar 11 4) tab11 [1, 6, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0677.g27116 ⟨trivial, a27115, trivial⟩

theorem a27117 : GoodAt (mkPar 11 4) tab11 [6, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0677.g27117 ⟨trivial, a27116, trivial, trivial⟩

theorem a27118 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0677.g27118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27119 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0677.g27119 ⟨trivial, a27118, trivial⟩

theorem a27120 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0678.g27120 ⟨trivial, a27119, trivial, trivial, trivial, trivial⟩

theorem a27121 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27121 ⟨trivial, a27120, trivial⟩

theorem a27122 : GoodAt (mkPar 11 4) tab11 [0, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0678.g27122 ⟨trivial, trivial, a27121, trivial⟩

theorem a27123 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0678.g27123 ⟨trivial, trivial, trivial, trivial⟩

theorem a27124 : GoodAt (mkPar 11 4) tab11 [2, 0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27124 ⟨trivial, a27123, trivial⟩

theorem a27125 : GoodAt (mkPar 11 4) tab11 [0, 8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0678.g27125 ⟨trivial, a27124, trivial, a27122, trivial⟩

theorem a27126 : GoodAt (mkPar 11 4) tab11 [8, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27126 ⟨trivial, a27125, trivial⟩

theorem a27127 : GoodAt (mkPar 11 4) tab11 [9, 6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0678.g27127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27128 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 10 174 Block0678.g27128 ⟨a27127, a27126, trivial, a27117, trivial, a27114, trivial, trivial, trivial, a27113, trivial⟩

theorem a27129 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0678.g27129 ⟨a27128, a27111, a27100, a27096, a27091, trivial, a27089, trivial⟩

theorem a27130 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0678.g27130 ⟨a27129, trivial, trivial⟩

theorem a27131 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0678.g27131 ⟨trivial, trivial, trivial, trivial⟩

theorem a27132 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0678.g27132 ⟨a27131, trivial, trivial⟩

theorem a27133 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0678.g27133 ⟨trivial, trivial, trivial⟩

theorem a27134 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0678.g27134 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27135 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0678.g27135 ⟨a27134, a27133, trivial⟩

theorem a27136 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27136 ⟨trivial, a27135, trivial⟩

theorem a27137 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0678.g27137 ⟨trivial, trivial, trivial, trivial⟩

theorem a27138 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27138 ⟨trivial, a27137, trivial⟩

theorem a27139 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0678.g27139 ⟨trivial, a27138, trivial, trivial, trivial, trivial, trivial⟩

theorem a27140 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0678.g27140 ⟨a27139, a27136, trivial, trivial⟩

theorem a27141 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27141 ⟨trivial, a27140, trivial⟩

theorem a27142 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0678.g27142 ⟨trivial, trivial, trivial, trivial⟩

theorem a27143 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27143 ⟨trivial, a27142, trivial⟩

theorem a27144 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0678.g27144 ⟨trivial, a27143, trivial, trivial, trivial⟩

theorem a27145 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0678.g27145 ⟨a27144, a27141, a27132, trivial⟩

theorem a27146 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0678.g27146 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27147 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0678.g27147 ⟨a27146, trivial, trivial, trivial, trivial⟩

theorem a27148 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0678.g27148 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27149 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27149 ⟨trivial, a27148, trivial⟩

theorem a27150 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0678.g27150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27151 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0678.g27151 ⟨a27150, a27149, trivial, trivial, a27147, trivial⟩

theorem a27152 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0678.g27152 ⟨a27151, trivial, trivial⟩

theorem a27153 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0678.g27153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27154 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0678.g27154 ⟨a27153, trivial, trivial, trivial⟩

theorem a27155 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0678.g27155 ⟨a27154, a27152, trivial⟩

theorem a27156 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0678.g27156 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27157 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0678.g27157 ⟨a27156, trivial⟩

theorem a27158 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0678.g27158 ⟨trivial, trivial, trivial, trivial⟩

theorem a27159 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0678.g27159 ⟨trivial, a27158, trivial⟩

theorem a27160 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0679.g27160 ⟨trivial, a27159, trivial⟩

theorem a27161 : GoodAt (mkPar 11 4) tab11 [4, 1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0679.g27161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27162 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0679.g27162 ⟨a27161, trivial, trivial, trivial, a27160, trivial⟩

theorem a27163 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0679.g27163 ⟨a27162, a27157, trivial⟩

theorem a27164 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0679.g27164 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27165 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0679.g27165 ⟨trivial, trivial, a27164, trivial⟩

theorem a27166 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0679.g27166 ⟨trivial, trivial, trivial, trivial⟩

theorem a27167 : GoodAt (mkPar 11 4) tab11 [5, 3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0679.g27167 ⟨trivial, a27166, trivial⟩

theorem a27168 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0679.g27168 ⟨trivial, a27167, trivial, trivial, trivial, trivial, a27165, trivial⟩

theorem a27169 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0679.g27169 ⟨a27168, trivial, trivial, trivial, trivial⟩

theorem a27170 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0679.g27170 ⟨a27169, a27163, a27155, trivial⟩

theorem a27171 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0679.g27171 ⟨trivial, trivial, trivial, trivial⟩

theorem a27172 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0679.g27172 ⟨trivial, a27171, trivial⟩

theorem a27173 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0679.g27173 ⟨trivial, trivial, a27172, trivial⟩

theorem a27174 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0679.g27174 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27175 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0679.g27175 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27176 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0679.g27176 ⟨trivial, a27175, trivial⟩

theorem a27177 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0679.g27177 ⟨trivial, a27176, trivial, trivial, trivial, trivial, trivial, a27174, trivial⟩

theorem a27178 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0679.g27178 ⟨a27177, trivial, trivial, a27173, trivial⟩

theorem a27179 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0679.g27179 ⟨a27178, a27170, trivial⟩

theorem a27180 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0679.g27180 ⟨trivial, trivial, trivial⟩

theorem a27181 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0679.g27181 ⟨trivial, a27180, trivial⟩

theorem a27182 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0679.g27182 ⟨a27181, a27179, trivial⟩

theorem a27183 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0679.g27183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27184 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0679.g27184 ⟨a27183, trivial, trivial⟩

theorem a27185 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0679.g27185 ⟨a27184, trivial⟩

theorem a27186 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0679.g27186 ⟨trivial, trivial, trivial, trivial⟩

theorem a27187 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0679.g27187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27188 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0679.g27188 ⟨a27187, a27186, trivial⟩

theorem a27189 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0679.g27189 ⟨trivial, a27188, a27185, trivial⟩

theorem a27190 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0679.g27190 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27191 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0679.g27191 ⟨a27190, a27189, trivial⟩

theorem a27192 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0679.g27192 ⟨trivial, trivial, trivial⟩

theorem a27193 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0679.g27193 ⟨trivial, trivial, trivial⟩

theorem a27194 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0679.g27194 ⟨trivial, a27193, trivial⟩

theorem a27195 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0679.g27195 ⟨trivial, a27194, trivial, trivial, trivial⟩

theorem a27196 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0679.g27196 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27197 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0679.g27197 ⟨a27196, trivial, trivial⟩

theorem a27198 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0679.g27198 ⟨trivial, a27197, trivial⟩

theorem a27199 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 3, 1, 0, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0679.g27199 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
