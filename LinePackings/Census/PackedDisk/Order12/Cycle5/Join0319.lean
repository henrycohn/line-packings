module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1276
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1277
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1278
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1279
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0318

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a51040 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1276.g51040 ⟨a51039, a51030, trivial, trivial, trivial⟩

theorem a51041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1276.g51041 ⟨a51040, a51011, trivial, trivial⟩

theorem a51042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1276.g51042 ⟨a51041, trivial⟩

theorem a51043 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1276.g51043 ⟨trivial, trivial, trivial, trivial⟩

theorem a51044 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1276.g51044 ⟨trivial, a51043, trivial⟩

theorem a51045 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1276.g51045 ⟨trivial, a51044, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51046 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1276.g51046 ⟨a51045, trivial, trivial⟩

theorem a51047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1276.g51047 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51048 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1276.g51048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51049 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1276.g51049 ⟨a51048, trivial, a51047, trivial⟩

theorem a51050 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1276.g51050 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51051 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1276.g51051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a51050, trivial⟩

theorem a51052 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1276.g51052 ⟨a51051, trivial, trivial, a51049, trivial⟩

theorem a51053 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1276.g51053 ⟨trivial, a51052, trivial⟩

theorem a51054 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1276.g51054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51055 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1276.g51055 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51056 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1276.g51056 ⟨trivial, trivial, trivial, trivial, a51055, trivial⟩

theorem a51057 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1276.g51057 ⟨trivial, a51056, trivial⟩

theorem a51058 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1276.g51058 ⟨trivial, a51057, trivial, trivial, trivial, trivial, trivial, a51054, trivial⟩

theorem a51059 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1276.g51059 ⟨a51058, a51053, trivial, trivial, trivial⟩

theorem a51060 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1276.g51060 ⟨a51059, trivial⟩

theorem a51061 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1276.g51061 ⟨trivial, a51060, trivial⟩

theorem a51062 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1276.g51062 ⟨trivial, trivial, trivial⟩

theorem a51063 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1276.g51063 ⟨trivial, trivial, a51062, trivial⟩

theorem a51064 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1276.g51064 ⟨trivial, a51063, trivial⟩

theorem a51065 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1276.g51065 ⟨trivial, a51064, trivial, trivial⟩

theorem a51066 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1276.g51066 ⟨trivial, trivial, trivial, trivial⟩

theorem a51067 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1276.g51067 ⟨trivial, trivial, trivial, a51066, trivial⟩

theorem a51068 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1276.g51068 ⟨trivial, a51067, trivial⟩

theorem a51069 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1276.g51069 ⟨trivial, a51068, trivial, trivial, trivial⟩

theorem a51070 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1276.g51070 ⟨a51069, trivial⟩

theorem a51071 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1276.g51071 ⟨trivial, a51070, trivial, trivial, trivial, a51065, trivial⟩

theorem a51072 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1276.g51072 ⟨a51071, a51061, trivial, trivial, a51046, trivial⟩

theorem a51073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1276.g51073 ⟨a51072, trivial, trivial⟩

theorem a51074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1276.g51074 ⟨a51073, a51042, trivial⟩

theorem a51075 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1276.g51075 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51076 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1276.g51076 ⟨a51075, trivial, trivial, trivial, trivial, trivial⟩

theorem a51077 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1276.g51077 ⟨a51076, trivial, trivial⟩

theorem a51078 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1276.g51078 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51079 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1276.g51079 ⟨a51078, a51077, trivial⟩

theorem a51080 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1277.g51080 ⟨trivial, trivial, trivial, trivial⟩

theorem a51081 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1277.g51081 ⟨trivial, trivial, trivial, trivial⟩

theorem a51082 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51082 ⟨trivial, a51081, trivial⟩

theorem a51083 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1277.g51083 ⟨trivial, a51082, trivial, trivial⟩

theorem a51084 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51084 ⟨trivial, a51083, trivial⟩

theorem a51085 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51085 ⟨trivial, a51084, trivial⟩

theorem a51086 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1277.g51086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51087 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51087 ⟨trivial, a51086, trivial⟩

theorem a51088 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1277.g51088 ⟨trivial, a51087, trivial, trivial, trivial, trivial⟩

theorem a51089 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1277.g51089 ⟨trivial, trivial, trivial, trivial⟩

theorem a51090 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 27 Block1277.g51090 ⟨trivial, trivial, a51089, trivial, trivial, trivial⟩

theorem a51091 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51091 ⟨trivial, a51090, trivial⟩

theorem a51092 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1277.g51092 ⟨trivial, a51091, trivial, a51088, trivial⟩

theorem a51093 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1277.g51093 ⟨a51092, trivial⟩

theorem a51094 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51094 ⟨trivial, a51093, trivial⟩

theorem a51095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1277.g51095 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51096 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51096 ⟨trivial, a51095, trivial⟩

theorem a51097 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1277.g51097 ⟨trivial, a51096, trivial, trivial⟩

theorem a51098 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51098 ⟨trivial, a51097, trivial⟩

theorem a51099 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1277.g51099 ⟨trivial, a51098, a51094, trivial, trivial, trivial, trivial, trivial⟩

theorem a51100 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1277.g51100 ⟨a51099, a51085, trivial, trivial, a51080, trivial⟩

theorem a51101 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1277.g51101 ⟨a51100, trivial, trivial, a51079, trivial⟩

theorem a51102 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1277.g51102 ⟨a51101, a51074, trivial⟩

theorem a51103 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1277.g51103 ⟨trivial, trivial, trivial, trivial⟩

theorem a51104 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1277.g51104 ⟨trivial, trivial, a51103, trivial⟩

theorem a51105 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1277.g51105 ⟨a51104, trivial⟩

theorem a51106 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1277.g51106 ⟨trivial, a51105, trivial, trivial⟩

theorem a51107 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51107 ⟨trivial, a51106, trivial⟩

theorem a51108 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1277.g51108 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51109 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51109 ⟨trivial, a51108, trivial⟩

theorem a51110 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1277.g51110 ⟨trivial, trivial, a51109, trivial⟩

theorem a51111 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51111 ⟨trivial, a51110, trivial⟩

theorem a51112 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1277.g51112 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51113 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1277.g51113 ⟨a51112, a51111, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51114 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1277.g51114 ⟨a51113, a51107, trivial, trivial, trivial⟩

theorem a51115 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1277.g51115 ⟨a51114, trivial, trivial⟩

theorem a51116 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1277.g51116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51117 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1277.g51117 ⟨a51116, trivial, trivial⟩

theorem a51118 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1277.g51118 ⟨trivial, a51117, trivial⟩

theorem a51119 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1277.g51119 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1278.g51120 ⟨a51119, a51118, trivial, trivial, trivial, trivial⟩

theorem a51121 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1278.g51121 ⟨a51120, a51115, trivial⟩

theorem a51122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1278.g51122 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51123 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1278.g51123 ⟨a51122, trivial, trivial⟩

theorem a51124 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1278.g51124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51125 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1278.g51125 ⟨a51124, a51123, trivial⟩

theorem a51126 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51126 ⟨trivial, a51125, trivial⟩

theorem a51127 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1278.g51127 ⟨trivial, trivial, trivial, trivial⟩

theorem a51128 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1278.g51128 ⟨trivial, trivial, trivial, trivial⟩

theorem a51129 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51129 ⟨trivial, a51128, trivial⟩

theorem a51130 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1278.g51130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51131 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1278.g51131 ⟨a51130, a51129, trivial, trivial, trivial, a51127, trivial⟩

theorem a51132 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1278.g51132 ⟨a51131, a51126, a51121, trivial⟩

theorem a51133 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1278.g51133 ⟨trivial, trivial, trivial, trivial⟩

theorem a51134 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51134 ⟨trivial, a51133, trivial⟩

theorem a51135 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1278.g51135 ⟨trivial, trivial, trivial, trivial⟩

theorem a51136 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1278.g51136 ⟨trivial, trivial, trivial, trivial, trivial, a51135, trivial⟩

theorem a51137 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1278.g51137 ⟨a51136, trivial, a51134, trivial⟩

theorem a51138 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51138 ⟨trivial, a51137, trivial⟩

theorem a51139 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1278.g51139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51140 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51140 ⟨trivial, a51139, trivial⟩

theorem a51141 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1278.g51141 ⟨trivial, a51140, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1278.g51142 ⟨a51141, a51138, trivial, trivial, trivial, trivial⟩

theorem a51143 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1278.g51143 ⟨a51142, trivial, trivial⟩

theorem a51144 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1278.g51144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51145 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1278.g51145 ⟨a51144, trivial, trivial, trivial, trivial⟩

theorem a51146 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1278.g51146 ⟨a51145, a51143, trivial⟩

theorem a51147 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1278.g51147 ⟨trivial, trivial, trivial, trivial⟩

theorem a51148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1278.g51148 ⟨trivial, trivial, trivial, trivial⟩

theorem a51149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51149 ⟨trivial, a51148, trivial⟩

theorem a51150 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1278.g51150 ⟨trivial, a51149, trivial, trivial⟩

theorem a51151 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51151 ⟨trivial, a51150, trivial⟩

theorem a51152 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51152 ⟨trivial, a51151, trivial⟩

theorem a51153 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1278.g51153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51154 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1278.g51154 ⟨a51153, a51152, trivial, trivial, a51147, trivial⟩

theorem a51155 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1278.g51155 ⟨a51154, a51146, trivial⟩

theorem a51156 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1278.g51156 ⟨trivial, a51155, trivial⟩

theorem a51157 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1278.g51157 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1278.g51158 ⟨a51157, trivial, trivial⟩

theorem a51159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1278.g51159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51160 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1279.g51160 ⟨a51159, trivial, trivial⟩

theorem a51161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51161 ⟨trivial, a51160, trivial⟩

theorem a51162 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1279.g51162 ⟨trivial, a51161, a51158, trivial⟩

theorem a51163 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1279.g51163 ⟨trivial, trivial, trivial, trivial⟩

theorem a51164 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51164 ⟨trivial, a51163, trivial⟩

theorem a51165 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1279.g51165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51166 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1279.g51166 ⟨a51165, a51164, trivial, a51162, trivial⟩

theorem a51167 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1279.g51167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51168 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1279.g51168 ⟨a51167, trivial, trivial, trivial⟩

theorem a51169 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51169 ⟨trivial, a51168, trivial⟩

theorem a51170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51170 ⟨trivial, a51169, trivial⟩

theorem a51171 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1279.g51171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1279.g51172 ⟨a51171, a51170, trivial, trivial⟩

theorem a51173 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51173 ⟨trivial, a51172, trivial⟩

theorem a51174 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1279.g51174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51175 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1279.g51175 ⟨a51174, a51173, trivial, trivial⟩

theorem a51176 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1279.g51176 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51177 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1279.g51177 ⟨a51176, a51175, trivial⟩

theorem a51178 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51178 ⟨trivial, a51177, trivial⟩

theorem a51179 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51179 ⟨trivial, a51178, trivial⟩

theorem a51180 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1279.g51180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1279.g51181 ⟨a51180, trivial, trivial⟩

theorem a51182 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51182 ⟨trivial, a51181, trivial⟩

theorem a51183 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1279.g51183 ⟨trivial, trivial, trivial⟩

theorem a51184 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51184 ⟨trivial, a51183, trivial⟩

theorem a51185 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1279.g51185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51186 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1279.g51186 ⟨a51185, a51184, a51182, trivial⟩

theorem a51187 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51187 ⟨trivial, a51186, trivial⟩

theorem a51188 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1279.g51188 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51189 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1279.g51189 ⟨trivial, trivial, trivial⟩

theorem a51190 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1279.g51190 ⟨trivial, a51189, trivial, trivial⟩

theorem a51191 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1279.g51191 ⟨a51190, trivial⟩

theorem a51192 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51192 ⟨trivial, a51191, trivial⟩

theorem a51193 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1279.g51193 ⟨trivial, a51192, trivial, trivial⟩

theorem a51194 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1279.g51194 ⟨trivial, trivial, trivial, trivial⟩

theorem a51195 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1279.g51195 ⟨trivial, a51194, trivial, trivial, trivial⟩

theorem a51196 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51196 ⟨trivial, a51195, trivial⟩

theorem a51197 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1279.g51197 ⟨trivial, a51196, trivial, trivial, trivial⟩

theorem a51198 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1279.g51198 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51199 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1279.g51199 ⟨trivial, a51198, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
