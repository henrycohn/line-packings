module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1676
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1677
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1678
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1679
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0418

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a67040 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1676.g67040 ⟨trivial, trivial, trivial⟩

theorem a67041 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67041 ⟨trivial, a67040, trivial⟩

theorem a67042 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1676.g67042 ⟨trivial, a67041, trivial, trivial, trivial⟩

theorem a67043 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1676.g67043 ⟨trivial, trivial, a67042, trivial⟩

theorem a67044 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67044 ⟨trivial, a67043, trivial⟩

theorem a67045 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1676.g67045 ⟨trivial, a67044, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67046 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1676.g67046 ⟨a67045, a67039, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67047 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1676.g67047 ⟨a67046, a67031, trivial, trivial, a67029, trivial⟩

theorem a67048 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1676.g67048 ⟨a67047, trivial, trivial⟩

theorem a67049 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1676.g67049 ⟨trivial, trivial, trivial⟩

theorem a67050 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67050 ⟨trivial, a67049, trivial⟩

theorem a67051 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1676.g67051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67052 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1676.g67052 ⟨a67051, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67053 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1676.g67053 ⟨a67052, a67050, trivial, trivial⟩

theorem a67054 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1676.g67054 ⟨trivial, trivial, trivial, trivial⟩

theorem a67055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1676.g67055 ⟨trivial, trivial, trivial⟩

theorem a67056 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67056 ⟨trivial, a67055, trivial⟩

theorem a67057 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1676.g67057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67058 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1676.g67058 ⟨a67057, a67056, trivial, trivial⟩

theorem a67059 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67059 ⟨trivial, a67058, trivial⟩

theorem a67060 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67060 ⟨trivial, a67059, trivial⟩

theorem a67061 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1676.g67061 ⟨trivial, trivial, trivial, trivial⟩

theorem a67062 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67062 ⟨trivial, a67061, trivial⟩

theorem a67063 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block1676.g67063 ⟨trivial, a67062, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67064 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1676.g67064 ⟨a67063, a67060, trivial, trivial, trivial, a67054, trivial⟩

theorem a67065 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1676.g67065 ⟨a67064, trivial, trivial⟩

theorem a67066 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67066 ⟨trivial, a67065, trivial⟩

theorem a67067 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1676.g67067 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67068 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1676.g67068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67069 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1676.g67069 ⟨a67068, trivial, trivial, trivial⟩

theorem a67070 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67070 ⟨trivial, a67069, trivial⟩

theorem a67071 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1676.g67071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67072 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1676.g67072 ⟨a67071, a67070, trivial, trivial, trivial, trivial, trivial, a67067, trivial⟩

theorem a67073 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1676.g67073 ⟨a67072, a67066, trivial, trivial, a67053, trivial⟩

theorem a67074 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1676.g67074 ⟨a67073, a67048, trivial⟩

theorem a67075 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1676.g67075 ⟨trivial, trivial, trivial⟩

theorem a67076 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1676.g67076 ⟨trivial, trivial, trivial⟩

theorem a67077 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67077 ⟨trivial, a67076, trivial⟩

theorem a67078 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1676.g67078 ⟨trivial, trivial, trivial, trivial⟩

theorem a67079 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1676.g67079 ⟨trivial, a67078, trivial⟩

theorem a67080 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1677.g67080 ⟨trivial, a67079, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block1677.g67081 ⟨a67080, a67077, a67075, trivial, trivial, trivial, trivial⟩

theorem a67082 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1677.g67082 ⟨a67081, trivial, trivial⟩

theorem a67083 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1677.g67083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67084 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1677.g67084 ⟨a67083, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1677.g67085 ⟨a67084, trivial, trivial⟩

theorem a67086 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1677.g67086 ⟨trivial, a67085, trivial⟩

theorem a67087 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1677.g67087 ⟨trivial, trivial, trivial, trivial⟩

theorem a67088 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1677.g67088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67089 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1677.g67089 ⟨a67088, trivial, trivial, trivial⟩

theorem a67090 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1677.g67090 ⟨trivial, a67089, trivial⟩

theorem a67091 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1677.g67091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67092 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1677.g67092 ⟨a67091, a67090, trivial, trivial, trivial, a67087, trivial⟩

theorem a67093 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1677.g67093 ⟨a67092, a67086, a67082, trivial⟩

theorem a67094 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1677.g67094 ⟨trivial, trivial, trivial, trivial⟩

theorem a67095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1677.g67095 ⟨trivial, a67094, trivial⟩

theorem a67096 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1677.g67096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1677.g67097 ⟨a67096, trivial, trivial, trivial, a67095, trivial⟩

theorem a67098 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1677.g67098 ⟨a67097, trivial, trivial⟩

theorem a67099 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1677.g67099 ⟨trivial, trivial, trivial, trivial⟩

theorem a67100 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1677.g67100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67101 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1677.g67101 ⟨a67100, trivial, trivial, trivial, a67099, trivial⟩

theorem a67102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1677.g67102 ⟨a67101, a67098, trivial⟩

theorem a67103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1677.g67103 ⟨trivial, a67102, trivial⟩

theorem a67104 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1677.g67104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67105 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1677.g67105 ⟨a67104, trivial, trivial⟩

theorem a67106 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1677.g67106 ⟨trivial, trivial, a67105, trivial⟩

theorem a67107 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1677.g67107 ⟨trivial, a67106, trivial⟩

theorem a67108 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1677.g67108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67109 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 31 Block1677.g67109 ⟨a67108, a67107, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67110 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1677.g67110 ⟨a67109, a67103, trivial, trivial⟩

theorem a67111 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1677.g67111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67112 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1677.g67112 ⟨trivial, trivial, trivial, trivial⟩

theorem a67113 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1677.g67113 ⟨trivial, a67112, trivial⟩

theorem a67114 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1677.g67114 ⟨trivial, a67113, trivial, trivial, trivial⟩

theorem a67115 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1677.g67115 ⟨trivial, a67114, trivial⟩

theorem a67116 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1677.g67116 ⟨trivial, a67115, trivial, trivial, a67111, trivial⟩

theorem a67117 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1677.g67117 ⟨a67116, a67110, trivial⟩

theorem a67118 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1677.g67118 ⟨trivial, a67117, trivial⟩

theorem a67119 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1677.g67119 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67120 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1678.g67120 ⟨a67119, trivial, trivial⟩

theorem a67121 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67121 ⟨trivial, a67120, trivial⟩

theorem a67122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67122 ⟨trivial, a67121, trivial⟩

theorem a67123 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1678.g67123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67124 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1678.g67124 ⟨a67123, a67122, trivial, trivial⟩

theorem a67125 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1678.g67125 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67126 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1678.g67126 ⟨a67125, trivial, trivial⟩

theorem a67127 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67127 ⟨trivial, a67126, trivial⟩

theorem a67128 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67128 ⟨trivial, a67127, trivial⟩

theorem a67129 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1678.g67129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67130 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1678.g67130 ⟨a67129, a67128, trivial, trivial⟩

theorem a67131 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67131 ⟨trivial, a67130, trivial⟩

theorem a67132 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1678.g67132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67133 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1678.g67133 ⟨a67132, a67131, trivial, a67124, trivial⟩

theorem a67134 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1678.g67134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67135 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1678.g67135 ⟨a67134, trivial, trivial, trivial⟩

theorem a67136 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1678.g67136 ⟨trivial, trivial, trivial, trivial⟩

theorem a67137 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1678.g67137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67138 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1678.g67138 ⟨a67137, a67136, a67135, trivial⟩

theorem a67139 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67139 ⟨trivial, a67138, trivial⟩

theorem a67140 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1678.g67140 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67141 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67141 ⟨trivial, a67140, trivial⟩

theorem a67142 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1678.g67142 ⟨trivial, a67141, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67143 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1678.g67143 ⟨a67142, a67139, trivial, trivial, trivial, trivial⟩

theorem a67144 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1678.g67144 ⟨trivial, trivial, trivial⟩

theorem a67145 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1678.g67145 ⟨trivial, trivial, trivial, trivial⟩

theorem a67146 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1678.g67146 ⟨trivial, trivial, a67145, trivial⟩

theorem a67147 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1678.g67147 ⟨trivial, trivial, trivial, trivial⟩

theorem a67148 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1678.g67148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67149 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1678.g67149 ⟨a67148, trivial, a67147, trivial⟩

theorem a67150 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67150 ⟨trivial, a67149, trivial⟩

theorem a67151 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1678.g67151 ⟨trivial, a67150, a67146, trivial⟩

theorem a67152 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1678.g67152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67153 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1678.g67153 ⟨a67152, trivial, trivial, trivial⟩

theorem a67154 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1678.g67154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67155 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1678.g67155 ⟨a67154, trivial, a67153, trivial⟩

theorem a67156 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1678.g67156 ⟨trivial, a67155, trivial⟩

theorem a67157 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1678.g67157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67158 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1678.g67158 ⟨trivial, trivial, trivial, trivial⟩

theorem a67159 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block1678.g67159 ⟨trivial, trivial, a67158, trivial, trivial, trivial, trivial, a67157, trivial⟩

theorem a67160 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block1679.g67160 ⟨a67159, a67156, a67151, a67144, trivial, trivial⟩

theorem a67161 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67161 ⟨trivial, a67160, trivial⟩

theorem a67162 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1679.g67162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67163 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1679.g67163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67164 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67164 ⟨trivial, a67163, trivial⟩

theorem a67165 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1679.g67165 ⟨trivial, a67164, trivial, trivial, trivial, trivial, a67162, trivial⟩

theorem a67166 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1679.g67166 ⟨a67165, a67161, trivial, a67143, trivial⟩

theorem a67167 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1679.g67167 ⟨a67166, trivial⟩

theorem a67168 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1679.g67168 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67169 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1679.g67169 ⟨a67168, trivial⟩

theorem a67170 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1679.g67170 ⟨a67169, a67167, trivial⟩

theorem a67171 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1679.g67171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1679.g67172 ⟨a67171, trivial, trivial⟩

theorem a67173 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1679.g67173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67174 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1679.g67174 ⟨a67173, a67172, trivial⟩

theorem a67175 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67175 ⟨trivial, a67174, trivial⟩

theorem a67176 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1679.g67176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67177 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1679.g67177 ⟨a67176, a67175, trivial, trivial, trivial⟩

theorem a67178 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1679.g67178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67179 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1679.g67179 ⟨a67178, trivial, trivial⟩

theorem a67180 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67180 ⟨trivial, a67179, trivial⟩

theorem a67181 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67181 ⟨trivial, a67180, trivial⟩

theorem a67182 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67182 ⟨trivial, a67181, trivial⟩

theorem a67183 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1679.g67183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67184 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1679.g67184 ⟨a67183, trivial, trivial⟩

theorem a67185 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1679.g67185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67186 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1679.g67186 ⟨a67185, a67184, trivial⟩

theorem a67187 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67187 ⟨trivial, a67186, trivial⟩

theorem a67188 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1679.g67188 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67189 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1679.g67189 ⟨a67188, a67187, a67182, trivial, trivial⟩

theorem a67190 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67190 ⟨trivial, a67189, trivial⟩

theorem a67191 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1679.g67191 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67192 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1679.g67192 ⟨a67191, a67190, a67177, trivial⟩

theorem a67193 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67193 ⟨trivial, a67192, trivial⟩

theorem a67194 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1679.g67194 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67195 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67195 ⟨trivial, a67194, trivial⟩

theorem a67196 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1679.g67196 ⟨trivial, a67195, trivial, trivial, trivial, trivial⟩

theorem a67197 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1679.g67197 ⟨trivial, trivial, trivial, trivial⟩

theorem a67198 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1679.g67198 ⟨trivial, a67197, trivial⟩

theorem a67199 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1679.g67199 ⟨trivial, a67198, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
