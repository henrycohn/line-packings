module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0976
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0977
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0978
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0979
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0240
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0242
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0243

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a39040 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0976.g39040 ⟨a39039, trivial, trivial⟩

theorem a39041 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39041 ⟨trivial, a39040, trivial⟩

theorem a39042 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0976.g39042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39043 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0976.g39043 ⟨a39042, a39041, a39038, a39037, trivial⟩

theorem a39044 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39044 ⟨trivial, a39043, trivial⟩

theorem a39045 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0976.g39045 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39046 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0976.g39046 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39047 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39047 ⟨trivial, a39046, trivial⟩

theorem a39048 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0976.g39048 ⟨trivial, a39047, trivial, trivial, trivial, trivial, a39045, trivial⟩

theorem a39049 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0976.g39049 ⟨a39048, a39044, a39035, a39034, trivial⟩

theorem a39050 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39050 ⟨trivial, a39049, trivial⟩

theorem a39051 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0976.g39051 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39052 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0976.g39052 ⟨trivial, trivial, trivial, trivial⟩

theorem a39053 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0976.g39053 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39054 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0976.g39054 ⟨trivial, trivial, a39053, trivial⟩

theorem a39055 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0976.g39055 ⟨trivial, trivial, trivial, trivial⟩

theorem a39056 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39056 ⟨trivial, a39055, trivial⟩

theorem a39057 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0976.g39057 ⟨trivial, a39056, trivial, trivial, trivial, trivial⟩

theorem a39058 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0976.g39058 ⟨trivial, trivial, trivial, trivial⟩

theorem a39059 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0976.g39059 ⟨trivial, trivial, trivial, trivial, a39058, trivial⟩

theorem a39060 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39060 ⟨trivial, a39059, trivial⟩

theorem a39061 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0976.g39061 ⟨trivial, a39060, trivial, trivial, a39057, trivial⟩

theorem a39062 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39062 ⟨trivial, a39061, trivial⟩

theorem a39063 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0976.g39063 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39064 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 30 Block0976.g39064 ⟨a39063, a39062, a39054, a39052, trivial, trivial, trivial, trivial, a39051, trivial⟩

theorem a39065 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block0976.g39065 ⟨a39064, a39050, a39027, a39022, trivial, trivial, trivial, a39021, trivial⟩

theorem a39066 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0976.g39066 ⟨a39065, a39002, a38858, trivial, trivial, a38846, trivial⟩

theorem a39067 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0976.g39067 ⟨a39066, a38769, a38460, trivial⟩

theorem a39068 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0976.g39068 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39069 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0976.g39069 ⟨a39068, trivial, trivial⟩

theorem a39070 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0976.g39070 ⟨a39069, trivial⟩

theorem a39071 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0976.g39071 ⟨trivial, trivial, trivial, trivial⟩

theorem a39072 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0976.g39072 ⟨a39071, a39070, trivial⟩

theorem a39073 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0976.g39073 ⟨trivial, trivial, trivial, trivial⟩

theorem a39074 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39074 ⟨trivial, a39073, trivial⟩

theorem a39075 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0976.g39075 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39076 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0976.g39076 ⟨a39075, a39074, trivial, trivial, trivial, trivial⟩

theorem a39077 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0976.g39077 ⟨a39076, a39072, trivial⟩

theorem a39078 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0976.g39078 ⟨trivial, trivial, trivial⟩

theorem a39079 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0976.g39079 ⟨trivial, a39078, trivial⟩

theorem a39080 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0977.g39080 ⟨trivial, a39079, trivial⟩

theorem a39081 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0977.g39081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39082 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0977.g39082 ⟨a39081, a39080, trivial, trivial⟩

theorem a39083 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0977.g39083 ⟨a39082, trivial, trivial⟩

theorem a39084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0977.g39084 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39085 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0977.g39085 ⟨a39084, a39083, trivial⟩

theorem a39086 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0977.g39086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39087 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0977.g39087 ⟨a39086, trivial, trivial, trivial, trivial, trivial⟩

theorem a39088 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0977.g39088 ⟨a39087, a39085, trivial⟩

theorem a39089 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0977.g39089 ⟨trivial, a39088, trivial⟩

theorem a39090 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0977.g39090 ⟨trivial, trivial, trivial, trivial⟩

theorem a39091 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0977.g39091 ⟨trivial, trivial, trivial, trivial⟩

theorem a39092 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0977.g39092 ⟨trivial, trivial, trivial, trivial⟩

theorem a39093 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0977.g39093 ⟨trivial, a39092, trivial⟩

theorem a39094 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0977.g39094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39095 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0977.g39095 ⟨a39094, a39093, a39091, trivial⟩

theorem a39096 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0977.g39096 ⟨trivial, a39095, trivial⟩

theorem a39097 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0977.g39097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39098 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0977.g39098 ⟨a39097, a39096, trivial, trivial, trivial, a39090, trivial⟩

theorem a39099 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0977.g39099 ⟨a39098, a39089, a39077, trivial⟩

theorem a39100 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0977.g39100 ⟨trivial, trivial, trivial, trivial⟩

theorem a39101 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0977.g39101 ⟨a39100, trivial⟩

theorem a39102 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0977.g39102 ⟨a39101, a39099, trivial⟩

theorem a39103 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0977.g39103 ⟨a39102, a39067, trivial⟩

theorem a39104 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0977.g39104 ⟨trivial, trivial, trivial⟩

theorem a39105 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0977.g39105 ⟨a39104, trivial⟩

theorem a39106 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0977.g39106 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39107 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0977.g39107 ⟨trivial, a39106, trivial⟩

theorem a39108 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0977.g39108 ⟨trivial, a39107, trivial, trivial, trivial, trivial⟩

theorem a39109 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0977.g39109 ⟨trivial, a39108, trivial⟩

theorem a39110 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0977.g39110 ⟨a39109, trivial⟩

theorem a39111 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block0977.g39111 ⟨trivial, a39110, a39105, trivial, trivial, trivial⟩

theorem a39112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0977.g39112 ⟨a39111, trivial, trivial⟩

theorem a39113 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0977.g39113 ⟨a39112, trivial⟩

theorem a39114 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0977.g39114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39115 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0977.g39115 ⟨a39114, trivial, trivial⟩

theorem a39116 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0977.g39116 ⟨trivial, a39115, trivial⟩

theorem a39117 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0977.g39117 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39118 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0977.g39118 ⟨a39117, a39116, trivial, trivial⟩

theorem a39119 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0977.g39119 ⟨a39118, a39113, trivial⟩

theorem a39120 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0978.g39120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39121 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0978.g39121 ⟨a39120, trivial, trivial, trivial, trivial⟩

theorem a39122 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0978.g39122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39123 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0978.g39123 ⟨a39122, a39121, trivial⟩

theorem a39124 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0978.g39124 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39125 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39125 ⟨trivial, a39124, trivial⟩

theorem a39126 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39126 ⟨trivial, a39125, trivial⟩

theorem a39127 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0978.g39127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0978.g39128 ⟨a39127, a39126, trivial, trivial, trivial, trivial⟩

theorem a39129 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0978.g39129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0978.g39130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a39129, trivial⟩

theorem a39131 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0978.g39131 ⟨a39130, a39128, trivial⟩

theorem a39132 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39132 ⟨trivial, a39131, trivial⟩

theorem a39133 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39133 ⟨trivial, a39132, trivial⟩

theorem a39134 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0978.g39134 ⟨trivial, trivial, trivial, trivial⟩

theorem a39135 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0978.g39135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0978.g39136 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39137 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39137 ⟨trivial, a39136, trivial⟩

theorem a39138 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0978.g39138 ⟨trivial, a39137, a39135, trivial⟩

theorem a39139 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39139 ⟨trivial, a39138, trivial⟩

theorem a39140 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39140 ⟨trivial, a39139, trivial⟩

theorem a39141 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0978.g39141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39142 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39142 ⟨trivial, a39141, trivial⟩

theorem a39143 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39143 ⟨trivial, a39142, trivial⟩

theorem a39144 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0978.g39144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39145 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block0978.g39145 ⟨a39144, a39143, a39140, trivial, trivial, trivial, trivial, a39134, trivial⟩

theorem a39146 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0978.g39146 ⟨a39145, a39133, trivial, trivial, a39123, trivial⟩

theorem a39147 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0978.g39147 ⟨a39146, trivial, trivial⟩

theorem a39148 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0978.g39148 ⟨trivial, trivial, trivial⟩

theorem a39149 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39149 ⟨trivial, a39148, trivial⟩

theorem a39150 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0978.g39150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39151 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0978.g39151 ⟨a39150, a39149, trivial, trivial⟩

theorem a39152 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0978.g39152 ⟨trivial, trivial, trivial⟩

theorem a39153 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0978.g39153 ⟨trivial, trivial, trivial⟩

theorem a39154 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39154 ⟨trivial, a39153, trivial⟩

theorem a39155 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block0978.g39155 ⟨trivial, trivial, a39154, trivial, trivial, trivial, trivial, trivial⟩

theorem a39156 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0978.g39156 ⟨a39155, a39152, trivial, trivial, a39151, trivial⟩

theorem a39157 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0978.g39157 ⟨a39156, a39147, trivial⟩

theorem a39158 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0978.g39158 ⟨trivial, trivial, trivial⟩

theorem a39159 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0978.g39159 ⟨trivial, a39158, trivial⟩

theorem a39160 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0979.g39160 ⟨a39159, a39157, trivial⟩

theorem a39161 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0979.g39161 ⟨trivial, trivial, trivial, trivial⟩

theorem a39162 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0979.g39162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39163 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0979.g39163 ⟨a39162, a39161, trivial, trivial, trivial, trivial⟩

theorem a39164 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0979.g39164 ⟨a39163, trivial, trivial⟩

theorem a39165 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0979.g39165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39166 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0979.g39166 ⟨a39165, a39164, trivial⟩

theorem a39167 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0979.g39167 ⟨trivial, trivial, trivial, trivial⟩

theorem a39168 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0979.g39168 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39169 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0979.g39169 ⟨a39168, trivial, trivial⟩

theorem a39170 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0979.g39170 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39171 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0979.g39171 ⟨a39170, trivial, trivial⟩

theorem a39172 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0979.g39172 ⟨trivial, a39171, trivial⟩

theorem a39173 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0979.g39173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39174 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0979.g39174 ⟨a39173, a39172, a39169, trivial⟩

theorem a39175 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0979.g39175 ⟨trivial, a39174, trivial⟩

theorem a39176 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0979.g39176 ⟨trivial, trivial, trivial⟩

theorem a39177 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0979.g39177 ⟨trivial, a39176, trivial⟩

theorem a39178 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0979.g39178 ⟨trivial, a39177, trivial, trivial⟩

theorem a39179 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0979.g39179 ⟨trivial, trivial, trivial, a39178, trivial⟩

theorem a39180 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0979.g39180 ⟨trivial, a39179, trivial⟩

theorem a39181 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0979.g39181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39182 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block0979.g39182 ⟨a39181, a39180, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39183 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0979.g39183 ⟨a39182, a39175, a39167, trivial, trivial, a39166, trivial⟩

theorem a39184 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0979.g39184 ⟨a39183, a39160, a39119, trivial⟩

theorem a39185 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0979.g39185 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39186 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0979.g39186 ⟨a39185, trivial, trivial⟩

theorem a39187 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0979.g39187 ⟨a39186, trivial, trivial⟩

theorem a39188 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0979.g39188 ⟨trivial, a39187, trivial⟩

theorem a39189 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0979.g39189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39190 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0979.g39190 ⟨a39189, trivial, trivial, trivial, trivial, trivial⟩

theorem a39191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0979.g39191 ⟨a39190, a39188, trivial⟩

theorem a39192 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0979.g39192 ⟨trivial, trivial, a39191, trivial⟩

theorem a39193 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0979.g39193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39194 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0979.g39194 ⟨a39193, trivial, trivial⟩

theorem a39195 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0979.g39195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a39196 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0979.g39196 ⟨a39195, trivial, trivial, trivial⟩

theorem a39197 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0979.g39197 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a39198 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0979.g39198 ⟨trivial, a39197, trivial⟩

theorem a39199 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0979.g39199 ⟨trivial, a39198, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
