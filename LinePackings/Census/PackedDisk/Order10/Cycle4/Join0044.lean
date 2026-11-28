module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0176
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0177
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0178
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0179
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0043

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a7040 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0176.g7040 ⟨a7039, a7038, trivial⟩

theorem a7041 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7041 ⟨trivial, a7040, trivial⟩

theorem a7042 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7042 ⟨trivial, a7041, trivial⟩

theorem a7043 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0176.g7043 ⟨trivial, trivial, trivial, trivial⟩

theorem a7044 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0176.g7044 ⟨trivial, trivial, trivial, trivial, a7043, trivial⟩

theorem a7045 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7045 ⟨trivial, a7044, trivial⟩

theorem a7046 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0176.g7046 ⟨trivial, trivial, trivial⟩

theorem a7047 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7047 ⟨trivial, a7046, trivial⟩

theorem a7048 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0176.g7048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7049 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0176.g7049 ⟨a7048, a7047, trivial, trivial, a7045, trivial⟩

theorem a7050 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0176.g7050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7051 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0176.g7051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7050, trivial⟩

theorem a7052 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0176.g7052 ⟨a7051, trivial, a7049, trivial⟩

theorem a7053 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0176.g7053 ⟨trivial, trivial, trivial, trivial⟩

theorem a7054 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7054 ⟨trivial, a7053, trivial⟩

theorem a7055 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7055 ⟨trivial, a7054, trivial⟩

theorem a7056 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0176.g7056 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7057 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7057 ⟨trivial, a7056, trivial⟩

theorem a7058 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7058 ⟨trivial, a7057, trivial⟩

theorem a7059 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0176.g7059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7060 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0176.g7060 ⟨trivial, trivial, trivial, a7059, trivial⟩

theorem a7061 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0176.g7061 ⟨trivial, trivial, trivial, trivial⟩

theorem a7062 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7062 ⟨trivial, a7061, trivial⟩

theorem a7063 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0176.g7063 ⟨trivial, a7062, trivial, trivial, trivial, trivial, a7060, trivial⟩

theorem a7064 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0176.g7064 ⟨a7063, a7058, a7055, trivial, trivial, trivial, a7052, trivial⟩

theorem a7065 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0176.g7065 ⟨a7064, a7042, a7037, trivial, trivial⟩

theorem a7066 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0176.g7066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7067 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7067 ⟨trivial, a7066, trivial⟩

theorem a7068 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0176.g7068 ⟨a7067, a7065, trivial⟩

theorem a7069 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0176.g7069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7070 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0176.g7070 ⟨a7069, trivial, trivial, trivial⟩

theorem a7071 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0176.g7071 ⟨trivial, trivial, trivial⟩

theorem a7072 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0176.g7072 ⟨trivial, trivial, trivial, trivial, a7071, trivial⟩

theorem a7073 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0176.g7073 ⟨a7072, trivial⟩

theorem a7074 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0176.g7074 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7075 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0176.g7075 ⟨a7074, trivial⟩

theorem a7076 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0176.g7076 ⟨trivial, a7075, trivial⟩

theorem a7077 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0176.g7077 ⟨trivial, a7076, trivial, trivial, trivial, trivial, a7073, trivial⟩

theorem a7078 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block0176.g7078 ⟨a7077, trivial, a7070, trivial, trivial⟩

theorem a7079 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0176.g7079 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7080 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0177.g7080 ⟨trivial, trivial, trivial⟩

theorem a7081 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0177.g7081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7082 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0177.g7082 ⟨a7081, trivial, trivial, trivial, a7080, trivial⟩

theorem a7083 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0177.g7083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7084 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0177.g7084 ⟨a7083, a7082, trivial⟩

theorem a7085 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7085 ⟨trivial, a7084, trivial⟩

theorem a7086 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0177.g7086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7087 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0177.g7087 ⟨trivial, trivial, a7086, trivial⟩

theorem a7088 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0177.g7088 ⟨trivial, trivial, trivial, trivial⟩

theorem a7089 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7089 ⟨trivial, a7088, trivial⟩

theorem a7090 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0177.g7090 ⟨trivial, a7089, trivial, trivial, trivial, trivial, trivial, a7087, trivial⟩

theorem a7091 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 5 Block0177.g7091 ⟨a7090, a7085, trivial, a7079, trivial, trivial⟩

theorem a7092 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7092 ⟨trivial, a7091, trivial⟩

theorem a7093 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0177.g7093 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7094 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0177.g7094 ⟨trivial, trivial, trivial, trivial⟩

theorem a7095 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7095 ⟨trivial, a7094, trivial⟩

theorem a7096 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0177.g7096 ⟨trivial, a7095, trivial, trivial, trivial, trivial, trivial⟩

theorem a7097 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7097 ⟨trivial, a7096, trivial⟩

theorem a7098 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0177.g7098 ⟨trivial, a7097, trivial, trivial, trivial, a7093, trivial⟩

theorem a7099 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0177.g7099 ⟨a7098, a7092, trivial, trivial, trivial, a7078, trivial⟩

theorem a7100 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0177.g7100 ⟨a7099, a7068, trivial, trivial⟩

theorem a7101 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0177.g7101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7102 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7102 ⟨trivial, a7101, trivial⟩

theorem a7103 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0177.g7103 ⟨trivial, a7102, trivial, trivial⟩

theorem a7104 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0177.g7104 ⟨trivial, trivial, trivial, trivial⟩

theorem a7105 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0177.g7105 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7106 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0177.g7106 ⟨a7105, trivial⟩

theorem a7107 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0177.g7107 ⟨trivial, trivial, trivial, trivial, trivial, a7106, trivial⟩

theorem a7108 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 5 Block0177.g7108 ⟨a7107, trivial, a7104, trivial, trivial⟩

theorem a7109 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7109 ⟨trivial, a7108, trivial⟩

theorem a7110 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0177.g7110 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7111 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7111 ⟨trivial, a7110, trivial⟩

theorem a7112 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0177.g7112 ⟨trivial, a7111, trivial, trivial, trivial, trivial, trivial⟩

theorem a7113 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0177.g7113 ⟨a7112, a7109, a7103, trivial, trivial⟩

theorem a7114 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0177.g7114 ⟨trivial, trivial, trivial, trivial⟩

theorem a7115 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0177.g7115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7114, trivial⟩

theorem a7116 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0177.g7116 ⟨a7115, trivial, trivial, trivial, trivial, trivial⟩

theorem a7117 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7117 ⟨trivial, a7116, trivial⟩

theorem a7118 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0177.g7118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7119 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0177.g7119 ⟨trivial, a7118, trivial⟩

theorem a7120 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0178.g7120 ⟨trivial, a7119, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7121 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0178.g7121 ⟨a7120, a7117, trivial, trivial, trivial⟩

theorem a7122 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0178.g7122 ⟨trivial, a7121, trivial⟩

theorem a7123 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0178.g7123 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7124 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0178.g7124 ⟨trivial, a7123, trivial⟩

theorem a7125 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0178.g7125 ⟨trivial, a7124, trivial, trivial, trivial, trivial⟩

theorem a7126 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0178.g7126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7127 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0178.g7127 ⟨trivial, a7126, trivial⟩

theorem a7128 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0178.g7128 ⟨trivial, a7127, trivial, trivial, trivial, trivial⟩

theorem a7129 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0178.g7129 ⟨trivial, a7128, trivial⟩

theorem a7130 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0178.g7130 ⟨trivial, a7129, trivial, trivial, trivial, trivial, a7125, trivial⟩

theorem a7131 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0178.g7131 ⟨a7130, a7122, trivial, trivial, a7113, trivial⟩

theorem a7132 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0178.g7132 ⟨a7131, a7100, trivial⟩

theorem a7133 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0178.g7133 ⟨trivial, trivial, trivial⟩

theorem a7134 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0178.g7134 ⟨trivial, trivial, trivial⟩

theorem a7135 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0178.g7135 ⟨trivial, trivial, trivial⟩

theorem a7136 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0178.g7136 ⟨trivial, a7135, trivial, trivial⟩

theorem a7137 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0178.g7137 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7138 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0178.g7138 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7139 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 12 Block0178.g7139 ⟨trivial, trivial, a7138, a7137, trivial⟩

theorem a7140 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0178.g7140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7141 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0178.g7141 ⟨a7140, trivial, a7139, trivial⟩

theorem a7142 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0178.g7142 ⟨trivial, trivial, trivial, trivial⟩

theorem a7143 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0178.g7143 ⟨trivial, trivial, trivial⟩

theorem a7144 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0178.g7144 ⟨trivial, a7143, trivial⟩

theorem a7145 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0178.g7145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7146 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0178.g7146 ⟨trivial, trivial, trivial, a7145, trivial⟩

theorem a7147 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0178.g7147 ⟨trivial, trivial, trivial, trivial, trivial, a7146, trivial⟩

theorem a7148 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0178.g7148 ⟨a7147, a7144, a7142, trivial, trivial, a7141, trivial⟩

theorem a7149 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0178.g7149 ⟨a7148, a7136, a7134, trivial, trivial⟩

theorem a7150 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0178.g7150 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7151 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0178.g7151 ⟨trivial, a7150, trivial⟩

theorem a7152 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0178.g7152 ⟨a7151, a7149, trivial⟩

theorem a7153 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0178.g7153 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7154 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0178.g7154 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7155 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0178.g7155 ⟨a7154, trivial⟩

theorem a7156 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0178.g7156 ⟨trivial, trivial, trivial, trivial, trivial, a7155, trivial⟩

theorem a7157 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0178.g7157 ⟨a7156, a7153, trivial, trivial, trivial⟩

theorem a7158 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0178.g7158 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7159 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0178.g7159 ⟨trivial, a7158, trivial⟩

theorem a7160 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0179.g7160 ⟨trivial, a7159, trivial⟩

theorem a7161 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0179.g7161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7162 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0179.g7162 ⟨trivial, trivial, a7161, trivial⟩

theorem a7163 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0179.g7163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7162, trivial⟩

theorem a7164 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0179.g7164 ⟨a7163, a7160, trivial, trivial, trivial, trivial⟩

theorem a7165 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0179.g7165 ⟨trivial, a7164, trivial⟩

theorem a7166 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0179.g7166 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7167 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0179.g7167 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7168 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0179.g7168 ⟨trivial, a7167, trivial⟩

theorem a7169 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0179.g7169 ⟨trivial, a7168, trivial, trivial, trivial, a7166, trivial⟩

theorem a7170 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0179.g7170 ⟨a7169, a7165, trivial, trivial, trivial, a7157, trivial⟩

theorem a7171 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0179.g7171 ⟨a7170, a7152, a7133, trivial, trivial⟩

theorem a7172 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0179.g7172 ⟨trivial, trivial, trivial, trivial⟩

theorem a7173 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0179.g7173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7174 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0179.g7174 ⟨a7173, trivial, trivial, trivial, a7172, trivial⟩

theorem a7175 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0179.g7175 ⟨a7174, trivial, trivial, trivial, trivial⟩

theorem a7176 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0179.g7176 ⟨trivial, a7175, trivial⟩

theorem a7177 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0179.g7177 ⟨trivial, trivial, trivial, trivial⟩

theorem a7178 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0179.g7178 ⟨a7177, a7176, trivial⟩

theorem a7179 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0179.g7179 ⟨trivial, trivial, trivial⟩

theorem a7180 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0179.g7180 ⟨trivial, a7179, trivial, trivial⟩

theorem a7181 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0179.g7181 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7182 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0179.g7182 ⟨trivial, trivial, trivial, a7181, trivial⟩

theorem a7183 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0179.g7183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7184 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0179.g7184 ⟨a7183, trivial, a7182, trivial⟩

theorem a7185 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0179.g7185 ⟨trivial, trivial, trivial, trivial⟩

theorem a7186 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0179.g7186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7187 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0179.g7187 ⟨trivial, trivial, trivial, a7186, trivial⟩

theorem a7188 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0179.g7188 ⟨trivial, trivial, trivial, trivial, trivial, a7187, trivial⟩

theorem a7189 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block0179.g7189 ⟨a7188, trivial, a7185, trivial, trivial, a7184, trivial⟩

theorem a7190 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0179.g7190 ⟨a7189, a7180, trivial, trivial, trivial⟩

theorem a7191 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0179.g7191 ⟨trivial, trivial, trivial⟩

theorem a7192 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0179.g7192 ⟨a7191, a7190, trivial⟩

theorem a7193 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0179.g7193 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7194 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0179.g7194 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7195 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0179.g7195 ⟨trivial, trivial, a7194, trivial⟩

theorem a7196 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0179.g7196 ⟨trivial, trivial, trivial, trivial⟩

theorem a7197 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0179.g7197 ⟨trivial, a7196, trivial⟩

theorem a7198 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0179.g7198 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7199 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0179.g7199 ⟨a7198, a7197, trivial, trivial, trivial, trivial, a7195, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
