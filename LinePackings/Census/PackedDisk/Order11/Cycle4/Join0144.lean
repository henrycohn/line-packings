module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0576
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0577
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0578
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0579
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0141
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0143

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a23040 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0576.g23040 ⟨a23039, a23024, trivial⟩

theorem a23041 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0576.g23041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23042 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0576.g23042 ⟨a23041, trivial, trivial, trivial⟩

theorem a23043 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0576.g23043 ⟨a23042, trivial, trivial⟩

theorem a23044 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0576.g23044 ⟨trivial, trivial, trivial, trivial⟩

theorem a23045 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0576.g23045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23046 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0576.g23046 ⟨trivial, a23045, trivial⟩

theorem a23047 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0576.g23047 ⟨trivial, a23046, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23048 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0576.g23048 ⟨a23047, a23044, trivial, trivial⟩

theorem a23049 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0576.g23049 ⟨a23048, a23043, trivial⟩

theorem a23050 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0576.g23050 ⟨trivial, trivial, trivial, trivial⟩

theorem a23051 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0576.g23051 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23052 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0576.g23052 ⟨a23051, a23050, trivial⟩

theorem a23053 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0576.g23053 ⟨trivial, trivial, trivial, trivial⟩

theorem a23054 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0576.g23054 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23055 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0576.g23055 ⟨a23054, a23053, trivial⟩

theorem a23056 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0576.g23056 ⟨trivial, a23055, trivial⟩

theorem a23057 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0576.g23057 ⟨trivial, trivial, trivial, trivial⟩

theorem a23058 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0576.g23058 ⟨trivial, a23057, trivial⟩

theorem a23059 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0576.g23059 ⟨trivial, a23058, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23060 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0576.g23060 ⟨a23059, a23056, trivial, a23052, trivial⟩

theorem a23061 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0576.g23061 ⟨a23060, a23049, trivial⟩

theorem a23062 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0576.g23062 ⟨trivial, a23061, trivial⟩

theorem a23063 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0576.g23063 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23064 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0576.g23064 ⟨a23063, trivial, trivial⟩

theorem a23065 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0576.g23065 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23066 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0576.g23066 ⟨a23065, a23064, trivial⟩

theorem a23067 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0576.g23067 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23068 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0576.g23068 ⟨a23067, trivial, trivial⟩

theorem a23069 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0576.g23069 ⟨trivial, trivial, trivial, trivial⟩

theorem a23070 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0576.g23070 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23071 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0576.g23071 ⟨a23070, a23069, trivial⟩

theorem a23072 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0576.g23072 ⟨trivial, a23071, trivial⟩

theorem a23073 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0576.g23073 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23074 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0576.g23074 ⟨a23073, a23072, a23068, trivial⟩

theorem a23075 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0576.g23075 ⟨trivial, a23074, trivial⟩

theorem a23076 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0576.g23076 ⟨trivial, trivial, trivial, trivial⟩

theorem a23077 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0576.g23077 ⟨trivial, trivial, trivial⟩

theorem a23078 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0576.g23078 ⟨trivial, a23077, trivial⟩

theorem a23079 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0576.g23079 ⟨trivial, a23078, trivial, trivial, trivial⟩

theorem a23080 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23080 ⟨trivial, a23079, trivial⟩

theorem a23081 : GoodAt (mkPar 11 4) tab11 [7, 4, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0577.g23081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23082 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0577.g23082 ⟨a23081, a23080, trivial, trivial, trivial, trivial, trivial, a23076, trivial⟩

theorem a23083 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0577.g23083 ⟨a23082, a23075, trivial, trivial, a23066, trivial⟩

theorem a23084 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0577.g23084 ⟨a23083, a23062, a23040, trivial⟩

theorem a23085 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0577.g23085 ⟨trivial, trivial, trivial, trivial⟩

theorem a23086 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23086 ⟨trivial, a23085, trivial⟩

theorem a23087 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0577.g23087 ⟨a23086, a23084, trivial⟩

theorem a23088 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0577.g23088 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23089 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0577.g23089 ⟨a23088, trivial, trivial⟩

theorem a23090 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0577.g23090 ⟨trivial, trivial, trivial⟩

theorem a23091 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23091 ⟨trivial, a23090, trivial⟩

theorem a23092 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0577.g23092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23093 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0577.g23093 ⟨a23092, a23091, trivial⟩

theorem a23094 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23094 ⟨trivial, a23093, trivial⟩

theorem a23095 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0577.g23095 ⟨trivial, trivial, trivial, trivial⟩

theorem a23096 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23096 ⟨trivial, a23095, trivial⟩

theorem a23097 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0577.g23097 ⟨trivial, a23096, trivial, trivial, trivial, trivial, trivial⟩

theorem a23098 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0577.g23098 ⟨a23097, a23094, a23089, trivial⟩

theorem a23099 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0577.g23099 ⟨trivial, trivial, trivial, trivial⟩

theorem a23100 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0577.g23100 ⟨trivial, trivial, a23099, trivial⟩

theorem a23101 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0577.g23101 ⟨trivial, trivial, trivial⟩

theorem a23102 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0577.g23102 ⟨trivial, trivial, a23101, trivial⟩

theorem a23103 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23103 ⟨trivial, a23102, trivial⟩

theorem a23104 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0577.g23104 ⟨trivial, a23103, a23100, trivial⟩

theorem a23105 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0577.g23105 ⟨trivial, trivial, trivial⟩

theorem a23106 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0577.g23106 ⟨trivial, trivial, trivial⟩

theorem a23107 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23107 ⟨trivial, a23106, trivial⟩

theorem a23108 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0577.g23108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23109 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0577.g23109 ⟨a23108, a23107, a23105, trivial⟩

theorem a23110 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0577.g23110 ⟨trivial, trivial, a23109, trivial⟩

theorem a23111 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0577.g23111 ⟨trivial, trivial, trivial, trivial⟩

theorem a23112 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23112 ⟨trivial, a23111, trivial⟩

theorem a23113 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0577.g23113 ⟨trivial, a23112, trivial, trivial, trivial⟩

theorem a23114 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0577.g23114 ⟨a23113, trivial⟩

theorem a23115 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0577.g23115 ⟨trivial, trivial, trivial, trivial⟩

theorem a23116 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23116 ⟨trivial, a23115, trivial⟩

theorem a23117 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0577.g23117 ⟨trivial, a23116, trivial, trivial⟩

theorem a23118 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0577.g23118 ⟨trivial, a23117, trivial⟩

theorem a23119 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0577.g23119 ⟨trivial, a23118, trivial, trivial, trivial⟩

theorem a23120 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0578.g23120 ⟨a23119, a23114, trivial⟩

theorem a23121 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0578.g23121 ⟨trivial, trivial, trivial, trivial⟩

theorem a23122 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0578.g23122 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23123 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0578.g23123 ⟨a23122, trivial, trivial⟩

theorem a23124 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0578.g23124 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23125 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0578.g23125 ⟨a23124, a23123, trivial⟩

theorem a23126 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0578.g23126 ⟨trivial, trivial, trivial⟩

theorem a23127 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0578.g23127 ⟨trivial, trivial, trivial, trivial⟩

theorem a23128 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0578.g23128 ⟨trivial, trivial, trivial, trivial⟩

theorem a23129 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23129 ⟨trivial, a23128, trivial⟩

theorem a23130 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 18 Block0578.g23130 ⟨trivial, a23129, a23127, trivial, a23126, trivial⟩

theorem a23131 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0578.g23131 ⟨a23130, a23125, trivial⟩

theorem a23132 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23132 ⟨trivial, a23131, trivial⟩

theorem a23133 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0578.g23133 ⟨trivial, trivial, trivial⟩

theorem a23134 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0578.g23134 ⟨trivial, trivial, trivial⟩

theorem a23135 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23135 ⟨trivial, a23134, trivial⟩

theorem a23136 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0578.g23136 ⟨trivial, a23135, trivial, trivial⟩

theorem a23137 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23137 ⟨trivial, a23136, trivial⟩

theorem a23138 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0578.g23138 ⟨trivial, a23137, trivial, trivial, trivial, a23133, trivial⟩

theorem a23139 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0578.g23139 ⟨a23138, a23132, a23121, a23120, trivial⟩

theorem a23140 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23140 ⟨trivial, a23139, trivial⟩

theorem a23141 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0578.g23141 ⟨trivial, trivial, trivial, trivial⟩

theorem a23142 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23142 ⟨trivial, a23141, trivial⟩

theorem a23143 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0578.g23143 ⟨trivial, a23142, trivial, trivial, trivial⟩

theorem a23144 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0578.g23144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23145 : GoodAt (mkPar 11 4) tab11 [0, 4, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0578.g23145 ⟨trivial, trivial, a23144, trivial⟩

theorem a23146 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0578.g23146 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23147 : GoodAt (mkPar 11 4) tab11 [1, 4, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23147 ⟨trivial, a23146, trivial⟩

theorem a23148 : GoodAt (mkPar 11 4) tab11 [4, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0578.g23148 ⟨trivial, a23147, a23145, trivial⟩

theorem a23149 : GoodAt (mkPar 11 4) tab11 [0, 5, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0578.g23149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23150 : GoodAt (mkPar 11 4) tab11 [5, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0578.g23150 ⟨trivial, trivial, a23149, trivial⟩

theorem a23151 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0578.g23151 ⟨trivial, trivial, trivial, trivial⟩

theorem a23152 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0578.g23152 ⟨trivial, trivial, trivial, trivial⟩

theorem a23153 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0578.g23153 ⟨trivial, trivial, trivial, trivial⟩

theorem a23154 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23154 ⟨trivial, a23153, trivial⟩

theorem a23155 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0578.g23155 ⟨trivial, a23154, trivial, trivial⟩

theorem a23156 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0578.g23156 ⟨trivial, a23155, a23152, trivial⟩

theorem a23157 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23157 ⟨trivial, a23156, trivial⟩

theorem a23158 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0578.g23158 ⟨trivial, a23157, trivial, trivial, a23151, trivial⟩

theorem a23159 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0578.g23159 ⟨trivial, a23158, trivial⟩

theorem a23160 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0579.g23160 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23161 : GoodAt (mkPar 11 4) tab11 [6, 7, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0579.g23161 ⟨a23160, trivial⟩

theorem a23162 : GoodAt (mkPar 11 4) tab11 [7, 7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 63 Block0579.g23162 ⟨a23161, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23163 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0579.g23163 ⟨a23162, a23159, a23150, a23148, trivial, trivial, trivial, a23143, trivial⟩

theorem a23164 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0579.g23164 ⟨a23163, a23140, a23110, a23104, trivial, trivial, trivial, a23098, trivial⟩

theorem a23165 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0579.g23165 ⟨a23164, a23087, a23018, a23012, trivial, a23003, trivial⟩

theorem a23166 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0579.g23166 ⟨a23165, a22948, a22709, trivial⟩

theorem a23167 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0579.g23167 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23168 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0579.g23168 ⟨a23167, trivial⟩

theorem a23169 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0579.g23169 ⟨a23168, trivial⟩

theorem a23170 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0579.g23170 ⟨trivial, trivial, trivial⟩

theorem a23171 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0579.g23171 ⟨trivial, a23170, trivial⟩

theorem a23172 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0579.g23172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23173 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0579.g23173 ⟨a23172, a23171, trivial, trivial⟩

theorem a23174 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0579.g23174 ⟨a23173, a23169, trivial⟩

theorem a23175 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0579.g23175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23176 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0579.g23176 ⟨a23175, trivial, trivial⟩

theorem a23177 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0579.g23177 ⟨a23176, trivial⟩

theorem a23178 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0579.g23178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23179 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0579.g23179 ⟨a23178, trivial, trivial⟩

theorem a23180 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0579.g23180 ⟨a23179, a23177, trivial⟩

theorem a23181 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0579.g23181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23182 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0579.g23182 ⟨a23181, trivial, trivial, trivial, trivial⟩

theorem a23183 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0579.g23183 ⟨a23182, a23180, trivial⟩

theorem a23184 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0579.g23184 ⟨trivial, a23183, trivial⟩

theorem a23185 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0579.g23185 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23186 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0579.g23186 ⟨a23185, trivial, trivial⟩

theorem a23187 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0579.g23187 ⟨trivial, trivial, trivial, trivial⟩

theorem a23188 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0579.g23188 ⟨trivial, a23187, trivial⟩

theorem a23189 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0579.g23189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23190 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0579.g23190 ⟨a23189, a23188, trivial, trivial, trivial, a23186, trivial⟩

theorem a23191 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0579.g23191 ⟨a23190, a23184, a23174, trivial⟩

theorem a23192 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0579.g23192 ⟨trivial, a23191, trivial⟩

theorem a23193 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0579.g23193 ⟨a23192, a23166, trivial⟩

theorem a23194 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 0, 0, 0, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0579.g23194 ⟨trivial, trivial, trivial, trivial⟩

theorem a23195 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 0, 0, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0579.g23195 ⟨trivial, a23194, trivial⟩

theorem a23196 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0579.g23196 ⟨trivial, a23195, trivial, trivial⟩

theorem a23197 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0579.g23197 ⟨trivial, a23196, trivial⟩

theorem a23198 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0579.g23198 ⟨trivial, a23197, trivial, trivial, trivial, trivial, trivial⟩

theorem a23199 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0579.g23199 ⟨a23198, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
