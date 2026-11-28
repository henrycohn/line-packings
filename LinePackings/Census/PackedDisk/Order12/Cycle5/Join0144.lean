module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0576
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0577
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0578
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0579
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0143

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a23040 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0576.g23040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23041 ⟨trivial, a23040, trivial⟩

theorem a23042 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0576.g23042 ⟨trivial, trivial, a23041, trivial⟩

theorem a23043 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0576.g23043 ⟨trivial, trivial, trivial, a23042, trivial⟩

theorem a23044 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0576.g23044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23045 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0576.g23045 ⟨trivial, trivial, a23044, trivial⟩

theorem a23046 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0576.g23046 ⟨trivial, trivial, trivial, trivial⟩

theorem a23047 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23047 ⟨trivial, a23046, trivial⟩

theorem a23048 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23048 ⟨trivial, a23047, trivial⟩

theorem a23049 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23049 ⟨trivial, a23048, trivial⟩

theorem a23050 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0576.g23050 ⟨trivial, trivial, trivial⟩

theorem a23051 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0576.g23051 ⟨trivial, trivial, a23050, trivial⟩

theorem a23052 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23052 ⟨trivial, a23051, trivial⟩

theorem a23053 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0576.g23053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23054 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0576.g23054 ⟨a23053, a23052, a23049, trivial, a23045, trivial, trivial, trivial, a23043, trivial⟩

theorem a23055 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0576.g23055 ⟨a23054, a23039, a23033, trivial, trivial, a23028, trivial⟩

theorem a23056 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0576.g23056 ⟨a23055, trivial, trivial⟩

theorem a23057 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23057 ⟨trivial, a23056, trivial⟩

theorem a23058 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0576.g23058 ⟨trivial, trivial, trivial⟩

theorem a23059 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23059 ⟨trivial, a23058, trivial⟩

theorem a23060 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23060 ⟨trivial, a23059, trivial⟩

theorem a23061 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0576.g23061 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23062 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0576.g23062 ⟨a23061, a23060, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23063 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0576.g23063 ⟨a23062, trivial, trivial⟩

theorem a23064 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0576.g23064 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23065 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0576.g23065 ⟨trivial, trivial, trivial, trivial⟩

theorem a23066 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0576.g23066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23067 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0576.g23067 ⟨a23066, trivial, trivial, trivial⟩

theorem a23068 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23068 ⟨trivial, a23067, trivial⟩

theorem a23069 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23069 ⟨trivial, a23068, trivial⟩

theorem a23070 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23070 ⟨trivial, a23069, trivial⟩

theorem a23071 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23071 ⟨trivial, a23070, trivial⟩

theorem a23072 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0576.g23072 ⟨trivial, trivial, trivial, trivial⟩

theorem a23073 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23073 ⟨trivial, a23072, trivial⟩

theorem a23074 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0576.g23074 ⟨trivial, a23073, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23075 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0576.g23075 ⟨a23074, a23071, trivial, trivial⟩

theorem a23076 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23076 ⟨trivial, a23075, trivial⟩

theorem a23077 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0576.g23077 ⟨trivial, trivial, trivial⟩

theorem a23078 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0576.g23078 ⟨trivial, a23077, trivial, trivial, trivial⟩

theorem a23079 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0576.g23079 ⟨trivial, a23078, trivial⟩

theorem a23080 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0577.g23080 ⟨trivial, a23079, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23081 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0577.g23081 ⟨a23080, a23076, a23065, a23064, trivial, trivial, a23063, trivial⟩

theorem a23082 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0577.g23082 ⟨a23081, a23057, trivial, trivial⟩

theorem a23083 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0577.g23083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23084 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0577.g23084 ⟨a23083, trivial, trivial⟩

theorem a23085 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0577.g23085 ⟨trivial, trivial, a23084, trivial⟩

theorem a23086 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0577.g23086 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23087 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0577.g23087 ⟨a23086, trivial, trivial⟩

theorem a23088 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23088 ⟨trivial, a23087, trivial⟩

theorem a23089 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23089 ⟨trivial, a23088, trivial⟩

theorem a23090 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0577.g23090 ⟨trivial, trivial, a23089, trivial⟩

theorem a23091 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0577.g23091 ⟨trivial, trivial, trivial, trivial⟩

theorem a23092 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23092 ⟨trivial, a23091, trivial⟩

theorem a23093 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0577.g23093 ⟨trivial, trivial, trivial, trivial⟩

theorem a23094 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0577.g23094 ⟨trivial, trivial, trivial, a23093, trivial⟩

theorem a23095 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0577.g23095 ⟨trivial, trivial, trivial, trivial⟩

theorem a23096 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23096 ⟨trivial, a23095, trivial⟩

theorem a23097 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23097 ⟨trivial, a23096, trivial⟩

theorem a23098 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23098 ⟨trivial, a23097, trivial⟩

theorem a23099 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0577.g23099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23100 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 190 Block0577.g23100 ⟨a23099, trivial, a23098, trivial, trivial, trivial, trivial, trivial, a23094, trivial⟩

theorem a23101 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 22 Block0577.g23101 ⟨a23100, trivial, a23092, trivial, trivial, a23090, trivial⟩

theorem a23102 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0577.g23102 ⟨a23101, trivial, trivial⟩

theorem a23103 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23103 ⟨trivial, a23102, trivial⟩

theorem a23104 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0577.g23104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23105 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0577.g23105 ⟨a23104, trivial, trivial, trivial⟩

theorem a23106 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0577.g23106 ⟨trivial, trivial, trivial, trivial⟩

theorem a23107 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0577.g23107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23108 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0577.g23108 ⟨a23107, trivial, trivial⟩

theorem a23109 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23109 ⟨trivial, a23108, trivial⟩

theorem a23110 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0577.g23110 ⟨trivial, a23109, trivial, trivial⟩

theorem a23111 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0577.g23111 ⟨trivial, trivial, trivial⟩

theorem a23112 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23112 ⟨trivial, a23111, trivial⟩

theorem a23113 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0577.g23113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23114 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0577.g23114 ⟨a23113, a23112, trivial, trivial⟩

theorem a23115 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23115 ⟨trivial, a23114, trivial⟩

theorem a23116 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0577.g23116 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23117 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0577.g23117 ⟨a23116, a23115, a23110, a23106, trivial, trivial, a23105, trivial⟩

theorem a23118 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0577.g23118 ⟨a23117, a23103, trivial, trivial⟩

theorem a23119 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0577.g23119 ⟨trivial, a23118, trivial⟩

theorem a23120 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0578.g23120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23121 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0578.g23121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23122 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0578.g23122 ⟨a23121, trivial, trivial⟩

theorem a23123 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23123 ⟨trivial, a23122, trivial⟩

theorem a23124 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0578.g23124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23125 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0578.g23125 ⟨a23124, a23123, a23120, trivial, trivial⟩

theorem a23126 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0578.g23126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23127 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0578.g23127 ⟨a23126, trivial, trivial, trivial⟩

theorem a23128 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23128 ⟨trivial, a23127, trivial⟩

theorem a23129 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0578.g23129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23130 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0578.g23130 ⟨a23129, a23128, trivial, trivial, trivial⟩

theorem a23131 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23131 ⟨trivial, a23130, trivial⟩

theorem a23132 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0578.g23132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23133 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0578.g23133 ⟨a23132, a23131, trivial, trivial, trivial, trivial, a23125, trivial⟩

theorem a23134 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0578.g23134 ⟨a23133, a23119, a23085, a23082, trivial⟩

theorem a23135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0578.g23135 ⟨trivial, trivial, trivial, trivial⟩

theorem a23136 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23136 ⟨trivial, a23135, trivial⟩

theorem a23137 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0578.g23137 ⟨trivial, a23136, trivial, trivial⟩

theorem a23138 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23138 ⟨trivial, a23137, trivial⟩

theorem a23139 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23139 ⟨trivial, a23138, trivial⟩

theorem a23140 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0578.g23140 ⟨a23139, trivial⟩

theorem a23141 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0578.g23141 ⟨trivial, trivial, trivial, trivial⟩

theorem a23142 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23142 ⟨trivial, a23141, trivial⟩

theorem a23143 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0578.g23143 ⟨trivial, a23142, trivial, trivial⟩

theorem a23144 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23144 ⟨trivial, a23143, trivial⟩

theorem a23145 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0578.g23145 ⟨trivial, trivial, trivial, trivial⟩

theorem a23146 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23146 ⟨trivial, a23145, trivial⟩

theorem a23147 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0578.g23147 ⟨trivial, a23146, trivial, trivial⟩

theorem a23148 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23148 ⟨trivial, a23147, trivial⟩

theorem a23149 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0578.g23149 ⟨trivial, a23148, trivial⟩

theorem a23150 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0578.g23150 ⟨trivial, a23149, a23144, trivial⟩

theorem a23151 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0578.g23151 ⟨a23150, a23140, trivial⟩

theorem a23152 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0578.g23152 ⟨trivial, trivial, trivial, trivial⟩

theorem a23153 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0578.g23153 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23154 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0578.g23154 ⟨a23153, trivial, trivial, trivial, trivial, a23152, trivial⟩

theorem a23155 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0578.g23155 ⟨a23154, trivial, trivial⟩

theorem a23156 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0578.g23156 ⟨trivial, trivial, a23155, trivial⟩

theorem a23157 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0578.g23157 ⟨trivial, trivial, trivial, trivial⟩

theorem a23158 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0578.g23158 ⟨trivial, trivial, trivial, trivial, trivial, a23157, trivial⟩

theorem a23159 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0578.g23159 ⟨a23158, trivial, trivial, trivial⟩

theorem a23160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0579.g23160 ⟨trivial, a23159, trivial⟩

theorem a23161 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0579.g23161 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0579.g23162 ⟨trivial, a23161, trivial⟩

theorem a23163 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0579.g23163 ⟨trivial, trivial, trivial, trivial, a23162, trivial⟩

theorem a23164 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0579.g23164 ⟨a23163, a23160, trivial⟩

theorem a23165 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0579.g23165 ⟨trivial, trivial, trivial, trivial⟩

theorem a23166 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0579.g23166 ⟨trivial, trivial, trivial, trivial, trivial, a23165, trivial⟩

theorem a23167 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0579.g23167 ⟨a23166, trivial, a23164, trivial⟩

theorem a23168 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0579.g23168 ⟨trivial, trivial, trivial, trivial⟩

theorem a23169 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0579.g23169 ⟨trivial, trivial, a23168, trivial⟩

theorem a23170 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0579.g23170 ⟨trivial, trivial, trivial⟩

theorem a23171 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0579.g23171 ⟨trivial, a23170, a23169, trivial⟩

theorem a23172 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0579.g23172 ⟨trivial, trivial, trivial⟩

theorem a23173 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0579.g23173 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23174 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0579.g23174 ⟨a23173, a23172, trivial⟩

theorem a23175 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0579.g23175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23176 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0579.g23176 ⟨a23175, trivial, trivial⟩

theorem a23177 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0579.g23177 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a23178 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0579.g23178 ⟨a23177, a23176, trivial⟩

theorem a23179 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0579.g23179 ⟨trivial, a23178, trivial⟩

theorem a23180 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0579.g23180 ⟨trivial, a23179, a23174, trivial⟩

theorem a23181 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0579.g23181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0579.g23182 ⟨trivial, a23181, trivial⟩

theorem a23183 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0579.g23183 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23184 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0579.g23184 ⟨a23183, a23182, trivial⟩

theorem a23185 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0579.g23185 ⟨trivial, trivial, trivial, trivial⟩

theorem a23186 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0579.g23186 ⟨trivial, trivial, trivial, trivial, a23185, trivial⟩

theorem a23187 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0579.g23187 ⟨a23186, a23184, trivial⟩

theorem a23188 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0579.g23188 ⟨trivial, a23187, trivial⟩

theorem a23189 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0579.g23189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a23190 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0579.g23190 ⟨trivial, a23189, trivial⟩

theorem a23191 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0579.g23191 ⟨trivial, trivial, a23190, trivial⟩

theorem a23192 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0579.g23192 ⟨trivial, trivial, trivial, a23191, trivial⟩

theorem a23193 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0579.g23193 ⟨trivial, trivial, trivial, trivial⟩

theorem a23194 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0579.g23194 ⟨trivial, trivial, a23193, trivial⟩

theorem a23195 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0579.g23195 ⟨trivial, trivial, trivial, trivial⟩

theorem a23196 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0579.g23196 ⟨trivial, trivial, trivial, trivial⟩

theorem a23197 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0579.g23197 ⟨trivial, trivial, a23196, trivial⟩

theorem a23198 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0579.g23198 ⟨trivial, a23197, trivial⟩

theorem a23199 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 2, 0, 0, 5, 4, 1, 0, 3, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0579.g23199 ⟨trivial, a23198, a23195, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
