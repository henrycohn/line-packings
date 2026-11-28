module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2576
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2577
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2578
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2579
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0643

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a103040 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2576.g103040 ⟨a103039, a103038, a103037, trivial⟩

theorem a103041 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2576.g103041 ⟨a103040, trivial⟩

theorem a103042 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2576.g103042 ⟨trivial, trivial, trivial, trivial⟩

theorem a103043 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2576.g103043 ⟨trivial, trivial, a103042, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103044 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2576.g103044 ⟨a103043, a103041, a103036, trivial, a103033, trivial⟩

theorem a103045 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2576.g103045 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103046 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2576.g103046 ⟨trivial, a103045, trivial⟩

theorem a103047 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2576.g103047 ⟨a103046, trivial⟩

theorem a103048 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2576.g103048 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103049 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2576.g103049 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103050 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2576.g103050 ⟨trivial, a103049, trivial⟩

theorem a103051 : GoodAt (mkPar 12 5) tab12 [2, 4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2576.g103051 ⟨trivial, a103050, a103048, trivial⟩

theorem a103052 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2576.g103052 ⟨a103051, a103047, a103044, trivial⟩

theorem a103053 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2576.g103053 ⟨trivial, trivial, trivial, trivial⟩

theorem a103054 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2576.g103054 ⟨a103053, trivial⟩

theorem a103055 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2576.g103055 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103056 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2576.g103056 ⟨trivial, trivial, trivial⟩

theorem a103057 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2576.g103057 ⟨trivial, a103056, trivial⟩

theorem a103058 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2576.g103058 ⟨trivial, a103057, trivial, trivial⟩

theorem a103059 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2576.g103059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2576.g103060 ⟨a103059, a103058, a103055, trivial, trivial⟩

theorem a103061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2576.g103061 ⟨a103060, a103054, trivial⟩

theorem a103062 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2576.g103062 ⟨trivial, trivial, trivial⟩

theorem a103063 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2576.g103063 ⟨trivial, a103062, trivial⟩

theorem a103064 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2576.g103064 ⟨trivial, trivial, a103063, trivial⟩

theorem a103065 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2576.g103065 ⟨trivial, trivial, trivial⟩

theorem a103066 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2576.g103066 ⟨trivial, a103065, trivial⟩

theorem a103067 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2576.g103067 ⟨trivial, a103066, trivial⟩

theorem a103068 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2576.g103068 ⟨trivial, a103067, a103064, trivial, trivial⟩

theorem a103069 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2576.g103069 ⟨trivial, trivial, trivial, trivial⟩

theorem a103070 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2576.g103070 ⟨trivial, a103069, trivial⟩

theorem a103071 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2576.g103071 ⟨trivial, trivial, trivial⟩

theorem a103072 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2576.g103072 ⟨trivial, a103071, trivial⟩

theorem a103073 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2576.g103073 ⟨trivial, a103072, trivial, trivial⟩

theorem a103074 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2576.g103074 ⟨trivial, a103073, trivial, trivial, trivial, trivial, trivial⟩

theorem a103075 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2576.g103075 ⟨a103074, a103070, trivial⟩

theorem a103076 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2576.g103076 ⟨trivial, trivial, trivial, trivial⟩

theorem a103077 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2576.g103077 ⟨trivial, trivial, trivial, trivial, trivial, a103076, trivial⟩

theorem a103078 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2576.g103078 ⟨a103077, a103075, trivial⟩

theorem a103079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2576.g103079 ⟨trivial, trivial, trivial, trivial⟩

theorem a103080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2577.g103080 ⟨trivial, trivial, trivial, trivial⟩

theorem a103081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103081 ⟨trivial, a103080, trivial⟩

theorem a103082 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2577.g103082 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103083 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103083 ⟨trivial, a103082, trivial⟩

theorem a103084 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2577.g103084 ⟨trivial, a103083, trivial, trivial⟩

theorem a103085 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2577.g103085 ⟨trivial, a103084, trivial, trivial, trivial, trivial⟩

theorem a103086 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2577.g103086 ⟨a103085, a103081, a103079, trivial⟩

theorem a103087 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2577.g103087 ⟨trivial, trivial, trivial, trivial⟩

theorem a103088 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 1, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2577.g103088 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103089 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 1, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103089 ⟨trivial, a103088, trivial⟩

theorem a103090 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2577.g103090 ⟨trivial, a103089, trivial, trivial, trivial⟩

theorem a103091 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103091 ⟨trivial, a103090, trivial⟩

theorem a103092 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2577.g103092 ⟨trivial, a103091, trivial, trivial⟩

theorem a103093 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2577.g103093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2577.g103094 ⟨a103093, a103092, trivial, trivial, trivial, a103087, trivial⟩

theorem a103095 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2577.g103095 ⟨a103094, a103086, trivial⟩

theorem a103096 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2577.g103096 ⟨trivial, trivial, trivial, trivial⟩

theorem a103097 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2577.g103097 ⟨trivial, trivial, trivial, trivial⟩

theorem a103098 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103098 ⟨trivial, a103097, trivial⟩

theorem a103099 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2577.g103099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103100 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2577.g103100 ⟨a103099, a103098, a103096, trivial⟩

theorem a103101 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2577.g103101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103102 ⟨trivial, a103101, trivial⟩

theorem a103103 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2577.g103103 ⟨trivial, a103102, trivial, trivial⟩

theorem a103104 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103104 ⟨trivial, a103103, trivial⟩

theorem a103105 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2577.g103105 ⟨trivial, a103104, trivial, trivial⟩

theorem a103106 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2577.g103106 ⟨trivial, trivial, trivial⟩

theorem a103107 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103107 ⟨trivial, a103106, trivial⟩

theorem a103108 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2577.g103108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103109 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2577.g103109 ⟨a103108, a103107, a103105, trivial, trivial, a103100, trivial⟩

theorem a103110 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2577.g103110 ⟨a103109, a103095, trivial⟩

theorem a103111 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2577.g103111 ⟨trivial, a103110, trivial⟩

theorem a103112 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2577.g103112 ⟨trivial, trivial, trivial, trivial⟩

theorem a103113 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2577.g103113 ⟨a103112, a103111, a103078, trivial⟩

theorem a103114 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2577.g103114 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103115 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2577.g103115 ⟨trivial, trivial, a103114, trivial⟩

theorem a103116 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2577.g103116 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103117 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2577.g103117 ⟨a103116, a103115, trivial⟩

theorem a103118 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2577.g103118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103119 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2577.g103119 ⟨a103118, a103117, trivial⟩

theorem a103120 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2578.g103120 ⟨trivial, trivial, trivial, trivial⟩

theorem a103121 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2578.g103121 ⟨trivial, trivial, a103120, trivial⟩

theorem a103122 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2578.g103122 ⟨trivial, trivial, a103121, trivial, trivial⟩

theorem a103123 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2578.g103123 ⟨trivial, trivial, trivial, trivial⟩

theorem a103124 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2578.g103124 ⟨trivial, trivial, trivial, trivial⟩

theorem a103125 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103125 ⟨trivial, a103124, trivial⟩

theorem a103126 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2578.g103126 ⟨trivial, trivial, trivial, trivial⟩

theorem a103127 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2578.g103127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103128 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2578.g103128 ⟨a103127, a103126, trivial⟩

theorem a103129 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103129 ⟨trivial, a103128, trivial⟩

theorem a103130 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2578.g103130 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103131 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2578.g103131 ⟨a103130, a103129, a103125, trivial⟩

theorem a103132 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103132 ⟨trivial, a103131, trivial⟩

theorem a103133 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2578.g103133 ⟨trivial, a103132, a103123, trivial⟩

theorem a103134 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2578.g103134 ⟨trivial, trivial, trivial, trivial⟩

theorem a103135 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103135 ⟨trivial, a103134, trivial⟩

theorem a103136 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103136 ⟨trivial, a103135, trivial⟩

theorem a103137 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103137 ⟨trivial, a103136, trivial⟩

theorem a103138 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2578.g103138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103139 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2578.g103139 ⟨a103138, a103137, a103133, a103122, trivial, trivial, trivial, a103119, trivial⟩

theorem a103140 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2578.g103140 ⟨a103139, a103113, a103068, a103061, trivial⟩

theorem a103141 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2578.g103141 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103142 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2578.g103142 ⟨trivial, trivial, trivial, trivial⟩

theorem a103143 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2578.g103143 ⟨trivial, trivial, trivial⟩

theorem a103144 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2578.g103144 ⟨trivial, trivial, a103143, trivial⟩

theorem a103145 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2578.g103145 ⟨trivial, trivial, a103144, trivial⟩

theorem a103146 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2578.g103146 ⟨trivial, trivial, trivial, trivial⟩

theorem a103147 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103147 ⟨trivial, a103146, trivial⟩

theorem a103148 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2578.g103148 ⟨trivial, a103147, a103145, a103142, trivial⟩

theorem a103149 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2578.g103149 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103150 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2578.g103150 ⟨a103149, trivial, trivial⟩

theorem a103151 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2578.g103151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103152 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2578.g103152 ⟨a103151, a103150, trivial⟩

theorem a103153 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2578.g103153 ⟨trivial, trivial, trivial⟩

theorem a103154 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103154 ⟨trivial, a103153, trivial⟩

theorem a103155 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2578.g103155 ⟨trivial, a103154, trivial⟩

theorem a103156 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2578.g103156 ⟨trivial, a103155, trivial, trivial⟩

theorem a103157 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2578.g103157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103158 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2578.g103158 ⟨a103157, trivial, trivial⟩

theorem a103159 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2578.g103159 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103160 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2579.g103160 ⟨a103159, a103158, trivial⟩

theorem a103161 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2579.g103161 ⟨a103160, trivial⟩

theorem a103162 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2579.g103162 ⟨trivial, trivial, trivial, trivial⟩

theorem a103163 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2579.g103163 ⟨trivial, trivial, a103162, trivial, trivial, trivial, trivial, trivial⟩

theorem a103164 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2579.g103164 ⟨a103163, a103161, a103156, a103152, trivial⟩

theorem a103165 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2579.g103165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103166 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2579.g103166 ⟨a103165, trivial, trivial⟩

theorem a103167 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2579.g103167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103168 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2579.g103168 ⟨trivial, a103167, trivial⟩

theorem a103169 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2579.g103169 ⟨trivial, a103168, trivial, trivial⟩

theorem a103170 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2579.g103170 ⟨trivial, a103169, trivial, trivial, trivial⟩

theorem a103171 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2579.g103171 ⟨a103170, a103166, trivial⟩

theorem a103172 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2579.g103172 ⟨trivial, trivial, trivial, trivial⟩

theorem a103173 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2579.g103173 ⟨trivial, a103172, trivial⟩

theorem a103174 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2579.g103174 ⟨trivial, a103173, trivial, trivial⟩

theorem a103175 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2579.g103175 ⟨trivial, trivial, a103174, trivial, trivial, trivial, trivial⟩

theorem a103176 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2579.g103176 ⟨a103175, a103171, trivial⟩

theorem a103177 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2579.g103177 ⟨trivial, trivial, trivial⟩

theorem a103178 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2579.g103178 ⟨trivial, a103177, trivial, trivial⟩

theorem a103179 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2579.g103179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103180 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2579.g103180 ⟨a103179, a103178, trivial⟩

theorem a103181 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2579.g103181 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a103182 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2579.g103182 ⟨a103181, a103180, trivial⟩

theorem a103183 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2579.g103183 ⟨trivial, a103182, trivial⟩

theorem a103184 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2579.g103184 ⟨trivial, a103183, trivial, trivial⟩

theorem a103185 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2579.g103185 ⟨trivial, trivial, trivial⟩

theorem a103186 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2579.g103186 ⟨trivial, trivial, trivial, trivial⟩

theorem a103187 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2579.g103187 ⟨trivial, a103186, trivial, trivial, trivial, trivial⟩

theorem a103188 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2579.g103188 ⟨a103187, a103185, trivial, trivial⟩

theorem a103189 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2579.g103189 ⟨trivial, trivial, trivial, trivial⟩

theorem a103190 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2579.g103190 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a103191 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2579.g103191 ⟨trivial, a103190, trivial⟩

theorem a103192 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2579.g103192 ⟨trivial, a103191, trivial, trivial⟩

theorem a103193 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2579.g103193 ⟨trivial, a103192, trivial, trivial, trivial, a103189, trivial⟩

theorem a103194 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2579.g103194 ⟨a103193, a103188, trivial⟩

theorem a103195 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2579.g103195 ⟨trivial, trivial, trivial, trivial⟩

theorem a103196 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2579.g103196 ⟨trivial, trivial, trivial, trivial⟩

theorem a103197 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2579.g103197 ⟨trivial, a103196, trivial⟩

theorem a103198 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2579.g103198 ⟨trivial, a103197, trivial, trivial⟩

theorem a103199 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block2579.g103199 ⟨trivial, trivial, a103198, trivial, trivial, a103195, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
