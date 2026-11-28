module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1576
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1577
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1578
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1579
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0391
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0393

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a63040 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63040 ⟨trivial, a63039, trivial⟩

theorem a63041 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63041 ⟨trivial, a63040, trivial⟩

theorem a63042 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63042 ⟨trivial, a63041, trivial⟩

theorem a63043 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1576.g63043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63044 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1576.g63044 ⟨a63043, a63042, a63038, trivial, trivial⟩

theorem a63045 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1576.g63045 ⟨trivial, trivial, trivial⟩

theorem a63046 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1576.g63046 ⟨trivial, trivial, a63045, trivial⟩

theorem a63047 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63047 ⟨trivial, a63046, trivial⟩

theorem a63048 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1576.g63048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63049 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1576.g63049 ⟨a63048, a63047, trivial, trivial, trivial⟩

theorem a63050 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63050 ⟨trivial, a63049, trivial⟩

theorem a63051 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1576.g63051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63052 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1576.g63052 ⟨a63051, a63050, trivial, trivial, trivial, trivial, a63044, trivial⟩

theorem a63053 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 2 Block1576.g63053 ⟨a63052, a63035, trivial, a63008, trivial⟩

theorem a63054 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1576.g63054 ⟨trivial, trivial, trivial⟩

theorem a63055 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63055 ⟨trivial, a63054, trivial⟩

theorem a63056 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1576.g63056 ⟨trivial, a63055, trivial, trivial⟩

theorem a63057 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1576.g63057 ⟨trivial, trivial, trivial, a63056, trivial⟩

theorem a63058 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63058 ⟨trivial, a63057, trivial⟩

theorem a63059 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1576.g63059 ⟨a63058, a63053, trivial⟩

theorem a63060 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1576.g63060 ⟨trivial, trivial, trivial⟩

theorem a63061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1576.g63061 ⟨trivial, a63060, trivial, trivial, trivial⟩

theorem a63062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1576.g63062 ⟨trivial, trivial, a63061, trivial⟩

theorem a63063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63063 ⟨trivial, a63062, trivial⟩

theorem a63064 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63064 ⟨trivial, a63063, trivial⟩

theorem a63065 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63065 ⟨trivial, a63064, trivial⟩

theorem a63066 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63066 ⟨trivial, a63065, trivial⟩

theorem a63067 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1576.g63067 ⟨trivial, trivial, trivial, trivial⟩

theorem a63068 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63068 ⟨trivial, a63067, trivial⟩

theorem a63069 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1576.g63069 ⟨trivial, a63068, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63070 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1576.g63070 ⟨a63069, a63066, trivial, trivial⟩

theorem a63071 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1576.g63071 ⟨trivial, trivial, trivial⟩

theorem a63072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63072 ⟨trivial, a63071, trivial⟩

theorem a63073 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63073 ⟨trivial, a63072, trivial⟩

theorem a63074 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1576.g63074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63075 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1576.g63075 ⟨a63074, a63073, trivial, trivial⟩

theorem a63076 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1576.g63076 ⟨trivial, a63075, trivial⟩

theorem a63077 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1576.g63077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63078 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 510 Block1576.g63078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a63077, trivial⟩

theorem a63079 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1576.g63079 ⟨a63078, a63076, trivial, trivial, a63070, trivial⟩

theorem a63080 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1577.g63080 ⟨trivial, trivial, trivial, trivial⟩

theorem a63081 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1577.g63081 ⟨trivial, trivial, trivial, trivial⟩

theorem a63082 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1577.g63082 ⟨trivial, trivial, trivial⟩

theorem a63083 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63083 ⟨trivial, a63082, trivial⟩

theorem a63084 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 8 Block1577.g63084 ⟨trivial, a63083, a63081, a63080, trivial⟩

theorem a63085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1577.g63085 ⟨trivial, trivial, trivial⟩

theorem a63086 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63086 ⟨trivial, a63085, trivial⟩

theorem a63087 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1577.g63087 ⟨trivial, a63086, trivial, trivial⟩

theorem a63088 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1577.g63088 ⟨trivial, trivial, trivial, a63087, trivial⟩

theorem a63089 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1577.g63089 ⟨trivial, trivial, a63088, trivial⟩

theorem a63090 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1577.g63090 ⟨trivial, trivial, trivial⟩

theorem a63091 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1577.g63091 ⟨trivial, trivial, a63090, trivial⟩

theorem a63092 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1577.g63092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63093 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1577.g63093 ⟨trivial, trivial, a63092, trivial⟩

theorem a63094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1577.g63094 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63095 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1577.g63095 ⟨a63094, a63093, trivial⟩

theorem a63096 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1577.g63096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63097 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1577.g63097 ⟨a63096, a63095, trivial⟩

theorem a63098 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1577.g63098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63099 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1577.g63099 ⟨a63098, a63097, trivial⟩

theorem a63100 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63100 ⟨trivial, a63099, trivial⟩

theorem a63101 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1577.g63101 ⟨trivial, trivial, trivial, trivial⟩

theorem a63102 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63102 ⟨trivial, a63101, trivial⟩

theorem a63103 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1577.g63103 ⟨trivial, a63102, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63104 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1577.g63104 ⟨a63103, a63100, a63091, trivial, trivial⟩

theorem a63105 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1577.g63105 ⟨trivial, trivial, trivial⟩

theorem a63106 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63106 ⟨trivial, a63105, trivial⟩

theorem a63107 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63107 ⟨trivial, a63106, trivial⟩

theorem a63108 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1577.g63108 ⟨trivial, a63107, trivial, trivial⟩

theorem a63109 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1577.g63109 ⟨trivial, trivial, trivial⟩

theorem a63110 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63110 ⟨trivial, a63109, trivial⟩

theorem a63111 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63111 ⟨trivial, a63110, trivial⟩

theorem a63112 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63112 ⟨trivial, a63111, trivial⟩

theorem a63113 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1577.g63113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63114 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1577.g63114 ⟨a63113, a63112, a63108, trivial, trivial⟩

theorem a63115 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1577.g63115 ⟨trivial, a63114, trivial⟩

theorem a63116 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1577.g63116 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63117 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 254 Block1577.g63117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a63116, trivial⟩

theorem a63118 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1577.g63118 ⟨a63117, a63115, trivial, trivial, a63104, trivial⟩

theorem a63119 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1577.g63119 ⟨trivial, trivial, trivial⟩

theorem a63120 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1578.g63120 ⟨a63119, a63118, trivial⟩

theorem a63121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1578.g63121 ⟨trivial, trivial, trivial, trivial⟩

theorem a63122 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63122 ⟨trivial, a63121, trivial⟩

theorem a63123 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63123 ⟨trivial, a63122, trivial⟩

theorem a63124 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63124 ⟨trivial, a63123, trivial⟩

theorem a63125 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63125 ⟨trivial, a63124, trivial⟩

theorem a63126 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1578.g63126 ⟨trivial, a63125, trivial, trivial, trivial⟩

theorem a63127 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1578.g63127 ⟨trivial, trivial, trivial⟩

theorem a63128 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1578.g63128 ⟨trivial, a63127, trivial, trivial, trivial, a63126, trivial⟩

theorem a63129 : GoodAt (mkPar 12 5) tab12 [5, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1578.g63129 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63130 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1578.g63130 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63131 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1578.g63131 ⟨trivial, trivial, a63130, trivial⟩

theorem a63132 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1578.g63132 ⟨trivial, trivial, trivial⟩

theorem a63133 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1578.g63133 ⟨trivial, trivial, a63132, trivial⟩

theorem a63134 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63134 ⟨trivial, a63133, trivial⟩

theorem a63135 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1578.g63135 ⟨trivial, a63134, trivial, trivial, trivial, trivial⟩

theorem a63136 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1578.g63136 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63137 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63137 ⟨trivial, a63136, trivial⟩

theorem a63138 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1578.g63138 ⟨trivial, a63137, trivial, trivial, trivial, a63135, trivial⟩

theorem a63139 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63139 ⟨trivial, a63138, trivial⟩

theorem a63140 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1578.g63140 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63141 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 94 Block1578.g63141 ⟨a63140, a63139, a63131, trivial, a63129, trivial, trivial, trivial, trivial, a63128, trivial⟩

theorem a63142 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 46 Block1578.g63142 ⟨a63141, a63120, a63089, trivial, a63084, trivial, trivial, trivial, a63079, trivial⟩

theorem a63143 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1578.g63143 ⟨a63142, a63059, a62957, trivial, trivial, trivial, a62951, trivial⟩

theorem a63144 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1578.g63144 ⟨a63143, a62901, a62696, a62668, trivial⟩

theorem a63145 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1578.g63145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63146 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1578.g63146 ⟨a63145, trivial, trivial⟩

theorem a63147 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1578.g63147 ⟨trivial, trivial, trivial, trivial⟩

theorem a63148 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63148 ⟨trivial, a63147, trivial⟩

theorem a63149 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63149 ⟨trivial, a63148, trivial⟩

theorem a63150 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63150 ⟨trivial, a63149, trivial⟩

theorem a63151 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63151 ⟨trivial, a63150, trivial⟩

theorem a63152 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1578.g63152 ⟨trivial, a63151, trivial, trivial⟩

theorem a63153 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 13 Block1578.g63153 ⟨trivial, trivial, a63152, trivial, trivial⟩

theorem a63154 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1578.g63154 ⟨trivial, a63153, trivial⟩

theorem a63155 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1578.g63155 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1578.g63156 ⟨a63155, a63154, trivial, trivial, trivial⟩

theorem a63157 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1578.g63157 ⟨a63156, trivial⟩

theorem a63158 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1578.g63158 ⟨trivial, a63157, trivial, trivial⟩

theorem a63159 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1578.g63159 ⟨a63158, trivial⟩

theorem a63160 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1579.g63160 ⟨a63159, trivial⟩

theorem a63161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1579.g63161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63162 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1579.g63162 ⟨a63161, trivial, trivial⟩

theorem a63163 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1579.g63163 ⟨trivial, a63162, trivial⟩

theorem a63164 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1579.g63164 ⟨a63163, trivial⟩

theorem a63165 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1579.g63165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63166 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1579.g63166 ⟨a63165, trivial, trivial⟩

theorem a63167 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1579.g63167 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63168 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1579.g63168 ⟨a63167, trivial, trivial⟩

theorem a63169 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1579.g63169 ⟨trivial, a63168, trivial⟩

theorem a63170 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1579.g63170 ⟨trivial, a63169, a63166, trivial⟩

theorem a63171 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1579.g63171 ⟨a63170, a63164, trivial⟩

theorem a63172 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1579.g63172 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63173 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1579.g63173 ⟨a63172, trivial, trivial⟩

theorem a63174 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1579.g63174 ⟨trivial, a63173, trivial⟩

theorem a63175 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1579.g63175 ⟨trivial, trivial, trivial, trivial⟩

theorem a63176 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1579.g63176 ⟨trivial, trivial, trivial⟩

theorem a63177 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1579.g63177 ⟨trivial, a63176, trivial⟩

theorem a63178 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1579.g63178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63179 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1579.g63179 ⟨a63178, a63177, trivial, trivial, a63175, trivial⟩

theorem a63180 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1579.g63180 ⟨a63179, a63174, trivial⟩

theorem a63181 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1579.g63181 ⟨trivial, trivial, trivial, trivial⟩

theorem a63182 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1579.g63182 ⟨a63181, trivial, a63180, trivial⟩

theorem a63183 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1579.g63183 ⟨trivial, trivial, trivial, trivial⟩

theorem a63184 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1579.g63184 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63185 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1579.g63185 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63186 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1579.g63186 ⟨trivial, trivial, trivial, trivial, trivial, a63185, trivial⟩

theorem a63187 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1579.g63187 ⟨a63186, trivial, a63184, trivial⟩

theorem a63188 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1579.g63188 ⟨trivial, a63187, trivial⟩

theorem a63189 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1579.g63189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63190 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1579.g63190 ⟨trivial, trivial, a63189, trivial⟩

theorem a63191 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1579.g63191 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a63192 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1579.g63192 ⟨trivial, a63191, trivial⟩

theorem a63193 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1579.g63193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63194 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1579.g63194 ⟨a63193, a63192, trivial, trivial, trivial, trivial, a63190, trivial⟩

theorem a63195 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 3 Block1579.g63195 ⟨a63194, a63188, a63183, trivial, trivial, trivial⟩

theorem a63196 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1579.g63196 ⟨a63195, trivial, trivial⟩

theorem a63197 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1579.g63197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a63198 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1579.g63198 ⟨a63197, trivial, trivial⟩

theorem a63199 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1579.g63199 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
