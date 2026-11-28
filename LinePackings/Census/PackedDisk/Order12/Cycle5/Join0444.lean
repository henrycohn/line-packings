module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1776
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1777
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1778
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1779
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0443

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a71040 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1776.g71040 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71041 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1776.g71041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71042 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1776.g71042 ⟨trivial, a71041, trivial⟩

theorem a71043 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1776.g71043 ⟨trivial, a71042, trivial, a71040, trivial⟩

theorem a71044 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1776.g71044 ⟨trivial, trivial, a71043, trivial⟩

theorem a71045 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1776.g71045 ⟨a71044, trivial⟩

theorem a71046 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1776.g71046 ⟨a71045, a71039, trivial, trivial, trivial⟩

theorem a71047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1776.g71047 ⟨a71046, trivial, trivial⟩

theorem a71048 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1776.g71048 ⟨a71047, trivial⟩

theorem a71049 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1776.g71049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71050 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1776.g71050 ⟨trivial, trivial, trivial, a71049, trivial⟩

theorem a71051 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1776.g71051 ⟨trivial, a71050, trivial⟩

theorem a71052 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1776.g71052 ⟨trivial, a71051, trivial, trivial, trivial⟩

theorem a71053 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1776.g71053 ⟨a71052, trivial⟩

theorem a71054 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1776.g71054 ⟨trivial, a71053, trivial, trivial, trivial, trivial, trivial⟩

theorem a71055 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1776.g71055 ⟨a71054, trivial, trivial, trivial, trivial⟩

theorem a71056 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1776.g71056 ⟨a71055, trivial, trivial⟩

theorem a71057 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1776.g71057 ⟨a71056, a71048, trivial⟩

theorem a71058 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1776.g71058 ⟨trivial, trivial, trivial, trivial⟩

theorem a71059 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1776.g71059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71060 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1776.g71060 ⟨trivial, trivial, a71059, trivial⟩

theorem a71061 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1776.g71061 ⟨trivial, a71060, trivial⟩

theorem a71062 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1776.g71062 ⟨trivial, a71061, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71063 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1776.g71063 ⟨a71062, trivial, trivial, trivial, a71058, trivial⟩

theorem a71064 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1776.g71064 ⟨a71063, trivial, trivial⟩

theorem a71065 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1776.g71065 ⟨trivial, trivial, trivial, trivial⟩

theorem a71066 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1776.g71066 ⟨trivial, trivial, trivial, trivial, a71065, trivial⟩

theorem a71067 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1776.g71067 ⟨a71066, a71064, trivial⟩

theorem a71068 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1776.g71068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71069 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1776.g71069 ⟨a71068, trivial, trivial⟩

theorem a71070 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1776.g71070 ⟨trivial, trivial, a71069, trivial⟩

theorem a71071 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1776.g71071 ⟨trivial, trivial, trivial, trivial⟩

theorem a71072 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1776.g71072 ⟨trivial, a71071, trivial⟩

theorem a71073 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1776.g71073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71074 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1776.g71074 ⟨a71073, a71072, trivial, trivial, trivial⟩

theorem a71075 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1776.g71075 ⟨trivial, trivial, trivial, trivial⟩

theorem a71076 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1776.g71076 ⟨trivial, a71075, trivial⟩

theorem a71077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1776.g71077 ⟨trivial, a71076, trivial, trivial, trivial⟩

theorem a71078 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1776.g71078 ⟨trivial, a71077, trivial⟩

theorem a71079 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1776.g71079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71080 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1777.g71080 ⟨a71079, a71078, a71074, trivial⟩

theorem a71081 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1777.g71081 ⟨a71080, trivial⟩

theorem a71082 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1777.g71082 ⟨trivial, a71081, trivial, trivial⟩

theorem a71083 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1777.g71083 ⟨trivial, trivial, a71082, trivial⟩

theorem a71084 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1777.g71084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71085 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1777.g71085 ⟨a71084, trivial, trivial, trivial, trivial⟩

theorem a71086 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1777.g71086 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71087 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1777.g71087 ⟨a71086, trivial, a71085, trivial⟩

theorem a71088 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1777.g71088 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71089 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1777.g71089 ⟨trivial, trivial, trivial, trivial, trivial, a71088, trivial⟩

theorem a71090 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1777.g71090 ⟨a71089, trivial, a71087, trivial⟩

theorem a71091 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1777.g71091 ⟨trivial, a71090, trivial⟩

theorem a71092 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1777.g71092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71093 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1777.g71093 ⟨trivial, a71092, trivial⟩

theorem a71094 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1777.g71094 ⟨trivial, a71093, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71095 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1777.g71095 ⟨a71094, a71091, trivial, trivial⟩

theorem a71096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1777.g71096 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71097 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1777.g71097 ⟨trivial, trivial, trivial, trivial, a71096, trivial⟩

theorem a71098 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1777.g71098 ⟨a71097, a71095, trivial⟩

theorem a71099 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1777.g71099 ⟨trivial, a71098, trivial⟩

theorem a71100 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1777.g71100 ⟨trivial, trivial, trivial, trivial⟩

theorem a71101 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1777.g71101 ⟨trivial, a71100, trivial⟩

theorem a71102 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1777.g71102 ⟨trivial, a71101, trivial, trivial⟩

theorem a71103 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1777.g71103 ⟨trivial, trivial, trivial, a71102, trivial⟩

theorem a71104 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1777.g71104 ⟨trivial, trivial, trivial, trivial⟩

theorem a71105 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1777.g71105 ⟨a71104, trivial⟩

theorem a71106 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1777.g71106 ⟨trivial, a71105, trivial, trivial⟩

theorem a71107 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1777.g71107 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71108 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1777.g71108 ⟨trivial, trivial, a71107, trivial⟩

theorem a71109 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1777.g71109 ⟨trivial, trivial, a71108, trivial⟩

theorem a71110 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1777.g71110 ⟨trivial, a71109, trivial⟩

theorem a71111 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1777.g71111 ⟨trivial, a71110, trivial, trivial, trivial⟩

theorem a71112 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1777.g71112 ⟨trivial, trivial, trivial, trivial⟩

theorem a71113 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1777.g71113 ⟨trivial, trivial, a71112, trivial⟩

theorem a71114 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1777.g71114 ⟨trivial, a71113, trivial⟩

theorem a71115 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1777.g71115 ⟨trivial, a71114, trivial, trivial, trivial⟩

theorem a71116 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1777.g71116 ⟨trivial, a71115, trivial⟩

theorem a71117 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1777.g71117 ⟨trivial, a71116, a71111, trivial⟩

theorem a71118 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1777.g71118 ⟨trivial, a71117, trivial⟩

theorem a71119 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1777.g71119 ⟨trivial, trivial, trivial, trivial⟩

theorem a71120 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1778.g71120 ⟨a71119, trivial⟩

theorem a71121 : GoodAt (mkPar 12 5) tab12 [7, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block1778.g71121 ⟨a71120, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71122 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block1778.g71122 ⟨a71121, a71118, trivial, a71106, trivial, trivial, trivial, a71103, trivial⟩

theorem a71123 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1778.g71123 ⟨a71122, a71099, a71083, trivial, trivial, a71070, trivial⟩

theorem a71124 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1778.g71124 ⟨a71123, trivial, trivial, a71067, trivial⟩

theorem a71125 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1778.g71125 ⟨a71124, a71057, trivial⟩

theorem a71126 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1778.g71126 ⟨trivial, trivial, trivial, trivial⟩

theorem a71127 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1778.g71127 ⟨trivial, trivial, a71126, trivial⟩

theorem a71128 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1778.g71128 ⟨trivial, a71127, trivial⟩

theorem a71129 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1778.g71129 ⟨trivial, a71128, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1778.g71130 ⟨a71129, trivial, trivial, trivial⟩

theorem a71131 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1778.g71131 ⟨a71130, trivial, trivial⟩

theorem a71132 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1778.g71132 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71133 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1778.g71133 ⟨a71132, a71131, trivial⟩

theorem a71134 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1778.g71134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71135 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1778.g71135 ⟨a71134, trivial, trivial, trivial, trivial, trivial⟩

theorem a71136 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1778.g71136 ⟨a71135, trivial, trivial⟩

theorem a71137 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1778.g71137 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71138 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1778.g71138 ⟨a71137, a71136, trivial⟩

theorem a71139 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1778.g71139 ⟨trivial, a71138, trivial⟩

theorem a71140 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1778.g71140 ⟨trivial, trivial, trivial, trivial⟩

theorem a71141 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1778.g71141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71142 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1778.g71142 ⟨a71141, trivial, trivial⟩

theorem a71143 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1778.g71143 ⟨trivial, trivial, a71142, trivial⟩

theorem a71144 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1778.g71144 ⟨trivial, a71143, trivial⟩

theorem a71145 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1778.g71145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71146 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1778.g71146 ⟨a71145, a71144, trivial, trivial, trivial, a71140, trivial⟩

theorem a71147 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1778.g71147 ⟨a71146, a71139, a71133, trivial⟩

theorem a71148 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1778.g71148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71149 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1778.g71149 ⟨a71148, trivial, trivial, trivial⟩

theorem a71150 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1778.g71150 ⟨trivial, a71149, trivial⟩

theorem a71151 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1778.g71151 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71152 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1778.g71152 ⟨trivial, a71151, trivial⟩

theorem a71153 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1778.g71153 ⟨trivial, a71152, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71154 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1778.g71154 ⟨a71153, a71150, trivial, trivial, trivial⟩

theorem a71155 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1778.g71155 ⟨a71154, trivial, trivial⟩

theorem a71156 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1778.g71156 ⟨trivial, a71155, trivial⟩

theorem a71157 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1778.g71157 ⟨trivial, trivial, trivial, trivial⟩

theorem a71158 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1778.g71158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71159 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1778.g71159 ⟨a71158, trivial, trivial, trivial⟩

theorem a71160 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71160 ⟨trivial, a71159, trivial⟩

theorem a71161 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1779.g71161 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71162 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1779.g71162 ⟨a71161, a71160, trivial, trivial⟩

theorem a71163 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71163 ⟨trivial, a71162, trivial⟩

theorem a71164 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71164 ⟨trivial, a71163, trivial⟩

theorem a71165 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1779.g71165 ⟨trivial, trivial, trivial, trivial⟩

theorem a71166 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71166 ⟨trivial, a71165, trivial⟩

theorem a71167 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1779.g71167 ⟨trivial, a71166, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71168 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1779.g71168 ⟨a71167, a71164, trivial, trivial, a71157, trivial⟩

theorem a71169 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1779.g71169 ⟨a71168, a71156, trivial⟩

theorem a71170 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71170 ⟨trivial, a71169, trivial⟩

theorem a71171 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1779.g71171 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71172 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1779.g71172 ⟨a71171, trivial, trivial⟩

theorem a71173 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1779.g71173 ⟨trivial, trivial, a71172, trivial⟩

theorem a71174 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71174 ⟨trivial, a71173, trivial⟩

theorem a71175 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1779.g71175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71176 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1779.g71176 ⟨a71175, a71174, trivial, trivial, trivial⟩

theorem a71177 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1779.g71177 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71178 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1779.g71178 ⟨a71177, trivial, trivial⟩

theorem a71179 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71179 ⟨trivial, a71178, trivial⟩

theorem a71180 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1779.g71180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71181 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1779.g71181 ⟨a71180, trivial, trivial⟩

theorem a71182 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71182 ⟨trivial, a71181, trivial⟩

theorem a71183 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71183 ⟨trivial, a71182, trivial⟩

theorem a71184 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1779.g71184 ⟨trivial, trivial, trivial, trivial⟩

theorem a71185 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71185 ⟨trivial, a71184, trivial⟩

theorem a71186 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1779.g71186 ⟨trivial, a71185, trivial, trivial, trivial, trivial, trivial⟩

theorem a71187 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1779.g71187 ⟨a71186, a71183, a71179, trivial⟩

theorem a71188 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71188 ⟨trivial, a71187, trivial⟩

theorem a71189 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1779.g71189 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71190 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71190 ⟨trivial, a71189, trivial⟩

theorem a71191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1779.g71191 ⟨trivial, a71190, trivial, trivial, trivial⟩

theorem a71192 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1779.g71192 ⟨a71191, trivial⟩

theorem a71193 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1779.g71193 ⟨trivial, a71192, trivial, trivial⟩

theorem a71194 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1779.g71194 ⟨trivial, trivial, a71193, trivial⟩

theorem a71195 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1779.g71195 ⟨trivial, trivial, trivial, trivial⟩

theorem a71196 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1779.g71196 ⟨trivial, trivial, a71195, trivial⟩

theorem a71197 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71197 ⟨trivial, a71196, trivial⟩

theorem a71198 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1779.g71198 ⟨trivial, a71197, trivial, trivial, trivial⟩

theorem a71199 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1779.g71199 ⟨trivial, a71198, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
