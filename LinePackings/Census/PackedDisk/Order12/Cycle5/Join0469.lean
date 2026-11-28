module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1876
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1877
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1878
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1879
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0468

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a75040 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1876.g75040 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1876.g75041 ⟨a75040, trivial, trivial⟩

theorem a75042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75042 ⟨trivial, a75041, trivial⟩

theorem a75043 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1876.g75043 ⟨trivial, a75042, trivial, trivial⟩

theorem a75044 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75044 ⟨trivial, a75043, trivial⟩

theorem a75045 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1876.g75045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75046 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1876.g75046 ⟨a75045, trivial, a75044, trivial⟩

theorem a75047 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1876.g75047 ⟨trivial, trivial, trivial⟩

theorem a75048 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75048 ⟨trivial, a75047, trivial⟩

theorem a75049 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1876.g75049 ⟨trivial, trivial, trivial, trivial⟩

theorem a75050 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1876.g75050 ⟨trivial, trivial, trivial, a75049, trivial⟩

theorem a75051 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1876.g75051 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75052 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1876.g75052 ⟨trivial, trivial, trivial, trivial⟩

theorem a75053 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75053 ⟨trivial, a75052, trivial⟩

theorem a75054 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1876.g75054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75055 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 110 Block1876.g75055 ⟨a75054, a75053, trivial, trivial, a75051, trivial, trivial, trivial, a75050, trivial⟩

theorem a75056 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1876.g75056 ⟨a75055, a75048, trivial, trivial, a75046, trivial⟩

theorem a75057 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1876.g75057 ⟨a75056, a75039, trivial⟩

theorem a75058 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1876.g75058 ⟨trivial, trivial, trivial⟩

theorem a75059 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75059 ⟨trivial, a75058, trivial⟩

theorem a75060 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1876.g75060 ⟨a75059, a75057, trivial⟩

theorem a75061 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1876.g75061 ⟨trivial, trivial, trivial, trivial⟩

theorem a75062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75062 ⟨trivial, a75061, trivial⟩

theorem a75063 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75063 ⟨trivial, a75062, trivial⟩

theorem a75064 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75064 ⟨trivial, a75063, trivial⟩

theorem a75065 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1876.g75065 ⟨a75064, trivial⟩

theorem a75066 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1876.g75066 ⟨a75065, trivial, trivial⟩

theorem a75067 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75067 ⟨trivial, a75066, trivial⟩

theorem a75068 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75068 ⟨trivial, a75067, trivial⟩

theorem a75069 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1876.g75069 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75070 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75070 ⟨trivial, a75069, trivial⟩

theorem a75071 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1876.g75071 ⟨trivial, a75070, trivial, trivial⟩

theorem a75072 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1876.g75072 ⟨a75071, a75068, trivial⟩

theorem a75073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1876.g75073 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75074 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1876.g75074 ⟨a75073, a75072, trivial⟩

theorem a75075 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1876.g75075 ⟨trivial, trivial, trivial⟩

theorem a75076 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1876.g75076 ⟨trivial, a75075, trivial⟩

theorem a75077 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1876.g75077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75078 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1876.g75078 ⟨a75077, a75076, a75074, trivial⟩

theorem a75079 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1876.g75079 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75080 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1877.g75080 ⟨trivial, trivial, a75079, trivial⟩

theorem a75081 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1877.g75081 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75082 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 57 Block1877.g75082 ⟨trivial, trivial, trivial, a75081, a75080, trivial, trivial⟩

theorem a75083 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1877.g75083 ⟨trivial, trivial, trivial⟩

theorem a75084 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75084 ⟨trivial, a75083, trivial⟩

theorem a75085 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1877.g75085 ⟨trivial, trivial, trivial⟩

theorem a75086 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75086 ⟨trivial, a75085, trivial⟩

theorem a75087 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75087 ⟨trivial, a75086, trivial⟩

theorem a75088 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75088 ⟨trivial, a75087, trivial⟩

theorem a75089 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1877.g75089 ⟨trivial, a75088, trivial, a75084, trivial⟩

theorem a75090 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1877.g75090 ⟨trivial, trivial, trivial, trivial⟩

theorem a75091 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75091 ⟨trivial, a75090, trivial⟩

theorem a75092 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75092 ⟨trivial, a75091, trivial⟩

theorem a75093 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75093 ⟨trivial, a75092, trivial⟩

theorem a75094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1877.g75094 ⟨a75093, trivial⟩

theorem a75095 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1877.g75095 ⟨trivial, a75094, trivial, trivial⟩

theorem a75096 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75096 ⟨trivial, a75095, trivial⟩

theorem a75097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1877.g75097 ⟨trivial, trivial, trivial, trivial⟩

theorem a75098 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1877.g75098 ⟨a75097, a75096, trivial⟩

theorem a75099 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1877.g75099 ⟨trivial, trivial, trivial, trivial⟩

theorem a75100 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1877.g75100 ⟨a75099, a75098, trivial⟩

theorem a75101 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1877.g75101 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75102 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1877.g75102 ⟨a75101, a75100, trivial⟩

theorem a75103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1877.g75103 ⟨trivial, trivial, trivial⟩

theorem a75104 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75104 ⟨trivial, a75103, trivial⟩

theorem a75105 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1877.g75105 ⟨trivial, trivial, trivial, trivial⟩

theorem a75106 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75106 ⟨trivial, a75105, trivial⟩

theorem a75107 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1877.g75107 ⟨trivial, a75106, trivial, trivial, trivial, trivial, trivial⟩

theorem a75108 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1877.g75108 ⟨a75107, a75104, a75102, trivial⟩

theorem a75109 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75109 ⟨trivial, a75108, trivial⟩

theorem a75110 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1877.g75110 ⟨trivial, trivial, trivial⟩

theorem a75111 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1877.g75111 ⟨trivial, trivial, a75110, trivial⟩

theorem a75112 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1877.g75112 ⟨trivial, trivial, trivial, a75111, trivial⟩

theorem a75113 : GoodAt (mkPar 12 5) tab12 [4, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1877.g75113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75114 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1877.g75114 ⟨trivial, trivial, trivial, trivial⟩

theorem a75115 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 61 Block1877.g75115 ⟨trivial, trivial, trivial, trivial, a75114, trivial, trivial⟩

theorem a75116 : GoodAt (mkPar 12 5) tab12 [2, 7, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1877.g75116 ⟨trivial, trivial, trivial⟩

theorem a75117 : GoodAt (mkPar 12 5) tab12 [7, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1877.g75117 ⟨trivial, a75116, trivial, trivial, trivial⟩

theorem a75118 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1877.g75118 ⟨trivial, trivial, trivial⟩

theorem a75119 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1877.g75119 ⟨trivial, a75118, trivial⟩

theorem a75120 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1878.g75120 ⟨trivial, trivial, a75119, trivial⟩

theorem a75121 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1878.g75121 ⟨trivial, trivial, trivial, trivial⟩

theorem a75122 : GoodAt (mkPar 12 5) tab12 [2, 0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1878.g75122 ⟨trivial, a75121, trivial⟩

theorem a75123 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1878.g75123 ⟨trivial, a75122, trivial, a75120, trivial⟩

theorem a75124 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1878.g75124 ⟨trivial, a75123, trivial⟩

theorem a75125 : GoodAt (mkPar 12 5) tab12 [10, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block1878.g75125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75126 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 334 Block1878.g75126 ⟨a75125, a75124, trivial, a75117, trivial, a75115, a75113, trivial, trivial, trivial, a75112, trivial⟩

theorem a75127 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block1878.g75127 ⟨a75126, a75109, trivial, a75089, a75082, trivial, trivial, a75078, trivial⟩

theorem a75128 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1878.g75128 ⟨a75127, a75060, a75010, trivial⟩

theorem a75129 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1878.g75129 ⟨trivial, trivial, trivial⟩

theorem a75130 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1878.g75130 ⟨trivial, a75129, trivial, trivial, trivial, trivial⟩

theorem a75131 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1878.g75131 ⟨a75130, trivial, trivial⟩

theorem a75132 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1878.g75132 ⟨trivial, trivial, trivial⟩

theorem a75133 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1878.g75133 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75134 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1878.g75134 ⟨a75133, a75132, trivial⟩

theorem a75135 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1878.g75135 ⟨trivial, trivial, trivial⟩

theorem a75136 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1878.g75136 ⟨trivial, trivial, trivial⟩

theorem a75137 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1878.g75137 ⟨trivial, a75136, trivial⟩

theorem a75138 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1878.g75138 ⟨trivial, a75137, trivial, trivial, trivial, trivial⟩

theorem a75139 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1878.g75139 ⟨a75138, a75135, trivial⟩

theorem a75140 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1878.g75140 ⟨trivial, a75139, trivial⟩

theorem a75141 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1878.g75141 ⟨trivial, a75140, trivial, a75134, trivial⟩

theorem a75142 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1878.g75142 ⟨trivial, trivial, trivial⟩

theorem a75143 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1878.g75143 ⟨trivial, trivial, trivial⟩

theorem a75144 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1878.g75144 ⟨trivial, a75143, trivial, trivial, trivial, trivial⟩

theorem a75145 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1878.g75145 ⟨a75144, a75142, trivial⟩

theorem a75146 : GoodAt (mkPar 12 5) tab12 [3, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1878.g75146 ⟨trivial, a75145, trivial⟩

theorem a75147 : GoodAt (mkPar 12 5) tab12 [4, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1878.g75147 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75148 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 4 Block1878.g75148 ⟨a75147, a75146, trivial, a75141, a75131, trivial⟩

theorem a75149 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1878.g75149 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75150 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1878.g75150 ⟨a75149, trivial, trivial⟩

theorem a75151 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1878.g75151 ⟨a75150, trivial, trivial⟩

theorem a75152 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1878.g75152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75153 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1878.g75153 ⟨a75152, a75151, trivial⟩

theorem a75154 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1878.g75154 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75155 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1878.g75155 ⟨a75154, trivial, trivial⟩

theorem a75156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1878.g75156 ⟨trivial, a75155, trivial⟩

theorem a75157 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1878.g75157 ⟨trivial, a75156, trivial⟩

theorem a75158 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1878.g75158 ⟨trivial, trivial, trivial, trivial⟩

theorem a75159 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1878.g75159 ⟨trivial, a75158, trivial⟩

theorem a75160 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1879.g75160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75161 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 15 Block1879.g75161 ⟨a75160, a75159, trivial, trivial, trivial, trivial, trivial⟩

theorem a75162 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1879.g75162 ⟨a75161, a75157, a75153, trivial⟩

theorem a75163 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1879.g75163 ⟨trivial, trivial, trivial, trivial⟩

theorem a75164 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1879.g75164 ⟨a75163, trivial, trivial⟩

theorem a75165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1879.g75165 ⟨trivial, trivial, trivial, trivial⟩

theorem a75166 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1879.g75166 ⟨trivial, trivial, trivial⟩

theorem a75167 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1879.g75167 ⟨a75166, trivial⟩

theorem a75168 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1879.g75168 ⟨trivial, a75167, trivial, trivial, trivial⟩

theorem a75169 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1879.g75169 ⟨a75168, a75165, trivial⟩

theorem a75170 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1879.g75170 ⟨a75169, trivial⟩

theorem a75171 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1879.g75171 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75172 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1879.g75172 ⟨a75171, trivial, trivial⟩

theorem a75173 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1879.g75173 ⟨a75172, a75170, trivial⟩

theorem a75174 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1879.g75174 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75175 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1879.g75175 ⟨a75174, a75173, trivial⟩

theorem a75176 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1879.g75176 ⟨trivial, trivial, trivial, trivial⟩

theorem a75177 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1879.g75177 ⟨a75176, trivial⟩

theorem a75178 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1879.g75178 ⟨trivial, a75177, trivial⟩

theorem a75179 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1879.g75179 ⟨trivial, a75178, trivial⟩

theorem a75180 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1879.g75180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75181 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1879.g75181 ⟨a75180, a75179, trivial, trivial⟩

theorem a75182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1879.g75182 ⟨a75181, trivial, trivial⟩

theorem a75183 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1879.g75183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75184 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1879.g75184 ⟨a75183, trivial, trivial, trivial, trivial⟩

theorem a75185 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1879.g75185 ⟨a75184, a75182, trivial⟩

theorem a75186 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1879.g75186 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75187 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1879.g75187 ⟨a75186, a75185, trivial⟩

theorem a75188 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1879.g75188 ⟨trivial, a75187, trivial⟩

theorem a75189 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1879.g75189 ⟨trivial, trivial, trivial, trivial⟩

theorem a75190 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1879.g75190 ⟨trivial, trivial, trivial⟩

theorem a75191 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1879.g75191 ⟨trivial, trivial, trivial⟩

theorem a75192 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1879.g75192 ⟨trivial, a75191, a75190, trivial⟩

theorem a75193 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1879.g75193 ⟨trivial, a75192, trivial⟩

theorem a75194 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1879.g75194 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75195 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1879.g75195 ⟨a75194, a75193, trivial, trivial, trivial, a75189, trivial⟩

theorem a75196 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1879.g75196 ⟨a75195, a75188, a75175, trivial⟩

theorem a75197 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1879.g75197 ⟨trivial, a75196, trivial⟩

theorem a75198 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1879.g75198 ⟨trivial, trivial, trivial, trivial⟩

theorem a75199 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1879.g75199 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
