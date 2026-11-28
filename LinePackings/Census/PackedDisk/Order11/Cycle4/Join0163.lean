module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0652
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0653
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0654
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0655
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0162

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a26080 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0652.g26080 ⟨a26079, a26076, trivial⟩

theorem a26081 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0652.g26081 ⟨trivial, trivial, trivial⟩

theorem a26082 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0652.g26082 ⟨trivial, a26081, trivial⟩

theorem a26083 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0652.g26083 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26084 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0652.g26084 ⟨a26083, a26082, trivial, trivial⟩

theorem a26085 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0652.g26085 ⟨trivial, a26084, trivial⟩

theorem a26086 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0652.g26086 ⟨trivial, trivial, trivial, trivial⟩

theorem a26087 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0652.g26087 ⟨a26086, a26085, trivial⟩

theorem a26088 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0652.g26088 ⟨a26087, a26080, trivial⟩

theorem a26089 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0652.g26089 ⟨trivial, trivial, trivial⟩

theorem a26090 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0652.g26090 ⟨trivial, trivial, trivial, trivial⟩

theorem a26091 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0652.g26091 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26092 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0652.g26092 ⟨a26091, a26090, trivial⟩

theorem a26093 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0652.g26093 ⟨trivial, trivial, trivial⟩

theorem a26094 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0652.g26094 ⟨trivial, trivial, trivial, trivial⟩

theorem a26095 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0652.g26095 ⟨trivial, trivial, trivial, a26094, trivial⟩

theorem a26096 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0652.g26096 ⟨a26095, a26093, trivial, a26092, trivial⟩

theorem a26097 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0652.g26097 ⟨a26096, a26089, trivial, trivial⟩

theorem a26098 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0652.g26098 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26099 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0652.g26099 ⟨a26098, trivial, trivial, trivial⟩

theorem a26100 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0652.g26100 ⟨trivial, a26099, trivial⟩

theorem a26101 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0652.g26101 ⟨trivial, trivial, trivial⟩

theorem a26102 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0652.g26102 ⟨trivial, a26101, trivial⟩

theorem a26103 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0652.g26103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26104 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0652.g26104 ⟨a26103, a26102, trivial, trivial, trivial⟩

theorem a26105 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0652.g26105 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26106 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0652.g26106 ⟨trivial, a26105, trivial⟩

theorem a26107 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0652.g26107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26108 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0652.g26108 ⟨trivial, trivial, trivial, trivial, a26107, trivial⟩

theorem a26109 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0652.g26109 ⟨a26108, a26106, trivial, trivial, a26104, trivial⟩

theorem a26110 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0652.g26110 ⟨a26109, a26100, trivial, trivial⟩

theorem a26111 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0652.g26111 ⟨a26110, a26097, trivial⟩

theorem a26112 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0652.g26112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26113 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0652.g26113 ⟨a26112, trivial, trivial, trivial⟩

theorem a26114 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0652.g26114 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26115 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0652.g26115 ⟨a26114, trivial, trivial⟩

theorem a26116 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0652.g26116 ⟨trivial, a26115, trivial⟩

theorem a26117 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0652.g26117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26118 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0652.g26118 ⟨a26117, trivial, trivial, trivial⟩

theorem a26119 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0652.g26119 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26120 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26120 ⟨trivial, a26119, trivial⟩

theorem a26121 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0653.g26121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26122 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0653.g26122 ⟨a26121, a26120, trivial, trivial, a26118, trivial⟩

theorem a26123 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0653.g26123 ⟨a26122, a26116, a26113, trivial⟩

theorem a26124 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26124 ⟨trivial, a26123, trivial⟩

theorem a26125 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0653.g26125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26126 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0653.g26126 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26127 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0653.g26127 ⟨a26126, trivial, trivial, trivial⟩

theorem a26128 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26128 ⟨trivial, a26127, trivial⟩

theorem a26129 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0653.g26129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26130 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0653.g26130 ⟨a26129, a26128, a26125, trivial⟩

theorem a26131 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0653.g26131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26132 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0653.g26132 ⟨a26131, trivial, trivial, trivial, trivial⟩

theorem a26133 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26133 ⟨trivial, a26132, trivial⟩

theorem a26134 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0653.g26134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26135 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0653.g26135 ⟨a26134, a26133, trivial, trivial, trivial⟩

theorem a26136 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26136 ⟨trivial, a26135, trivial⟩

theorem a26137 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0653.g26137 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26138 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0653.g26138 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26139 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26139 ⟨trivial, a26138, trivial⟩

theorem a26140 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0653.g26140 ⟨trivial, a26139, trivial, trivial, trivial, a26137, trivial⟩

theorem a26141 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0653.g26141 ⟨a26140, a26136, trivial, trivial, trivial, a26130, trivial⟩

theorem a26142 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0653.g26142 ⟨a26141, a26124, trivial, trivial⟩

theorem a26143 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0653.g26143 ⟨a26142, a26111, trivial⟩

theorem a26144 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0653.g26144 ⟨trivial, trivial, trivial⟩

theorem a26145 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26145 ⟨trivial, a26144, trivial⟩

theorem a26146 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0653.g26146 ⟨trivial, trivial, trivial⟩

theorem a26147 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0653.g26147 ⟨trivial, trivial, trivial, trivial⟩

theorem a26148 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26148 ⟨trivial, a26147, trivial⟩

theorem a26149 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0653.g26149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26150 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0653.g26150 ⟨a26149, a26148, trivial, trivial, trivial, a26146, trivial⟩

theorem a26151 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0653.g26151 ⟨a26150, a26145, trivial, trivial, trivial⟩

theorem a26152 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0653.g26152 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26153 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0653.g26153 ⟨trivial, a26152, trivial⟩

theorem a26154 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0653.g26154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26155 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0653.g26155 ⟨a26154, a26153, trivial, trivial, trivial⟩

theorem a26156 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0653.g26156 ⟨a26155, a26151, trivial⟩

theorem a26157 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0653.g26157 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26158 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0653.g26158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26159 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0653.g26159 ⟨a26158, a26157, trivial⟩

theorem a26160 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0654.g26160 ⟨trivial, trivial, trivial, trivial⟩

theorem a26161 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26161 ⟨trivial, a26160, trivial⟩

theorem a26162 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0654.g26162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26163 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0654.g26163 ⟨a26162, a26161, trivial, trivial⟩

theorem a26164 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26164 ⟨trivial, a26163, trivial⟩

theorem a26165 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0654.g26165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26166 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26166 ⟨trivial, a26165, trivial⟩

theorem a26167 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 191 Block0654.g26167 ⟨trivial, a26166, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26168 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0654.g26168 ⟨a26167, a26164, trivial, trivial, a26159, trivial⟩

theorem a26169 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0654.g26169 ⟨a26168, a26156, trivial⟩

theorem a26170 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0654.g26170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26171 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0654.g26171 ⟨a26170, trivial, trivial⟩

theorem a26172 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26172 ⟨trivial, a26171, trivial⟩

theorem a26173 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0654.g26173 ⟨trivial, a26172, trivial, trivial⟩

theorem a26174 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0654.g26174 ⟨trivial, trivial, trivial⟩

theorem a26175 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26175 ⟨trivial, a26174, trivial⟩

theorem a26176 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0654.g26176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26177 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0654.g26177 ⟨a26176, a26175, trivial, trivial, trivial, trivial⟩

theorem a26178 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0654.g26178 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26179 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0654.g26179 ⟨a26178, a26177, trivial⟩

theorem a26180 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0654.g26180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26181 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0654.g26181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26182 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0654.g26182 ⟨a26181, a26180, trivial⟩

theorem a26183 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26183 ⟨trivial, a26182, trivial⟩

theorem a26184 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0654.g26184 ⟨trivial, trivial, trivial, trivial⟩

theorem a26185 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26185 ⟨trivial, a26184, trivial⟩

theorem a26186 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0654.g26186 ⟨trivial, a26185, trivial, trivial, trivial, trivial, trivial⟩

theorem a26187 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0654.g26187 ⟨a26186, a26183, a26179, trivial⟩

theorem a26188 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0654.g26188 ⟨trivial, trivial, trivial, trivial⟩

theorem a26189 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26189 ⟨trivial, a26188, trivial⟩

theorem a26190 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0654.g26190 ⟨trivial, a26189, trivial, trivial⟩

theorem a26191 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0654.g26191 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26192 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0654.g26192 ⟨trivial, trivial, a26191, trivial⟩

theorem a26193 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0654.g26193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26194 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0654.g26194 ⟨a26193, trivial, trivial, trivial⟩

theorem a26195 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26195 ⟨trivial, a26194, trivial⟩

theorem a26196 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0654.g26196 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26197 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0654.g26197 ⟨trivial, a26196, trivial⟩

theorem a26198 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0654.g26198 ⟨trivial, a26197, trivial, trivial, trivial, trivial, trivial⟩

theorem a26199 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0654.g26199 ⟨a26198, a26195, trivial, a26192, trivial⟩

theorem a26200 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26200 ⟨trivial, a26199, trivial⟩

theorem a26201 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0655.g26201 ⟨trivial, trivial, trivial, trivial⟩

theorem a26202 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0655.g26202 ⟨trivial, trivial, trivial, trivial⟩

theorem a26203 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26203 ⟨trivial, a26202, trivial⟩

theorem a26204 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0655.g26204 ⟨trivial, a26203, trivial, a26201, trivial⟩

theorem a26205 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0655.g26205 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26206 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26206 ⟨trivial, a26205, trivial⟩

theorem a26207 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0655.g26207 ⟨trivial, a26206, trivial, trivial, trivial, trivial⟩

theorem a26208 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26208 ⟨trivial, a26207, trivial⟩

theorem a26209 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0655.g26209 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26210 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0655.g26210 ⟨a26209, a26208, trivial, trivial, trivial, trivial, a26204, trivial⟩

theorem a26211 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0655.g26211 ⟨a26210, a26200, trivial, a26190, trivial, trivial, a26187, trivial⟩

theorem a26212 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0655.g26212 ⟨a26211, a26173, trivial, a26169, trivial⟩

theorem a26213 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0655.g26213 ⟨a26212, a26143, trivial⟩

theorem a26214 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0655.g26214 ⟨trivial, trivial, trivial⟩

theorem a26215 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0655.g26215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26216 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0655.g26216 ⟨a26215, trivial, trivial, trivial, trivial⟩

theorem a26217 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0655.g26217 ⟨a26216, a26214, trivial⟩

theorem a26218 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26218 ⟨trivial, a26217, trivial⟩

theorem a26219 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0655.g26219 ⟨a26218, a26213, trivial⟩

theorem a26220 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0655.g26220 ⟨trivial, trivial, trivial⟩

theorem a26221 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0655.g26221 ⟨trivial, trivial, trivial, trivial, a26220, trivial⟩

theorem a26222 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0655.g26222 ⟨a26221, trivial, trivial, trivial, trivial⟩

theorem a26223 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26223 ⟨trivial, a26222, trivial⟩

theorem a26224 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0655.g26224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26225 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0655.g26225 ⟨a26224, trivial, trivial, trivial, trivial, trivial⟩

theorem a26226 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0655.g26226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26227 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26227 ⟨trivial, a26226, trivial⟩

theorem a26228 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0655.g26228 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26229 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0655.g26229 ⟨trivial, trivial, trivial, trivial, a26228, trivial⟩

theorem a26230 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0655.g26230 ⟨a26229, a26227, trivial, trivial, a26225, trivial⟩

theorem a26231 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0655.g26231 ⟨a26230, a26223, trivial, trivial⟩

theorem a26232 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0655.g26232 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26233 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26233 ⟨trivial, a26232, trivial⟩

theorem a26234 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0655.g26234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26235 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0655.g26235 ⟨a26234, a26233, trivial, trivial⟩

theorem a26236 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26236 ⟨trivial, a26235, trivial⟩

theorem a26237 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0655.g26237 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a26238 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0655.g26238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a26239 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0655.g26239 ⟨trivial, a26238, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
