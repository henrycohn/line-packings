module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0452
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0453
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0454
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0455
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0112

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a18080 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0452.g18080 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18081 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0452.g18081 ⟨a18080, a18079, trivial⟩

theorem a18082 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0452.g18082 ⟨trivial, a18081, trivial⟩

theorem a18083 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0452.g18083 ⟨a18082, a18074, trivial⟩

theorem a18084 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0452.g18084 ⟨trivial, trivial, trivial, trivial⟩

theorem a18085 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0452.g18085 ⟨trivial, trivial, trivial, trivial⟩

theorem a18086 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0452.g18086 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18087 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0452.g18087 ⟨trivial, a18086, trivial⟩

theorem a18088 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0452.g18088 ⟨trivial, a18087, trivial, trivial, trivial⟩

theorem a18089 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0452.g18089 ⟨trivial, a18088, trivial⟩

theorem a18090 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0452.g18090 ⟨trivial, a18089, trivial, trivial, a18085, trivial⟩

theorem a18091 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0452.g18091 ⟨a18090, a18084, trivial⟩

theorem a18092 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0452.g18092 ⟨a18091, trivial⟩

theorem a18093 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0452.g18093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18094 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0452.g18094 ⟨trivial, a18093, trivial⟩

theorem a18095 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0452.g18095 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18096 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0452.g18096 ⟨a18095, a18094, trivial, trivial, trivial⟩

theorem a18097 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0452.g18097 ⟨trivial, trivial, a18096, trivial⟩

theorem a18098 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0452.g18098 ⟨trivial, trivial, a18097, trivial⟩

theorem a18099 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0452.g18099 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18100 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0452.g18100 ⟨trivial, trivial, trivial, trivial, trivial, a18099, trivial⟩

theorem a18101 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0452.g18101 ⟨a18100, a18098, trivial⟩

theorem a18102 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0452.g18102 ⟨trivial, trivial, trivial, trivial⟩

theorem a18103 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0452.g18103 ⟨trivial, a18102, trivial⟩

theorem a18104 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0452.g18104 ⟨trivial, a18103, trivial, trivial, trivial⟩

theorem a18105 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0452.g18105 ⟨trivial, trivial, trivial, trivial⟩

theorem a18106 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0452.g18106 ⟨trivial, a18105, trivial⟩

theorem a18107 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0452.g18107 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18108 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0452.g18108 ⟨a18107, a18106, trivial, a18104, trivial⟩

theorem a18109 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0452.g18109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18110 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0452.g18110 ⟨trivial, trivial, a18109, trivial⟩

theorem a18111 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0452.g18111 ⟨trivial, trivial, trivial, trivial⟩

theorem a18112 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0452.g18112 ⟨trivial, trivial, trivial⟩

theorem a18113 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0452.g18113 ⟨trivial, a18112, trivial, trivial, trivial, trivial, trivial⟩

theorem a18114 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0452.g18114 ⟨a18113, a18111, a18110, trivial⟩

theorem a18115 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0452.g18115 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18116 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0452.g18116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18117 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0452.g18117 ⟨trivial, a18116, trivial⟩

theorem a18118 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0452.g18118 ⟨trivial, a18117, trivial, trivial, trivial, a18115, trivial⟩

theorem a18119 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0452.g18119 ⟨a18118, a18114, trivial⟩

theorem a18120 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0453.g18120 ⟨trivial, a18119, trivial⟩

theorem a18121 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0453.g18121 ⟨trivial, trivial, trivial, trivial⟩

theorem a18122 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0453.g18122 ⟨trivial, trivial, a18121, trivial⟩

theorem a18123 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0453.g18123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18124 : GoodAt (mkPar 10 4) tab10 [2, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0453.g18124 ⟨trivial, trivial, trivial, a18123, trivial⟩

theorem a18125 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0453.g18125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18126 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0453.g18126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18127 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0453.g18127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18128 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0453.g18128 ⟨trivial, a18127, trivial⟩

theorem a18129 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0453.g18129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18130 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0453.g18130 ⟨a18129, a18128, a18126, trivial⟩

theorem a18131 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0453.g18131 ⟨trivial, a18130, trivial⟩

theorem a18132 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0453.g18132 ⟨trivial, trivial, trivial, trivial⟩

theorem a18133 : GoodAt (mkPar 10 4) tab10 [5, 6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0453.g18133 ⟨a18132, trivial⟩

theorem a18134 : GoodAt (mkPar 10 4) tab10 [6, 4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block0453.g18134 ⟨a18133, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18135 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 18 Block0453.g18135 ⟨a18134, a18131, trivial, a18125, a18124, trivial, a18122, trivial⟩

theorem a18136 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0453.g18136 ⟨a18135, a18120, a18108, trivial, a18101, trivial⟩

theorem a18137 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0453.g18137 ⟨a18136, a18092, trivial⟩

theorem a18138 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0453.g18138 ⟨trivial, trivial, trivial⟩

theorem a18139 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0453.g18139 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18140 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0453.g18140 ⟨trivial, a18139, trivial⟩

theorem a18141 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0453.g18141 ⟨trivial, a18140, trivial, trivial, trivial, trivial⟩

theorem a18142 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0453.g18142 ⟨a18141, trivial, trivial, trivial⟩

theorem a18143 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0453.g18143 ⟨a18142, a18138, trivial⟩

theorem a18144 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0453.g18144 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18145 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0453.g18145 ⟨a18144, trivial, trivial, trivial⟩

theorem a18146 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0453.g18146 ⟨a18145, a18143, trivial⟩

theorem a18147 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0453.g18147 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18148 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0453.g18148 ⟨a18147, trivial, trivial, trivial⟩

theorem a18149 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0453.g18149 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18150 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0453.g18150 ⟨a18149, trivial, a18148, trivial⟩

theorem a18151 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0453.g18151 ⟨trivial, trivial, trivial⟩

theorem a18152 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0453.g18152 ⟨trivial, a18151, trivial, trivial⟩

theorem a18153 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0453.g18153 ⟨trivial, trivial, a18152, trivial⟩

theorem a18154 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0453.g18154 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18155 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0453.g18155 ⟨a18154, trivial, trivial, trivial⟩

theorem a18156 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0453.g18156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18157 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0453.g18157 ⟨a18156, a18155, trivial⟩

theorem a18158 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0453.g18158 ⟨trivial, a18157, trivial⟩

theorem a18159 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0453.g18159 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18160 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0454.g18160 ⟨trivial, trivial, trivial, a18159, trivial⟩

theorem a18161 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0454.g18161 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18162 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0454.g18162 ⟨trivial, trivial, a18161, trivial⟩

theorem a18163 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0454.g18163 ⟨trivial, a18162, trivial⟩

theorem a18164 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0454.g18164 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18165 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0454.g18165 ⟨a18164, a18163, trivial, trivial, trivial, trivial, trivial, a18160, trivial⟩

theorem a18166 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0454.g18166 ⟨a18165, a18158, a18153, trivial, trivial, a18150, trivial⟩

theorem a18167 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0454.g18167 ⟨a18166, a18146, trivial⟩

theorem a18168 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0454.g18168 ⟨trivial, trivial, trivial⟩

theorem a18169 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0454.g18169 ⟨trivial, a18168, trivial⟩

theorem a18170 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0454.g18170 ⟨a18169, a18167, trivial⟩

theorem a18171 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0454.g18171 ⟨trivial, trivial, trivial⟩

theorem a18172 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0454.g18172 ⟨trivial, a18171, trivial⟩

theorem a18173 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0454.g18173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18174 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0454.g18174 ⟨a18173, a18172, trivial⟩

theorem a18175 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0454.g18175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18176 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0454.g18176 ⟨a18175, trivial, trivial, trivial⟩

theorem a18177 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0454.g18177 ⟨trivial, trivial, a18176, trivial⟩

theorem a18178 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0454.g18178 ⟨trivial, trivial, a18177, trivial⟩

theorem a18179 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0454.g18179 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18180 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0454.g18180 ⟨a18179, a18178, trivial⟩

theorem a18181 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0454.g18181 ⟨trivial, a18180, trivial⟩

theorem a18182 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0454.g18182 ⟨trivial, trivial, trivial, trivial⟩

theorem a18183 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0454.g18183 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18184 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0454.g18184 ⟨trivial, trivial, trivial, trivial⟩

theorem a18185 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0454.g18185 ⟨trivial, trivial, a18184, trivial⟩

theorem a18186 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0454.g18186 ⟨trivial, a18185, trivial⟩

theorem a18187 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block0454.g18187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18188 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 54 Block0454.g18188 ⟨a18187, a18186, trivial, trivial, a18183, trivial, trivial, a18182, trivial⟩

theorem a18189 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0454.g18189 ⟨a18188, a18181, a18174, trivial⟩

theorem a18190 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0454.g18190 ⟨trivial, trivial, trivial⟩

theorem a18191 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0454.g18191 ⟨trivial, a18190, trivial⟩

theorem a18192 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0454.g18192 ⟨trivial, a18191, trivial, trivial, trivial⟩

theorem a18193 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0454.g18193 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18194 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0454.g18194 ⟨a18193, trivial, trivial⟩

theorem a18195 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0454.g18195 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18196 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0454.g18196 ⟨a18195, a18194, trivial⟩

theorem a18197 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0454.g18197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18198 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0454.g18198 ⟨a18197, trivial, trivial, trivial⟩

theorem a18199 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0454.g18199 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18200 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0455.g18200 ⟨trivial, trivial, trivial, trivial, trivial, a18199, trivial⟩

theorem a18201 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0455.g18201 ⟨a18200, a18198, trivial⟩

theorem a18202 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0455.g18202 ⟨trivial, a18201, trivial⟩

theorem a18203 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0455.g18203 ⟨trivial, trivial, trivial, trivial⟩

theorem a18204 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0455.g18204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18205 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0455.g18205 ⟨trivial, trivial, a18204, trivial⟩

theorem a18206 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0455.g18206 ⟨trivial, a18205, trivial⟩

theorem a18207 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0455.g18207 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18208 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0455.g18208 ⟨a18207, a18206, trivial, trivial, trivial, trivial, a18203, trivial⟩

theorem a18209 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0455.g18209 ⟨a18208, a18202, a18196, trivial⟩

theorem a18210 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0455.g18210 ⟨trivial, a18209, trivial⟩

theorem a18211 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0455.g18211 ⟨trivial, trivial, trivial, trivial⟩

theorem a18212 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0455.g18212 ⟨trivial, trivial, a18211, trivial⟩

theorem a18213 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0455.g18213 ⟨trivial, a18212, trivial⟩

theorem a18214 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0455.g18214 ⟨trivial, a18213, trivial, trivial, trivial⟩

theorem a18215 : GoodAt (mkPar 10 4) tab10 [0, 3, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0455.g18215 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18216 : GoodAt (mkPar 10 4) tab10 [3, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0455.g18216 ⟨trivial, trivial, trivial, a18215, trivial⟩

theorem a18217 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0455.g18217 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18218 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0455.g18218 ⟨trivial, trivial, trivial, trivial⟩

theorem a18219 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0455.g18219 ⟨trivial, trivial, a18218, trivial⟩

theorem a18220 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0455.g18220 ⟨trivial, a18219, trivial⟩

theorem a18221 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0455.g18221 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18222 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0455.g18222 ⟨a18221, a18220, trivial, trivial, trivial⟩

theorem a18223 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0455.g18223 ⟨trivial, a18222, trivial⟩

theorem a18224 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0455.g18224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18225 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block0455.g18225 ⟨a18224, a18223, trivial, a18217, a18216, trivial, trivial, a18214, trivial⟩

theorem a18226 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block0455.g18226 ⟨a18225, a18210, trivial, a18192, trivial, trivial, a18189, trivial⟩

theorem a18227 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0455.g18227 ⟨a18226, a18170, a18137, trivial⟩

theorem a18228 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0455.g18228 ⟨trivial, trivial, trivial⟩

theorem a18229 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0455.g18229 ⟨a18228, trivial⟩

theorem a18230 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0455.g18230 ⟨trivial, trivial, trivial⟩

theorem a18231 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0455.g18231 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18232 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0455.g18232 ⟨a18231, trivial, trivial, trivial, trivial, trivial⟩

theorem a18233 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0455.g18233 ⟨a18232, a18230, trivial⟩

theorem a18234 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0455.g18234 ⟨trivial, a18233, trivial⟩

theorem a18235 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0455.g18235 ⟨trivial, trivial, trivial⟩

theorem a18236 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0455.g18236 ⟨trivial, trivial, trivial, trivial⟩

theorem a18237 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0455.g18237 ⟨trivial, a18236, trivial⟩

theorem a18238 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0455.g18238 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18239 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0455.g18239 ⟨a18238, a18237, trivial, trivial, a18235, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
