module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0752
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0753
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0754
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0755
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0187

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a30080 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0752.g30080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a30079, trivial⟩

theorem a30081 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0752.g30081 ⟨a30080, a30078, trivial, trivial, trivial⟩

theorem a30082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0752.g30082 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30083 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0752.g30083 ⟨trivial, trivial, trivial⟩

theorem a30084 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0752.g30084 ⟨trivial, a30083, trivial, trivial, trivial, trivial, a30082, trivial⟩

theorem a30085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0752.g30085 ⟨a30084, a30081, trivial⟩

theorem a30086 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30086 ⟨trivial, a30085, trivial⟩

theorem a30087 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0752.g30087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30088 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0752.g30088 ⟨trivial, trivial, a30087, trivial⟩

theorem a30089 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0752.g30089 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30090 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0752.g30090 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30091 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30091 ⟨trivial, a30090, trivial⟩

theorem a30092 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0752.g30092 ⟨trivial, a30091, a30089, trivial⟩

theorem a30093 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30093 ⟨trivial, a30092, trivial⟩

theorem a30094 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0752.g30094 ⟨trivial, a30093, trivial, trivial, trivial, trivial, a30088, trivial⟩

theorem a30095 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0752.g30095 ⟨a30094, a30086, trivial, trivial⟩

theorem a30096 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30096 ⟨trivial, a30095, trivial⟩

theorem a30097 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0752.g30097 ⟨trivial, trivial, trivial, trivial⟩

theorem a30098 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0752.g30098 ⟨a30097, a30096, a30077, trivial⟩

theorem a30099 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0752.g30099 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30100 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0752.g30100 ⟨trivial, trivial, a30099, trivial⟩

theorem a30101 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0752.g30101 ⟨trivial, trivial, trivial⟩

theorem a30102 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0752.g30102 ⟨trivial, a30101, trivial, trivial⟩

theorem a30103 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0752.g30103 ⟨trivial, trivial, a30102, trivial⟩

theorem a30104 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0752.g30104 ⟨trivial, trivial, trivial⟩

theorem a30105 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30105 ⟨trivial, a30104, trivial⟩

theorem a30106 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0752.g30106 ⟨trivial, a30105, trivial, trivial⟩

theorem a30107 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0752.g30107 ⟨trivial, trivial, trivial, trivial⟩

theorem a30108 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30108 ⟨trivial, a30107, trivial⟩

theorem a30109 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0752.g30109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30110 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0752.g30110 ⟨a30109, a30108, trivial, trivial, trivial, trivial⟩

theorem a30111 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30111 ⟨trivial, a30110, trivial⟩

theorem a30112 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30112 ⟨trivial, a30111, trivial⟩

theorem a30113 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0752.g30113 ⟨trivial, trivial, trivial⟩

theorem a30114 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0752.g30114 ⟨a30113, trivial⟩

theorem a30115 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 255 Block0752.g30115 ⟨a30114, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30116 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0752.g30116 ⟨a30115, a30112, a30106, a30103, trivial, trivial, a30100, trivial⟩

theorem a30117 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0752.g30117 ⟨a30116, trivial, trivial⟩

theorem a30118 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0752.g30118 ⟨trivial, a30117, trivial⟩

theorem a30119 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0752.g30119 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30120 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0753.g30120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30121 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0753.g30121 ⟨a30120, trivial, a30119, trivial⟩

theorem a30122 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30122 ⟨trivial, a30121, trivial⟩

theorem a30123 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0753.g30123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30124 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0753.g30124 ⟨a30123, a30122, trivial, trivial, trivial⟩

theorem a30125 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0753.g30125 ⟨trivial, trivial, trivial, trivial⟩

theorem a30126 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0753.g30126 ⟨trivial, trivial, a30125, trivial⟩

theorem a30127 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0753.g30127 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30128 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0753.g30128 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30129 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0753.g30129 ⟨a30128, trivial, a30127, trivial⟩

theorem a30130 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30130 ⟨trivial, a30129, trivial⟩

theorem a30131 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0753.g30131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30132 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0753.g30132 ⟨a30131, a30130, trivial, trivial, trivial⟩

theorem a30133 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30133 ⟨trivial, a30132, trivial⟩

theorem a30134 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0753.g30134 ⟨trivial, a30133, trivial, trivial⟩

theorem a30135 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0753.g30135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30136 ⟨trivial, a30135, trivial⟩

theorem a30137 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30137 ⟨trivial, a30136, trivial⟩

theorem a30138 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0753.g30138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30139 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0753.g30139 ⟨a30138, a30137, trivial, trivial⟩

theorem a30140 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30140 ⟨trivial, a30139, trivial⟩

theorem a30141 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0753.g30141 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30142 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0753.g30142 ⟨a30141, a30140, a30134, a30126, trivial, trivial, trivial, a30124, trivial⟩

theorem a30143 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0753.g30143 ⟨a30142, a30118, a30098, trivial, trivial, a30072, trivial⟩

theorem a30144 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0753.g30144 ⟨a30143, a30024, trivial⟩

theorem a30145 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0753.g30145 ⟨trivial, trivial, trivial⟩

theorem a30146 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30146 ⟨trivial, a30145, trivial⟩

theorem a30147 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0753.g30147 ⟨trivial, a30146, trivial, trivial⟩

theorem a30148 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0753.g30148 ⟨trivial, a30147, trivial, trivial, trivial, trivial, trivial⟩

theorem a30149 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0753.g30149 ⟨a30148, trivial, trivial⟩

theorem a30150 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0753.g30150 ⟨trivial, trivial, trivial, trivial⟩

theorem a30151 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0753.g30151 ⟨trivial, trivial, trivial, trivial, trivial, a30150, trivial⟩

theorem a30152 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0753.g30152 ⟨a30151, a30149, trivial⟩

theorem a30153 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30153 ⟨trivial, a30152, trivial⟩

theorem a30154 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0753.g30154 ⟨a30153, a30144, trivial⟩

theorem a30155 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0753.g30155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30156 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0753.g30156 ⟨trivial, a30155, trivial⟩

theorem a30157 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0753.g30157 ⟨trivial, trivial, trivial⟩

theorem a30158 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0753.g30158 ⟨trivial, a30157, trivial, trivial, trivial, trivial⟩

theorem a30159 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0753.g30159 ⟨trivial, trivial, trivial, a30158, trivial⟩

theorem a30160 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0754.g30160 ⟨trivial, trivial, trivial⟩

theorem a30161 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0754.g30161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30162 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30162 ⟨trivial, a30161, trivial⟩

theorem a30163 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30163 ⟨trivial, a30162, trivial⟩

theorem a30164 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0754.g30164 ⟨trivial, a30163, trivial, a30160, trivial⟩

theorem a30165 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0754.g30165 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30166 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30166 ⟨trivial, a30165, trivial⟩

theorem a30167 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30167 ⟨trivial, a30166, trivial⟩

theorem a30168 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0754.g30168 ⟨trivial, a30167, a30164, trivial, trivial⟩

theorem a30169 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0754.g30169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30170 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0754.g30170 ⟨a30169, a30168, a30159, trivial, trivial, a30156, trivial⟩

theorem a30171 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0754.g30171 ⟨a30170, trivial, trivial⟩

theorem a30172 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0754.g30172 ⟨trivial, trivial, trivial⟩

theorem a30173 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30173 ⟨trivial, a30172, trivial⟩

theorem a30174 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0754.g30174 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30175 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0754.g30175 ⟨a30174, a30173, trivial, trivial⟩

theorem a30176 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0754.g30176 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30177 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0754.g30177 ⟨trivial, trivial, trivial, a30176, trivial, trivial⟩

theorem a30178 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0754.g30178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30179 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0754.g30179 ⟨a30178, trivial, trivial⟩

theorem a30180 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30180 ⟨trivial, a30179, trivial⟩

theorem a30181 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0754.g30181 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30182 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0754.g30182 ⟨a30181, a30180, trivial, a30177, trivial, trivial, a30175, trivial⟩

theorem a30183 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0754.g30183 ⟨a30182, a30171, trivial⟩

theorem a30184 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0754.g30184 ⟨trivial, trivial, trivial⟩

theorem a30185 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30185 ⟨trivial, a30184, trivial⟩

theorem a30186 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0754.g30186 ⟨trivial, a30185, trivial, trivial⟩

theorem a30187 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30187 ⟨trivial, a30186, trivial⟩

theorem a30188 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0754.g30188 ⟨trivial, trivial, a30187, trivial⟩

theorem a30189 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0754.g30189 ⟨trivial, trivial, trivial⟩

theorem a30190 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30190 ⟨trivial, a30189, trivial⟩

theorem a30191 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0754.g30191 ⟨trivial, a30190, trivial, trivial⟩

theorem a30192 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30192 ⟨trivial, a30191, trivial⟩

theorem a30193 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30193 ⟨trivial, a30192, trivial⟩

theorem a30194 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0754.g30194 ⟨trivial, a30193, a30188, trivial, trivial⟩

theorem a30195 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0754.g30195 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30196 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0754.g30196 ⟨a30195, trivial, trivial⟩

theorem a30197 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0754.g30197 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30198 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0754.g30198 ⟨a30197, trivial, trivial⟩

theorem a30199 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0754.g30199 ⟨trivial, a30198, trivial⟩

theorem a30200 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0755.g30200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30201 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0755.g30201 ⟨a30200, a30199, a30196, trivial⟩

theorem a30202 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0755.g30202 ⟨trivial, trivial, trivial, trivial⟩

theorem a30203 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30203 ⟨trivial, a30202, trivial⟩

theorem a30204 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0755.g30204 ⟨a30203, trivial⟩

theorem a30205 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0755.g30205 ⟨trivial, trivial, trivial, trivial⟩

theorem a30206 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0755.g30206 ⟨trivial, trivial, trivial, trivial⟩

theorem a30207 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30207 ⟨trivial, a30206, trivial⟩

theorem a30208 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0755.g30208 ⟨trivial, a30207, a30205, trivial⟩

theorem a30209 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0755.g30209 ⟨a30208, a30204, a30201, trivial⟩

theorem a30210 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0755.g30210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30211 ⟨trivial, a30210, trivial⟩

theorem a30212 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0755.g30212 ⟨trivial, trivial, trivial, trivial⟩

theorem a30213 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30213 ⟨trivial, a30212, trivial⟩

theorem a30214 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0755.g30214 ⟨trivial, a30213, trivial, trivial, trivial⟩

theorem a30215 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0755.g30215 ⟨trivial, trivial, trivial, a30214, trivial⟩

theorem a30216 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0755.g30216 ⟨trivial, trivial, trivial⟩

theorem a30217 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0755.g30217 ⟨trivial, trivial, a30216, trivial⟩

theorem a30218 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0755.g30218 ⟨trivial, trivial, trivial⟩

theorem a30219 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30219 ⟨trivial, a30218, trivial⟩

theorem a30220 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0755.g30220 ⟨trivial, a30219, a30217, trivial, trivial⟩

theorem a30221 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0755.g30221 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30222 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0755.g30222 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30223 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0755.g30223 ⟨a30222, a30221, trivial⟩

theorem a30224 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30224 ⟨trivial, a30223, trivial⟩

theorem a30225 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0755.g30225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30226 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0755.g30226 ⟨a30225, a30224, a30220, a30215, trivial, trivial, a30211, trivial⟩

theorem a30227 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0755.g30227 ⟨a30226, trivial, trivial⟩

theorem a30228 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0755.g30228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30229 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0755.g30229 ⟨trivial, trivial, a30228, trivial⟩

theorem a30230 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0755.g30230 ⟨trivial, trivial, trivial, trivial⟩

theorem a30231 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30231 ⟨trivial, a30230, trivial⟩

theorem a30232 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0755.g30232 ⟨trivial, a30231, trivial, trivial⟩

theorem a30233 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0755.g30233 ⟨trivial, trivial, a30232, trivial⟩

theorem a30234 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0755.g30234 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30235 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30235 ⟨trivial, a30234, trivial⟩

theorem a30236 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30236 ⟨trivial, a30235, trivial⟩

theorem a30237 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30237 ⟨trivial, a30236, trivial⟩

theorem a30238 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0755.g30238 ⟨trivial, trivial, trivial⟩

theorem a30239 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 5, 3, 0, 0, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0755.g30239 ⟨trivial, a30238, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
