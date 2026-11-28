module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0752
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0753
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0754
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0755
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0184
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0185
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0186
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0187

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a30080 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0752.g30080 ⟨a30079, a30078, trivial, trivial, trivial, trivial, a30072, trivial⟩

theorem a30081 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0752.g30081 ⟨a30080, a30071, a30059, trivial⟩

theorem a30082 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0752.g30082 ⟨trivial, trivial, trivial, trivial⟩

theorem a30083 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0752.g30083 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30084 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0752.g30084 ⟨a30083, trivial, a30082, trivial⟩

theorem a30085 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0752.g30085 ⟨trivial, trivial, a30084, trivial⟩

theorem a30086 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0752.g30086 ⟨trivial, trivial, trivial⟩

theorem a30087 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0752.g30087 ⟨trivial, trivial, a30086, trivial⟩

theorem a30088 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0752.g30088 ⟨trivial, a30087, trivial⟩

theorem a30089 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0752.g30089 ⟨trivial, a30088, a30085, trivial⟩

theorem a30090 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0752.g30090 ⟨trivial, trivial, trivial, trivial⟩

theorem a30091 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0752.g30091 ⟨trivial, a30090, trivial⟩

theorem a30092 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0752.g30092 ⟨trivial, a30091, trivial, trivial, trivial, trivial⟩

theorem a30093 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0752.g30093 ⟨a30092, trivial, trivial⟩

theorem a30094 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0752.g30094 ⟨trivial, trivial, trivial⟩

theorem a30095 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0752.g30095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30096 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0752.g30096 ⟨a30095, a30094, trivial⟩

theorem a30097 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0752.g30097 ⟨trivial, a30096, trivial⟩

theorem a30098 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0752.g30098 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30099 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0752.g30099 ⟨a30098, a30097, trivial, a30093, trivial⟩

theorem a30100 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0752.g30100 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30101 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0752.g30101 ⟨a30100, trivial, trivial⟩

theorem a30102 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0752.g30102 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30103 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0752.g30103 ⟨trivial, a30102, trivial⟩

theorem a30104 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0752.g30104 ⟨trivial, a30103, trivial, trivial, trivial, trivial, trivial⟩

theorem a30105 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0752.g30105 ⟨a30104, trivial, a30101, trivial⟩

theorem a30106 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0752.g30106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30107 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0752.g30107 ⟨a30106, trivial, trivial, trivial⟩

theorem a30108 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0752.g30108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30109 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0752.g30109 ⟨a30108, trivial, trivial⟩

theorem a30110 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0752.g30110 ⟨trivial, a30109, trivial⟩

theorem a30111 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0752.g30111 ⟨trivial, a30110, trivial, trivial⟩

theorem a30112 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0752.g30112 ⟨trivial, trivial, trivial, trivial⟩

theorem a30113 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0752.g30113 ⟨trivial, trivial, trivial⟩

theorem a30114 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0752.g30114 ⟨trivial, a30113, trivial, trivial⟩

theorem a30115 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0752.g30115 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30116 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0752.g30116 ⟨trivial, a30115, trivial⟩

theorem a30117 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 78 Block0752.g30117 ⟨trivial, a30116, a30114, trivial, trivial, trivial, a30112, trivial⟩

theorem a30118 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0752.g30118 ⟨a30117, a30111, a30107, trivial⟩

theorem a30119 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0752.g30119 ⟨trivial, a30118, trivial⟩

theorem a30120 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0753.g30120 ⟨trivial, trivial, trivial, trivial⟩

theorem a30121 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0753.g30121 ⟨trivial, trivial, trivial, trivial⟩

theorem a30122 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0753.g30122 ⟨trivial, a30121, trivial⟩

theorem a30123 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0753.g30123 ⟨trivial, a30122, trivial, trivial, trivial⟩

theorem a30124 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0753.g30124 ⟨trivial, a30123, trivial⟩

theorem a30125 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0753.g30125 ⟨trivial, a30124, trivial, trivial, trivial, a30120, trivial⟩

theorem a30126 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0753.g30126 ⟨a30125, a30119, trivial, a30105, trivial⟩

theorem a30127 : GoodAt (mkPar 11 4) tab11 [1, 1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0753.g30127 ⟨trivial, trivial, trivial⟩

theorem a30128 : GoodAt (mkPar 11 4) tab11 [1, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0753.g30128 ⟨a30127, a30126, trivial⟩

theorem a30129 : GoodAt (mkPar 11 4) tab11 [2, 5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0753.g30129 ⟨trivial, trivial, trivial, trivial⟩

theorem a30130 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0753.g30130 ⟨a30129, a30128, a30099, trivial⟩

theorem a30131 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0753.g30131 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30132 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0753.g30132 ⟨trivial, a30131, trivial⟩

theorem a30133 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0753.g30133 ⟨trivial, a30132, trivial, trivial, trivial, trivial⟩

theorem a30134 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0753.g30134 ⟨a30133, trivial⟩

theorem a30135 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0753.g30135 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30136 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0753.g30136 ⟨trivial, trivial, a30135, trivial⟩

theorem a30137 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0753.g30137 ⟨trivial, a30136, trivial⟩

theorem a30138 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0753.g30138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30139 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0753.g30139 ⟨a30138, a30137, trivial, trivial, trivial, trivial, trivial⟩

theorem a30140 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0753.g30140 ⟨a30139, a30134, trivial⟩

theorem a30141 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0753.g30141 ⟨trivial, trivial, trivial⟩

theorem a30142 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0753.g30142 ⟨trivial, trivial, a30141, trivial⟩

theorem a30143 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0753.g30143 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30144 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0753.g30144 ⟨a30143, trivial, trivial, trivial⟩

theorem a30145 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0753.g30145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30146 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 31 Block0753.g30146 ⟨a30145, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30147 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0753.g30147 ⟨a30146, a30144, trivial⟩

theorem a30148 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0753.g30148 ⟨trivial, trivial, trivial⟩

theorem a30149 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0753.g30149 ⟨trivial, trivial, trivial, trivial⟩

theorem a30150 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0753.g30150 ⟨trivial, a30149, trivial⟩

theorem a30151 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0753.g30151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30152 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0753.g30152 ⟨a30151, a30150, trivial, trivial, trivial, trivial, a30148, trivial⟩

theorem a30153 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0753.g30153 ⟨a30152, a30147, trivial⟩

theorem a30154 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0753.g30154 ⟨trivial, a30153, trivial⟩

theorem a30155 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0753.g30155 ⟨trivial, trivial, trivial⟩

theorem a30156 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0753.g30156 ⟨trivial, trivial, trivial⟩

theorem a30157 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0753.g30157 ⟨trivial, a30156, trivial⟩

theorem a30158 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0753.g30158 ⟨trivial, a30157, trivial, trivial⟩

theorem a30159 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0753.g30159 ⟨trivial, a30158, trivial⟩

theorem a30160 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0754.g30160 ⟨trivial, a30159, trivial, trivial, trivial, trivial, a30155, trivial⟩

theorem a30161 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 0 Block0754.g30161 ⟨a30160, a30154, a30142, a30140, trivial⟩

theorem a30162 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30162 ⟨trivial, a30161, trivial⟩

theorem a30163 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0754.g30163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30164 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0754.g30164 ⟨a30163, trivial, trivial, trivial⟩

theorem a30165 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0754.g30165 ⟨trivial, trivial, trivial⟩

theorem a30166 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0754.g30166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30167 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0754.g30167 ⟨a30166, trivial, a30165, trivial⟩

theorem a30168 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30168 ⟨trivial, a30167, trivial⟩

theorem a30169 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0754.g30169 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30170 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0754.g30170 ⟨a30169, a30168, trivial, a30164, trivial⟩

theorem a30171 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0754.g30171 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30172 : GoodAt (mkPar 11 4) tab11 [0, 4, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0754.g30172 ⟨trivial, trivial, a30171, trivial⟩

theorem a30173 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0754.g30173 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30174 : GoodAt (mkPar 11 4) tab11 [1, 4, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30174 ⟨trivial, a30173, trivial⟩

theorem a30175 : GoodAt (mkPar 11 4) tab11 [4, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0754.g30175 ⟨trivial, a30174, a30172, trivial⟩

theorem a30176 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0754.g30176 ⟨trivial, trivial, trivial, trivial⟩

theorem a30177 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30177 ⟨trivial, a30176, trivial⟩

theorem a30178 : GoodAt (mkPar 11 4) tab11 [0, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0754.g30178 ⟨trivial, a30177, trivial, trivial, trivial, trivial⟩

theorem a30179 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0754.g30179 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30180 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0754.g30180 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30181 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0754.g30181 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30182 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30182 ⟨trivial, a30181, trivial⟩

theorem a30183 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0754.g30183 ⟨trivial, a30182, trivial, trivial⟩

theorem a30184 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0754.g30184 ⟨trivial, a30183, trivial, a30180, trivial⟩

theorem a30185 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30185 ⟨trivial, a30184, trivial⟩

theorem a30186 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0754.g30186 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30187 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0754.g30187 ⟨a30186, a30185, trivial, trivial, a30179, trivial⟩

theorem a30188 : GoodAt (mkPar 11 4) tab11 [1, 5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30188 ⟨trivial, a30187, trivial⟩

theorem a30189 : GoodAt (mkPar 11 4) tab11 [5, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0754.g30189 ⟨trivial, a30188, a30178, trivial⟩

theorem a30190 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0754.g30190 ⟨trivial, trivial, trivial, trivial⟩

theorem a30191 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0754.g30191 ⟨trivial, trivial, trivial, trivial⟩

theorem a30192 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 6, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0754.g30192 ⟨trivial, trivial, trivial, trivial⟩

theorem a30193 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0754.g30193 ⟨trivial, a30192, a30191, trivial⟩

theorem a30194 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30194 ⟨trivial, a30193, trivial⟩

theorem a30195 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 22 Block0754.g30195 ⟨trivial, a30194, trivial, trivial, a30190, trivial⟩

theorem a30196 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0754.g30196 ⟨trivial, a30195, trivial⟩

theorem a30197 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 7, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0754.g30197 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30198 : GoodAt (mkPar 11 4) tab11 [1, 5, 7, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0754.g30198 ⟨a30197, trivial⟩

theorem a30199 : GoodAt (mkPar 11 4) tab11 [5, 7, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0754.g30199 ⟨a30198, trivial, trivial⟩

theorem a30200 : GoodAt (mkPar 11 4) tab11 [7, 7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0755.g30200 ⟨trivial, a30199, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30201 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0755.g30201 ⟨a30200, a30196, a30189, a30175, trivial, trivial, trivial, a30170, trivial⟩

theorem a30202 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 14 Block0755.g30202 ⟨a30201, a30162, a30130, a30089, trivial, trivial, trivial, a30081, trivial⟩

theorem a30203 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0755.g30203 ⟨a30202, a30048, a29926, a29840, trivial, a29829, trivial⟩

theorem a30204 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0755.g30204 ⟨a30203, a29707, a29582, trivial⟩

theorem a30205 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0755.g30205 ⟨trivial, trivial, trivial⟩

theorem a30206 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0755.g30206 ⟨trivial, a30205, trivial⟩

theorem a30207 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0755.g30207 ⟨trivial, a30206, trivial⟩

theorem a30208 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0755.g30208 ⟨trivial, trivial, trivial, trivial⟩

theorem a30209 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 27 Block0755.g30209 ⟨trivial, trivial, a30208, trivial, trivial, trivial⟩

theorem a30210 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0755.g30210 ⟨a30209, a30207, trivial, trivial⟩

theorem a30211 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0755.g30211 ⟨a30210, trivial⟩

theorem a30212 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0755.g30212 ⟨trivial, trivial, trivial, trivial⟩

theorem a30213 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0755.g30213 ⟨trivial, a30212, trivial⟩

theorem a30214 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0755.g30214 ⟨trivial, a30213, trivial, trivial⟩

theorem a30215 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0755.g30215 ⟨trivial, trivial, trivial⟩

theorem a30216 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0755.g30216 ⟨trivial, a30215, trivial⟩

theorem a30217 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0755.g30217 ⟨a30216, trivial⟩

theorem a30218 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0755.g30218 ⟨trivial, trivial, trivial, trivial⟩

theorem a30219 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 55 Block0755.g30219 ⟨trivial, trivial, a30218, trivial, trivial, trivial, trivial⟩

theorem a30220 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0755.g30220 ⟨a30219, a30217, a30214, trivial, trivial⟩

theorem a30221 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0755.g30221 ⟨a30220, a30211, trivial⟩

theorem a30222 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0755.g30222 ⟨trivial, trivial, trivial⟩

theorem a30223 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0755.g30223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30224 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0755.g30224 ⟨a30223, trivial, trivial⟩

theorem a30225 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0755.g30225 ⟨trivial, a30224, trivial⟩

theorem a30226 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0755.g30226 ⟨trivial, a30225, trivial⟩

theorem a30227 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0755.g30227 ⟨trivial, a30226, a30222, trivial⟩

theorem a30228 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0755.g30228 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30229 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0755.g30229 ⟨a30228, trivial, trivial⟩

theorem a30230 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0755.g30230 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30231 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0755.g30231 ⟨a30230, a30229, trivial⟩

theorem a30232 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0755.g30232 ⟨trivial, trivial, trivial, trivial⟩

theorem a30233 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0755.g30233 ⟨trivial, a30232, trivial⟩

theorem a30234 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0755.g30234 ⟨trivial, a30233, trivial, trivial⟩

theorem a30235 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0755.g30235 ⟨trivial, trivial, trivial⟩

theorem a30236 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0755.g30236 ⟨trivial, trivial, trivial⟩

theorem a30237 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0755.g30237 ⟨trivial, a30236, trivial⟩

theorem a30238 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0755.g30238 ⟨trivial, a30237, a30235, trivial⟩

theorem a30239 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0755.g30239 ⟨a30238, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
