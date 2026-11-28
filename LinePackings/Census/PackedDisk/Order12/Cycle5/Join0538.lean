module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2152
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2153
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2154
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2155
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0537

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a86080 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2152.g86080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86081 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2152.g86081 ⟨a86080, trivial, trivial, trivial, trivial⟩

theorem a86082 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2152.g86082 ⟨a86081, a86079, trivial⟩

theorem a86083 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2152.g86083 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86084 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2152.g86084 ⟨a86083, a86082, trivial⟩

theorem a86085 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2152.g86085 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86086 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2152.g86086 ⟨a86085, trivial, trivial⟩

theorem a86087 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2152.g86087 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86088 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2152.g86088 ⟨a86087, a86086, trivial⟩

theorem a86089 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86089 ⟨trivial, a86088, trivial⟩

theorem a86090 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2152.g86090 ⟨trivial, trivial, trivial, trivial⟩

theorem a86091 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2152.g86091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86092 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2152.g86092 ⟨a86091, trivial, trivial⟩

theorem a86093 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86093 ⟨trivial, a86092, trivial⟩

theorem a86094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86094 ⟨trivial, a86093, trivial⟩

theorem a86095 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2152.g86095 ⟨trivial, a86094, trivial, trivial⟩

theorem a86096 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2152.g86096 ⟨trivial, trivial, trivial, trivial⟩

theorem a86097 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86097 ⟨trivial, a86096, trivial⟩

theorem a86098 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2152.g86098 ⟨trivial, a86097, a86095, trivial⟩

theorem a86099 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86099 ⟨trivial, a86098, trivial⟩

theorem a86100 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2152.g86100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86101 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86101 ⟨trivial, a86100, trivial⟩

theorem a86102 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2152.g86102 ⟨trivial, a86101, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86103 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2152.g86103 ⟨a86102, a86099, trivial, trivial, trivial, a86090, trivial⟩

theorem a86104 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2152.g86104 ⟨a86103, a86089, trivial, trivial, a86084, trivial⟩

theorem a86105 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2152.g86105 ⟨a86104, a86075, trivial⟩

theorem a86106 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2152.g86106 ⟨trivial, trivial, trivial⟩

theorem a86107 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2152.g86107 ⟨trivial, trivial, trivial, trivial⟩

theorem a86108 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2152.g86108 ⟨trivial, trivial, trivial, trivial⟩

theorem a86109 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86109 ⟨trivial, a86108, trivial⟩

theorem a86110 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2152.g86110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86111 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2152.g86111 ⟨a86110, a86109, a86107, trivial⟩

theorem a86112 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2152.g86112 ⟨a86111, trivial⟩

theorem a86113 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86113 ⟨trivial, a86112, trivial⟩

theorem a86114 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2152.g86114 ⟨trivial, trivial, trivial⟩

theorem a86115 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2152.g86115 ⟨trivial, a86114, trivial⟩

theorem a86116 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2152.g86116 ⟨trivial, trivial, trivial, trivial⟩

theorem a86117 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2152.g86117 ⟨a86116, trivial⟩

theorem a86118 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2152.g86118 ⟨trivial, a86117, trivial, trivial, trivial, trivial⟩

theorem a86119 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2152.g86119 ⟨a86118, a86115, a86113, trivial, a86106, trivial⟩

theorem a86120 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2153.g86120 ⟨a86119, trivial, trivial⟩

theorem a86121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2153.g86121 ⟨a86120, trivial, trivial⟩

theorem a86122 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 3, 1, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2153.g86122 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86123 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 3, 1, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2153.g86123 ⟨a86122, trivial⟩

theorem a86124 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2153.g86124 ⟨trivial, a86123, trivial⟩

theorem a86125 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2153.g86125 ⟨trivial, trivial, a86124, trivial, trivial, trivial, trivial⟩

theorem a86126 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2153.g86126 ⟨a86125, trivial, trivial, trivial, trivial, trivial⟩

theorem a86127 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2153.g86127 ⟨a86126, trivial, trivial, trivial, trivial⟩

theorem a86128 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2153.g86128 ⟨a86127, a86121, trivial⟩

theorem a86129 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2153.g86129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2153.g86130 ⟨a86129, trivial, trivial, trivial, trivial, trivial⟩

theorem a86131 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2153.g86131 ⟨a86130, trivial, trivial⟩

theorem a86132 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2153.g86132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86133 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2153.g86133 ⟨a86132, trivial, a86131, trivial⟩

theorem a86134 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2153.g86134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86135 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2153.g86135 ⟨a86134, trivial, trivial⟩

theorem a86136 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2153.g86136 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86137 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2153.g86137 ⟨a86136, a86135, trivial⟩

theorem a86138 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2153.g86138 ⟨trivial, a86137, trivial⟩

theorem a86139 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2153.g86139 ⟨trivial, trivial, trivial⟩

theorem a86140 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2153.g86140 ⟨trivial, a86139, trivial⟩

theorem a86141 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2153.g86141 ⟨trivial, a86140, trivial, trivial⟩

theorem a86142 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2153.g86142 ⟨trivial, trivial, trivial, a86141, trivial⟩

theorem a86143 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2153.g86143 ⟨trivial, trivial, trivial, trivial⟩

theorem a86144 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2153.g86144 ⟨trivial, a86143, trivial⟩

theorem a86145 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2153.g86145 ⟨trivial, a86144, trivial⟩

theorem a86146 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2153.g86146 ⟨trivial, a86145, trivial⟩

theorem a86147 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2153.g86147 ⟨trivial, trivial, trivial, trivial⟩

theorem a86148 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2153.g86148 ⟨trivial, trivial, a86147, trivial⟩

theorem a86149 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2153.g86149 ⟨trivial, a86148, trivial⟩

theorem a86150 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2153.g86150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86151 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 8 254 Block2153.g86151 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a86150, trivial⟩

theorem a86152 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2153.g86152 ⟨a86151, a86149, a86146, trivial, trivial, trivial, a86142, trivial⟩

theorem a86153 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2153.g86153 ⟨a86152, a86138, trivial, trivial, a86133, trivial⟩

theorem a86154 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2153.g86154 ⟨a86153, a86128, trivial⟩

theorem a86155 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2153.g86155 ⟨trivial, trivial, trivial⟩

theorem a86156 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2153.g86156 ⟨trivial, a86155, trivial⟩

theorem a86157 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2153.g86157 ⟨a86156, a86154, trivial⟩

theorem a86158 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2153.g86158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86159 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2153.g86159 ⟨a86158, trivial, trivial⟩

theorem a86160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2154.g86160 ⟨a86159, trivial, trivial⟩

theorem a86161 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2154.g86161 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86162 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2154.g86162 ⟨a86161, a86160, trivial⟩

theorem a86163 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2154.g86163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86164 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2154.g86164 ⟨a86163, trivial, trivial, trivial, trivial⟩

theorem a86165 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2154.g86165 ⟨a86164, trivial, trivial⟩

theorem a86166 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2154.g86166 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86167 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2154.g86167 ⟨a86166, a86165, trivial⟩

theorem a86168 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2154.g86168 ⟨trivial, a86167, trivial⟩

theorem a86169 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2154.g86169 ⟨trivial, trivial, trivial, trivial⟩

theorem a86170 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2154.g86170 ⟨trivial, trivial, trivial, trivial⟩

theorem a86171 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2154.g86171 ⟨trivial, a86170, trivial⟩

theorem a86172 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2154.g86172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86173 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2154.g86173 ⟨a86172, a86171, trivial, trivial, trivial, trivial, a86169, trivial⟩

theorem a86174 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2154.g86174 ⟨a86173, a86168, a86162, trivial⟩

theorem a86175 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2154.g86175 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86176 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2154.g86176 ⟨a86175, trivial, trivial⟩

theorem a86177 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2154.g86177 ⟨trivial, trivial, a86176, trivial⟩

theorem a86178 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2154.g86178 ⟨trivial, trivial, trivial⟩

theorem a86179 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2154.g86179 ⟨trivial, a86178, trivial⟩

theorem a86180 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2154.g86180 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86181 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2154.g86181 ⟨a86180, a86179, trivial, trivial⟩

theorem a86182 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2154.g86182 ⟨a86181, trivial, trivial⟩

theorem a86183 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2154.g86183 ⟨trivial, trivial, trivial, trivial⟩

theorem a86184 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2154.g86184 ⟨trivial, a86183, trivial⟩

theorem a86185 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2154.g86185 ⟨trivial, a86184, trivial, trivial, trivial, trivial⟩

theorem a86186 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2154.g86186 ⟨a86185, a86182, trivial⟩

theorem a86187 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2154.g86187 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86188 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2154.g86188 ⟨a86187, trivial, trivial, trivial, trivial, trivial⟩

theorem a86189 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2154.g86189 ⟨a86188, trivial, trivial⟩

theorem a86190 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2154.g86190 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2154.g86191 ⟨a86190, a86189, trivial⟩

theorem a86192 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2154.g86192 ⟨trivial, a86191, trivial⟩

theorem a86193 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2154.g86193 ⟨trivial, trivial, trivial, trivial⟩

theorem a86194 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2154.g86194 ⟨trivial, trivial, trivial⟩

theorem a86195 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2154.g86195 ⟨trivial, a86194, trivial⟩

theorem a86196 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2154.g86196 ⟨trivial, a86195, trivial, trivial⟩

theorem a86197 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2154.g86197 ⟨trivial, trivial, trivial, trivial⟩

theorem a86198 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2154.g86198 ⟨trivial, a86197, trivial⟩

theorem a86199 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2154.g86199 ⟨trivial, a86198, a86196, trivial⟩

theorem a86200 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86200 ⟨trivial, a86199, trivial⟩

theorem a86201 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2155.g86201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a86202 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86202 ⟨trivial, a86201, trivial⟩

theorem a86203 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2155.g86203 ⟨trivial, a86202, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86204 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2155.g86204 ⟨a86203, a86200, trivial, trivial, trivial, a86193, trivial⟩

theorem a86205 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2155.g86205 ⟨a86204, a86192, a86186, trivial⟩

theorem a86206 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2155.g86206 ⟨trivial, trivial, trivial⟩

theorem a86207 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2155.g86207 ⟨a86206, a86205, trivial⟩

theorem a86208 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2155.g86208 ⟨trivial, trivial, trivial, trivial⟩

theorem a86209 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2155.g86209 ⟨trivial, trivial, trivial, trivial⟩

theorem a86210 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86210 ⟨trivial, a86209, trivial⟩

theorem a86211 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2155.g86211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86212 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2155.g86212 ⟨a86211, a86210, trivial, a86208, trivial⟩

theorem a86213 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2155.g86213 ⟨trivial, trivial, trivial, trivial⟩

theorem a86214 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2155.g86214 ⟨trivial, trivial, a86213, trivial⟩

theorem a86215 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2155.g86215 ⟨trivial, trivial, trivial, trivial⟩

theorem a86216 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2155.g86216 ⟨trivial, trivial, trivial, trivial⟩

theorem a86217 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86217 ⟨trivial, a86216, trivial⟩

theorem a86218 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2155.g86218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86219 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2155.g86219 ⟨a86218, a86217, trivial, a86215, trivial⟩

theorem a86220 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86220 ⟨trivial, a86219, trivial⟩

theorem a86221 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2155.g86221 ⟨trivial, trivial, trivial⟩

theorem a86222 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2155.g86222 ⟨trivial, a86221, trivial, trivial, trivial, trivial⟩

theorem a86223 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86223 ⟨trivial, a86222, trivial⟩

theorem a86224 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2155.g86224 ⟨trivial, a86223, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86225 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block2155.g86225 ⟨a86224, a86220, a86214, trivial, trivial, trivial, trivial, a86212, trivial⟩

theorem a86226 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2155.g86226 ⟨a86225, a86207, a86177, trivial, trivial, a86174, trivial⟩

theorem a86227 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2155.g86227 ⟨a86226, a86157, a86105, trivial⟩

theorem a86228 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2155.g86228 ⟨trivial, trivial, trivial⟩

theorem a86229 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86229 ⟨trivial, a86228, trivial⟩

theorem a86230 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2155.g86230 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a86231 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2155.g86231 ⟨a86230, trivial, trivial⟩

theorem a86232 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86232 ⟨trivial, a86231, trivial⟩

theorem a86233 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2155.g86233 ⟨trivial, trivial, trivial, trivial⟩

theorem a86234 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86234 ⟨trivial, a86233, trivial⟩

theorem a86235 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2155.g86235 ⟨trivial, a86234, trivial, trivial, trivial, trivial, trivial⟩

theorem a86236 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2155.g86236 ⟨a86235, a86232, a86229, trivial⟩

theorem a86237 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2155.g86237 ⟨trivial, a86236, trivial⟩

theorem a86238 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2155.g86238 ⟨a86237, a86227, trivial⟩

theorem a86239 : GoodAt (mkPar 12 5) tab12 [5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2155.g86239 ⟨a86238, a86039, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
