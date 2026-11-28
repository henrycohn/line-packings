module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2452
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2453
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2454
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2455
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0612

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a98080 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2452.g98080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98081 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2452.g98081 ⟨a98080, a98079, trivial, trivial⟩

theorem a98082 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98082 ⟨trivial, a98081, trivial⟩

theorem a98083 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2452.g98083 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98084 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2452.g98084 ⟨a98083, trivial, trivial, trivial⟩

theorem a98085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98085 ⟨trivial, a98084, trivial⟩

theorem a98086 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98086 ⟨trivial, a98085, trivial⟩

theorem a98087 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2452.g98087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98088 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2452.g98088 ⟨a98087, a98086, a98082, trivial⟩

theorem a98089 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98089 ⟨trivial, a98088, trivial⟩

theorem a98090 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2452.g98090 ⟨trivial, trivial, trivial⟩

theorem a98091 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2452.g98091 ⟨a98090, trivial⟩

theorem a98092 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2452.g98092 ⟨a98091, trivial, trivial, trivial⟩

theorem a98093 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2452.g98093 ⟨a98092, trivial⟩

theorem a98094 : GoodAt (mkPar 12 5) tab12 [6, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2452.g98094 ⟨a98093, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98095 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2452.g98095 ⟨a98094, a98089, a98078, a98077, trivial, trivial, a98069, trivial⟩

theorem a98096 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block2452.g98096 ⟨a98095, a98065, a98015, a98002, trivial, trivial⟩

theorem a98097 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2452.g98097 ⟨a98096, a97997, a97982, trivial⟩

theorem a98098 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2452.g98098 ⟨trivial, trivial, trivial⟩

theorem a98099 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2452.g98099 ⟨a98098, trivial⟩

theorem a98100 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98100 ⟨trivial, a98099, trivial⟩

theorem a98101 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98101 ⟨trivial, a98100, trivial⟩

theorem a98102 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2452.g98102 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98103 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2452.g98103 ⟨a98102, a98101, trivial⟩

theorem a98104 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2452.g98104 ⟨trivial, trivial, trivial⟩

theorem a98105 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2452.g98105 ⟨a98104, trivial⟩

theorem a98106 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98106 ⟨trivial, a98105, trivial⟩

theorem a98107 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98107 ⟨trivial, a98106, trivial⟩

theorem a98108 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2452.g98108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98109 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2452.g98109 ⟨a98108, a98107, trivial⟩

theorem a98110 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2452.g98110 ⟨trivial, trivial, a98109, trivial⟩

theorem a98111 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2452.g98111 ⟨trivial, trivial, trivial⟩

theorem a98112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2452.g98112 ⟨a98111, trivial⟩

theorem a98113 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98113 ⟨trivial, a98112, trivial⟩

theorem a98114 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98114 ⟨trivial, a98113, trivial⟩

theorem a98115 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2452.g98115 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98116 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2452.g98116 ⟨a98115, a98114, trivial⟩

theorem a98117 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2452.g98117 ⟨trivial, a98116, trivial⟩

theorem a98118 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2452.g98118 ⟨trivial, a98117, a98110, a98103, trivial⟩

theorem a98119 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2452.g98119 ⟨trivial, trivial, trivial, trivial⟩

theorem a98120 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2453.g98120 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98121 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2453.g98121 ⟨a98120, trivial, trivial, trivial, trivial⟩

theorem a98122 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2453.g98122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98123 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2453.g98123 ⟨a98122, a98121, trivial⟩

theorem a98124 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2453.g98124 ⟨a98123, trivial⟩

theorem a98125 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2453.g98125 ⟨trivial, a98124, trivial⟩

theorem a98126 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2453.g98126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98127 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2453.g98127 ⟨a98126, a98125, a98119, trivial⟩

theorem a98128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2453.g98128 ⟨a98127, trivial⟩

theorem a98129 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2453.g98129 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98130 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2453.g98130 ⟨a98129, trivial, trivial⟩

theorem a98131 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2453.g98131 ⟨a98130, a98128, trivial⟩

theorem a98132 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2453.g98132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98133 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2453.g98133 ⟨a98132, trivial, trivial, trivial, trivial⟩

theorem a98134 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2453.g98134 ⟨a98133, a98131, trivial⟩

theorem a98135 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2453.g98135 ⟨trivial, trivial, trivial⟩

theorem a98136 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2453.g98136 ⟨trivial, trivial, a98135, trivial⟩

theorem a98137 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2453.g98137 ⟨trivial, trivial, trivial, trivial⟩

theorem a98138 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2453.g98138 ⟨trivial, trivial, trivial⟩

theorem a98139 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2453.g98139 ⟨a98138, trivial⟩

theorem a98140 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2453.g98140 ⟨trivial, trivial, trivial, trivial⟩

theorem a98141 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2453.g98141 ⟨trivial, trivial, a98140, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98142 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2453.g98142 ⟨a98141, a98139, a98137, trivial, trivial, a98136, trivial⟩

theorem a98143 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2453.g98143 ⟨a98142, a98134, trivial⟩

theorem a98144 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2453.g98144 ⟨trivial, trivial, trivial, trivial⟩

theorem a98145 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2453.g98145 ⟨trivial, a98144, trivial⟩

theorem a98146 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2453.g98146 ⟨a98145, trivial⟩

theorem a98147 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2453.g98147 ⟨trivial, trivial, trivial, trivial⟩

theorem a98148 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2453.g98148 ⟨trivial, trivial, trivial, trivial⟩

theorem a98149 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2453.g98149 ⟨trivial, a98148, trivial⟩

theorem a98150 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2453.g98150 ⟨trivial, a98149, a98147, trivial⟩

theorem a98151 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2453.g98151 ⟨a98150, a98146, a98143, trivial⟩

theorem a98152 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2453.g98152 ⟨trivial, trivial, trivial, trivial⟩

theorem a98153 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2453.g98153 ⟨a98152, trivial⟩

theorem a98154 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2453.g98154 ⟨a98153, trivial, trivial⟩

theorem a98155 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2453.g98155 ⟨trivial, trivial, trivial, trivial⟩

theorem a98156 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2453.g98156 ⟨a98155, trivial⟩

theorem a98157 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2453.g98157 ⟨trivial, a98156, trivial, trivial⟩

theorem a98158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2453.g98158 ⟨a98157, a98154, trivial⟩

theorem a98159 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2453.g98159 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98160 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2454.g98160 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98161 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2454.g98161 ⟨a98160, trivial, trivial, trivial, trivial⟩

theorem a98162 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2454.g98162 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98163 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2454.g98163 ⟨a98162, a98161, trivial⟩

theorem a98164 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2454.g98164 ⟨a98163, trivial⟩

theorem a98165 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2454.g98165 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98166 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2454.g98166 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98167 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2454.g98167 ⟨a98166, a98165, trivial⟩

theorem a98168 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2454.g98168 ⟨a98167, trivial⟩

theorem a98169 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2454.g98169 ⟨trivial, a98168, a98164, trivial⟩

theorem a98170 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2454.g98170 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98171 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2454.g98171 ⟨trivial, a98170, trivial⟩

theorem a98172 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2454.g98172 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98173 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2454.g98173 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a98172, trivial⟩

theorem a98174 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block2454.g98174 ⟨a98173, a98171, trivial, trivial, trivial, trivial⟩

theorem a98175 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2454.g98175 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98176 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2454.g98176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98177 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2454.g98177 ⟨trivial, a98176, trivial⟩

theorem a98178 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2454.g98178 ⟨trivial, a98177, trivial, trivial, trivial, trivial, a98175, trivial⟩

theorem a98179 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2454.g98179 ⟨a98178, trivial, a98174, trivial⟩

theorem a98180 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2454.g98180 ⟨a98179, trivial⟩

theorem a98181 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2454.g98181 ⟨trivial, a98180, trivial⟩

theorem a98182 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2454.g98182 ⟨trivial, trivial, trivial⟩

theorem a98183 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2454.g98183 ⟨a98182, trivial⟩

theorem a98184 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2454.g98184 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98185 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2454.g98185 ⟨trivial, trivial, a98184, trivial⟩

theorem a98186 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2454.g98186 ⟨a98185, trivial⟩

theorem a98187 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2454.g98187 ⟨trivial, a98186, a98183, trivial, trivial, trivial⟩

theorem a98188 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2454.g98188 ⟨a98187, a98181, a98169, a98159, trivial⟩

theorem a98189 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2454.g98189 ⟨a98188, a98158, trivial⟩

theorem a98190 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2454.g98190 ⟨trivial, trivial, trivial, trivial⟩

theorem a98191 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2454.g98191 ⟨trivial, a98190, trivial⟩

theorem a98192 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2454.g98192 ⟨trivial, a98191, trivial⟩

theorem a98193 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2454.g98193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98194 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2454.g98194 ⟨a98193, a98192, trivial, trivial⟩

theorem a98195 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2454.g98195 ⟨trivial, trivial, a98194, trivial⟩

theorem a98196 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2454.g98196 ⟨trivial, a98195, trivial, trivial⟩

theorem a98197 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2454.g98197 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98198 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2454.g98198 ⟨a98197, trivial⟩

theorem a98199 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2454.g98199 ⟨trivial, trivial, a98198, trivial, trivial⟩

theorem a98200 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 4, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2455.g98200 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98201 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2455.g98201 ⟨trivial, trivial, trivial, a98200, trivial⟩

theorem a98202 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2455.g98202 ⟨trivial, a98201, trivial⟩

theorem a98203 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2455.g98203 ⟨trivial, a98202, trivial, trivial, trivial, trivial⟩

theorem a98204 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2455.g98204 ⟨a98203, trivial⟩

theorem a98205 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2455.g98205 ⟨trivial, a98204, trivial, trivial⟩

theorem a98206 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 39 Block2455.g98206 ⟨trivial, a98205, a98199, trivial, trivial, trivial, trivial⟩

theorem a98207 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2455.g98207 ⟨a98206, a98196, trivial, trivial⟩

theorem a98208 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2455.g98208 ⟨a98207, a98189, trivial⟩

theorem a98209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2455.g98209 ⟨trivial, trivial, trivial, trivial⟩

theorem a98210 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2455.g98210 ⟨trivial, a98209, trivial⟩

theorem a98211 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2455.g98211 ⟨trivial, a98210, trivial, trivial⟩

theorem a98212 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2455.g98212 ⟨trivial, a98211, trivial⟩

theorem a98213 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2455.g98213 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98214 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2455.g98214 ⟨a98213, a98212, trivial, trivial⟩

theorem a98215 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2455.g98215 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98216 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2455.g98216 ⟨a98215, a98214, trivial⟩

theorem a98217 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2455.g98217 ⟨trivial, trivial, trivial⟩

theorem a98218 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2455.g98218 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98219 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2455.g98219 ⟨a98218, trivial, trivial, trivial, trivial⟩

theorem a98220 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2455.g98220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98221 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2455.g98221 ⟨a98220, trivial, a98219, trivial⟩

theorem a98222 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2455.g98222 ⟨trivial, a98221, trivial⟩

theorem a98223 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2455.g98223 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98224 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2455.g98224 ⟨trivial, a98223, trivial⟩

theorem a98225 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2455.g98225 ⟨trivial, a98224, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98226 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2455.g98226 ⟨a98225, a98222, trivial, trivial, trivial⟩

theorem a98227 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2455.g98227 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98228 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2455.g98228 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98229 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2455.g98229 ⟨trivial, a98228, trivial⟩

theorem a98230 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2455.g98230 ⟨trivial, a98229, trivial, trivial, trivial, a98227, trivial⟩

theorem a98231 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2455.g98231 ⟨a98230, a98226, trivial⟩

theorem a98232 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2455.g98232 ⟨trivial, a98231, trivial⟩

theorem a98233 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2455.g98233 ⟨trivial, a98232, a98217, trivial⟩

theorem a98234 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2455.g98234 ⟨trivial, trivial, trivial, trivial⟩

theorem a98235 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2455.g98235 ⟨trivial, trivial, a98234, trivial⟩

theorem a98236 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2455.g98236 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98237 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2455.g98237 ⟨trivial, trivial, a98236, trivial⟩

theorem a98238 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2455.g98238 ⟨trivial, trivial, a98237, trivial, trivial⟩

theorem a98239 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 4, 4, 1, 0, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2455.g98239 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
