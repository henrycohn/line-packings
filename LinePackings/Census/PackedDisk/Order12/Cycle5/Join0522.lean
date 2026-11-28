module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2088
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2089
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2090
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2091
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0521

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a83520 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83520 ⟨trivial, a83519, trivial⟩

theorem a83521 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2088.g83521 ⟨trivial, a83520, trivial, trivial, trivial, trivial, trivial⟩

theorem a83522 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2088.g83522 ⟨a83521, trivial, trivial, trivial⟩

theorem a83523 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2088.g83523 ⟨a83522, a83517, trivial⟩

theorem a83524 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2088.g83524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83525 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2088.g83525 ⟨a83524, trivial, trivial, trivial, trivial⟩

theorem a83526 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2088.g83526 ⟨a83525, a83523, trivial⟩

theorem a83527 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2088.g83527 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83528 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2088.g83528 ⟨a83527, trivial, trivial, trivial⟩

theorem a83529 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83529 ⟨trivial, a83528, trivial⟩

theorem a83530 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2088.g83530 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83531 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2088.g83531 ⟨a83530, a83529, trivial⟩

theorem a83532 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2088.g83532 ⟨trivial, trivial, trivial⟩

theorem a83533 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2088.g83533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83534 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2088.g83534 ⟨a83533, a83532, a83531, trivial⟩

theorem a83535 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2088.g83535 ⟨trivial, trivial, trivial⟩

theorem a83536 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83536 ⟨trivial, a83535, trivial⟩

theorem a83537 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83537 ⟨trivial, a83536, trivial⟩

theorem a83538 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83538 ⟨trivial, a83537, trivial⟩

theorem a83539 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2088.g83539 ⟨trivial, trivial, trivial, trivial⟩

theorem a83540 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2088.g83540 ⟨trivial, trivial, trivial, a83539, trivial⟩

theorem a83541 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2088.g83541 ⟨trivial, trivial, trivial, trivial⟩

theorem a83542 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2088.g83542 ⟨trivial, trivial, trivial, trivial⟩

theorem a83543 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83543 ⟨trivial, a83542, trivial⟩

theorem a83544 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83544 ⟨trivial, a83543, trivial⟩

theorem a83545 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83545 ⟨trivial, a83544, trivial⟩

theorem a83546 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2088.g83546 ⟨trivial, trivial, trivial, trivial⟩

theorem a83547 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83547 ⟨trivial, a83546, trivial⟩

theorem a83548 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2088.g83548 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83549 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2088.g83549 ⟨a83548, a83547, a83545, a83541, trivial, trivial, trivial, a83540, trivial⟩

theorem a83550 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2088.g83550 ⟨a83549, a83538, trivial, trivial, a83534, trivial⟩

theorem a83551 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2088.g83551 ⟨a83550, a83526, trivial⟩

theorem a83552 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2088.g83552 ⟨trivial, trivial, trivial⟩

theorem a83553 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83553 ⟨trivial, a83552, trivial⟩

theorem a83554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2088.g83554 ⟨a83553, a83551, trivial⟩

theorem a83555 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2088.g83555 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83556 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2088.g83556 ⟨a83555, trivial⟩

theorem a83557 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2088.g83557 ⟨trivial, a83556, trivial, trivial, trivial, trivial⟩

theorem a83558 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2088.g83558 ⟨a83557, trivial, trivial, trivial⟩

theorem a83559 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2088.g83559 ⟨trivial, a83558, trivial⟩

theorem a83560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83560 ⟨trivial, a83559, trivial⟩

theorem a83561 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83561 ⟨trivial, a83560, trivial⟩

theorem a83562 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2089.g83562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83563 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2089.g83563 ⟨a83562, a83561, trivial⟩

theorem a83564 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2089.g83564 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2089.g83565 ⟨a83564, trivial, trivial, trivial⟩

theorem a83566 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83566 ⟨trivial, a83565, trivial⟩

theorem a83567 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83567 ⟨trivial, a83566, trivial⟩

theorem a83568 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83568 ⟨trivial, a83567, trivial⟩

theorem a83569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2089.g83569 ⟨trivial, trivial, trivial, trivial⟩

theorem a83570 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83570 ⟨trivial, a83569, trivial⟩

theorem a83571 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83571 ⟨trivial, a83570, trivial⟩

theorem a83572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83572 ⟨trivial, a83571, trivial⟩

theorem a83573 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83573 ⟨trivial, a83572, trivial⟩

theorem a83574 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2089.g83574 ⟨trivial, trivial, trivial, trivial⟩

theorem a83575 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2089.g83575 ⟨trivial, trivial, trivial, trivial, trivial, a83574, trivial⟩

theorem a83576 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2089.g83576 ⟨a83575, a83573, a83568, trivial⟩

theorem a83577 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83577 ⟨trivial, a83576, trivial⟩

theorem a83578 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2089.g83578 ⟨trivial, trivial, trivial, trivial⟩

theorem a83579 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2089.g83579 ⟨trivial, trivial, trivial, trivial⟩

theorem a83580 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83580 ⟨trivial, a83579, trivial⟩

theorem a83581 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2089.g83581 ⟨trivial, a83580, trivial, trivial, trivial⟩

theorem a83582 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83582 ⟨trivial, a83581, trivial⟩

theorem a83583 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2089.g83583 ⟨trivial, a83582, trivial, trivial, trivial, trivial, trivial, trivial, a83578, trivial⟩

theorem a83584 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2089.g83584 ⟨a83583, a83577, trivial, trivial, trivial, a83563, trivial⟩

theorem a83585 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2089.g83585 ⟨a83584, a83554, trivial, trivial⟩

theorem a83586 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2089.g83586 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83587 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2089.g83587 ⟨a83586, trivial, trivial⟩

theorem a83588 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2089.g83588 ⟨trivial, trivial, a83587, trivial⟩

theorem a83589 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2089.g83589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83590 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2089.g83590 ⟨a83589, trivial⟩

theorem a83591 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2089.g83591 ⟨a83590, trivial, trivial, trivial⟩

theorem a83592 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2089.g83592 ⟨a83591, trivial, trivial⟩

theorem a83593 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83593 ⟨trivial, a83592, trivial⟩

theorem a83594 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2089.g83594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83595 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2089.g83595 ⟨a83594, trivial, trivial, trivial⟩

theorem a83596 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2089.g83596 ⟨a83595, a83593, trivial⟩

theorem a83597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2089.g83597 ⟨trivial, a83596, trivial⟩

theorem a83598 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2089.g83598 ⟨trivial, trivial, trivial⟩

theorem a83599 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2089.g83599 ⟨trivial, trivial, a83598, trivial⟩

theorem a83600 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2090.g83600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83601 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2090.g83601 ⟨a83600, trivial, trivial, trivial, a83599, trivial⟩

theorem a83602 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2090.g83602 ⟨a83601, a83597, trivial⟩

theorem a83603 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83603 ⟨trivial, a83602, trivial⟩

theorem a83604 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2090.g83604 ⟨trivial, trivial, trivial⟩

theorem a83605 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83605 ⟨trivial, a83604, trivial⟩

theorem a83606 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2090.g83606 ⟨trivial, a83605, trivial, trivial⟩

theorem a83607 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2090.g83607 ⟨trivial, trivial, trivial⟩

theorem a83608 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83608 ⟨trivial, a83607, trivial⟩

theorem a83609 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2090.g83609 ⟨trivial, trivial, a83608, trivial⟩

theorem a83610 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83610 ⟨trivial, a83609, trivial⟩

theorem a83611 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2090.g83611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83612 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 7 Block2090.g83612 ⟨a83611, a83610, a83606, trivial, trivial, trivial, trivial⟩

theorem a83613 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2090.g83613 ⟨a83612, a83603, trivial, trivial⟩

theorem a83614 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83614 ⟨trivial, a83613, trivial⟩

theorem a83615 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2090.g83615 ⟨trivial, trivial, trivial⟩

theorem a83616 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83616 ⟨trivial, a83615, trivial⟩

theorem a83617 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2090.g83617 ⟨trivial, a83616, trivial, trivial, trivial⟩

theorem a83618 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2090.g83618 ⟨trivial, trivial, trivial, trivial⟩

theorem a83619 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83619 ⟨trivial, a83618, trivial⟩

theorem a83620 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83620 ⟨trivial, a83619, trivial⟩

theorem a83621 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83621 ⟨trivial, a83620, trivial⟩

theorem a83622 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2090.g83622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83623 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2090.g83623 ⟨a83622, a83621, trivial⟩

theorem a83624 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83624 ⟨trivial, a83623, trivial⟩

theorem a83625 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2090.g83625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83626 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2090.g83626 ⟨a83625, a83624, a83617, trivial, trivial⟩

theorem a83627 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2090.g83627 ⟨trivial, trivial, trivial⟩

theorem a83628 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2090.g83628 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83629 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2090.g83629 ⟨a83628, trivial, a83627, trivial⟩

theorem a83630 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83630 ⟨trivial, a83629, trivial⟩

theorem a83631 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2090.g83631 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83632 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83632 ⟨trivial, a83631, trivial⟩

theorem a83633 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2090.g83633 ⟨trivial, a83632, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83634 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2090.g83634 ⟨a83633, a83630, trivial, trivial, trivial⟩

theorem a83635 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83635 ⟨trivial, a83634, trivial⟩

theorem a83636 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2090.g83636 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83637 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2090.g83637 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83638 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2090.g83638 ⟨trivial, a83637, trivial⟩

theorem a83639 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2090.g83639 ⟨trivial, a83638, trivial, trivial, trivial, trivial, trivial, trivial, a83636, trivial⟩

theorem a83640 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2091.g83640 ⟨a83639, a83635, trivial, trivial, trivial, trivial, a83626, trivial⟩

theorem a83641 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2091.g83641 ⟨a83640, a83614, a83588, a83585, trivial⟩

theorem a83642 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2091.g83642 ⟨trivial, trivial, trivial⟩

theorem a83643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2091.g83643 ⟨trivial, trivial, trivial⟩

theorem a83644 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2091.g83644 ⟨trivial, trivial, trivial⟩

theorem a83645 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2091.g83645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83646 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2091.g83646 ⟨a83645, a83644, trivial, trivial, a83643, trivial⟩

theorem a83647 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2091.g83647 ⟨a83646, a83642, trivial⟩

theorem a83648 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2091.g83648 ⟨trivial, trivial, trivial⟩

theorem a83649 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2091.g83649 ⟨trivial, trivial, trivial⟩

theorem a83650 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2091.g83650 ⟨trivial, a83649, trivial⟩

theorem a83651 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2091.g83651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83652 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2091.g83652 ⟨a83651, a83650, a83648, trivial⟩

theorem a83653 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2091.g83653 ⟨trivial, trivial, trivial, trivial⟩

theorem a83654 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2091.g83654 ⟨trivial, a83653, trivial⟩

theorem a83655 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2091.g83655 ⟨trivial, a83654, trivial⟩

theorem a83656 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2091.g83656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83657 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2091.g83657 ⟨a83656, trivial, trivial⟩

theorem a83658 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2091.g83658 ⟨trivial, a83657, trivial⟩

theorem a83659 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2091.g83659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83660 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2091.g83660 ⟨trivial, trivial, trivial⟩

theorem a83661 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block2091.g83661 ⟨trivial, trivial, a83660, trivial, trivial, trivial, trivial, a83659, trivial⟩

theorem a83662 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2091.g83662 ⟨a83661, a83658, a83655, trivial, trivial, a83652, trivial⟩

theorem a83663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2091.g83663 ⟨a83662, a83647, trivial⟩

theorem a83664 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2091.g83664 ⟨trivial, a83663, trivial⟩

theorem a83665 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2091.g83665 ⟨trivial, trivial, trivial⟩

theorem a83666 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2091.g83666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83667 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2091.g83667 ⟨a83666, a83665, trivial⟩

theorem a83668 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2091.g83668 ⟨trivial, trivial, trivial⟩

theorem a83669 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2091.g83669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83670 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2091.g83670 ⟨a83669, trivial, trivial⟩

theorem a83671 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2091.g83671 ⟨trivial, a83670, trivial⟩

theorem a83672 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2091.g83672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83673 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2091.g83673 ⟨a83672, a83671, a83668, trivial⟩

theorem a83674 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2091.g83674 ⟨trivial, a83673, trivial⟩

theorem a83675 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2091.g83675 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a83676 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2091.g83676 ⟨trivial, a83675, trivial⟩

theorem a83677 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2091.g83677 ⟨trivial, a83676, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a83678 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2091.g83678 ⟨a83677, a83674, trivial, trivial, trivial, a83667, trivial⟩

theorem a83679 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2091.g83679 ⟨a83678, a83664, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
