module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0788
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0789
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0790
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0791
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0196

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a31520 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0788.g31520 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31521 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0788.g31521 ⟨trivial, trivial, a31520, trivial⟩

theorem a31522 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0788.g31522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31523 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0788.g31523 ⟨a31522, a31521, a31519, trivial⟩

theorem a31524 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0788.g31524 ⟨trivial, a31523, trivial⟩

theorem a31525 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0788.g31525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31526 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0788.g31526 ⟨trivial, trivial, trivial, trivial⟩

theorem a31527 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0788.g31527 ⟨a31526, trivial⟩

theorem a31528 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 510 Block0788.g31528 ⟨a31527, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a31525, trivial⟩

theorem a31529 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0788.g31529 ⟨a31528, a31524, a31518, a31517, trivial, trivial, trivial, a31514, trivial⟩

theorem a31530 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0788.g31530 ⟨a31529, a31502, trivial, trivial⟩

theorem a31531 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0788.g31531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31532 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0788.g31532 ⟨a31531, trivial, trivial, trivial, trivial⟩

theorem a31533 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0788.g31533 ⟨trivial, a31532, trivial⟩

theorem a31534 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0788.g31534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31535 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0788.g31535 ⟨a31534, a31533, trivial, trivial, trivial⟩

theorem a31536 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0788.g31536 ⟨trivial, trivial, trivial, trivial⟩

theorem a31537 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0788.g31537 ⟨a31536, trivial, a31535, trivial⟩

theorem a31538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0788.g31538 ⟨trivial, trivial, trivial⟩

theorem a31539 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0788.g31539 ⟨trivial, a31538, trivial⟩

theorem a31540 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0788.g31540 ⟨trivial, a31539, trivial, trivial⟩

theorem a31541 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0788.g31541 ⟨trivial, a31540, trivial⟩

theorem a31542 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0788.g31542 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31543 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0788.g31543 ⟨a31542, a31541, a31537, trivial⟩

theorem a31544 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0788.g31544 ⟨trivial, trivial, trivial, trivial⟩

theorem a31545 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0788.g31545 ⟨trivial, trivial, trivial, trivial⟩

theorem a31546 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0788.g31546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31545, trivial⟩

theorem a31547 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0788.g31547 ⟨a31546, trivial, trivial, trivial⟩

theorem a31548 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0788.g31548 ⟨trivial, a31547, trivial⟩

theorem a31549 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0788.g31549 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31550 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0788.g31550 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31551 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0788.g31551 ⟨trivial, a31550, trivial⟩

theorem a31552 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0788.g31552 ⟨trivial, a31551, trivial, trivial, trivial, trivial, trivial, a31549, trivial⟩

theorem a31553 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0788.g31553 ⟨a31552, a31548, a31544, trivial, trivial⟩

theorem a31554 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0788.g31554 ⟨trivial, trivial, trivial, trivial⟩

theorem a31555 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0788.g31555 ⟨trivial, trivial, a31554, trivial⟩

theorem a31556 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0788.g31556 ⟨trivial, trivial, trivial, trivial⟩

theorem a31557 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0788.g31557 ⟨trivial, a31556, trivial⟩

theorem a31558 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0788.g31558 ⟨trivial, a31557, a31555, trivial⟩

theorem a31559 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0788.g31559 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31560 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0789.g31560 ⟨a31559, trivial, trivial, trivial⟩

theorem a31561 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0789.g31561 ⟨trivial, trivial, trivial⟩

theorem a31562 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0789.g31562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31563 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0789.g31563 ⟨trivial, trivial, trivial⟩

theorem a31564 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0789.g31564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31565 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0789.g31565 ⟨a31564, a31563, trivial, trivial, trivial, trivial, a31562, trivial⟩

theorem a31566 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0789.g31566 ⟨a31565, a31561, a31560, trivial⟩

theorem a31567 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0789.g31567 ⟨trivial, a31566, trivial⟩

theorem a31568 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0789.g31568 ⟨trivial, trivial, trivial, trivial⟩

theorem a31569 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0789.g31569 ⟨trivial, trivial, trivial⟩

theorem a31570 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0789.g31570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31571 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0789.g31571 ⟨a31570, trivial, a31569, a31568, trivial⟩

theorem a31572 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0789.g31572 ⟨trivial, trivial, trivial, trivial⟩

theorem a31573 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0789.g31573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31574 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0789.g31574 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31575 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0789.g31575 ⟨trivial, a31574, trivial⟩

theorem a31576 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0789.g31576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31577 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0789.g31577 ⟨a31576, a31575, trivial, a31573, trivial⟩

theorem a31578 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0789.g31578 ⟨trivial, a31577, trivial⟩

theorem a31579 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0789.g31579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31580 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0789.g31580 ⟨a31579, a31578, trivial, a31572, trivial, trivial, trivial, a31571, trivial⟩

theorem a31581 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0789.g31581 ⟨a31580, a31567, a31558, trivial, trivial⟩

theorem a31582 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0789.g31582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31583 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0789.g31583 ⟨trivial, a31582, trivial⟩

theorem a31584 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0789.g31584 ⟨a31583, a31581, trivial⟩

theorem a31585 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0789.g31585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31586 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0789.g31586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31587 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0789.g31587 ⟨trivial, a31586, trivial⟩

theorem a31588 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0789.g31588 ⟨trivial, a31587, a31585, trivial⟩

theorem a31589 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0789.g31589 ⟨a31588, a31584, a31553, trivial⟩

theorem a31590 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0789.g31590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31591 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0789.g31591 ⟨a31590, trivial, trivial, trivial⟩

theorem a31592 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0789.g31592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31593 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0789.g31593 ⟨a31592, trivial, trivial, trivial⟩

theorem a31594 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0789.g31594 ⟨trivial, a31593, trivial⟩

theorem a31595 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0789.g31595 ⟨trivial, a31594, trivial, a31591, trivial⟩

theorem a31596 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0789.g31596 ⟨trivial, trivial, trivial, trivial⟩

theorem a31597 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0789.g31597 ⟨trivial, a31596, trivial⟩

theorem a31598 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0789.g31598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31599 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0789.g31599 ⟨a31598, a31597, a31595, trivial⟩

theorem a31600 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0790.g31600 ⟨trivial, trivial, trivial, trivial⟩

theorem a31601 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0790.g31601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31602 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0790.g31602 ⟨trivial, a31601, trivial⟩

theorem a31603 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0790.g31603 ⟨trivial, trivial, trivial, trivial⟩

theorem a31604 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0790.g31604 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31603, trivial⟩

theorem a31605 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0790.g31605 ⟨a31604, trivial, a31602, a31600, trivial⟩

theorem a31606 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0790.g31606 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31607 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0790.g31607 ⟨trivial, trivial, trivial, a31606, trivial⟩

theorem a31608 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0790.g31608 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31609 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0790.g31609 ⟨trivial, trivial, trivial, trivial⟩

theorem a31610 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0790.g31610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31611 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0790.g31611 ⟨a31610, trivial, a31609, trivial⟩

theorem a31612 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0790.g31612 ⟨trivial, a31611, trivial⟩

theorem a31613 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0790.g31613 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31614 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0790.g31614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a31613, trivial⟩

theorem a31615 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0790.g31615 ⟨a31614, a31612, a31608, a31607, trivial, trivial, trivial, a31605, trivial⟩

theorem a31616 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0790.g31616 ⟨a31615, a31599, trivial, trivial⟩

theorem a31617 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0790.g31617 ⟨trivial, a31616, trivial⟩

theorem a31618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0790.g31618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31619 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0790.g31619 ⟨trivial, trivial, trivial, a31618, trivial⟩

theorem a31620 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0790.g31620 ⟨trivial, trivial, trivial, trivial⟩

theorem a31621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0790.g31621 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31622 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0790.g31622 ⟨trivial, a31621, trivial⟩

theorem a31623 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0790.g31623 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31624 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0790.g31624 ⟨a31623, a31622, a31620, trivial⟩

theorem a31625 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0790.g31625 ⟨trivial, a31624, trivial⟩

theorem a31626 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0790.g31626 ⟨trivial, trivial, trivial, trivial⟩

theorem a31627 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0790.g31627 ⟨a31626, trivial⟩

theorem a31628 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 127 Block0790.g31628 ⟨a31627, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31629 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0790.g31629 ⟨a31628, a31625, a31619, trivial, trivial⟩

theorem a31630 : GoodAt (mkPar 12 5) tab12 [3, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0790.g31630 ⟨trivial, trivial, trivial, trivial⟩

theorem a31631 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0790.g31631 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31632 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0790.g31632 ⟨trivial, trivial, a31631, trivial⟩

theorem a31633 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0790.g31633 ⟨trivial, trivial, a31632, trivial⟩

theorem a31634 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0790.g31634 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31635 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0790.g31635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31636 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0790.g31636 ⟨a31635, trivial, trivial, trivial, trivial⟩

theorem a31637 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0790.g31637 ⟨trivial, a31636, trivial⟩

theorem a31638 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 5, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0790.g31638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31639 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0790.g31639 ⟨a31638, a31637, trivial, trivial, trivial, trivial⟩

theorem a31640 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0791.g31640 ⟨trivial, a31639, trivial⟩

theorem a31641 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0791.g31641 ⟨trivial, a31640, a31634, trivial⟩

theorem a31642 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0791.g31642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31643 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0791.g31643 ⟨trivial, trivial, trivial, trivial⟩

theorem a31644 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0791.g31644 ⟨trivial, a31643, trivial⟩

theorem a31645 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0791.g31645 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31646 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0791.g31646 ⟨a31645, a31644, a31642, trivial, trivial⟩

theorem a31647 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0791.g31647 ⟨trivial, a31646, trivial⟩

theorem a31648 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0791.g31648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31649 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0791.g31649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31648, trivial⟩

theorem a31650 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0791.g31650 ⟨a31649, a31647, a31641, a31633, a31630, trivial, trivial, a31629, trivial⟩

theorem a31651 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0791.g31651 ⟨a31650, a31617, a31589, a31543, trivial, trivial, a31530, trivial⟩

theorem a31652 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0791.g31652 ⟨a31651, a31491, trivial, trivial⟩

theorem a31653 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0791.g31653 ⟨trivial, trivial, trivial⟩

theorem a31654 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0791.g31654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31655 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0791.g31655 ⟨a31654, trivial, trivial, trivial, a31653, trivial⟩

theorem a31656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0791.g31656 ⟨a31655, trivial, trivial, trivial⟩

theorem a31657 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0791.g31657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31658 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0791.g31658 ⟨a31657, trivial, trivial, trivial, trivial⟩

theorem a31659 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0791.g31659 ⟨trivial, trivial, trivial⟩

theorem a31660 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0791.g31660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31661 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0791.g31661 ⟨a31660, a31659, trivial, trivial, trivial, a31658, trivial⟩

theorem a31662 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0791.g31662 ⟨a31661, trivial, a31656, trivial⟩

theorem a31663 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0791.g31663 ⟨trivial, trivial, trivial⟩

theorem a31664 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0791.g31664 ⟨a31663, a31662, trivial⟩

theorem a31665 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0791.g31665 ⟨trivial, trivial, trivial, trivial⟩

theorem a31666 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0791.g31666 ⟨a31665, a31664, trivial⟩

theorem a31667 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0791.g31667 ⟨trivial, trivial, trivial⟩

theorem a31668 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0791.g31668 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31669 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0791.g31669 ⟨trivial, a31668, trivial⟩

theorem a31670 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0791.g31670 ⟨trivial, trivial, trivial, trivial, trivial, a31669, trivial⟩

theorem a31671 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0791.g31671 ⟨a31670, a31667, trivial, trivial⟩

theorem a31672 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0791.g31672 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31673 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0791.g31673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31674 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0791.g31674 ⟨trivial, a31673, trivial⟩

theorem a31675 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0791.g31675 ⟨trivial, a31674, trivial, trivial, trivial, trivial, trivial, a31672, trivial⟩

theorem a31676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0791.g31676 ⟨a31675, trivial, trivial, a31671, trivial⟩

theorem a31677 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0791.g31677 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31678 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0791.g31678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31679 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0791.g31679 ⟨trivial, a31678, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
