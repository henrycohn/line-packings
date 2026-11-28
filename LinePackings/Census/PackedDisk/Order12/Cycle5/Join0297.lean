module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1188
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1189
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1190
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1191
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0284
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0288
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0290
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0291
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0294
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0295
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0296

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a47520 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47520 ⟨trivial, a47519, trivial⟩

theorem a47521 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1188.g47521 ⟨trivial, a47520, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47522 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1188.g47522 ⟨a47521, a47518, trivial, a47513, trivial⟩

theorem a47523 : GoodAt (mkPar 12 5) tab12 [2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47523 ⟨trivial, a47522, trivial⟩

theorem a47524 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1188.g47524 ⟨trivial, a47523, trivial, a47506, trivial⟩

theorem a47525 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1188.g47525 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47526 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1188.g47526 ⟨a47525, trivial, trivial⟩

theorem a47527 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1188.g47527 ⟨trivial, trivial, trivial, trivial⟩

theorem a47528 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1188.g47528 ⟨trivial, trivial, trivial, trivial⟩

theorem a47529 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1188.g47529 ⟨a47528, trivial⟩

theorem a47530 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47530 ⟨trivial, a47529, trivial⟩

theorem a47531 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1188.g47531 ⟨trivial, a47530, trivial, trivial, trivial, trivial⟩

theorem a47532 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1188.g47532 ⟨a47531, trivial, trivial, trivial⟩

theorem a47533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47533 ⟨trivial, a47532, trivial⟩

theorem a47534 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1188.g47534 ⟨trivial, trivial, trivial⟩

theorem a47535 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47535 ⟨trivial, a47534, trivial⟩

theorem a47536 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1188.g47536 ⟨trivial, a47535, trivial, trivial⟩

theorem a47537 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1188.g47537 ⟨trivial, a47536, trivial, trivial, trivial, trivial⟩

theorem a47538 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1188.g47538 ⟨a47537, a47533, trivial⟩

theorem a47539 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1188.g47539 ⟨trivial, trivial, trivial, trivial⟩

theorem a47540 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1188.g47540 ⟨trivial, trivial, a47539, trivial, trivial, trivial, trivial⟩

theorem a47541 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1188.g47541 ⟨a47540, a47538, trivial⟩

theorem a47542 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47542 ⟨trivial, a47541, trivial⟩

theorem a47543 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1188.g47543 ⟨trivial, trivial, trivial, trivial⟩

theorem a47544 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47544 ⟨trivial, a47543, trivial⟩

theorem a47545 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1188.g47545 ⟨trivial, a47544, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47546 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1188.g47546 ⟨a47545, a47542, a47527, a47526, trivial⟩

theorem a47547 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1188.g47547 ⟨trivial, trivial, trivial, trivial⟩

theorem a47548 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1188.g47548 ⟨trivial, trivial, a47547, trivial⟩

theorem a47549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1188.g47549 ⟨trivial, trivial, trivial, trivial⟩

theorem a47550 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1188.g47550 ⟨a47549, trivial, trivial⟩

theorem a47551 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1188.g47551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47552 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1188.g47552 ⟨a47551, a47550, trivial⟩

theorem a47553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1188.g47553 ⟨trivial, trivial, trivial⟩

theorem a47554 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1188.g47554 ⟨trivial, trivial, trivial⟩

theorem a47555 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47555 ⟨trivial, a47554, trivial⟩

theorem a47556 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47556 ⟨trivial, a47555, trivial⟩

theorem a47557 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1188.g47557 ⟨trivial, a47556, trivial⟩

theorem a47558 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1188.g47558 ⟨trivial, a47557, a47553, trivial⟩

theorem a47559 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1188.g47559 ⟨trivial, trivial, trivial⟩

theorem a47560 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1189.g47560 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47561 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1189.g47561 ⟨a47560, a47559, trivial⟩

theorem a47562 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1189.g47562 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47563 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1189.g47563 ⟨a47562, a47561, trivial⟩

theorem a47564 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47564 ⟨trivial, a47563, trivial⟩

theorem a47565 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1189.g47565 ⟨trivial, trivial, trivial, trivial⟩

theorem a47566 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47566 ⟨trivial, a47565, trivial⟩

theorem a47567 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1189.g47567 ⟨trivial, a47566, trivial, trivial⟩

theorem a47568 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1189.g47568 ⟨trivial, trivial, a47567, trivial, trivial, trivial, trivial, trivial⟩

theorem a47569 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1189.g47569 ⟨a47568, a47564, a47558, a47552, trivial⟩

theorem a47570 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47570 ⟨trivial, a47569, trivial⟩

theorem a47571 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1189.g47571 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47572 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1189.g47572 ⟨trivial, trivial, trivial, trivial⟩

theorem a47573 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1189.g47573 ⟨trivial, trivial, trivial, trivial⟩

theorem a47574 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47574 ⟨trivial, a47573, trivial⟩

theorem a47575 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1189.g47575 ⟨trivial, a47574, trivial, trivial, a47572, trivial⟩

theorem a47576 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47576 ⟨trivial, a47575, trivial⟩

theorem a47577 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1189.g47577 ⟨trivial, a47576, trivial, trivial, trivial, trivial, trivial, a47571, trivial⟩

theorem a47578 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1189.g47578 ⟨a47577, a47570, a47548, trivial, a47546, trivial⟩

theorem a47579 : GoodAt (mkPar 12 5) tab12 [0, 1, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1189.g47579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47580 : GoodAt (mkPar 12 5) tab12 [1, 8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47580 ⟨trivial, a47579, trivial⟩

theorem a47581 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1189.g47581 ⟨a47580, a47578, trivial⟩

theorem a47582 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1189.g47582 ⟨trivial, trivial, trivial, trivial⟩

theorem a47583 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47583 ⟨trivial, a47582, trivial⟩

theorem a47584 : GoodAt (mkPar 12 5) tab12 [0, 0, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1189.g47584 ⟨trivial, a47583, trivial, trivial, trivial, trivial⟩

theorem a47585 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1189.g47585 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47586 : GoodAt (mkPar 12 5) tab12 [4, 0, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47586 ⟨trivial, a47585, trivial⟩

theorem a47587 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1189.g47587 ⟨trivial, a47586, trivial, trivial, trivial, a47584, trivial⟩

theorem a47588 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1189.g47588 ⟨trivial, trivial, trivial, trivial⟩

theorem a47589 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47589 ⟨trivial, a47588, trivial⟩

theorem a47590 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1189.g47590 ⟨trivial, a47589, trivial, trivial, trivial⟩

theorem a47591 : GoodAt (mkPar 12 5) tab12 [0, 5, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1189.g47591 ⟨a47590, trivial⟩

theorem a47592 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1189.g47592 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47593 : GoodAt (mkPar 12 5) tab12 [1, 5, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1189.g47593 ⟨a47592, trivial⟩

theorem a47594 : GoodAt (mkPar 12 5) tab12 [5, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1189.g47594 ⟨trivial, a47593, a47591, trivial⟩

theorem a47595 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1189.g47595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47596 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1189.g47596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47597 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1189.g47597 ⟨trivial, a47596, trivial⟩

theorem a47598 : GoodAt (mkPar 12 5) tab12 [0, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1189.g47598 ⟨trivial, a47597, trivial, trivial, a47595, trivial⟩

theorem a47599 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1189.g47599 ⟨trivial, trivial, trivial, trivial⟩

theorem a47600 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1190.g47600 ⟨trivial, a47599, trivial, trivial⟩

theorem a47601 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1190.g47601 ⟨trivial, a47600, trivial⟩

theorem a47602 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1190.g47602 ⟨trivial, a47601, trivial, trivial, trivial⟩

theorem a47603 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1190.g47603 ⟨trivial, trivial, trivial, trivial⟩

theorem a47604 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1190.g47604 ⟨trivial, trivial, trivial, trivial⟩

theorem a47605 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1190.g47605 ⟨trivial, a47604, trivial⟩

theorem a47606 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1190.g47606 ⟨trivial, a47605, trivial, trivial⟩

theorem a47607 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1190.g47607 ⟨trivial, trivial, trivial, trivial⟩

theorem a47608 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1190.g47608 ⟨trivial, a47607, trivial⟩

theorem a47609 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block1190.g47609 ⟨trivial, a47608, a47606, a47603, trivial⟩

theorem a47610 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1190.g47610 ⟨trivial, a47609, trivial⟩

theorem a47611 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1190.g47611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47612 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1190.g47612 ⟨a47611, a47610, trivial, trivial, a47602, trivial⟩

theorem a47613 : GoodAt (mkPar 12 5) tab12 [2, 6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1190.g47613 ⟨a47612, trivial⟩

theorem a47614 : GoodAt (mkPar 12 5) tab12 [6, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1190.g47614 ⟨trivial, a47613, trivial, a47598, trivial⟩

theorem a47615 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1190.g47615 ⟨trivial, trivial, trivial⟩

theorem a47616 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1190.g47616 ⟨trivial, trivial, trivial, trivial⟩

theorem a47617 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1190.g47617 ⟨trivial, a47616, a47615, trivial⟩

theorem a47618 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1190.g47618 ⟨trivial, a47617, trivial⟩

theorem a47619 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1190.g47619 ⟨trivial, a47618, trivial, trivial, trivial, trivial⟩

theorem a47620 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1190.g47620 ⟨trivial, trivial, trivial, trivial⟩

theorem a47621 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1190.g47621 ⟨trivial, trivial, trivial, trivial⟩

theorem a47622 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1190.g47622 ⟨trivial, trivial, trivial, trivial⟩

theorem a47623 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1190.g47623 ⟨trivial, a47622, trivial⟩

theorem a47624 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 18 Block1190.g47624 ⟨trivial, a47623, a47621, trivial, a47620, trivial⟩

theorem a47625 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1190.g47625 ⟨trivial, a47624, trivial⟩

theorem a47626 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1190.g47626 ⟨trivial, a47625, trivial, trivial, trivial, a47619, trivial⟩

theorem a47627 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1190.g47627 ⟨trivial, a47626, trivial⟩

theorem a47628 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 9, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1190.g47628 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47629 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 9, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1190.g47629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47630 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 9, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1190.g47630 ⟨a47629, trivial⟩

theorem a47631 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block1190.g47631 ⟨a47630, trivial, trivial, trivial, trivial, a47628, trivial⟩

theorem a47632 : GoodAt (mkPar 12 5) tab12 [8, 9, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1190.g47632 ⟨a47631, trivial⟩

theorem a47633 : GoodAt (mkPar 12 5) tab12 [9, 9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 255 Block1190.g47633 ⟨a47632, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47634 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 158 Block1190.g47634 ⟨a47633, a47627, trivial, a47614, a47594, trivial, trivial, trivial, trivial, a47587, trivial⟩

theorem a47635 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 142 Block1190.g47635 ⟨a47634, a47581, trivial, a47524, a47499, a47492, trivial, trivial, trivial, a47470, trivial⟩

theorem a47636 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block1190.g47636 ⟨a47635, a47432, trivial, a47265, a47204, trivial, trivial, trivial, a47192, trivial⟩

theorem a47637 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1190.g47637 ⟨a47636, a47043, a46638, a46634, trivial, trivial, a46533, trivial⟩

theorem a47638 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1190.g47638 ⟨a47637, a46190, a45452, trivial⟩

theorem a47639 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1190.g47639 ⟨trivial, trivial, trivial⟩

theorem a47640 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1191.g47640 ⟨trivial, trivial, trivial⟩

theorem a47641 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1191.g47641 ⟨trivial, a47640, trivial⟩

theorem a47642 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1191.g47642 ⟨trivial, a47641, trivial, trivial, a47639, trivial⟩

theorem a47643 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1191.g47643 ⟨a47642, trivial, trivial⟩

theorem a47644 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1191.g47644 ⟨trivial, trivial, trivial, trivial⟩

theorem a47645 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 2, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1191.g47645 ⟨trivial, trivial, trivial, trivial⟩

theorem a47646 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 2, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1191.g47646 ⟨trivial, a47645, trivial⟩

theorem a47647 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1191.g47647 ⟨trivial, a47646, trivial, a47644, trivial⟩

theorem a47648 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1191.g47648 ⟨a47647, trivial, trivial⟩

theorem a47649 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1191.g47649 ⟨a47648, trivial, trivial⟩

theorem a47650 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1191.g47650 ⟨trivial, trivial, trivial⟩

theorem a47651 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1191.g47651 ⟨a47650, trivial⟩

theorem a47652 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1191.g47652 ⟨trivial, a47651, trivial⟩

theorem a47653 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1191.g47653 ⟨a47652, trivial⟩

theorem a47654 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1191.g47654 ⟨a47653, trivial⟩

theorem a47655 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1191.g47655 ⟨trivial, a47654, trivial⟩

theorem a47656 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1191.g47656 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47657 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1191.g47657 ⟨a47656, trivial, trivial, trivial, trivial⟩

theorem a47658 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1191.g47658 ⟨a47657, a47655, trivial⟩

theorem a47659 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1191.g47659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47660 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1191.g47660 ⟨a47659, trivial, trivial, trivial⟩

theorem a47661 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1191.g47661 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47662 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1191.g47662 ⟨a47661, trivial, trivial⟩

theorem a47663 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1191.g47663 ⟨trivial, a47662, trivial⟩

theorem a47664 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1191.g47664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47665 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1191.g47665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a47664, trivial⟩

theorem a47666 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1191.g47666 ⟨a47665, a47663, trivial, trivial, a47660, trivial⟩

theorem a47667 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1191.g47667 ⟨a47666, a47658, trivial⟩

theorem a47668 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1191.g47668 ⟨trivial, trivial, trivial⟩

theorem a47669 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1191.g47669 ⟨a47668, a47667, trivial⟩

theorem a47670 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1191.g47670 ⟨a47669, trivial⟩

theorem a47671 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1191.g47671 ⟨trivial, trivial, trivial⟩

theorem a47672 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1191.g47672 ⟨a47671, trivial⟩

theorem a47673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1191.g47673 ⟨a47672, trivial⟩

theorem a47674 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1191.g47674 ⟨a47673, trivial⟩

theorem a47675 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1191.g47675 ⟨trivial, a47674, trivial⟩

theorem a47676 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1191.g47676 ⟨trivial, trivial, trivial⟩

theorem a47677 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1191.g47677 ⟨trivial, a47676, trivial⟩

theorem a47678 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1191.g47678 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47679 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1191.g47679 ⟨a47678, a47677, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
