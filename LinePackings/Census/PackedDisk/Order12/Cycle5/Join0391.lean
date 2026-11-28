module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1564
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1565
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1566
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1567
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0390

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a62560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1564.g62560 ⟨a62559, trivial, trivial⟩

theorem a62561 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1564.g62561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62562 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1564.g62562 ⟨a62561, a62560, trivial⟩

theorem a62563 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1564.g62563 ⟨trivial, trivial, a62562, trivial⟩

theorem a62564 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1564.g62564 ⟨trivial, trivial, trivial, trivial⟩

theorem a62565 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62565 ⟨trivial, a62564, trivial⟩

theorem a62566 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62566 ⟨trivial, a62565, trivial⟩

theorem a62567 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1564.g62567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1564.g62568 ⟨a62567, a62566, trivial, trivial, trivial, trivial⟩

theorem a62569 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1564.g62569 ⟨a62568, trivial, trivial⟩

theorem a62570 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1564.g62570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62571 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1564.g62571 ⟨a62570, a62569, trivial⟩

theorem a62572 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1564.g62572 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62573 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1564.g62573 ⟨a62572, a62571, trivial⟩

theorem a62574 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62574 ⟨trivial, a62573, trivial⟩

theorem a62575 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1564.g62575 ⟨trivial, trivial, trivial, trivial⟩

theorem a62576 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1564.g62576 ⟨trivial, trivial, trivial, a62575, trivial⟩

theorem a62577 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1564.g62577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62578 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1564.g62578 ⟨a62577, trivial, trivial, trivial⟩

theorem a62579 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62579 ⟨trivial, a62578, trivial⟩

theorem a62580 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1564.g62580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1564.g62581 ⟨a62580, a62579, trivial, trivial⟩

theorem a62582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1564.g62582 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62583 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1564.g62583 ⟨a62582, a62581, trivial⟩

theorem a62584 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62584 ⟨trivial, a62583, trivial⟩

theorem a62585 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62585 ⟨trivial, a62584, trivial⟩

theorem a62586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1564.g62586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62587 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1564.g62587 ⟨a62586, trivial, trivial⟩

theorem a62588 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62588 ⟨trivial, a62587, trivial⟩

theorem a62589 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1564.g62589 ⟨trivial, trivial, a62588, trivial⟩

theorem a62590 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62590 ⟨trivial, a62589, trivial⟩

theorem a62591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1564.g62591 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62592 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1564.g62592 ⟨trivial, trivial, a62591, trivial⟩

theorem a62593 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62593 ⟨trivial, a62592, trivial⟩

theorem a62594 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62594 ⟨trivial, a62593, trivial⟩

theorem a62595 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1564.g62595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62596 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1564.g62596 ⟨trivial, a62595, trivial⟩

theorem a62597 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 319 Block1564.g62597 ⟨trivial, a62596, a62594, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62598 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1564.g62598 ⟨a62597, a62590, a62585, trivial, trivial, trivial, trivial, a62576, trivial⟩

theorem a62599 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1564.g62599 ⟨a62598, a62574, trivial, trivial, a62563, trivial⟩

theorem a62600 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1565.g62600 ⟨a62599, trivial, trivial⟩

theorem a62601 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1565.g62601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62602 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1565.g62602 ⟨a62601, trivial, trivial⟩

theorem a62603 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1565.g62603 ⟨trivial, a62602, trivial⟩

theorem a62604 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1565.g62604 ⟨a62603, a62600, trivial⟩

theorem a62605 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1565.g62605 ⟨trivial, trivial, trivial, trivial⟩

theorem a62606 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1565.g62606 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62607 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1565.g62607 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62608 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1565.g62608 ⟨trivial, trivial, a62607, trivial⟩

theorem a62609 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1565.g62609 ⟨trivial, a62608, trivial⟩

theorem a62610 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1565.g62610 ⟨trivial, a62609, trivial, trivial, trivial, trivial⟩

theorem a62611 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1565.g62611 ⟨a62610, trivial, trivial⟩

theorem a62612 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1565.g62612 ⟨trivial, a62611, trivial⟩

theorem a62613 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1565.g62613 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62614 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1565.g62614 ⟨a62613, a62612, trivial⟩

theorem a62615 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1565.g62615 ⟨trivial, a62614, trivial⟩

theorem a62616 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1565.g62616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62617 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 991 Block1565.g62617 ⟨trivial, trivial, trivial, trivial, a62616, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62618 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1565.g62618 ⟨a62617, a62615, a62606, trivial, trivial, a62605, trivial⟩

theorem a62619 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1565.g62619 ⟨a62618, trivial, trivial⟩

theorem a62620 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1565.g62620 ⟨trivial, trivial, trivial, trivial⟩

theorem a62621 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1565.g62621 ⟨trivial, trivial, trivial, trivial⟩

theorem a62622 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1565.g62622 ⟨a62621, trivial⟩

theorem a62623 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1565.g62623 ⟨trivial, a62622, trivial⟩

theorem a62624 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1565.g62624 ⟨trivial, a62623, trivial⟩

theorem a62625 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1565.g62625 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62626 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1565.g62626 ⟨trivial, a62625, trivial⟩

theorem a62627 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1565.g62627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a62626, trivial⟩

theorem a62628 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1565.g62628 ⟨a62627, a62624, trivial, trivial, trivial⟩

theorem a62629 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1565.g62629 ⟨a62628, trivial, trivial⟩

theorem a62630 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1565.g62630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1565.g62631 ⟨a62630, trivial, trivial, trivial, trivial⟩

theorem a62632 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1565.g62632 ⟨a62631, a62629, trivial⟩

theorem a62633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1565.g62633 ⟨trivial, trivial, trivial, trivial⟩

theorem a62634 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1565.g62634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62635 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1565.g62635 ⟨a62634, trivial, trivial, trivial, a62633, trivial⟩

theorem a62636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1565.g62636 ⟨a62635, a62632, trivial⟩

theorem a62637 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1565.g62637 ⟨trivial, a62636, trivial⟩

theorem a62638 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1565.g62638 ⟨trivial, trivial, trivial, trivial⟩

theorem a62639 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1565.g62639 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62640 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1566.g62640 ⟨a62639, trivial, trivial⟩

theorem a62641 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62641 ⟨trivial, a62640, trivial⟩

theorem a62642 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1566.g62642 ⟨trivial, trivial, a62641, trivial⟩

theorem a62643 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62643 ⟨trivial, a62642, trivial⟩

theorem a62644 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1566.g62644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62645 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1566.g62645 ⟨a62644, a62643, trivial, trivial, trivial, a62638, trivial⟩

theorem a62646 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1566.g62646 ⟨a62645, a62637, trivial, trivial⟩

theorem a62647 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62647 ⟨trivial, a62646, trivial⟩

theorem a62648 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1566.g62648 ⟨trivial, trivial, trivial⟩

theorem a62649 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62649 ⟨trivial, a62648, trivial⟩

theorem a62650 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62650 ⟨trivial, a62649, trivial⟩

theorem a62651 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1566.g62651 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62652 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1566.g62652 ⟨a62651, a62650, trivial, trivial⟩

theorem a62653 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1566.g62653 ⟨trivial, trivial, trivial, trivial⟩

theorem a62654 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1566.g62654 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62655 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1566.g62655 ⟨a62654, trivial, trivial⟩

theorem a62656 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62656 ⟨trivial, a62655, trivial⟩

theorem a62657 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1566.g62657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62658 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1566.g62658 ⟨a62657, trivial, a62656, trivial⟩

theorem a62659 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62659 ⟨trivial, a62658, trivial⟩

theorem a62660 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1566.g62660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62661 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1566.g62661 ⟨a62660, a62659, trivial, trivial, trivial⟩

theorem a62662 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62662 ⟨trivial, a62661, trivial⟩

theorem a62663 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1566.g62663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62664 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62664 ⟨trivial, a62663, trivial⟩

theorem a62665 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 191 Block1566.g62665 ⟨trivial, a62664, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62666 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1566.g62666 ⟨a62665, a62662, a62653, trivial, trivial, trivial, a62652, trivial⟩

theorem a62667 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1566.g62667 ⟨a62666, a62647, a62620, trivial, trivial, a62619, trivial⟩

theorem a62668 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1566.g62668 ⟨a62667, a62604, a62557, trivial⟩

theorem a62669 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1566.g62669 ⟨trivial, trivial, trivial⟩

theorem a62670 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62670 ⟨trivial, a62669, trivial⟩

theorem a62671 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62671 ⟨trivial, a62670, trivial⟩

theorem a62672 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1566.g62672 ⟨trivial, trivial, trivial, trivial⟩

theorem a62673 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62673 ⟨trivial, a62672, trivial⟩

theorem a62674 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1566.g62674 ⟨a62673, trivial⟩

theorem a62675 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62675 ⟨trivial, a62674, trivial⟩

theorem a62676 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1566.g62676 ⟨trivial, a62675, trivial⟩

theorem a62677 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1566.g62677 ⟨trivial, trivial, trivial⟩

theorem a62678 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1566.g62678 ⟨a62677, trivial⟩

theorem a62679 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1566.g62679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62680 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 7 Block1567.g62680 ⟨a62679, a62678, a62676, trivial, trivial, trivial, trivial⟩

theorem a62681 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1567.g62681 ⟨a62680, trivial, trivial, a62671, trivial⟩

theorem a62682 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1567.g62682 ⟨a62681, trivial, trivial⟩

theorem a62683 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1567.g62683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62684 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1567.g62684 ⟨a62683, trivial, trivial, trivial⟩

theorem a62685 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1567.g62685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62686 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 63 Block1567.g62686 ⟨a62685, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62687 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 14 Block1567.g62687 ⟨a62686, trivial, trivial, trivial, a62684, trivial⟩

theorem a62688 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1567.g62688 ⟨a62687, a62682, trivial⟩

theorem a62689 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1567.g62689 ⟨trivial, trivial, trivial⟩

theorem a62690 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1567.g62690 ⟨trivial, a62689, trivial⟩

theorem a62691 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1567.g62691 ⟨a62690, trivial⟩

theorem a62692 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1567.g62692 ⟨trivial, trivial, trivial⟩

theorem a62693 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1567.g62693 ⟨trivial, trivial, trivial⟩

theorem a62694 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1567.g62694 ⟨trivial, a62693, trivial⟩

theorem a62695 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1567.g62695 ⟨trivial, a62694, a62692, trivial⟩

theorem a62696 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1567.g62696 ⟨a62695, a62691, a62688, trivial⟩

theorem a62697 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1567.g62697 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62698 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1567.g62698 ⟨trivial, trivial, trivial, trivial, a62697, trivial⟩

theorem a62699 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1567.g62699 ⟨trivial, trivial, a62698, trivial⟩

theorem a62700 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1567.g62700 ⟨a62699, trivial⟩

theorem a62701 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1567.g62701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62702 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1567.g62702 ⟨trivial, trivial, a62701, trivial⟩

theorem a62703 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1567.g62703 ⟨a62702, trivial⟩

theorem a62704 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1567.g62704 ⟨a62703, a62700, trivial, trivial, trivial⟩

theorem a62705 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1567.g62705 ⟨a62704, trivial, trivial⟩

theorem a62706 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1567.g62706 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62707 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1567.g62707 ⟨a62706, trivial⟩

theorem a62708 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1567.g62708 ⟨trivial, a62707, trivial, trivial, trivial, trivial⟩

theorem a62709 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1567.g62709 ⟨a62708, trivial, trivial, trivial⟩

theorem a62710 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1567.g62710 ⟨a62709, a62705, trivial⟩

theorem a62711 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1567.g62711 ⟨trivial, a62710, trivial⟩

theorem a62712 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1567.g62712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62713 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1567.g62713 ⟨a62712, trivial, trivial, trivial⟩

theorem a62714 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1567.g62714 ⟨trivial, a62713, trivial⟩

theorem a62715 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1567.g62715 ⟨trivial, a62714, trivial⟩

theorem a62716 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1567.g62716 ⟨trivial, trivial, trivial, trivial⟩

theorem a62717 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1567.g62717 ⟨trivial, a62716, trivial⟩

theorem a62718 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1567.g62718 ⟨trivial, a62717, trivial⟩

theorem a62719 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1567.g62719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
