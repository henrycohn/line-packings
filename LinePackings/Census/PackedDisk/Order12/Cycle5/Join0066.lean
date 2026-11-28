module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0264
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0265
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0266
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0267
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0065

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a10560 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0264.g10560 ⟨a10559, a10557, trivial, a10551, trivial⟩

theorem a10561 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10561 ⟨trivial, a10560, trivial⟩

theorem a10562 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0264.g10562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10563 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0264.g10563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10564 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0264.g10564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10565 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10565 ⟨trivial, a10564, trivial⟩

theorem a10566 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0264.g10566 ⟨trivial, a10565, trivial, trivial, a10563, trivial⟩

theorem a10567 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10567 ⟨trivial, a10566, trivial⟩

theorem a10568 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0264.g10568 ⟨trivial, a10567, trivial, trivial, trivial, trivial, a10562, trivial⟩

theorem a10569 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0264.g10569 ⟨a10568, a10561, a10544, trivial, trivial, trivial, a10542, trivial⟩

theorem a10570 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0264.g10570 ⟨a10569, a10535, a10475, trivial, trivial, a10466, trivial⟩

theorem a10571 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0264.g10571 ⟨a10570, a10436, trivial, trivial⟩

theorem a10572 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0264.g10572 ⟨trivial, trivial, trivial⟩

theorem a10573 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0264.g10573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10574 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0264.g10574 ⟨a10573, trivial, trivial, trivial, a10572, trivial⟩

theorem a10575 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0264.g10575 ⟨a10574, trivial, trivial⟩

theorem a10576 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0264.g10576 ⟨trivial, trivial, trivial, trivial⟩

theorem a10577 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0264.g10577 ⟨trivial, trivial, trivial, trivial, a10576, trivial⟩

theorem a10578 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0264.g10578 ⟨a10577, a10575, trivial⟩

theorem a10579 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10579 ⟨trivial, a10578, trivial⟩

theorem a10580 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0264.g10580 ⟨trivial, a10579, trivial, trivial⟩

theorem a10581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0264.g10581 ⟨trivial, trivial, trivial, trivial⟩

theorem a10582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10582 ⟨trivial, a10581, trivial⟩

theorem a10583 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10583 ⟨trivial, a10582, trivial⟩

theorem a10584 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10584 ⟨trivial, a10583, trivial⟩

theorem a10585 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0264.g10585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10586 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10586 ⟨trivial, a10585, trivial⟩

theorem a10587 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0264.g10587 ⟨trivial, trivial, trivial, trivial⟩

theorem a10588 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0264.g10588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a10587, trivial⟩

theorem a10589 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0264.g10589 ⟨a10588, a10586, trivial, trivial, a10584, trivial⟩

theorem a10590 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0264.g10590 ⟨a10589, trivial, trivial⟩

theorem a10591 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0264.g10591 ⟨trivial, trivial, trivial⟩

theorem a10592 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10592 ⟨trivial, a10591, trivial⟩

theorem a10593 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0264.g10593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10594 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0264.g10594 ⟨a10593, a10592, trivial, trivial⟩

theorem a10595 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0264.g10595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10596 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0264.g10596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a10595, trivial⟩

theorem a10597 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0264.g10597 ⟨a10596, trivial, trivial, trivial, trivial, a10594, trivial⟩

theorem a10598 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0264.g10598 ⟨a10597, a10590, trivial⟩

theorem a10599 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0264.g10599 ⟨trivial, a10598, trivial⟩

theorem a10600 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0265.g10600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10601 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0265.g10601 ⟨a10600, trivial, trivial⟩

theorem a10602 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0265.g10602 ⟨trivial, trivial, a10601, trivial⟩

theorem a10603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0265.g10603 ⟨trivial, trivial, trivial⟩

theorem a10604 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10604 ⟨trivial, a10603, trivial⟩

theorem a10605 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0265.g10605 ⟨trivial, a10604, trivial, trivial⟩

theorem a10606 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10606 ⟨trivial, a10605, trivial⟩

theorem a10607 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0265.g10607 ⟨trivial, trivial, trivial, trivial⟩

theorem a10608 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10608 ⟨trivial, a10607, trivial⟩

theorem a10609 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0265.g10609 ⟨trivial, a10608, trivial, trivial⟩

theorem a10610 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0265.g10610 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10611 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0265.g10611 ⟨a10610, trivial, trivial⟩

theorem a10612 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0265.g10612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10613 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0265.g10613 ⟨a10612, trivial, a10611, trivial⟩

theorem a10614 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10614 ⟨trivial, a10613, trivial⟩

theorem a10615 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0265.g10615 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10616 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10616 ⟨trivial, a10615, trivial⟩

theorem a10617 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 10 767 Block0265.g10617 ⟨trivial, a10616, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10618 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0265.g10618 ⟨a10617, a10614, trivial, a10609, a10606, trivial, trivial, a10602, trivial⟩

theorem a10619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0265.g10619 ⟨a10618, a10599, a10580, trivial, trivial⟩

theorem a10620 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0265.g10620 ⟨trivial, trivial, trivial, trivial⟩

theorem a10621 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10621 ⟨trivial, a10620, trivial⟩

theorem a10622 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10622 ⟨trivial, a10621, trivial⟩

theorem a10623 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0265.g10623 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10624 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0265.g10624 ⟨a10623, a10622, trivial⟩

theorem a10625 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0265.g10625 ⟨trivial, trivial, trivial, trivial⟩

theorem a10626 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10626 ⟨trivial, a10625, trivial⟩

theorem a10627 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0265.g10627 ⟨trivial, trivial, trivial⟩

theorem a10628 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10628 ⟨trivial, a10627, trivial⟩

theorem a10629 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0265.g10629 ⟨trivial, trivial, trivial, trivial⟩

theorem a10630 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0265.g10630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a10629, trivial⟩

theorem a10631 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0265.g10631 ⟨a10630, a10628, a10626, trivial, trivial, a10624, trivial⟩

theorem a10632 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0265.g10632 ⟨a10631, trivial, trivial⟩

theorem a10633 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0265.g10633 ⟨trivial, trivial, trivial⟩

theorem a10634 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0265.g10634 ⟨trivial, a10633, trivial⟩

theorem a10635 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0265.g10635 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10636 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0265.g10636 ⟨a10635, a10634, trivial, trivial⟩

theorem a10637 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0265.g10637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10638 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0265.g10638 ⟨a10637, trivial, trivial, trivial, trivial, a10636, trivial⟩

theorem a10639 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0265.g10639 ⟨a10638, trivial, a10632, trivial⟩

theorem a10640 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10640 ⟨trivial, a10639, trivial⟩

theorem a10641 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0266.g10641 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10642 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0266.g10642 ⟨a10641, trivial, trivial⟩

theorem a10643 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0266.g10643 ⟨trivial, trivial, trivial, a10642, trivial⟩

theorem a10644 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0266.g10644 ⟨trivial, trivial, trivial⟩

theorem a10645 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10645 ⟨trivial, a10644, trivial⟩

theorem a10646 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0266.g10646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10647 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0266.g10647 ⟨a10646, a10645, trivial, trivial⟩

theorem a10648 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0266.g10648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10649 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0266.g10649 ⟨a10648, trivial, trivial, a10647, trivial⟩

theorem a10650 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10650 ⟨trivial, a10649, trivial⟩

theorem a10651 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0266.g10651 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10652 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10652 ⟨trivial, a10651, trivial⟩

theorem a10653 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0266.g10653 ⟨trivial, a10652, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10654 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0266.g10654 ⟨a10653, a10650, trivial, trivial, trivial, trivial, a10643, trivial⟩

theorem a10655 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0266.g10655 ⟨a10654, a10640, trivial, trivial, trivial⟩

theorem a10656 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0266.g10656 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10657 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10657 ⟨trivial, a10656, trivial⟩

theorem a10658 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0266.g10658 ⟨a10657, a10655, trivial⟩

theorem a10659 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0266.g10659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0266.g10660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10661 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0266.g10661 ⟨a10660, trivial, trivial⟩

theorem a10662 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0266.g10662 ⟨trivial, trivial, a10661, trivial⟩

theorem a10663 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10663 ⟨trivial, a10662, trivial⟩

theorem a10664 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0266.g10664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10665 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0266.g10665 ⟨a10664, a10663, trivial, a10659, trivial, trivial⟩

theorem a10666 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0266.g10666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10667 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0266.g10667 ⟨a10666, trivial, trivial⟩

theorem a10668 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0266.g10668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10669 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0266.g10669 ⟨a10668, trivial, trivial, a10667, trivial⟩

theorem a10670 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10670 ⟨trivial, a10669, trivial⟩

theorem a10671 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0266.g10671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10672 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0266.g10672 ⟨a10671, a10670, trivial, trivial, trivial, trivial⟩

theorem a10673 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10673 ⟨trivial, a10672, trivial⟩

theorem a10674 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0266.g10674 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10675 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0266.g10675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10676 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0266.g10676 ⟨trivial, a10675, trivial⟩

theorem a10677 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0266.g10677 ⟨trivial, a10676, trivial, trivial, trivial, trivial, trivial, a10674, trivial⟩

theorem a10678 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0266.g10678 ⟨a10677, a10673, trivial, trivial, trivial, trivial, a10665, trivial⟩

theorem a10679 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0266.g10679 ⟨a10678, a10658, trivial, trivial, a10619, trivial⟩

theorem a10680 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0267.g10680 ⟨a10679, a10571, trivial⟩

theorem a10681 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0267.g10681 ⟨trivial, trivial, trivial⟩

theorem a10682 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0267.g10682 ⟨trivial, trivial, trivial⟩

theorem a10683 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0267.g10683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10684 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0267.g10684 ⟨a10683, a10682, trivial, trivial, a10681, trivial⟩

theorem a10685 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0267.g10685 ⟨a10684, trivial, trivial⟩

theorem a10686 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0267.g10686 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0267.g10687 ⟨a10686, a10685, trivial⟩

theorem a10688 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10688 ⟨trivial, a10687, trivial⟩

theorem a10689 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0267.g10689 ⟨trivial, trivial, trivial⟩

theorem a10690 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0267.g10690 ⟨trivial, trivial, trivial, trivial⟩

theorem a10691 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10691 ⟨trivial, a10690, trivial⟩

theorem a10692 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0267.g10692 ⟨trivial, a10691, trivial, trivial, trivial, a10689, trivial⟩

theorem a10693 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0267.g10693 ⟨a10692, a10688, trivial, trivial⟩

theorem a10694 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0267.g10694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10695 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0267.g10695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10696 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10696 ⟨trivial, a10695, trivial⟩

theorem a10697 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0267.g10697 ⟨trivial, a10696, trivial, trivial, a10694, trivial⟩

theorem a10698 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0267.g10698 ⟨a10697, a10693, trivial⟩

theorem a10699 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10699 ⟨trivial, a10698, trivial⟩

theorem a10700 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0267.g10700 ⟨a10699, a10680, trivial⟩

theorem a10701 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0267.g10701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10702 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0267.g10702 ⟨a10701, trivial, trivial, trivial, trivial⟩

theorem a10703 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0267.g10703 ⟨trivial, trivial, a10702, trivial⟩

theorem a10704 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0267.g10704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10705 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0267.g10705 ⟨a10704, a10703, trivial⟩

theorem a10706 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0267.g10706 ⟨trivial, trivial, trivial⟩

theorem a10707 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0267.g10707 ⟨trivial, a10706, trivial, trivial, trivial⟩

theorem a10708 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0267.g10708 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10709 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0267.g10709 ⟨a10708, a10707, trivial⟩

theorem a10710 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10710 ⟨trivial, a10709, trivial⟩

theorem a10711 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10711 ⟨trivial, a10710, trivial⟩

theorem a10712 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0267.g10712 ⟨trivial, trivial, trivial, trivial⟩

theorem a10713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0267.g10713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10714 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10714 ⟨trivial, a10713, trivial⟩

theorem a10715 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0267.g10715 ⟨trivial, a10714, trivial, trivial⟩

theorem a10716 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10716 ⟨trivial, a10715, trivial⟩

theorem a10717 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10717 ⟨trivial, a10716, trivial⟩

theorem a10718 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0267.g10718 ⟨trivial, trivial, trivial⟩

theorem a10719 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0267.g10719 ⟨trivial, a10718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
