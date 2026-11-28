module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0264
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0265
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0266
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0267
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0065

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a10560 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10560 ⟨trivial, a10559, trivial⟩

theorem a10561 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0264.g10561 ⟨trivial, trivial, trivial, trivial⟩

theorem a10562 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0264.g10562 ⟨a10561, a10560, trivial⟩

theorem a10563 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0264.g10563 ⟨trivial, trivial, trivial, trivial⟩

theorem a10564 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10564 ⟨trivial, a10563, trivial⟩

theorem a10565 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0264.g10565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10566 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0264.g10566 ⟨a10565, a10564, trivial, trivial, trivial, trivial⟩

theorem a10567 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0264.g10567 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10568 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0264.g10568 ⟨a10567, trivial, trivial, trivial, trivial, trivial⟩

theorem a10569 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10569 ⟨trivial, a10568, trivial⟩

theorem a10570 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0264.g10570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10571 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0264.g10571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a10570, trivial⟩

theorem a10572 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0264.g10572 ⟨a10571, a10569, a10566, trivial⟩

theorem a10573 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10573 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10574 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0264.g10574 ⟨trivial, trivial, trivial⟩

theorem a10575 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0264.g10575 ⟨trivial, a10574, trivial, trivial, trivial, a10573, trivial⟩

theorem a10576 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0264.g10576 ⟨a10575, trivial, a10572, trivial⟩

theorem a10577 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10577 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10578 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0264.g10578 ⟨a10577, trivial⟩

theorem a10579 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10579 ⟨trivial, a10578, trivial⟩

theorem a10580 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10580 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10581 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10581 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10582 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10582 ⟨trivial, a10581, trivial⟩

theorem a10583 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0264.g10583 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10584 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0264.g10584 ⟨a10583, a10582, trivial, a10580, trivial⟩

theorem a10585 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10585 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10586 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0264.g10586 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10587 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0264.g10587 ⟨a10586, trivial, trivial, a10585, trivial⟩

theorem a10588 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10588 ⟨trivial, a10587, trivial⟩

theorem a10589 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10589 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10590 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10590 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10591 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10591 ⟨trivial, a10590, trivial⟩

theorem a10592 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0264.g10592 ⟨trivial, a10591, trivial, trivial, trivial, trivial, a10589, trivial⟩

theorem a10593 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0264.g10593 ⟨a10592, a10588, trivial, a10584, trivial⟩

theorem a10594 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10594 ⟨trivial, a10593, trivial⟩

theorem a10595 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10596 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10597 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10597 ⟨trivial, a10596, trivial⟩

theorem a10598 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0264.g10598 ⟨trivial, a10597, trivial, a10595, trivial⟩

theorem a10599 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10600 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0265.g10600 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10601 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10601 ⟨trivial, a10600, trivial⟩

theorem a10602 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0265.g10602 ⟨trivial, a10601, trivial, trivial, a10599, trivial⟩

theorem a10603 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0265.g10603 ⟨a10602, trivial⟩

theorem a10604 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0265.g10604 ⟨trivial, a10603, trivial, a10598, trivial⟩

theorem a10605 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0265.g10605 ⟨a10604, a10594, a10579, a10576, trivial⟩

theorem a10606 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0265.g10606 ⟨a10605, a10562, trivial⟩

theorem a10607 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0265.g10607 ⟨a10606, trivial⟩

theorem a10608 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0265.g10608 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10609 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0265.g10609 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10610 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10610 ⟨trivial, a10609, trivial⟩

theorem a10611 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0265.g10611 ⟨trivial, a10610, a10608, trivial⟩

theorem a10612 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0265.g10612 ⟨trivial, trivial, a10611, trivial⟩

theorem a10613 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10613 ⟨trivial, a10612, trivial⟩

theorem a10614 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0265.g10614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10615 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0265.g10615 ⟨trivial, trivial, trivial, a10614, trivial⟩

theorem a10616 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10616 ⟨trivial, a10615, trivial⟩

theorem a10617 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0265.g10617 ⟨trivial, a10616, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10618 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0265.g10618 ⟨a10617, a10613, trivial, trivial, trivial, trivial⟩

theorem a10619 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0265.g10619 ⟨a10618, trivial, trivial⟩

theorem a10620 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0265.g10620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10621 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0265.g10621 ⟨a10620, trivial, trivial, trivial, trivial⟩

theorem a10622 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0265.g10622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10623 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0265.g10623 ⟨a10622, a10621, trivial⟩

theorem a10624 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0265.g10624 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10625 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0265.g10625 ⟨a10624, trivial, a10623, trivial⟩

theorem a10626 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10626 ⟨trivial, a10625, trivial⟩

theorem a10627 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0265.g10627 ⟨trivial, trivial, trivial, trivial⟩

theorem a10628 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0265.g10628 ⟨trivial, trivial, trivial, a10627, trivial⟩

theorem a10629 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10629 ⟨trivial, a10628, trivial⟩

theorem a10630 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0265.g10630 ⟨trivial, a10629, trivial, trivial, trivial, trivial, trivial⟩

theorem a10631 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0265.g10631 ⟨a10630, a10626, trivial, trivial⟩

theorem a10632 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0265.g10632 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10633 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10633 ⟨trivial, a10632, trivial⟩

theorem a10634 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0265.g10634 ⟨trivial, a10633, trivial, trivial, trivial⟩

theorem a10635 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10635 ⟨trivial, a10634, trivial⟩

theorem a10636 : GoodAt (mkPar 10 4) tab10 [2, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10636 ⟨trivial, a10635, trivial⟩

theorem a10637 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0265.g10637 ⟨trivial, trivial, trivial, trivial⟩

theorem a10638 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0265.g10638 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10639 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0265.g10639 ⟨trivial, trivial, trivial, trivial, trivial, a10638, trivial⟩

theorem a10640 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0266.g10640 ⟨a10639, trivial, trivial, a10637, trivial⟩

theorem a10641 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10641 ⟨trivial, a10640, trivial⟩

theorem a10642 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0266.g10642 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10643 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10643 ⟨trivial, a10642, trivial⟩

theorem a10644 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0266.g10644 ⟨trivial, a10643, trivial, trivial, trivial, trivial, trivial⟩

theorem a10645 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0266.g10645 ⟨a10644, a10641, trivial, trivial⟩

theorem a10646 : GoodAt (mkPar 10 4) tab10 [3, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10646 ⟨trivial, a10645, trivial⟩

theorem a10647 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0266.g10647 ⟨trivial, trivial, trivial, trivial⟩

theorem a10648 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0266.g10648 ⟨trivial, trivial, trivial, a10647, trivial⟩

theorem a10649 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10649 ⟨trivial, a10648, trivial⟩

theorem a10650 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0266.g10650 ⟨trivial, a10649, trivial, trivial, trivial⟩

theorem a10651 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0266.g10651 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10652 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10652 ⟨trivial, a10651, trivial⟩

theorem a10653 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0266.g10653 ⟨trivial, a10652, trivial, trivial, trivial⟩

theorem a10654 : GoodAt (mkPar 10 4) tab10 [3, 4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10654 ⟨trivial, a10653, trivial⟩

theorem a10655 : GoodAt (mkPar 10 4) tab10 [4, 2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0266.g10655 ⟨trivial, a10654, trivial, trivial, a10650, trivial⟩

theorem a10656 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0266.g10656 ⟨a10655, a10646, a10636, trivial, a10631, trivial⟩

theorem a10657 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0266.g10657 ⟨a10656, trivial, a10619, trivial⟩

theorem a10658 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0266.g10658 ⟨a10657, a10607, trivial⟩

theorem a10659 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0266.g10659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10660 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0266.g10660 ⟨a10659, trivial, trivial, trivial⟩

theorem a10661 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0266.g10661 ⟨a10660, trivial⟩

theorem a10662 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0266.g10662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10663 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0266.g10663 ⟨a10662, trivial, trivial⟩

theorem a10664 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0266.g10664 ⟨trivial, a10663, a10661, trivial⟩

theorem a10665 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0266.g10665 ⟨trivial, trivial, trivial⟩

theorem a10666 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10666 ⟨trivial, a10665, trivial⟩

theorem a10667 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0266.g10667 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10668 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0266.g10668 ⟨a10667, a10666, trivial, trivial, trivial⟩

theorem a10669 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10669 ⟨trivial, a10668, trivial⟩

theorem a10670 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0266.g10670 ⟨trivial, trivial, trivial, trivial⟩

theorem a10671 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0266.g10671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10672 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0266.g10672 ⟨a10671, a10670, a10669, trivial⟩

theorem a10673 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10673 ⟨trivial, a10672, trivial⟩

theorem a10674 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0266.g10674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10675 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0266.g10675 ⟨trivial, trivial, trivial, trivial⟩

theorem a10676 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0266.g10676 ⟨trivial, trivial, trivial, a10675, trivial⟩

theorem a10677 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10677 ⟨trivial, a10676, trivial⟩

theorem a10678 : GoodAt (mkPar 10 4) tab10 [6, 4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0266.g10678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10679 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0266.g10679 ⟨a10678, a10677, trivial, trivial, trivial, trivial, a10674, trivial⟩

theorem a10680 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0267.g10680 ⟨a10679, a10673, trivial, trivial, a10664, trivial⟩

theorem a10681 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0267.g10681 ⟨a10680, trivial, trivial⟩

theorem a10682 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0267.g10682 ⟨trivial, trivial, trivial⟩

theorem a10683 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0267.g10683 ⟨trivial, trivial, a10682, trivial⟩

theorem a10684 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10684 ⟨trivial, a10683, trivial⟩

theorem a10685 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0267.g10685 ⟨trivial, trivial, trivial, trivial⟩

theorem a10686 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0267.g10686 ⟨trivial, trivial, trivial, a10685, trivial⟩

theorem a10687 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10687 ⟨trivial, a10686, trivial⟩

theorem a10688 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0267.g10688 ⟨trivial, a10687, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10689 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0267.g10689 ⟨a10688, a10684, trivial, trivial, trivial, trivial⟩

theorem a10690 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0267.g10690 ⟨a10689, trivial, trivial⟩

theorem a10691 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10691 ⟨trivial, a10690, trivial⟩

theorem a10692 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0267.g10692 ⟨trivial, trivial, trivial, trivial⟩

theorem a10693 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10693 ⟨trivial, a10692, trivial⟩

theorem a10694 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0267.g10694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10695 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0267.g10695 ⟨a10694, a10693, trivial, trivial⟩

theorem a10696 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0267.g10696 ⟨trivial, trivial, trivial⟩

theorem a10697 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0267.g10697 ⟨trivial, trivial, a10696, trivial⟩

theorem a10698 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10698 ⟨trivial, a10697, trivial⟩

theorem a10699 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0267.g10699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10700 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0267.g10700 ⟨a10699, a10698, trivial, trivial⟩

theorem a10701 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10701 ⟨trivial, a10700, trivial⟩

theorem a10702 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0267.g10702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10703 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10703 ⟨trivial, a10702, trivial⟩

theorem a10704 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0267.g10704 ⟨trivial, a10703, trivial, trivial, trivial⟩

theorem a10705 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10705 ⟨trivial, a10704, trivial⟩

theorem a10706 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0267.g10706 ⟨trivial, a10705, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10707 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0267.g10707 ⟨a10706, a10701, trivial, trivial, trivial, a10695, trivial⟩

theorem a10708 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0267.g10708 ⟨a10707, a10691, a10681, trivial⟩

theorem a10709 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0267.g10709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10710 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0267.g10710 ⟨a10709, trivial, trivial, trivial⟩

theorem a10711 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0267.g10711 ⟨trivial, trivial, trivial⟩

theorem a10712 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0267.g10712 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10713 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10713 ⟨trivial, a10712, trivial⟩

theorem a10714 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10714 ⟨trivial, a10713, trivial⟩

theorem a10715 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0267.g10715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10716 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0267.g10716 ⟨a10715, a10714, trivial, a10711, trivial⟩

theorem a10717 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10717 ⟨trivial, a10716, trivial⟩

theorem a10718 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0267.g10718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10719 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0267.g10719 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
