module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0264
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0265
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0266
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0267
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0063
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0064
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0065

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a10560 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0264.g10560 ⟨a10559, a10552, trivial, trivial, trivial⟩

theorem a10561 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0264.g10561 ⟨trivial, trivial, trivial, trivial⟩

theorem a10562 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10563 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0264.g10563 ⟨trivial, trivial, a10562, trivial⟩

theorem a10564 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10565 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0264.g10565 ⟨trivial, trivial, a10564, trivial⟩

theorem a10566 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10566 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10567 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10567 ⟨trivial, a10566, trivial⟩

theorem a10568 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block0264.g10568 ⟨trivial, a10567, a10565, trivial, trivial⟩

theorem a10569 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10569 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10570 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10571 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10571 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10572 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0264.g10572 ⟨trivial, trivial, a10571, trivial⟩

theorem a10573 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0264.g10573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10574 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block0264.g10574 ⟨a10573, trivial, trivial, trivial, trivial, trivial, trivial, a10572, trivial⟩

theorem a10575 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0264.g10575 ⟨a10574, a10570, a10569, trivial, trivial⟩

theorem a10576 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10576 ⟨trivial, a10575, trivial⟩

theorem a10577 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0264.g10577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10578 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0264.g10578 ⟨a10577, trivial, trivial, trivial, trivial⟩

theorem a10579 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10580 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10580 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10581 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10581 ⟨trivial, a10580, trivial⟩

theorem a10582 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0264.g10582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10583 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block0264.g10583 ⟨a10582, a10581, trivial, a10579, trivial, trivial, trivial, a10578, trivial⟩

theorem a10584 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0264.g10584 ⟨a10583, a10576, a10568, trivial, trivial, trivial⟩

theorem a10585 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10585 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10586 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10586 ⟨trivial, a10585, trivial⟩

theorem a10587 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0264.g10587 ⟨a10586, a10584, trivial⟩

theorem a10588 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0264.g10588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10589 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10589 ⟨trivial, a10588, trivial⟩

theorem a10590 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0264.g10590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10591 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0264.g10591 ⟨a10590, a10589, trivial, trivial, trivial, trivial⟩

theorem a10592 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0264.g10592 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10593 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10593 ⟨trivial, a10592, trivial⟩

theorem a10594 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0264.g10594 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10595 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0264.g10595 ⟨a10594, a10593, trivial, trivial, trivial, trivial, trivial⟩

theorem a10596 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0264.g10596 ⟨trivial, a10595, trivial⟩

theorem a10597 : GoodAt (mkPar 11 4) tab11 [7, 5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0264.g10597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10598 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0264.g10598 ⟨a10597, a10596, trivial, trivial, trivial, trivial, trivial, a10591, trivial⟩

theorem a10599 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0264.g10599 ⟨a10598, a10587, a10563, a10561, trivial, a10560, trivial⟩

theorem a10600 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0265.g10600 ⟨a10599, a10550, a10466, a10464, trivial⟩

theorem a10601 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0265.g10601 ⟨a10600, trivial⟩

theorem a10602 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0265.g10602 ⟨trivial, trivial, trivial⟩

theorem a10603 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0265.g10603 ⟨trivial, a10602, trivial, trivial⟩

theorem a10604 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0265.g10604 ⟨trivial, trivial, trivial⟩

theorem a10605 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0265.g10605 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10606 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10606 ⟨trivial, a10605, trivial⟩

theorem a10607 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0265.g10607 ⟨trivial, a10606, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10608 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0265.g10608 ⟨a10607, a10604, a10603, trivial, trivial⟩

theorem a10609 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0265.g10609 ⟨trivial, trivial, trivial, trivial⟩

theorem a10610 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0265.g10610 ⟨trivial, trivial, trivial, trivial⟩

theorem a10611 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10611 ⟨trivial, a10610, trivial⟩

theorem a10612 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0265.g10612 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10613 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0265.g10613 ⟨a10612, a10611, a10609, trivial, trivial⟩

theorem a10614 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10614 ⟨trivial, a10613, trivial⟩

theorem a10615 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10615 ⟨trivial, a10614, trivial⟩

theorem a10616 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0265.g10616 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10617 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10617 ⟨trivial, a10616, trivial⟩

theorem a10618 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10618 ⟨trivial, a10617, trivial⟩

theorem a10619 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0265.g10619 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10620 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10620 ⟨trivial, a10619, trivial⟩

theorem a10621 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block0265.g10621 ⟨trivial, a10620, a10618, trivial, trivial, trivial, trivial, trivial⟩

theorem a10622 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0265.g10622 ⟨a10621, a10615, trivial, trivial, trivial⟩

theorem a10623 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10623 ⟨trivial, a10622, trivial⟩

theorem a10624 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0265.g10624 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10625 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10625 ⟨trivial, a10624, trivial⟩

theorem a10626 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0265.g10626 ⟨trivial, a10625, trivial, trivial, trivial, trivial⟩

theorem a10627 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10627 ⟨trivial, a10626, trivial⟩

theorem a10628 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0265.g10628 ⟨trivial, a10627, trivial, trivial, trivial, trivial, trivial⟩

theorem a10629 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0265.g10629 ⟨a10628, a10623, trivial, a10608, trivial⟩

theorem a10630 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0265.g10630 ⟨a10629, trivial⟩

theorem a10631 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0265.g10631 ⟨a10630, a10601, a10431, trivial⟩

theorem a10632 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0265.g10632 ⟨a10631, a10364, a10181, trivial⟩

theorem a10633 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0265.g10633 ⟨a10632, trivial⟩

theorem a10634 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0265.g10634 ⟨a10633, trivial⟩

theorem a10635 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0265.g10635 ⟨trivial, trivial, trivial⟩

theorem a10636 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0265.g10636 ⟨a10635, trivial⟩

theorem a10637 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0265.g10637 ⟨a10636, trivial⟩

theorem a10638 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0265.g10638 ⟨trivial, a10637, trivial⟩

theorem a10639 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0265.g10639 ⟨trivial, trivial, trivial⟩

theorem a10640 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0266.g10640 ⟨trivial, trivial, trivial⟩

theorem a10641 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0266.g10641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10642 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0266.g10642 ⟨a10641, trivial, trivial⟩

theorem a10643 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0266.g10643 ⟨trivial, trivial, trivial, trivial⟩

theorem a10644 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10644 ⟨trivial, a10643, trivial⟩

theorem a10645 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0266.g10645 ⟨trivial, trivial, trivial, trivial⟩

theorem a10646 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0266.g10646 ⟨trivial, trivial, trivial, a10645, trivial⟩

theorem a10647 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0266.g10647 ⟨a10646, a10644, trivial, a10642, trivial⟩

theorem a10648 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0266.g10648 ⟨a10647, a10640, a10639, trivial⟩

theorem a10649 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0266.g10649 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10650 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0266.g10650 ⟨a10649, trivial, trivial, trivial, trivial⟩

theorem a10651 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10651 ⟨trivial, a10650, trivial⟩

theorem a10652 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0266.g10652 ⟨trivial, trivial, trivial⟩

theorem a10653 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10653 ⟨trivial, a10652, trivial⟩

theorem a10654 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0266.g10654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10655 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0266.g10655 ⟨a10654, a10653, trivial, trivial, trivial, trivial⟩

theorem a10656 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0266.g10656 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10657 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10657 ⟨trivial, a10656, trivial⟩

theorem a10658 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0266.g10658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10659 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0266.g10659 ⟨trivial, trivial, trivial, trivial, a10658, trivial⟩

theorem a10660 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0266.g10660 ⟨a10659, a10657, trivial, trivial, a10655, trivial⟩

theorem a10661 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0266.g10661 ⟨a10660, a10651, trivial, trivial⟩

theorem a10662 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0266.g10662 ⟨a10661, a10648, trivial⟩

theorem a10663 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0266.g10663 ⟨trivial, trivial, trivial, trivial⟩

theorem a10664 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10664 ⟨trivial, a10663, trivial⟩

theorem a10665 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0266.g10665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10666 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0266.g10666 ⟨a10665, a10664, trivial, trivial, trivial, trivial⟩

theorem a10667 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0266.g10667 ⟨a10666, trivial, trivial, trivial⟩

theorem a10668 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0266.g10668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10669 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0266.g10669 ⟨a10668, trivial, trivial, trivial⟩

theorem a10670 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0266.g10670 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10671 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10671 ⟨trivial, a10670, trivial⟩

theorem a10672 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0266.g10672 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10673 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0266.g10673 ⟨trivial, a10672, trivial⟩

theorem a10674 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0266.g10674 ⟨trivial, a10673, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10675 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0266.g10675 ⟨a10674, a10671, trivial, trivial, a10669, trivial⟩

theorem a10676 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0266.g10676 ⟨a10675, a10667, trivial⟩

theorem a10677 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0266.g10677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10678 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0266.g10678 ⟨a10677, trivial, trivial, trivial, trivial⟩

theorem a10679 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0266.g10679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10680 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0267.g10680 ⟨a10679, trivial, trivial, trivial, trivial⟩

theorem a10681 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10681 ⟨trivial, a10680, trivial⟩

theorem a10682 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0267.g10682 ⟨trivial, trivial, trivial⟩

theorem a10683 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0267.g10683 ⟨trivial, a10682, trivial, trivial, trivial, trivial, trivial⟩

theorem a10684 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0267.g10684 ⟨a10683, a10681, a10678, trivial⟩

theorem a10685 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 4, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0267.g10685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10686 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0267.g10686 ⟨a10685, trivial, trivial, trivial, trivial⟩

theorem a10687 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10687 ⟨trivial, a10686, trivial⟩

theorem a10688 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0267.g10688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10689 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0267.g10689 ⟨a10688, a10687, trivial, trivial, trivial⟩

theorem a10690 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10690 ⟨trivial, a10689, trivial⟩

theorem a10691 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0267.g10691 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10692 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10692 ⟨trivial, a10691, trivial⟩

theorem a10693 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0267.g10693 ⟨trivial, a10692, trivial, trivial, trivial⟩

theorem a10694 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0267.g10694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10695 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10695 ⟨trivial, a10694, trivial⟩

theorem a10696 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0267.g10696 ⟨trivial, a10695, trivial, trivial, trivial, a10693, trivial⟩

theorem a10697 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0267.g10697 ⟨a10696, a10690, trivial, trivial, trivial, a10684, trivial⟩

theorem a10698 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0267.g10698 ⟨a10697, trivial, a10676, trivial⟩

theorem a10699 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0267.g10699 ⟨a10698, a10662, trivial⟩

theorem a10700 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0267.g10700 ⟨trivial, trivial, trivial, trivial⟩

theorem a10701 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0267.g10701 ⟨a10700, trivial, trivial⟩

theorem a10702 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0267.g10702 ⟨trivial, trivial, trivial, trivial⟩

theorem a10703 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0267.g10703 ⟨a10702, a10701, trivial⟩

theorem a10704 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10704 ⟨trivial, a10703, trivial⟩

theorem a10705 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0267.g10705 ⟨a10704, a10699, trivial⟩

theorem a10706 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0267.g10706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10707 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0267.g10707 ⟨a10706, trivial, trivial⟩

theorem a10708 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0267.g10708 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10709 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0267.g10709 ⟨a10708, trivial, trivial, trivial⟩

theorem a10710 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10710 ⟨trivial, a10709, trivial⟩

theorem a10711 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0267.g10711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10712 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0267.g10712 ⟨a10711, trivial, trivial, trivial, trivial⟩

theorem a10713 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0267.g10713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a10714 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10714 ⟨trivial, a10713, trivial⟩

theorem a10715 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0267.g10715 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a10716 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0267.g10716 ⟨a10715, a10714, trivial, trivial, a10712, trivial⟩

theorem a10717 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0267.g10717 ⟨a10716, a10710, a10707, trivial⟩

theorem a10718 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0267.g10718 ⟨trivial, trivial, trivial, trivial⟩

theorem a10719 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0267.g10719 ⟨trivial, a10718, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
