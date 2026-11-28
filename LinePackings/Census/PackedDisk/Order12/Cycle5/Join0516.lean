module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2064
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2065
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2066
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2067
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0515

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a82560 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82560 ⟨trivial, a82559, trivial⟩

theorem a82561 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82561 ⟨trivial, a82560, trivial⟩

theorem a82562 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2064.g82562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82563 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82563 ⟨trivial, a82562, trivial⟩

theorem a82564 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 318 Block2064.g82564 ⟨trivial, a82563, a82561, trivial, trivial, trivial, trivial, trivial, a82557, trivial⟩

theorem a82565 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2064.g82565 ⟨a82564, a82556, a82548, trivial, trivial, a82539, trivial⟩

theorem a82566 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2064.g82566 ⟨a82565, a82535, trivial, trivial⟩

theorem a82567 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2064.g82567 ⟨trivial, trivial, trivial, trivial⟩

theorem a82568 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82568 ⟨trivial, a82567, trivial⟩

theorem a82569 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2064.g82569 ⟨a82568, a82566, trivial⟩

theorem a82570 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2064.g82570 ⟨trivial, trivial, trivial⟩

theorem a82571 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82571 ⟨trivial, a82570, trivial⟩

theorem a82572 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2064.g82572 ⟨trivial, a82571, trivial, trivial, trivial⟩

theorem a82573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2064.g82573 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82574 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2064.g82574 ⟨a82573, trivial, trivial⟩

theorem a82575 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2064.g82575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82576 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2064.g82576 ⟨a82575, a82574, trivial⟩

theorem a82577 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82577 ⟨trivial, a82576, trivial⟩

theorem a82578 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2064.g82578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82579 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2064.g82579 ⟨a82578, a82577, a82572, trivial, trivial⟩

theorem a82580 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2064.g82580 ⟨trivial, trivial, trivial, trivial⟩

theorem a82581 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2064.g82581 ⟨trivial, trivial, trivial, trivial⟩

theorem a82582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2064.g82582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a82581, trivial⟩

theorem a82583 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2064.g82583 ⟨a82582, trivial, trivial⟩

theorem a82584 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2064.g82584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82585 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2064.g82585 ⟨a82584, trivial, a82583, trivial⟩

theorem a82586 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82586 ⟨trivial, a82585, trivial⟩

theorem a82587 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2064.g82587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82588 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82588 ⟨trivial, a82587, trivial⟩

theorem a82589 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2064.g82589 ⟨trivial, a82588, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82590 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2064.g82590 ⟨a82589, a82586, trivial, trivial, trivial⟩

theorem a82591 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82591 ⟨trivial, a82590, trivial⟩

theorem a82592 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2064.g82592 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82593 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2064.g82593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82594 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2064.g82594 ⟨trivial, a82593, trivial⟩

theorem a82595 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2064.g82595 ⟨trivial, a82594, trivial, trivial, trivial, trivial, trivial, a82592, trivial⟩

theorem a82596 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2064.g82596 ⟨a82595, a82591, a82580, trivial, trivial, a82579, trivial⟩

theorem a82597 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2064.g82597 ⟨a82596, a82569, a82511, trivial⟩

theorem a82598 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2064.g82598 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82599 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2064.g82599 ⟨a82598, trivial, trivial⟩

theorem a82600 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82600 ⟨trivial, a82599, trivial⟩

theorem a82601 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82601 ⟨trivial, a82600, trivial⟩

theorem a82602 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2065.g82602 ⟨trivial, a82601, trivial, trivial⟩

theorem a82603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2065.g82603 ⟨trivial, trivial, trivial, trivial⟩

theorem a82604 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82604 ⟨trivial, a82603, trivial⟩

theorem a82605 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2065.g82605 ⟨trivial, a82604, a82602, trivial⟩

theorem a82606 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82606 ⟨trivial, a82605, trivial⟩

theorem a82607 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2065.g82607 ⟨a82606, a82597, trivial⟩

theorem a82608 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2065.g82608 ⟨trivial, trivial, trivial, trivial⟩

theorem a82609 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2065.g82609 ⟨trivial, trivial, trivial, trivial⟩

theorem a82610 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82610 ⟨trivial, a82609, trivial⟩

theorem a82611 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82611 ⟨trivial, a82610, trivial⟩

theorem a82612 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2065.g82612 ⟨trivial, a82611, trivial, trivial, trivial, a82608, trivial⟩

theorem a82613 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2065.g82613 ⟨a82612, trivial, trivial⟩

theorem a82614 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2065.g82614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82615 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2065.g82615 ⟨a82614, a82613, trivial⟩

theorem a82616 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82616 ⟨trivial, a82615, trivial⟩

theorem a82617 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2065.g82617 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82618 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2065.g82618 ⟨a82617, a82616, trivial, trivial⟩

theorem a82619 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2065.g82619 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82620 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2065.g82620 ⟨a82619, trivial, trivial⟩

theorem a82621 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82621 ⟨trivial, a82620, trivial⟩

theorem a82622 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82622 ⟨trivial, a82621, trivial⟩

theorem a82623 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2065.g82623 ⟨trivial, trivial, trivial, trivial⟩

theorem a82624 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2065.g82624 ⟨trivial, trivial, a82623, trivial, trivial, trivial, trivial⟩

theorem a82625 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2065.g82625 ⟨a82624, a82622, trivial, trivial⟩

theorem a82626 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82626 ⟨trivial, a82625, trivial⟩

theorem a82627 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2065.g82627 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82628 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2065.g82628 ⟨a82627, a82626, trivial, a82618, trivial⟩

theorem a82629 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2065.g82629 ⟨trivial, trivial, trivial, trivial⟩

theorem a82630 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82630 ⟨trivial, a82629, trivial⟩

theorem a82631 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2065.g82631 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82632 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2065.g82632 ⟨a82631, a82630, trivial, trivial⟩

theorem a82633 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82633 ⟨trivial, a82632, trivial⟩

theorem a82634 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2065.g82634 ⟨a82633, trivial⟩

theorem a82635 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2065.g82635 ⟨trivial, trivial, trivial, trivial⟩

theorem a82636 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2065.g82636 ⟨trivial, a82635, trivial⟩

theorem a82637 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2065.g82637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82638 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2065.g82638 ⟨a82637, a82636, trivial, trivial⟩

theorem a82639 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2065.g82639 ⟨a82638, trivial⟩

theorem a82640 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2066.g82640 ⟨a82639, trivial⟩

theorem a82641 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2066.g82641 ⟨trivial, a82640, a82634, trivial⟩

theorem a82642 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2066.g82642 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82643 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2066.g82643 ⟨a82642, trivial, trivial⟩

theorem a82644 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82644 ⟨trivial, a82643, trivial⟩

theorem a82645 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82645 ⟨trivial, a82644, trivial⟩

theorem a82646 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2066.g82646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82647 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2066.g82647 ⟨a82646, a82645, trivial, trivial, trivial⟩

theorem a82648 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2066.g82648 ⟨trivial, trivial, trivial⟩

theorem a82649 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82649 ⟨trivial, a82648, trivial⟩

theorem a82650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2066.g82650 ⟨trivial, a82649, trivial, trivial, trivial⟩

theorem a82651 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82651 ⟨trivial, a82650, trivial⟩

theorem a82652 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2066.g82652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82653 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2066.g82653 ⟨a82652, a82651, a82647, trivial⟩

theorem a82654 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2066.g82654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82655 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2066.g82655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82656 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82656 ⟨trivial, a82655, trivial⟩

theorem a82657 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2066.g82657 ⟨trivial, a82656, a82654, trivial⟩

theorem a82658 : GoodAt (mkPar 12 5) tab12 [2, 4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2066.g82658 ⟨a82657, trivial⟩

theorem a82659 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2066.g82659 ⟨a82658, trivial, a82653, trivial⟩

theorem a82660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2066.g82660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82661 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2066.g82661 ⟨a82660, trivial, trivial⟩

theorem a82662 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82662 ⟨trivial, a82661, trivial⟩

theorem a82663 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2066.g82663 ⟨trivial, trivial, a82662, trivial⟩

theorem a82664 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2066.g82664 ⟨trivial, trivial, trivial, trivial⟩

theorem a82665 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2066.g82665 ⟨trivial, trivial, trivial, trivial⟩

theorem a82666 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2066.g82666 ⟨trivial, trivial, trivial, trivial⟩

theorem a82667 : GoodAt (mkPar 12 5) tab12 [1, 5, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82667 ⟨trivial, a82666, trivial⟩

theorem a82668 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2066.g82668 ⟨trivial, a82667, trivial, trivial⟩

theorem a82669 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2066.g82669 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2066.g82670 ⟨a82669, a82668, a82665, trivial, trivial, trivial, a82664, trivial⟩

theorem a82671 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2066.g82671 ⟨a82670, trivial, trivial⟩

theorem a82672 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2066.g82672 ⟨trivial, trivial, trivial, trivial⟩

theorem a82673 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82673 ⟨trivial, a82672, trivial⟩

theorem a82674 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2066.g82674 ⟨trivial, a82673, trivial, trivial⟩

theorem a82675 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2066.g82675 ⟨trivial, trivial, trivial, trivial⟩

theorem a82676 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block2066.g82676 ⟨trivial, trivial, a82675, trivial, trivial, a82674, trivial⟩

theorem a82677 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2066.g82677 ⟨a82676, a82671, trivial⟩

theorem a82678 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2066.g82678 ⟨trivial, a82677, trivial⟩

theorem a82679 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2066.g82679 ⟨trivial, trivial, trivial, trivial⟩

theorem a82680 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2067.g82680 ⟨trivial, a82679, trivial⟩

theorem a82681 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2067.g82681 ⟨trivial, a82680, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82682 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2067.g82682 ⟨a82681, a82678, a82663, trivial, trivial⟩

theorem a82683 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82683 ⟨trivial, trivial, trivial, trivial⟩

theorem a82684 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2067.g82684 ⟨trivial, trivial, a82683, trivial⟩

theorem a82685 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2067.g82685 ⟨trivial, trivial, trivial⟩

theorem a82686 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82686 ⟨trivial, trivial, trivial, trivial⟩

theorem a82687 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2067.g82687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a82686, trivial⟩

theorem a82688 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2067.g82688 ⟨a82687, trivial, trivial⟩

theorem a82689 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2067.g82689 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82690 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2067.g82690 ⟨a82689, a82688, trivial⟩

theorem a82691 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2067.g82691 ⟨trivial, a82690, trivial⟩

theorem a82692 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2067.g82692 ⟨trivial, a82691, a82685, trivial⟩

theorem a82693 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82693 ⟨trivial, trivial, trivial, trivial⟩

theorem a82694 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82694 ⟨trivial, trivial, trivial, trivial⟩

theorem a82695 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82695 ⟨trivial, trivial, trivial, trivial⟩

theorem a82696 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2067.g82696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82697 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2067.g82697 ⟨a82696, a82695, a82694, trivial, trivial, trivial, a82693, trivial⟩

theorem a82698 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2067.g82698 ⟨a82697, trivial, trivial⟩

theorem a82699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82699 ⟨trivial, trivial, trivial, trivial⟩

theorem a82700 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82700 ⟨trivial, trivial, trivial, trivial⟩

theorem a82701 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 54 Block2067.g82701 ⟨trivial, trivial, a82700, trivial, trivial, a82699, trivial⟩

theorem a82702 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2067.g82702 ⟨a82701, a82698, trivial⟩

theorem a82703 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2067.g82703 ⟨trivial, a82702, trivial⟩

theorem a82704 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82704 ⟨trivial, trivial, trivial, trivial⟩

theorem a82705 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2067.g82705 ⟨trivial, trivial, a82704, trivial⟩

theorem a82706 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2067.g82706 ⟨trivial, a82705, trivial⟩

theorem a82707 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2067.g82707 ⟨trivial, a82706, trivial, trivial⟩

theorem a82708 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2067.g82708 ⟨trivial, trivial, trivial, trivial⟩

theorem a82709 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2067.g82709 ⟨trivial, a82708, trivial⟩

theorem a82710 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 79 Block2067.g82710 ⟨trivial, a82709, a82707, trivial, trivial, trivial, trivial, trivial⟩

theorem a82711 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2067.g82711 ⟨a82710, a82703, a82692, trivial, trivial⟩

theorem a82712 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2067.g82712 ⟨trivial, a82711, trivial⟩

theorem a82713 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2067.g82713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82714 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2067.g82714 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82715 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2067.g82715 ⟨trivial, a82714, trivial⟩

theorem a82716 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2067.g82716 ⟨trivial, a82715, trivial, trivial, trivial, trivial, a82713, trivial⟩

theorem a82717 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2067.g82717 ⟨a82716, a82712, a82684, a82682, trivial⟩

theorem a82718 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2067.g82718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82719 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2067.g82719 ⟨a82718, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
