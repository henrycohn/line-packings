module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2564
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2565
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2566
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2567
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0637
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0640

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a102560 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2564.g102560 ⟨trivial, a102559, trivial, trivial, trivial⟩

theorem a102561 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2564.g102561 ⟨trivial, trivial, trivial, a102560, trivial, trivial⟩

theorem a102562 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2564.g102562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102563 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2564.g102563 ⟨trivial, trivial, trivial, trivial⟩

theorem a102564 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2564.g102564 ⟨trivial, a102563, trivial⟩

theorem a102565 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2564.g102565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102566 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2564.g102566 ⟨a102565, a102564, trivial, a102562, a102561, trivial, trivial, trivial, a102557, trivial⟩

theorem a102567 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2564.g102567 ⟨a102566, a102556, a102535, a102521, a102512, trivial⟩

theorem a102568 : GoodAt (mkPar 12 5) tab12 [3, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2564.g102568 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102569 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2564.g102569 ⟨trivial, trivial, trivial, trivial⟩

theorem a102570 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2564.g102570 ⟨trivial, trivial, trivial, trivial⟩

theorem a102571 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2564.g102571 ⟨trivial, trivial, a102570, trivial⟩

theorem a102572 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2564.g102572 ⟨trivial, trivial, trivial, trivial⟩

theorem a102573 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2564.g102573 ⟨trivial, a102572, trivial⟩

theorem a102574 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2564.g102574 ⟨trivial, a102573, a102571, a102569, trivial⟩

theorem a102575 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2564.g102575 ⟨trivial, trivial, trivial⟩

theorem a102576 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2564.g102576 ⟨trivial, a102575, trivial, trivial⟩

theorem a102577 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2564.g102577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102578 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2564.g102578 ⟨a102577, trivial, trivial⟩

theorem a102579 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2564.g102579 ⟨trivial, trivial, a102578, trivial⟩

theorem a102580 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2564.g102580 ⟨trivial, a102579, trivial⟩

theorem a102581 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2564.g102581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102582 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2564.g102582 ⟨trivial, a102581, trivial⟩

theorem a102583 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2564.g102583 ⟨trivial, a102582, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102584 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2564.g102584 ⟨a102583, a102580, trivial, a102576, trivial⟩

theorem a102585 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2564.g102585 ⟨trivial, trivial, a102584, trivial⟩

theorem a102586 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2564.g102586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102587 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2564.g102587 ⟨trivial, trivial, trivial, a102586, trivial, trivial⟩

theorem a102588 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2564.g102588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102589 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2564.g102589 ⟨trivial, trivial, trivial⟩

theorem a102590 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2564.g102590 ⟨trivial, a102589, trivial⟩

theorem a102591 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 17 Block2564.g102591 ⟨trivial, a102590, a102588, a102587, trivial, trivial⟩

theorem a102592 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2564.g102592 ⟨a102591, trivial, trivial⟩

theorem a102593 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2564.g102593 ⟨trivial, trivial, trivial, trivial⟩

theorem a102594 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2564.g102594 ⟨trivial, trivial, trivial⟩

theorem a102595 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2564.g102595 ⟨trivial, a102594, trivial⟩

theorem a102596 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2564.g102596 ⟨trivial, trivial, a102595, trivial⟩

theorem a102597 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2564.g102597 ⟨trivial, trivial, trivial⟩

theorem a102598 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2564.g102598 ⟨trivial, a102597, trivial⟩

theorem a102599 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2564.g102599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102600 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 7 Block2565.g102600 ⟨a102599, a102598, a102596, a102593, trivial, trivial, trivial, trivial⟩

theorem a102601 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2565.g102601 ⟨a102600, trivial, trivial⟩

theorem a102602 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102602 ⟨trivial, a102601, trivial⟩

theorem a102603 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2565.g102603 ⟨trivial, trivial, trivial⟩

theorem a102604 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102604 ⟨trivial, a102603, trivial⟩

theorem a102605 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2565.g102605 ⟨trivial, a102604, trivial, trivial⟩

theorem a102606 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102606 ⟨trivial, a102605, trivial⟩

theorem a102607 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2565.g102607 ⟨trivial, a102606, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102608 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2565.g102608 ⟨a102607, a102602, a102592, trivial⟩

theorem a102609 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2565.g102609 ⟨trivial, trivial, trivial⟩

theorem a102610 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2565.g102610 ⟨trivial, trivial, a102609, trivial⟩

theorem a102611 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2565.g102611 ⟨trivial, trivial, trivial⟩

theorem a102612 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102612 ⟨trivial, a102611, trivial⟩

theorem a102613 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2565.g102613 ⟨trivial, a102612, a102610, trivial, trivial⟩

theorem a102614 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2565.g102614 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102615 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2565.g102615 ⟨a102614, trivial, trivial⟩

theorem a102616 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102616 ⟨trivial, a102615, trivial⟩

theorem a102617 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2565.g102617 ⟨trivial, trivial, a102616, trivial⟩

theorem a102618 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2565.g102618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102619 ⟨trivial, a102618, trivial⟩

theorem a102620 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2565.g102620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102621 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2565.g102621 ⟨trivial, trivial, trivial, a102620, trivial⟩

theorem a102622 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2565.g102622 ⟨trivial, trivial, trivial⟩

theorem a102623 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102623 ⟨trivial, a102622, trivial⟩

theorem a102624 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2565.g102624 ⟨trivial, a102623, trivial, trivial⟩

theorem a102625 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2565.g102625 ⟨trivial, trivial, a102624, trivial, trivial⟩

theorem a102626 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2565.g102626 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102627 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102627 ⟨trivial, a102626, trivial⟩

theorem a102628 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102628 ⟨trivial, a102627, trivial⟩

theorem a102629 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2565.g102629 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102630 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2565.g102630 ⟨a102629, a102628, a102625, a102621, trivial, trivial, a102619, trivial⟩

theorem a102631 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2565.g102631 ⟨a102630, trivial, trivial⟩

theorem a102632 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2565.g102632 ⟨trivial, trivial, trivial, trivial⟩

theorem a102633 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2565.g102633 ⟨trivial, trivial, a102632, trivial, trivial, trivial, trivial, trivial⟩

theorem a102634 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2565.g102634 ⟨a102633, trivial, trivial⟩

theorem a102635 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102635 ⟨trivial, a102634, trivial⟩

theorem a102636 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2565.g102636 ⟨trivial, trivial, trivial⟩

theorem a102637 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2565.g102637 ⟨trivial, a102636, trivial⟩

theorem a102638 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2565.g102638 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102639 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2565.g102639 ⟨a102638, a102637, trivial, trivial⟩

theorem a102640 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2566.g102640 ⟨trivial, trivial, trivial, trivial⟩

theorem a102641 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2566.g102641 ⟨trivial, trivial, a102640, trivial, trivial⟩

theorem a102642 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2566.g102642 ⟨trivial, trivial, trivial, trivial⟩

theorem a102643 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102643 ⟨trivial, a102642, trivial⟩

theorem a102644 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 86 Block2566.g102644 ⟨trivial, a102643, trivial, a102641, trivial, trivial, a102639, trivial⟩

theorem a102645 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2566.g102645 ⟨a102644, a102635, a102631, trivial⟩

theorem a102646 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102646 ⟨trivial, a102645, trivial⟩

theorem a102647 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2566.g102647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102648 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2566.g102648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102649 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2566.g102649 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102650 ⟨trivial, a102649, trivial⟩

theorem a102651 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102651 ⟨trivial, a102650, trivial⟩

theorem a102652 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2566.g102652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102653 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2566.g102653 ⟨a102652, a102651, trivial, trivial⟩

theorem a102654 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2566.g102654 ⟨trivial, trivial, trivial⟩

theorem a102655 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102655 ⟨trivial, a102654, trivial⟩

theorem a102656 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2566.g102656 ⟨trivial, a102655, trivial, trivial⟩

theorem a102657 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102657 ⟨trivial, a102656, trivial⟩

theorem a102658 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2566.g102658 ⟨trivial, a102657, trivial, a102653, trivial⟩

theorem a102659 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102659 ⟨trivial, a102658, trivial⟩

theorem a102660 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2566.g102660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102661 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block2566.g102661 ⟨a102660, a102659, trivial, a102648, trivial, trivial, trivial, a102647, trivial⟩

theorem a102662 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2566.g102662 ⟨a102661, a102646, a102617, a102613, a102608, trivial⟩

theorem a102663 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2566.g102663 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102664 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102664 ⟨trivial, a102663, trivial⟩

theorem a102665 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2566.g102665 ⟨a102664, a102662, trivial⟩

theorem a102666 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2566.g102666 ⟨trivial, trivial, trivial, trivial⟩

theorem a102667 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2566.g102667 ⟨trivial, trivial, trivial⟩

theorem a102668 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2566.g102668 ⟨trivial, trivial, a102667, trivial⟩

theorem a102669 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102669 ⟨trivial, a102668, trivial⟩

theorem a102670 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2566.g102670 ⟨trivial, a102669, trivial, trivial, trivial, a102666, trivial⟩

theorem a102671 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2566.g102671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102672 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2566.g102672 ⟨trivial, trivial, a102671, trivial⟩

theorem a102673 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2566.g102673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102674 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2566.g102674 ⟨trivial, a102673, trivial⟩

theorem a102675 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2566.g102675 ⟨trivial, a102674, a102672, trivial, trivial⟩

theorem a102676 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2566.g102676 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102677 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2566.g102677 ⟨trivial, trivial, a102676, trivial⟩

theorem a102678 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2566.g102678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102679 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2566.g102679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102680 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2567.g102680 ⟨a102679, trivial, trivial⟩

theorem a102681 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2567.g102681 ⟨trivial, trivial, trivial, a102680, trivial⟩

theorem a102682 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102682 ⟨trivial, a102681, trivial⟩

theorem a102683 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2567.g102683 ⟨trivial, a102682, trivial, trivial, trivial, a102678, trivial⟩

theorem a102684 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102684 ⟨trivial, a102683, trivial⟩

theorem a102685 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2567.g102685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102686 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 10 62 Block2567.g102686 ⟨a102685, a102684, a102677, a102675, trivial, trivial, trivial, trivial, trivial, a102670, trivial⟩

theorem a102687 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 6 Block2567.g102687 ⟨a102686, a102665, a102585, a102574, a102568, trivial, trivial, a102567, trivial⟩

theorem a102688 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 0 Block2567.g102688 ⟨a102687, a102501, a102075, a102039, a102028, trivial⟩

theorem a102689 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2567.g102689 ⟨trivial, trivial, trivial⟩

theorem a102690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2567.g102690 ⟨trivial, trivial, trivial, trivial⟩

theorem a102691 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102691 ⟨trivial, a102690, trivial⟩

theorem a102692 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2567.g102692 ⟨trivial, trivial, trivial⟩

theorem a102693 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102693 ⟨trivial, a102692, trivial⟩

theorem a102694 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2567.g102694 ⟨trivial, a102693, trivial, trivial⟩

theorem a102695 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2567.g102695 ⟨trivial, a102694, trivial, trivial, trivial, trivial, trivial⟩

theorem a102696 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2567.g102696 ⟨a102695, a102691, trivial⟩

theorem a102697 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2567.g102697 ⟨trivial, trivial, trivial, trivial⟩

theorem a102698 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2567.g102698 ⟨trivial, trivial, trivial, trivial, trivial, a102697, trivial⟩

theorem a102699 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2567.g102699 ⟨a102698, a102696, trivial⟩

theorem a102700 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102700 ⟨trivial, a102699, trivial⟩

theorem a102701 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2567.g102701 ⟨trivial, trivial, trivial⟩

theorem a102702 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2567.g102702 ⟨trivial, trivial, trivial, trivial⟩

theorem a102703 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102703 ⟨trivial, a102702, trivial⟩

theorem a102704 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2567.g102704 ⟨trivial, a102703, trivial, trivial, trivial, trivial, a102701, trivial⟩

theorem a102705 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2567.g102705 ⟨a102704, a102700, trivial, a102689, trivial⟩

theorem a102706 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2567.g102706 ⟨trivial, trivial, trivial, trivial⟩

theorem a102707 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2567.g102707 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2567.g102708 ⟨a102707, trivial, trivial⟩

theorem a102709 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102709 ⟨trivial, a102708, trivial⟩

theorem a102710 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2567.g102710 ⟨trivial, trivial, trivial⟩

theorem a102711 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102711 ⟨trivial, a102710, trivial⟩

theorem a102712 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102712 ⟨trivial, a102711, trivial⟩

theorem a102713 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2567.g102713 ⟨trivial, a102712, trivial, trivial⟩

theorem a102714 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2567.g102714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102715 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2567.g102715 ⟨a102714, trivial, trivial⟩

theorem a102716 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2567.g102716 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102717 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2567.g102717 ⟨a102716, a102715, trivial⟩

theorem a102718 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2567.g102718 ⟨trivial, a102717, trivial⟩

theorem a102719 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 1, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2567.g102719 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
