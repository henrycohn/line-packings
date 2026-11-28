module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1264
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1265
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1266
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1267
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0315

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a50560 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1264.g50560 ⟨trivial, a50559, trivial, trivial, trivial, trivial⟩

theorem a50561 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1264.g50561 ⟨a50560, trivial, trivial⟩

theorem a50562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50562 ⟨trivial, a50561, trivial⟩

theorem a50563 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50563 ⟨trivial, a50562, trivial⟩

theorem a50564 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1264.g50564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50565 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1264.g50565 ⟨a50564, a50563, trivial⟩

theorem a50566 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50566 ⟨trivial, a50565, trivial⟩

theorem a50567 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1264.g50567 ⟨trivial, trivial, trivial⟩

theorem a50568 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1264.g50568 ⟨trivial, a50567, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50569 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1264.g50569 ⟨a50568, a50566, trivial, a50556, trivial⟩

theorem a50570 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1264.g50570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50571 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1264.g50571 ⟨a50570, trivial, trivial⟩

theorem a50572 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1264.g50572 ⟨trivial, trivial, trivial⟩

theorem a50573 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50573 ⟨trivial, a50572, trivial⟩

theorem a50574 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1264.g50574 ⟨trivial, a50573, trivial, trivial⟩

theorem a50575 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1264.g50575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50576 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1264.g50576 ⟨a50575, trivial, trivial⟩

theorem a50577 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50577 ⟨trivial, a50576, trivial⟩

theorem a50578 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1264.g50578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50579 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1264.g50579 ⟨a50578, a50577, a50574, a50571, trivial⟩

theorem a50580 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50580 ⟨trivial, a50579, trivial⟩

theorem a50581 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1264.g50581 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50582 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50582 ⟨trivial, a50581, trivial⟩

theorem a50583 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1264.g50583 ⟨trivial, a50582, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50584 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1264.g50584 ⟨a50583, a50580, trivial, trivial, a50569, trivial⟩

theorem a50585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1264.g50585 ⟨trivial, trivial, trivial, trivial⟩

theorem a50586 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50586 ⟨trivial, a50585, trivial⟩

theorem a50587 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1264.g50587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50588 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1264.g50588 ⟨a50587, a50586, trivial, trivial⟩

theorem a50589 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1264.g50589 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50590 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1264.g50590 ⟨a50589, a50588, trivial⟩

theorem a50591 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1264.g50591 ⟨a50590, trivial⟩

theorem a50592 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1264.g50592 ⟨trivial, trivial, trivial, trivial⟩

theorem a50593 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1264.g50593 ⟨trivial, a50592, trivial⟩

theorem a50594 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1264.g50594 ⟨trivial, a50593, trivial, trivial⟩

theorem a50595 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1264.g50595 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50596 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1264.g50596 ⟨a50595, a50594, trivial⟩

theorem a50597 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1264.g50597 ⟨a50596, trivial⟩

theorem a50598 : GoodAt (mkPar 12 5) tab12 [0, 4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1264.g50598 ⟨trivial, a50597, a50591, trivial⟩

theorem a50599 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1264.g50599 ⟨trivial, trivial, a50598, trivial⟩

theorem a50600 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1265.g50600 ⟨trivial, trivial, trivial, trivial⟩

theorem a50601 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1265.g50601 ⟨trivial, trivial, a50600, trivial⟩

theorem a50602 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1265.g50602 ⟨trivial, trivial, trivial, trivial⟩

theorem a50603 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50603 ⟨trivial, a50602, trivial⟩

theorem a50604 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1265.g50604 ⟨trivial, a50603, a50601, trivial⟩

theorem a50605 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1265.g50605 ⟨trivial, trivial, trivial, trivial⟩

theorem a50606 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1265.g50606 ⟨trivial, trivial, trivial, trivial⟩

theorem a50607 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50607 ⟨trivial, a50606, trivial⟩

theorem a50608 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1265.g50608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50609 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1265.g50609 ⟨a50608, a50607, trivial, a50605, trivial⟩

theorem a50610 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1265.g50610 ⟨trivial, trivial, a50609, trivial⟩

theorem a50611 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1265.g50611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50612 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1265.g50612 ⟨a50611, trivial, trivial, trivial⟩

theorem a50613 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1265.g50613 ⟨trivial, trivial, trivial, trivial⟩

theorem a50614 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1265.g50614 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50615 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1265.g50615 ⟨a50614, trivial, trivial, trivial⟩

theorem a50616 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50616 ⟨trivial, a50615, trivial⟩

theorem a50617 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1265.g50617 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50618 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1265.g50618 ⟨a50617, a50616, trivial⟩

theorem a50619 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1265.g50619 ⟨trivial, trivial, trivial⟩

theorem a50620 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1265.g50620 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50621 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50621 ⟨trivial, a50620, trivial⟩

theorem a50622 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1265.g50622 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50623 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1265.g50623 ⟨a50622, a50621, trivial⟩

theorem a50624 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50624 ⟨trivial, a50623, trivial⟩

theorem a50625 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1265.g50625 ⟨trivial, a50624, a50619, trivial⟩

theorem a50626 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1265.g50626 ⟨trivial, trivial, trivial, trivial⟩

theorem a50627 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1265.g50627 ⟨trivial, trivial, trivial, trivial⟩

theorem a50628 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50628 ⟨trivial, a50627, trivial⟩

theorem a50629 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1265.g50629 ⟨trivial, a50628, trivial, trivial⟩

theorem a50630 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1265.g50630 ⟨trivial, trivial, trivial⟩

theorem a50631 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50631 ⟨trivial, a50630, trivial⟩

theorem a50632 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block1265.g50632 ⟨trivial, a50631, a50629, trivial, trivial, trivial, a50626, trivial⟩

theorem a50633 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1265.g50633 ⟨a50632, a50625, a50618, trivial⟩

theorem a50634 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50634 ⟨trivial, a50633, trivial⟩

theorem a50635 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1265.g50635 ⟨trivial, trivial, trivial, trivial⟩

theorem a50636 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1265.g50636 ⟨trivial, trivial, trivial⟩

theorem a50637 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50637 ⟨trivial, a50636, trivial⟩

theorem a50638 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1265.g50638 ⟨trivial, a50637, trivial, trivial, trivial⟩

theorem a50639 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1265.g50639 ⟨trivial, a50638, trivial⟩

theorem a50640 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1266.g50640 ⟨trivial, a50639, trivial, trivial, trivial, trivial, a50635, trivial⟩

theorem a50641 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1266.g50641 ⟨a50640, a50634, a50613, a50612, trivial⟩

theorem a50642 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1266.g50642 ⟨trivial, trivial, trivial, trivial⟩

theorem a50643 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1266.g50643 ⟨trivial, trivial, a50642, trivial⟩

theorem a50644 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1266.g50644 ⟨trivial, trivial, trivial⟩

theorem a50645 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1266.g50645 ⟨trivial, trivial, trivial⟩

theorem a50646 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50646 ⟨trivial, a50645, trivial⟩

theorem a50647 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50647 ⟨trivial, a50646, trivial⟩

theorem a50648 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1266.g50648 ⟨trivial, a50647, trivial, trivial⟩

theorem a50649 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1266.g50649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50650 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1266.g50650 ⟨a50649, a50648, a50644, trivial⟩

theorem a50651 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1266.g50651 ⟨trivial, trivial, trivial, trivial⟩

theorem a50652 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1266.g50652 ⟨trivial, trivial, trivial⟩

theorem a50653 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1266.g50653 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50654 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1266.g50654 ⟨a50653, a50652, trivial, trivial⟩

theorem a50655 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50655 ⟨trivial, a50654, trivial⟩

theorem a50656 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1266.g50656 ⟨trivial, a50655, a50651, trivial⟩

theorem a50657 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1266.g50657 ⟨trivial, trivial, trivial⟩

theorem a50658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1266.g50658 ⟨trivial, trivial, trivial⟩

theorem a50659 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1266.g50659 ⟨trivial, trivial, trivial⟩

theorem a50660 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50660 ⟨trivial, a50659, trivial⟩

theorem a50661 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1266.g50661 ⟨trivial, a50660, a50658, trivial⟩

theorem a50662 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1266.g50662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50663 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1266.g50663 ⟨a50662, a50661, a50657, trivial⟩

theorem a50664 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50664 ⟨trivial, a50663, trivial⟩

theorem a50665 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1266.g50665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50666 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1266.g50666 ⟨trivial, trivial, trivial, trivial⟩

theorem a50667 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 110 Block1266.g50667 ⟨trivial, trivial, a50666, trivial, trivial, trivial, a50665, trivial⟩

theorem a50668 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1266.g50668 ⟨a50667, a50664, a50656, a50650, trivial⟩

theorem a50669 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50669 ⟨trivial, a50668, trivial⟩

theorem a50670 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1266.g50670 ⟨trivial, trivial, trivial, trivial⟩

theorem a50671 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50671 ⟨trivial, a50670, trivial⟩

theorem a50672 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1266.g50672 ⟨trivial, a50671, trivial, trivial, trivial, trivial⟩

theorem a50673 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1266.g50673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50674 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1266.g50674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50675 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50675 ⟨trivial, a50674, trivial⟩

theorem a50676 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1266.g50676 ⟨trivial, a50675, trivial, trivial, a50673, trivial⟩

theorem a50677 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1266.g50677 ⟨trivial, a50676, trivial⟩

theorem a50678 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1266.g50678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50679 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1266.g50679 ⟨a50678, a50677, trivial, trivial, trivial, trivial, trivial, a50672, trivial⟩

theorem a50680 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1267.g50680 ⟨a50679, a50669, a50643, trivial, a50641, trivial⟩

theorem a50681 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1267.g50681 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50682 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50682 ⟨trivial, a50681, trivial⟩

theorem a50683 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1267.g50683 ⟨a50682, a50680, trivial⟩

theorem a50684 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1267.g50684 ⟨trivial, trivial, trivial, trivial⟩

theorem a50685 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1267.g50685 ⟨trivial, a50684, trivial, trivial⟩

theorem a50686 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50686 ⟨trivial, a50685, trivial⟩

theorem a50687 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1267.g50687 ⟨trivial, a50686, trivial, trivial, trivial, trivial⟩

theorem a50688 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1267.g50688 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50689 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50689 ⟨trivial, a50688, trivial⟩

theorem a50690 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1267.g50690 ⟨trivial, a50689, trivial, trivial, trivial, a50687, trivial⟩

theorem a50691 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1267.g50691 ⟨trivial, trivial, trivial, trivial⟩

theorem a50692 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50692 ⟨trivial, a50691, trivial⟩

theorem a50693 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1267.g50693 ⟨trivial, a50692, trivial, trivial, trivial⟩

theorem a50694 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1267.g50694 ⟨a50693, trivial⟩

theorem a50695 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1267.g50695 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50696 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1267.g50696 ⟨a50695, trivial⟩

theorem a50697 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1267.g50697 ⟨trivial, a50696, a50694, trivial⟩

theorem a50698 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1267.g50698 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50699 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1267.g50699 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50700 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50700 ⟨trivial, a50699, trivial⟩

theorem a50701 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1267.g50701 ⟨trivial, a50700, trivial, trivial, a50698, trivial⟩

theorem a50702 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1267.g50702 ⟨trivial, trivial, a50701, trivial⟩

theorem a50703 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1267.g50703 ⟨trivial, trivial, trivial⟩

theorem a50704 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50704 ⟨trivial, a50703, trivial⟩

theorem a50705 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1267.g50705 ⟨trivial, a50704, trivial, trivial⟩

theorem a50706 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1267.g50706 ⟨trivial, a50705, trivial, trivial, trivial⟩

theorem a50707 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50707 ⟨trivial, a50706, trivial⟩

theorem a50708 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1267.g50708 ⟨trivial, a50707, trivial, trivial, trivial, trivial⟩

theorem a50709 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1267.g50709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50710 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1267.g50710 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a50711 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50711 ⟨trivial, a50710, trivial⟩

theorem a50712 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1267.g50712 ⟨trivial, a50711, trivial, trivial⟩

theorem a50713 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1267.g50713 ⟨trivial, trivial, trivial, trivial⟩

theorem a50714 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1267.g50714 ⟨trivial, a50713, trivial, trivial, trivial⟩

theorem a50715 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50715 ⟨trivial, a50714, trivial⟩

theorem a50716 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 18 Block1267.g50716 ⟨trivial, a50715, a50712, trivial, a50709, trivial⟩

theorem a50717 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1267.g50717 ⟨trivial, a50716, trivial⟩

theorem a50718 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1267.g50718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a50719 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1267.g50719 ⟨a50718, a50717, trivial, trivial, trivial, a50708, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
