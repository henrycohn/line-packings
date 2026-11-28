module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0240
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0241
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0242
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0243
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0059

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a9600 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0240.g9600 ⟨a9599, trivial⟩

theorem a9601 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0240.g9601 ⟨trivial, trivial, trivial, trivial, a9600, trivial⟩

theorem a9602 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0240.g9602 ⟨a9601, a9598, trivial, trivial⟩

theorem a9603 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0240.g9603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9604 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0240.g9604 ⟨trivial, a9603, trivial⟩

theorem a9605 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0240.g9605 ⟨trivial, a9604, trivial⟩

theorem a9606 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0240.g9606 ⟨trivial, trivial, trivial, trivial⟩

theorem a9607 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0240.g9607 ⟨a9606, trivial⟩

theorem a9608 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0240.g9608 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9609 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0240.g9609 ⟨trivial, trivial, trivial, trivial, trivial, a9608, trivial⟩

theorem a9610 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0240.g9610 ⟨a9609, a9607, a9605, trivial, trivial, a9602, trivial⟩

theorem a9611 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0240.g9611 ⟨a9610, a9597, trivial, trivial⟩

theorem a9612 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0240.g9612 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9613 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0240.g9613 ⟨a9612, trivial, trivial, trivial⟩

theorem a9614 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0240.g9614 ⟨trivial, trivial, trivial⟩

theorem a9615 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0240.g9615 ⟨trivial, trivial, trivial, trivial, a9614, trivial⟩

theorem a9616 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0240.g9616 ⟨a9615, trivial, trivial, trivial, trivial⟩

theorem a9617 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0240.g9617 ⟨trivial, a9616, trivial⟩

theorem a9618 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0240.g9618 ⟨trivial, trivial, trivial, trivial⟩

theorem a9619 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0240.g9619 ⟨a9618, a9617, a9613, trivial⟩

theorem a9620 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0240.g9620 ⟨trivial, trivial, trivial⟩

theorem a9621 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0240.g9621 ⟨trivial, trivial, trivial⟩

theorem a9622 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0240.g9622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9623 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0240.g9623 ⟨trivial, a9622, trivial⟩

theorem a9624 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0240.g9624 ⟨trivial, trivial, trivial, trivial⟩

theorem a9625 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0240.g9625 ⟨trivial, trivial, trivial, trivial, trivial, a9624, trivial⟩

theorem a9626 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0240.g9626 ⟨a9625, trivial, trivial, trivial, a9623, trivial⟩

theorem a9627 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0240.g9627 ⟨a9626, a9621, a9620, trivial⟩

theorem a9628 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0240.g9628 ⟨trivial, a9627, trivial⟩

theorem a9629 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0240.g9629 ⟨trivial, trivial, trivial, trivial⟩

theorem a9630 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0240.g9630 ⟨trivial, a9629, trivial⟩

theorem a9631 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0240.g9631 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9632 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0240.g9632 ⟨trivial, trivial, a9631, trivial⟩

theorem a9633 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0240.g9633 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9634 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0240.g9634 ⟨trivial, a9633, trivial⟩

theorem a9635 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0240.g9635 ⟨trivial, trivial, trivial, trivial⟩

theorem a9636 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0240.g9636 ⟨trivial, a9635, trivial⟩

theorem a9637 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0240.g9637 ⟨trivial, a9636, trivial, trivial, trivial, trivial, a9634, trivial⟩

theorem a9638 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0240.g9638 ⟨a9637, trivial, a9632, a9630, trivial⟩

theorem a9639 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0240.g9639 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9640 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0241.g9640 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9641 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0241.g9641 ⟨trivial, a9640, trivial⟩

theorem a9642 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0241.g9642 ⟨trivial, a9641, a9639, trivial⟩

theorem a9643 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0241.g9643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9644 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0241.g9644 ⟨a9643, trivial, trivial, trivial, trivial, trivial⟩

theorem a9645 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0241.g9645 ⟨trivial, a9644, trivial⟩

theorem a9646 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0241.g9646 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9647 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0241.g9647 ⟨trivial, trivial, trivial, trivial⟩

theorem a9648 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0241.g9648 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9649 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0241.g9649 ⟨trivial, a9648, trivial⟩

theorem a9650 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0241.g9650 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9651 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0241.g9651 ⟨a9650, a9649, a9647, trivial, trivial, trivial, a9646, trivial⟩

theorem a9652 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0241.g9652 ⟨a9651, a9645, a9642, trivial, trivial, a9638, trivial⟩

theorem a9653 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0241.g9653 ⟨a9652, a9628, a9619, trivial, trivial⟩

theorem a9654 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0241.g9654 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9655 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0241.g9655 ⟨a9654, trivial, trivial, trivial, trivial⟩

theorem a9656 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0241.g9656 ⟨trivial, a9655, trivial⟩

theorem a9657 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0241.g9657 ⟨a9656, a9653, trivial⟩

theorem a9658 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0241.g9658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9659 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0241.g9659 ⟨a9658, trivial, trivial, trivial, trivial⟩

theorem a9660 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0241.g9660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9661 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0241.g9661 ⟨a9660, trivial, trivial, trivial, trivial⟩

theorem a9662 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0241.g9662 ⟨trivial, a9661, trivial⟩

theorem a9663 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0241.g9663 ⟨trivial, a9662, a9659, trivial⟩

theorem a9664 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0241.g9664 ⟨a9663, a9657, a9611, trivial⟩

theorem a9665 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0241.g9665 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9666 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0241.g9666 ⟨trivial, trivial, trivial, a9665, trivial, trivial⟩

theorem a9667 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0241.g9667 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9668 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0241.g9668 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9669 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0241.g9669 ⟨trivial, trivial, a9668, trivial⟩

theorem a9670 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0241.g9670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9671 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0241.g9671 ⟨a9670, trivial, a9669, trivial, trivial⟩

theorem a9672 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0241.g9672 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9673 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0241.g9673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9674 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0241.g9674 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9675 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0241.g9675 ⟨trivial, a9674, trivial⟩

theorem a9676 : GoodAt (mkPar 11 4) tab11 [0, 7, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0241.g9676 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9677 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0241.g9677 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9676, trivial⟩

theorem a9678 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0241.g9678 ⟨a9677, a9675, trivial, a9673, a9672, trivial, trivial, a9671, trivial⟩

theorem a9679 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0241.g9679 ⟨a9678, a9667, a9666, trivial, trivial⟩

theorem a9680 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0242.g9680 ⟨trivial, trivial, trivial, trivial⟩

theorem a9681 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0242.g9681 ⟨trivial, trivial, trivial, trivial⟩

theorem a9682 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0242.g9682 ⟨trivial, a9681, trivial⟩

theorem a9683 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0242.g9683 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9684 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0242.g9684 ⟨a9683, a9682, trivial, trivial, trivial⟩

theorem a9685 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0242.g9685 ⟨trivial, trivial, a9684, trivial⟩

theorem a9686 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0242.g9686 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9687 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0242.g9687 ⟨trivial, a9686, trivial⟩

theorem a9688 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0242.g9688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9689 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0242.g9689 ⟨a9688, a9687, a9685, trivial⟩

theorem a9690 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0242.g9690 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9691 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0242.g9691 ⟨a9690, trivial, trivial, trivial⟩

theorem a9692 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0242.g9692 ⟨trivial, a9691, trivial⟩

theorem a9693 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0242.g9693 ⟨trivial, trivial, trivial, trivial⟩

theorem a9694 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0242.g9694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9693, trivial⟩

theorem a9695 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0242.g9695 ⟨a9694, a9692, trivial, trivial, trivial⟩

theorem a9696 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0242.g9696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9697 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0242.g9697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9698 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0242.g9698 ⟨a9697, trivial, trivial, trivial, trivial⟩

theorem a9699 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0242.g9699 ⟨trivial, a9698, trivial⟩

theorem a9700 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0242.g9700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9701 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0242.g9701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9702 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0242.g9702 ⟨trivial, a9701, trivial⟩

theorem a9703 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0242.g9703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9704 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0242.g9704 ⟨a9703, a9702, trivial, trivial, trivial, trivial, a9700, trivial⟩

theorem a9705 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0242.g9705 ⟨a9704, a9699, trivial, a9696, trivial, trivial⟩

theorem a9706 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0242.g9706 ⟨trivial, a9705, trivial⟩

theorem a9707 : GoodAt (mkPar 11 4) tab11 [2, 4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0242.g9707 ⟨trivial, trivial, trivial, trivial⟩

theorem a9708 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0242.g9708 ⟨a9707, a9706, a9695, trivial⟩

theorem a9709 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0242.g9709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9710 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0242.g9710 ⟨trivial, trivial, trivial, a9709, trivial, trivial⟩

theorem a9711 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0242.g9711 ⟨trivial, trivial, trivial⟩

theorem a9712 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0242.g9712 ⟨trivial, a9711, trivial, trivial, trivial⟩

theorem a9713 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0242.g9713 ⟨trivial, trivial, trivial⟩

theorem a9714 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0242.g9714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9715 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0242.g9715 ⟨a9714, trivial, a9713, trivial, trivial⟩

theorem a9716 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0242.g9716 ⟨trivial, a9715, trivial⟩

theorem a9717 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0242.g9717 ⟨trivial, trivial, trivial, trivial⟩

theorem a9718 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0242.g9718 ⟨trivial, trivial, a9717, trivial, trivial⟩

theorem a9719 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0242.g9719 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9720 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0243.g9720 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9721 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9721 ⟨trivial, a9720, trivial⟩

theorem a9722 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0243.g9722 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9723 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0243.g9723 ⟨a9722, a9721, trivial, trivial, a9719, trivial, trivial, a9718, trivial⟩

theorem a9724 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0243.g9724 ⟨a9723, a9716, a9712, a9710, trivial, trivial⟩

theorem a9725 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9725 ⟨trivial, a9724, trivial⟩

theorem a9726 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0243.g9726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9727 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0243.g9727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9728 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9728 ⟨trivial, a9727, trivial⟩

theorem a9729 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0243.g9729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9730 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0243.g9730 ⟨a9729, a9728, trivial, a9726, trivial, trivial⟩

theorem a9731 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0243.g9731 ⟨trivial, trivial, trivial, trivial⟩

theorem a9732 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0243.g9732 ⟨trivial, trivial, a9731, trivial⟩

theorem a9733 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0243.g9733 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9734 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 5, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0243.g9734 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9735 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 5, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9735 ⟨trivial, a9734, trivial⟩

theorem a9736 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0243.g9736 ⟨trivial, a9735, trivial, trivial, trivial, trivial, trivial⟩

theorem a9737 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9737 ⟨trivial, a9736, trivial⟩

theorem a9738 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0243.g9738 ⟨trivial, a9737, a9733, trivial⟩

theorem a9739 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0243.g9739 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9740 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9740 ⟨trivial, a9739, trivial⟩

theorem a9741 : GoodAt (mkPar 11 4) tab11 [5, 0, 6, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0243.g9741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9742 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0243.g9742 ⟨a9741, a9740, trivial, trivial, trivial, trivial, trivial⟩

theorem a9743 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9743 ⟨trivial, a9742, trivial⟩

theorem a9744 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0243.g9744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9745 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0243.g9745 ⟨a9744, a9743, a9738, a9732, trivial, trivial, trivial, a9730, trivial⟩

theorem a9746 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0243.g9746 ⟨a9745, a9725, a9708, a9689, a9680, trivial, a9679, trivial⟩

theorem a9747 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0243.g9747 ⟨a9746, a9664, a9593, trivial, trivial⟩

theorem a9748 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 1, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0243.g9748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9749 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 1, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0243.g9749 ⟨a9748, trivial, trivial, trivial, trivial⟩

theorem a9750 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 1, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9750 ⟨trivial, a9749, trivial⟩

theorem a9751 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0243.g9751 ⟨trivial, a9750, trivial, trivial⟩

theorem a9752 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 1, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0243.g9752 ⟨trivial, trivial, trivial, trivial⟩

theorem a9753 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0243.g9753 ⟨trivial, trivial, a9752, trivial, trivial, trivial, trivial, trivial⟩

theorem a9754 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0243.g9754 ⟨a9753, a9751, trivial, trivial, trivial⟩

theorem a9755 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0243.g9755 ⟨trivial, a9754, trivial⟩

theorem a9756 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0243.g9756 ⟨a9755, a9747, trivial⟩

theorem a9757 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0243.g9757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9758 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0243.g9758 ⟨trivial, trivial, a9757, trivial⟩

theorem a9759 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0243.g9759 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
