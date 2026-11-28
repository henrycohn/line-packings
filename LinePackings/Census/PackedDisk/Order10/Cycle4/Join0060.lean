module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0240
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0241
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0242
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0243
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0059

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a9600 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0240.g9600 ⟨a9599, a9595, trivial⟩

theorem a9601 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0240.g9601 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9602 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0240.g9602 ⟨a9601, trivial, trivial, trivial⟩

theorem a9603 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0240.g9603 ⟨a9602, a9600, trivial⟩

theorem a9604 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0240.g9604 ⟨trivial, trivial, trivial⟩

theorem a9605 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0240.g9605 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9606 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0240.g9606 ⟨a9605, a9604, trivial⟩

theorem a9607 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0240.g9607 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9608 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0240.g9608 ⟨a9607, trivial, a9606, trivial⟩

theorem a9609 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0240.g9609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9610 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0240.g9610 ⟨a9609, trivial, trivial, trivial⟩

theorem a9611 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0240.g9611 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9612 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0240.g9612 ⟨a9611, a9610, trivial⟩

theorem a9613 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0240.g9613 ⟨trivial, a9612, trivial⟩

theorem a9614 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0240.g9614 ⟨trivial, trivial, trivial, trivial⟩

theorem a9615 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0240.g9615 ⟨trivial, trivial, trivial, a9614, trivial⟩

theorem a9616 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0240.g9616 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9617 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0240.g9617 ⟨trivial, trivial, a9616, trivial⟩

theorem a9618 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0240.g9618 ⟨trivial, a9617, trivial⟩

theorem a9619 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0240.g9619 ⟨trivial, a9618, trivial, trivial, trivial, trivial, trivial, a9615, trivial⟩

theorem a9620 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0240.g9620 ⟨a9619, a9613, trivial, trivial, trivial, a9608, trivial⟩

theorem a9621 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0240.g9621 ⟨a9620, a9603, trivial⟩

theorem a9622 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0240.g9622 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9623 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0240.g9623 ⟨a9622, trivial, trivial⟩

theorem a9624 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0240.g9624 ⟨trivial, trivial, trivial, trivial⟩

theorem a9625 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0240.g9625 ⟨trivial, a9624, trivial⟩

theorem a9626 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0240.g9626 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9627 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0240.g9627 ⟨a9626, a9625, trivial, trivial, trivial⟩

theorem a9628 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0240.g9628 ⟨a9627, a9623, trivial⟩

theorem a9629 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0240.g9629 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9630 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0240.g9630 ⟨a9629, trivial, trivial⟩

theorem a9631 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0240.g9631 ⟨trivial, trivial, trivial, trivial⟩

theorem a9632 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0240.g9632 ⟨trivial, trivial, trivial⟩

theorem a9633 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0240.g9633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9634 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0240.g9634 ⟨a9633, a9632, trivial, trivial, a9631, trivial⟩

theorem a9635 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0240.g9635 ⟨a9634, a9630, trivial⟩

theorem a9636 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0240.g9636 ⟨trivial, a9635, trivial⟩

theorem a9637 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0240.g9637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9638 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0240.g9638 ⟨a9637, trivial, trivial⟩

theorem a9639 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0240.g9639 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9640 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0241.g9640 ⟨a9639, trivial, a9638, trivial⟩

theorem a9641 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0241.g9641 ⟨trivial, trivial, trivial, trivial⟩

theorem a9642 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0241.g9642 ⟨trivial, trivial, trivial, trivial⟩

theorem a9643 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9643 ⟨trivial, a9642, trivial⟩

theorem a9644 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0241.g9644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9645 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0241.g9645 ⟨a9644, a9643, a9641, trivial⟩

theorem a9646 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9646 ⟨trivial, a9645, trivial⟩

theorem a9647 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0241.g9647 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9648 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0241.g9648 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9649 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9649 ⟨trivial, a9648, trivial⟩

theorem a9650 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0241.g9650 ⟨trivial, a9649, trivial, trivial, trivial, trivial, a9647, trivial⟩

theorem a9651 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0241.g9651 ⟨a9650, a9646, trivial, trivial, trivial, a9640, trivial⟩

theorem a9652 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0241.g9652 ⟨a9651, a9636, a9628, trivial⟩

theorem a9653 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0241.g9653 ⟨trivial, trivial, trivial, trivial⟩

theorem a9654 : GoodAt (mkPar 10 4) tab10 [1, 2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9654 ⟨trivial, a9653, trivial⟩

theorem a9655 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0241.g9655 ⟨a9654, a9652, trivial⟩

theorem a9656 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0241.g9656 ⟨trivial, trivial, trivial⟩

theorem a9657 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9657 ⟨trivial, a9656, trivial⟩

theorem a9658 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0241.g9658 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9659 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0241.g9659 ⟨a9658, trivial, trivial⟩

theorem a9660 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0241.g9660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9661 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0241.g9661 ⟨a9660, a9659, trivial⟩

theorem a9662 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9662 ⟨trivial, a9661, trivial⟩

theorem a9663 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0241.g9663 ⟨trivial, trivial, trivial, trivial⟩

theorem a9664 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9664 ⟨trivial, a9663, trivial⟩

theorem a9665 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0241.g9665 ⟨trivial, a9664, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9666 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0241.g9666 ⟨a9665, a9662, a9657, trivial⟩

theorem a9667 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0241.g9667 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9668 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0241.g9668 ⟨a9667, trivial, trivial, trivial⟩

theorem a9669 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0241.g9669 ⟨trivial, trivial, trivial, trivial⟩

theorem a9670 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0241.g9670 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9671 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0241.g9671 ⟨a9670, trivial, a9669, trivial⟩

theorem a9672 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9672 ⟨trivial, a9671, trivial⟩

theorem a9673 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0241.g9673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9674 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0241.g9674 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9675 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9675 ⟨trivial, a9674, trivial⟩

theorem a9676 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0241.g9676 ⟨trivial, a9675, trivial, trivial, trivial, trivial, a9673, trivial⟩

theorem a9677 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0241.g9677 ⟨a9676, a9672, trivial, a9668, trivial⟩

theorem a9678 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0241.g9678 ⟨trivial, a9677, trivial⟩

theorem a9679 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0241.g9679 ⟨trivial, trivial, trivial, trivial⟩

theorem a9680 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9680 ⟨trivial, a9679, trivial⟩

theorem a9681 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0242.g9681 ⟨trivial, a9680, trivial, trivial, trivial⟩

theorem a9682 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0242.g9682 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9683 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9683 ⟨trivial, a9682, trivial⟩

theorem a9684 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0242.g9684 ⟨trivial, a9683, trivial, trivial, trivial, trivial⟩

theorem a9685 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9685 ⟨trivial, a9684, trivial⟩

theorem a9686 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0242.g9686 ⟨trivial, a9685, trivial, trivial, a9681, trivial⟩

theorem a9687 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0242.g9687 ⟨a9686, a9678, trivial, trivial, a9666, trivial⟩

theorem a9688 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0242.g9688 ⟨a9687, a9655, trivial, a9621, trivial⟩

theorem a9689 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0242.g9689 ⟨a9688, trivial, trivial⟩

theorem a9690 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0242.g9690 ⟨trivial, trivial, trivial⟩

theorem a9691 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9691 ⟨trivial, a9690, trivial⟩

theorem a9692 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0242.g9692 ⟨trivial, trivial, trivial⟩

theorem a9693 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0242.g9693 ⟨trivial, trivial, a9692, trivial⟩

theorem a9694 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0242.g9694 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9695 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0242.g9695 ⟨trivial, trivial, trivial, trivial⟩

theorem a9696 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9696 ⟨trivial, a9695, trivial⟩

theorem a9697 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0242.g9697 ⟨trivial, a9696, trivial, trivial, trivial, trivial, trivial, a9694, trivial⟩

theorem a9698 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0242.g9698 ⟨a9697, trivial, trivial, trivial, trivial, a9693, trivial⟩

theorem a9699 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0242.g9699 ⟨a9698, a9691, trivial⟩

theorem a9700 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9700 ⟨trivial, a9699, trivial⟩

theorem a9701 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0242.g9701 ⟨trivial, trivial, trivial⟩

theorem a9702 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0242.g9702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9703 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0242.g9703 ⟨a9702, trivial, a9701, trivial⟩

theorem a9704 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0242.g9704 ⟨trivial, trivial, trivial, trivial⟩

theorem a9705 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9705 ⟨trivial, a9704, trivial⟩

theorem a9706 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0242.g9706 ⟨trivial, a9705, trivial, trivial⟩

theorem a9707 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0242.g9707 ⟨trivial, trivial, trivial⟩

theorem a9708 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9708 ⟨trivial, a9707, trivial⟩

theorem a9709 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0242.g9709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9710 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0242.g9710 ⟨a9709, trivial, a9708, trivial⟩

theorem a9711 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9711 ⟨trivial, a9710, trivial⟩

theorem a9712 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0242.g9712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9713 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0242.g9713 ⟨trivial, a9712, trivial⟩

theorem a9714 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0242.g9714 ⟨trivial, a9713, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9715 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0242.g9715 ⟨a9714, a9711, trivial, a9706, trivial, trivial, a9703, trivial⟩

theorem a9716 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0242.g9716 ⟨a9715, a9700, trivial, trivial⟩

theorem a9717 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0242.g9717 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9718 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0242.g9718 ⟨a9717, trivial, trivial, trivial, trivial⟩

theorem a9719 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0242.g9719 ⟨a9718, trivial, trivial⟩

theorem a9720 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0243.g9720 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9721 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0243.g9721 ⟨a9720, trivial, trivial, trivial⟩

theorem a9722 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0243.g9722 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9723 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0243.g9723 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9722, trivial⟩

theorem a9724 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0243.g9724 ⟨a9723, trivial, trivial, trivial, trivial, a9721, trivial⟩

theorem a9725 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0243.g9725 ⟨a9724, trivial, a9719, trivial⟩

theorem a9726 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9726 ⟨trivial, a9725, trivial⟩

theorem a9727 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0243.g9727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9728 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0243.g9728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9729 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0243.g9729 ⟨a9728, trivial, trivial, trivial, trivial⟩

theorem a9730 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9730 ⟨trivial, a9729, trivial⟩

theorem a9731 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0243.g9731 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9732 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9732 ⟨trivial, a9731, trivial⟩

theorem a9733 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0243.g9733 ⟨trivial, a9732, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9734 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0243.g9734 ⟨a9733, a9730, trivial, trivial, trivial, a9727, trivial⟩

theorem a9735 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0243.g9735 ⟨a9734, a9726, trivial, trivial⟩

theorem a9736 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0243.g9736 ⟨trivial, trivial, trivial⟩

theorem a9737 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0243.g9737 ⟨a9736, a9735, trivial⟩

theorem a9738 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0243.g9738 ⟨trivial, trivial, trivial⟩

theorem a9739 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9739 ⟨trivial, a9738, trivial⟩

theorem a9740 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0243.g9740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9741 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0243.g9741 ⟨a9740, trivial, a9739, trivial⟩

theorem a9742 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9742 ⟨trivial, a9741, trivial⟩

theorem a9743 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0243.g9743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9744 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0243.g9744 ⟨a9743, a9742, trivial, trivial, trivial⟩

theorem a9745 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0243.g9745 ⟨trivial, trivial, trivial⟩

theorem a9746 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0243.g9746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9747 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0243.g9747 ⟨a9746, trivial, trivial, a9745, trivial⟩

theorem a9748 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9748 ⟨trivial, a9747, trivial⟩

theorem a9749 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0243.g9749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9750 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0243.g9750 ⟨a9749, a9748, trivial, trivial, trivial⟩

theorem a9751 : GoodAt (mkPar 10 4) tab10 [4, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9751 ⟨trivial, a9750, trivial⟩

theorem a9752 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0243.g9752 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9753 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0243.g9753 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9754 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9754 ⟨trivial, a9753, trivial⟩

theorem a9755 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0243.g9755 ⟨trivial, a9754, trivial, trivial, trivial, trivial⟩

theorem a9756 : GoodAt (mkPar 10 4) tab10 [4, 5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0243.g9756 ⟨trivial, a9755, trivial⟩

theorem a9757 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0243.g9757 ⟨trivial, a9756, trivial, trivial, trivial, a9752, trivial⟩

theorem a9758 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0243.g9758 ⟨a9757, a9751, trivial, trivial, trivial, a9744, trivial⟩

theorem a9759 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0243.g9759 ⟨a9758, a9737, trivial, trivial, a9716, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
