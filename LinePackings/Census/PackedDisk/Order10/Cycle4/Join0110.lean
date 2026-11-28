module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0440
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0441
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0442
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0443

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a17600 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0440.g17600 ⟨trivial, trivial, trivial⟩

theorem a17601 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0440.g17601 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17602 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0440.g17602 ⟨a17601, a17600, trivial, trivial⟩

theorem a17603 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0440.g17603 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17604 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0440.g17604 ⟨trivial, trivial, trivial, trivial, a17603, trivial⟩

theorem a17605 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0440.g17605 ⟨a17604, a17602, trivial⟩

theorem a17606 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0440.g17606 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17607 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0440.g17607 ⟨a17606, trivial, trivial⟩

theorem a17608 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0440.g17608 ⟨trivial, a17607, trivial⟩

theorem a17609 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0440.g17609 ⟨trivial, trivial, trivial⟩

theorem a17610 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0440.g17610 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17611 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0440.g17611 ⟨a17610, trivial, trivial, trivial, a17609, trivial⟩

theorem a17612 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0440.g17612 ⟨a17611, a17608, trivial, trivial, trivial⟩

theorem a17613 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0440.g17613 ⟨trivial, trivial, trivial⟩

theorem a17614 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0440.g17614 ⟨trivial, trivial, trivial, trivial⟩

theorem a17615 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0440.g17615 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17616 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0440.g17616 ⟨a17615, trivial, trivial, trivial, a17614, trivial⟩

theorem a17617 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0440.g17617 ⟨a17616, a17613, trivial, trivial, trivial⟩

theorem a17618 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0440.g17618 ⟨trivial, a17617, trivial⟩

theorem a17619 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0440.g17619 ⟨trivial, trivial, trivial⟩

theorem a17620 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0440.g17620 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17621 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0440.g17621 ⟨a17620, a17619, trivial, trivial, trivial, trivial⟩

theorem a17622 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0440.g17622 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17623 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0440.g17623 ⟨a17622, trivial, trivial, trivial, trivial, trivial⟩

theorem a17624 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0440.g17624 ⟨trivial, a17623, trivial⟩

theorem a17625 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0440.g17625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17626 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0440.g17626 ⟨trivial, trivial, trivial, trivial, trivial, a17625, trivial⟩

theorem a17627 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0440.g17627 ⟨a17626, a17624, trivial, trivial, trivial, a17621, trivial⟩

theorem a17628 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0440.g17628 ⟨a17627, a17618, a17612, trivial⟩

theorem a17629 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0440.g17629 ⟨trivial, trivial, trivial, trivial⟩

theorem a17630 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0440.g17630 ⟨a17629, trivial⟩

theorem a17631 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0440.g17631 ⟨a17630, a17628, trivial⟩

theorem a17632 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0440.g17632 ⟨trivial, trivial, trivial, trivial⟩

theorem a17633 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0440.g17633 ⟨trivial, trivial, trivial, trivial⟩

theorem a17634 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0440.g17634 ⟨a17633, trivial⟩

theorem a17635 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0440.g17635 ⟨trivial, a17634, a17632, trivial⟩

theorem a17636 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0440.g17636 ⟨a17635, a17631, a17605, trivial⟩

theorem a17637 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0440.g17637 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17638 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0440.g17638 ⟨trivial, trivial, trivial, trivial⟩

theorem a17639 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0440.g17639 ⟨trivial, trivial, trivial, trivial, trivial, a17638, trivial⟩

theorem a17640 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0441.g17640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17641 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0441.g17641 ⟨a17640, trivial, trivial, a17639, trivial⟩

theorem a17642 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0441.g17642 ⟨trivial, a17641, trivial⟩

theorem a17643 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0441.g17643 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17644 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0441.g17644 ⟨trivial, trivial, trivial, a17643, trivial⟩

theorem a17645 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0441.g17645 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17646 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0441.g17646 ⟨trivial, a17645, trivial⟩

theorem a17647 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0441.g17647 ⟨trivial, a17646, trivial, trivial, trivial, trivial, a17644, trivial⟩

theorem a17648 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0441.g17648 ⟨a17647, a17642, a17637, trivial, trivial⟩

theorem a17649 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0441.g17649 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17650 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0441.g17650 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17651 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0441.g17651 ⟨trivial, a17650, trivial⟩

theorem a17652 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0441.g17652 ⟨trivial, a17651, trivial, trivial, trivial, a17649, trivial⟩

theorem a17653 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0441.g17653 ⟨a17652, a17648, trivial⟩

theorem a17654 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0441.g17654 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17655 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0441.g17655 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17656 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0441.g17656 ⟨trivial, a17655, trivial⟩

theorem a17657 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0441.g17657 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17658 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0441.g17658 ⟨a17657, a17656, a17654, trivial⟩

theorem a17659 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0441.g17659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17660 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0441.g17660 ⟨a17659, trivial, trivial, trivial, trivial, trivial⟩

theorem a17661 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0441.g17661 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17662 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0441.g17662 ⟨a17661, trivial, trivial, trivial, trivial, trivial⟩

theorem a17663 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0441.g17663 ⟨trivial, a17662, trivial⟩

theorem a17664 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0441.g17664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17665 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0441.g17665 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a17664, trivial⟩

theorem a17666 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0441.g17666 ⟨a17665, a17663, trivial, a17660, trivial⟩

theorem a17667 : GoodAt (mkPar 10 4) tab10 [1, 1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0441.g17667 ⟨a17666, trivial⟩

theorem a17668 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0441.g17668 ⟨trivial, a17667, a17658, trivial⟩

theorem a17669 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0441.g17669 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17670 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0441.g17670 ⟨trivial, a17669, trivial⟩

theorem a17671 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0441.g17671 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17672 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0441.g17672 ⟨a17671, a17670, trivial, trivial, trivial, trivial⟩

theorem a17673 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0441.g17673 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17674 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0441.g17674 ⟨trivial, a17673, trivial⟩

theorem a17675 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0441.g17675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17676 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0441.g17676 ⟨a17675, a17674, trivial, trivial, trivial, trivial⟩

theorem a17677 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0441.g17677 ⟨trivial, a17676, trivial⟩

theorem a17678 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0441.g17678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17679 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0441.g17679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17680 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0442.g17680 ⟨trivial, a17679, trivial⟩

theorem a17681 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0442.g17681 ⟨trivial, a17680, trivial, trivial, trivial, trivial, a17678, trivial⟩

theorem a17682 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0442.g17682 ⟨a17681, a17677, a17672, trivial⟩

theorem a17683 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0442.g17683 ⟨trivial, a17682, trivial⟩

theorem a17684 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0442.g17684 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17685 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0442.g17685 ⟨trivial, a17684, trivial⟩

theorem a17686 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0442.g17686 ⟨trivial, a17685, trivial, trivial, trivial, trivial⟩

theorem a17687 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0442.g17687 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17688 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0442.g17688 ⟨trivial, a17687, trivial⟩

theorem a17689 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0442.g17689 ⟨trivial, a17688, a17686, trivial⟩

theorem a17690 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0442.g17690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17691 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0442.g17691 ⟨a17690, trivial⟩

theorem a17692 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0442.g17692 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17693 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0442.g17693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17694 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0442.g17694 ⟨trivial, a17693, trivial⟩

theorem a17695 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0442.g17695 ⟨trivial, a17694, trivial, a17692, trivial⟩

theorem a17696 : GoodAt (mkPar 10 4) tab10 [2, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0442.g17696 ⟨a17695, trivial⟩

theorem a17697 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0442.g17697 ⟨trivial, trivial, trivial, trivial⟩

theorem a17698 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0442.g17698 ⟨a17697, trivial⟩

theorem a17699 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0442.g17699 ⟨a17698, a17696, a17691, a17689, trivial⟩

theorem a17700 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0442.g17700 ⟨a17699, a17683, a17668, a17653, trivial⟩

theorem a17701 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0442.g17701 ⟨a17700, a17636, trivial⟩

theorem a17702 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0442.g17702 ⟨a17701, trivial⟩

theorem a17703 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0442.g17703 ⟨trivial, trivial, trivial, trivial⟩

theorem a17704 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0442.g17704 ⟨a17703, trivial, trivial⟩

theorem a17705 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0442.g17705 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17706 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0442.g17706 ⟨trivial, trivial, trivial, trivial, a17705, trivial⟩

theorem a17707 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0442.g17707 ⟨trivial, trivial, a17706, trivial⟩

theorem a17708 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0442.g17708 ⟨trivial, a17707, trivial⟩

theorem a17709 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0442.g17709 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17710 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0442.g17710 ⟨a17709, trivial⟩

theorem a17711 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0442.g17711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17712 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0442.g17712 ⟨trivial, a17711, trivial⟩

theorem a17713 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block0442.g17713 ⟨trivial, a17712, trivial, trivial, a17710, trivial⟩

theorem a17714 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0442.g17714 ⟨a17713, a17708, trivial, trivial, trivial⟩

theorem a17715 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0442.g17715 ⟨a17714, a17704, trivial⟩

theorem a17716 : GoodAt (mkPar 10 4) tab10 [4, 2, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0442.g17716 ⟨trivial, trivial, trivial⟩

theorem a17717 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0442.g17717 ⟨trivial, a17716, trivial, trivial, trivial, trivial, trivial⟩

theorem a17718 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0442.g17718 ⟨a17717, trivial, trivial, trivial⟩

theorem a17719 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0442.g17719 ⟨a17718, a17715, trivial⟩

theorem a17720 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0443.g17720 ⟨trivial, trivial, trivial⟩

theorem a17721 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0443.g17721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17722 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0443.g17722 ⟨a17721, trivial⟩

theorem a17723 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0443.g17723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17724 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0443.g17724 ⟨a17723, trivial⟩

theorem a17725 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0443.g17725 ⟨trivial, a17724, trivial⟩

theorem a17726 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0443.g17726 ⟨trivial, a17725, trivial, trivial, trivial, a17722, trivial⟩

theorem a17727 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0443.g17727 ⟨a17726, a17720, trivial, trivial⟩

theorem a17728 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0443.g17728 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17729 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0443.g17729 ⟨trivial, trivial, trivial, trivial, a17728, trivial⟩

theorem a17730 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0443.g17730 ⟨a17729, trivial, a17727, trivial⟩

theorem a17731 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0443.g17731 ⟨trivial, trivial, trivial, trivial⟩

theorem a17732 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0443.g17732 ⟨trivial, a17731, trivial⟩

theorem a17733 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0443.g17733 ⟨trivial, a17732, trivial, trivial⟩

theorem a17734 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0443.g17734 ⟨trivial, trivial, a17733, trivial⟩

theorem a17735 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0443.g17735 ⟨trivial, trivial, trivial, trivial⟩

theorem a17736 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0443.g17736 ⟨trivial, trivial, trivial, trivial⟩

theorem a17737 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0443.g17737 ⟨trivial, trivial, trivial, trivial, a17736, trivial⟩

theorem a17738 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0443.g17738 ⟨trivial, trivial, a17737, trivial⟩

theorem a17739 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0443.g17739 ⟨trivial, a17738, trivial⟩

theorem a17740 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0443.g17740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17741 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0443.g17741 ⟨trivial, trivial, a17740, trivial⟩

theorem a17742 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0443.g17742 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17743 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0443.g17743 ⟨trivial, a17742, trivial⟩

theorem a17744 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0443.g17744 ⟨trivial, a17743, trivial, trivial, trivial, trivial, a17741, trivial⟩

theorem a17745 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0443.g17745 ⟨a17744, a17739, a17735, trivial, trivial⟩

theorem a17746 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0443.g17746 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17747 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0443.g17747 ⟨trivial, trivial, trivial, trivial, trivial, a17746, trivial⟩

theorem a17748 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0443.g17748 ⟨a17747, a17745, trivial⟩

theorem a17749 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0443.g17749 ⟨trivial, a17748, trivial⟩

theorem a17750 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 1 Block0443.g17750 ⟨trivial, trivial⟩

theorem a17751 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0443.g17751 ⟨trivial, a17750, trivial⟩

theorem a17752 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0443.g17752 ⟨trivial, a17751, trivial, trivial, trivial⟩

theorem a17753 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0443.g17753 ⟨trivial, trivial, trivial, a17752, trivial⟩

theorem a17754 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 6, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0443.g17754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17755 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 6, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0443.g17755 ⟨trivial, trivial, a17754, trivial⟩

theorem a17756 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0443.g17756 ⟨trivial, a17755, trivial⟩

theorem a17757 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0443.g17757 ⟨trivial, a17756, trivial, trivial, trivial, trivial⟩

theorem a17758 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0443.g17758 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17759 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 5, 1, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0443.g17759 ⟨trivial, a17758, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
