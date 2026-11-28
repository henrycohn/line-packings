module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1616
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1617
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1618
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1619
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0403

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a64640 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1616.g64640 ⟨trivial, trivial, trivial, trivial⟩

theorem a64641 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1616.g64641 ⟨a64640, trivial, trivial⟩

theorem a64642 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1616.g64642 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64643 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1616.g64643 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64644 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1616.g64644 ⟨trivial, a64643, trivial⟩

theorem a64645 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1616.g64645 ⟨trivial, a64644, trivial⟩

theorem a64646 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1616.g64646 ⟨trivial, a64645, trivial⟩

theorem a64647 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 43 Block1616.g64647 ⟨trivial, a64646, trivial, a64642, trivial, trivial, trivial⟩

theorem a64648 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1616.g64648 ⟨a64647, a64641, a64639, trivial, trivial⟩

theorem a64649 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1616.g64649 ⟨trivial, trivial, trivial⟩

theorem a64650 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1616.g64650 ⟨trivial, a64649, trivial⟩

theorem a64651 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1616.g64651 ⟨trivial, a64650, trivial⟩

theorem a64652 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1616.g64652 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64653 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1616.g64653 ⟨a64652, a64651, trivial, trivial⟩

theorem a64654 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1616.g64654 ⟨trivial, trivial, a64653, trivial⟩

theorem a64655 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1616.g64655 ⟨trivial, trivial, trivial⟩

theorem a64656 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1616.g64656 ⟨trivial, trivial, a64655, trivial⟩

theorem a64657 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1616.g64657 ⟨trivial, trivial, trivial⟩

theorem a64658 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1616.g64658 ⟨trivial, a64657, trivial⟩

theorem a64659 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1616.g64659 ⟨trivial, a64658, a64656, trivial⟩

theorem a64660 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1616.g64660 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64661 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1616.g64661 ⟨a64660, trivial, trivial⟩

theorem a64662 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1616.g64662 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64663 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1616.g64663 ⟨a64662, a64661, trivial⟩

theorem a64664 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1616.g64664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64665 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1616.g64665 ⟨a64664, trivial, trivial, trivial, trivial⟩

theorem a64666 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1616.g64666 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64667 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1616.g64667 ⟨a64666, a64665, trivial⟩

theorem a64668 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1616.g64668 ⟨trivial, trivial, trivial, trivial⟩

theorem a64669 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1616.g64669 ⟨trivial, trivial, trivial, trivial⟩

theorem a64670 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1616.g64670 ⟨trivial, trivial, trivial⟩

theorem a64671 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1616.g64671 ⟨trivial, a64670, trivial⟩

theorem a64672 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1616.g64672 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64673 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1616.g64673 ⟨a64672, a64671, a64669, trivial, trivial, a64668, trivial⟩

theorem a64674 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1616.g64674 ⟨a64673, a64667, trivial⟩

theorem a64675 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1616.g64675 ⟨trivial, a64674, trivial⟩

theorem a64676 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1616.g64676 ⟨trivial, a64675, a64663, trivial⟩

theorem a64677 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1616.g64677 ⟨trivial, trivial, trivial, trivial⟩

theorem a64678 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1616.g64678 ⟨trivial, trivial, trivial, trivial⟩

theorem a64679 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1616.g64679 ⟨trivial, trivial, trivial, trivial⟩

theorem a64680 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1617.g64680 ⟨trivial, a64679, trivial⟩

theorem a64681 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1617.g64681 ⟨trivial, a64680, trivial, trivial⟩

theorem a64682 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1617.g64682 ⟨trivial, trivial, trivial⟩

theorem a64683 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1617.g64683 ⟨trivial, a64682, trivial⟩

theorem a64684 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1617.g64684 ⟨trivial, a64683, trivial⟩

theorem a64685 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1617.g64685 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64686 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1617.g64686 ⟨a64685, a64684, a64681, a64678, trivial, trivial, trivial, a64677, trivial⟩

theorem a64687 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1617.g64687 ⟨a64686, a64676, a64659, trivial, trivial⟩

theorem a64688 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1617.g64688 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64689 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1617.g64689 ⟨trivial, a64688, trivial⟩

theorem a64690 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1617.g64690 ⟨a64689, a64687, trivial⟩

theorem a64691 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1617.g64691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64692 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1617.g64692 ⟨trivial, a64691, trivial, trivial, trivial⟩

theorem a64693 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1617.g64693 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64694 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1617.g64694 ⟨trivial, trivial, trivial⟩

theorem a64695 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1617.g64695 ⟨trivial, a64694, trivial⟩

theorem a64696 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1617.g64696 ⟨trivial, a64695, trivial⟩

theorem a64697 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 19 Block1617.g64697 ⟨trivial, a64696, a64693, trivial, trivial, trivial⟩

theorem a64698 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1617.g64698 ⟨trivial, a64697, trivial⟩

theorem a64699 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1617.g64699 ⟨trivial, a64698, trivial, trivial, trivial, trivial, a64692, trivial⟩

theorem a64700 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1617.g64700 ⟨a64699, a64690, a64654, a64648, trivial⟩

theorem a64701 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1617.g64701 ⟨trivial, trivial, trivial⟩

theorem a64702 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1617.g64702 ⟨trivial, trivial, a64701, trivial⟩

theorem a64703 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 13 Block1617.g64703 ⟨trivial, trivial, a64702, trivial, trivial⟩

theorem a64704 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1617.g64704 ⟨trivial, trivial, trivial, trivial⟩

theorem a64705 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1617.g64705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64706 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1617.g64706 ⟨a64705, a64704, trivial, trivial⟩

theorem a64707 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1617.g64707 ⟨trivial, trivial, a64706, trivial⟩

theorem a64708 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1617.g64708 ⟨trivial, trivial, a64707, trivial⟩

theorem a64709 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1617.g64709 ⟨trivial, trivial, trivial, trivial⟩

theorem a64710 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 13 Block1617.g64710 ⟨trivial, trivial, a64709, trivial, trivial⟩

theorem a64711 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1617.g64711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64712 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1617.g64712 ⟨a64711, trivial, trivial⟩

theorem a64713 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1617.g64713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64714 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1617.g64714 ⟨a64713, a64712, trivial⟩

theorem a64715 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1617.g64715 ⟨trivial, trivial, trivial, trivial⟩

theorem a64716 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1617.g64716 ⟨trivial, trivial, trivial, trivial⟩

theorem a64717 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1617.g64717 ⟨trivial, a64716, trivial, trivial, trivial, trivial, trivial⟩

theorem a64718 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1617.g64718 ⟨a64717, a64715, trivial⟩

theorem a64719 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1617.g64719 ⟨trivial, trivial, trivial, trivial⟩

theorem a64720 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1618.g64720 ⟨trivial, trivial, trivial, trivial⟩

theorem a64721 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 54 Block1618.g64721 ⟨trivial, trivial, a64720, trivial, trivial, a64719, trivial⟩

theorem a64722 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1618.g64722 ⟨a64721, a64718, trivial⟩

theorem a64723 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64723 ⟨trivial, a64722, trivial⟩

theorem a64724 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1618.g64724 ⟨trivial, a64723, a64714, trivial⟩

theorem a64725 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1618.g64725 ⟨trivial, trivial, trivial⟩

theorem a64726 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64726 ⟨trivial, a64725, trivial⟩

theorem a64727 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1618.g64727 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64728 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1618.g64728 ⟨trivial, trivial, trivial, trivial⟩

theorem a64729 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64729 ⟨trivial, a64728, trivial⟩

theorem a64730 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1618.g64730 ⟨trivial, a64729, trivial, trivial⟩

theorem a64731 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1618.g64731 ⟨trivial, trivial, trivial⟩

theorem a64732 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64732 ⟨trivial, a64731, trivial⟩

theorem a64733 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1618.g64733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64734 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1618.g64734 ⟨a64733, a64732, a64730, a64727, trivial, trivial, trivial, a64726, trivial⟩

theorem a64735 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1618.g64735 ⟨a64734, a64724, a64710, trivial, trivial⟩

theorem a64736 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1618.g64736 ⟨trivial, trivial, trivial⟩

theorem a64737 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1618.g64737 ⟨trivial, trivial, trivial⟩

theorem a64738 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1618.g64738 ⟨a64737, trivial⟩

theorem a64739 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 9 Block1618.g64739 ⟨trivial, a64738, a64736, trivial, trivial⟩

theorem a64740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1618.g64740 ⟨trivial, trivial, trivial⟩

theorem a64741 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64741 ⟨trivial, a64740, trivial⟩

theorem a64742 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64742 ⟨trivial, a64741, trivial⟩

theorem a64743 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64743 ⟨trivial, a64742, trivial⟩

theorem a64744 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1618.g64744 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64745 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1618.g64745 ⟨a64744, trivial, trivial⟩

theorem a64746 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1618.g64746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64747 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1618.g64747 ⟨a64746, a64745, trivial⟩

theorem a64748 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64748 ⟨trivial, a64747, trivial⟩

theorem a64749 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1618.g64749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64750 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1618.g64750 ⟨a64749, a64748, a64743, trivial, trivial⟩

theorem a64751 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1618.g64751 ⟨trivial, a64750, trivial⟩

theorem a64752 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1618.g64752 ⟨trivial, a64751, a64739, trivial⟩

theorem a64753 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1618.g64753 ⟨trivial, trivial, trivial⟩

theorem a64754 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1618.g64754 ⟨trivial, trivial, a64753, trivial⟩

theorem a64755 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1618.g64755 ⟨trivial, trivial, a64754, trivial⟩

theorem a64756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1618.g64756 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64757 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1618.g64757 ⟨a64756, trivial, trivial⟩

theorem a64758 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1618.g64758 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64759 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1618.g64759 ⟨a64758, a64757, trivial⟩

theorem a64760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1619.g64760 ⟨trivial, trivial, trivial, trivial⟩

theorem a64761 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1619.g64761 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64762 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1619.g64762 ⟨a64761, a64760, trivial⟩

theorem a64763 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1619.g64763 ⟨trivial, trivial, trivial, trivial⟩

theorem a64764 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1619.g64764 ⟨trivial, trivial, trivial, trivial, trivial, a64763, trivial⟩

theorem a64765 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1619.g64765 ⟨a64764, a64762, trivial⟩

theorem a64766 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64766 ⟨trivial, a64765, trivial⟩

theorem a64767 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1619.g64767 ⟨trivial, a64766, a64759, trivial⟩

theorem a64768 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1619.g64768 ⟨trivial, trivial, trivial, trivial⟩

theorem a64769 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64769 ⟨trivial, a64768, trivial⟩

theorem a64770 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1619.g64770 ⟨trivial, a64769, trivial, trivial⟩

theorem a64771 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 223 Block1619.g64771 ⟨trivial, trivial, a64770, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64772 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 1 Block1619.g64772 ⟨a64771, a64767, a64755, trivial, trivial⟩

theorem a64773 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64773 ⟨trivial, a64772, trivial⟩

theorem a64774 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1619.g64774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64775 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1619.g64775 ⟨trivial, trivial, trivial⟩

theorem a64776 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64776 ⟨trivial, a64775, trivial⟩

theorem a64777 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 19 Block1619.g64777 ⟨trivial, a64776, a64774, trivial, trivial, trivial⟩

theorem a64778 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1619.g64778 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64779 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64779 ⟨trivial, a64778, trivial⟩

theorem a64780 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1619.g64780 ⟨trivial, a64779, trivial, trivial⟩

theorem a64781 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1619.g64781 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64782 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64782 ⟨trivial, a64781, trivial⟩

theorem a64783 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 78 Block1619.g64783 ⟨trivial, a64782, a64780, trivial, trivial, trivial, a64777, trivial⟩

theorem a64784 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 0 Block1619.g64784 ⟨a64783, a64773, a64752, a64735, trivial⟩

theorem a64785 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1619.g64785 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64786 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64786 ⟨trivial, a64785, trivial⟩

theorem a64787 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1619.g64787 ⟨a64786, a64784, trivial⟩

theorem a64788 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1619.g64788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64789 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1619.g64789 ⟨trivial, a64788, trivial, trivial, trivial⟩

theorem a64790 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1619.g64790 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64791 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1619.g64791 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64792 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64792 ⟨trivial, a64791, trivial⟩

theorem a64793 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1619.g64793 ⟨trivial, a64792, trivial, trivial, trivial⟩

theorem a64794 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1619.g64794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64795 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1619.g64795 ⟨trivial, a64794, trivial, trivial, trivial⟩

theorem a64796 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1619.g64796 ⟨trivial, a64795, trivial⟩

theorem a64797 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 16 Block1619.g64797 ⟨trivial, a64796, a64793, a64790, a64789, trivial⟩

theorem a64798 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1619.g64798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64799 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1619.g64799 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
