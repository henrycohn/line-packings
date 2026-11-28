module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1740
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1741
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1742
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1743
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0432
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0433
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0434

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a69600 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1740.g69600 ⟨a69599, trivial, trivial⟩

theorem a69601 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69601 ⟨trivial, a69600, trivial⟩

theorem a69602 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1740.g69602 ⟨trivial, trivial, trivial, trivial⟩

theorem a69603 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69603 ⟨trivial, a69602, trivial⟩

theorem a69604 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1740.g69604 ⟨trivial, a69603, trivial, trivial, trivial, trivial, trivial⟩

theorem a69605 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1740.g69605 ⟨a69604, a69601, a69598, trivial⟩

theorem a69606 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1740.g69606 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69607 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1740.g69607 ⟨a69606, trivial, trivial⟩

theorem a69608 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1740.g69608 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69609 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1740.g69609 ⟨a69608, trivial, trivial⟩

theorem a69610 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69610 ⟨trivial, a69609, trivial⟩

theorem a69611 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1740.g69611 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69612 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1740.g69612 ⟨a69611, a69610, a69607, trivial⟩

theorem a69613 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69613 ⟨trivial, a69612, trivial⟩

theorem a69614 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1740.g69614 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69615 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69615 ⟨trivial, a69614, trivial⟩

theorem a69616 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1740.g69616 ⟨trivial, a69615, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69617 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1740.g69617 ⟨a69616, a69613, trivial, a69605, trivial⟩

theorem a69618 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1740.g69618 ⟨trivial, trivial, trivial, trivial⟩

theorem a69619 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69619 ⟨trivial, a69618, trivial⟩

theorem a69620 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1740.g69620 ⟨trivial, a69619, trivial, trivial⟩

theorem a69621 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1740.g69621 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69622 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1740.g69622 ⟨a69621, a69620, trivial⟩

theorem a69623 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1740.g69623 ⟨trivial, trivial, a69622, trivial⟩

theorem a69624 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1740.g69624 ⟨trivial, trivial, trivial, trivial⟩

theorem a69625 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69625 ⟨trivial, a69624, trivial⟩

theorem a69626 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1740.g69626 ⟨trivial, a69625, trivial, trivial⟩

theorem a69627 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1740.g69627 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69628 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1740.g69628 ⟨a69627, a69626, trivial⟩

theorem a69629 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69629 ⟨trivial, a69628, trivial⟩

theorem a69630 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1740.g69630 ⟨trivial, a69629, a69623, trivial⟩

theorem a69631 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1740.g69631 ⟨trivial, trivial, trivial, trivial⟩

theorem a69632 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1740.g69632 ⟨trivial, trivial, a69631, trivial⟩

theorem a69633 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1740.g69633 ⟨trivial, trivial, trivial⟩

theorem a69634 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69634 ⟨trivial, a69633, trivial⟩

theorem a69635 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1740.g69635 ⟨trivial, a69634, trivial, trivial, trivial, trivial⟩

theorem a69636 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1740.g69636 ⟨a69635, trivial, trivial⟩

theorem a69637 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1740.g69637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69638 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1740.g69638 ⟨a69637, trivial, trivial⟩

theorem a69639 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1740.g69639 ⟨trivial, a69638, trivial⟩

theorem a69640 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1741.g69640 ⟨trivial, trivial, trivial, trivial⟩

theorem a69641 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69641 ⟨trivial, a69640, trivial⟩

theorem a69642 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1741.g69642 ⟨trivial, a69641, trivial, trivial, trivial, trivial, trivial⟩

theorem a69643 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1741.g69643 ⟨a69642, a69639, a69636, trivial⟩

theorem a69644 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1741.g69644 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69645 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1741.g69645 ⟨a69644, trivial, trivial⟩

theorem a69646 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1741.g69646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69647 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1741.g69647 ⟨a69646, trivial, trivial⟩

theorem a69648 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69648 ⟨trivial, a69647, trivial⟩

theorem a69649 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1741.g69649 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69650 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1741.g69650 ⟨a69649, a69648, a69645, trivial⟩

theorem a69651 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69651 ⟨trivial, a69650, trivial⟩

theorem a69652 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1741.g69652 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69653 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1741.g69653 ⟨trivial, trivial, trivial, trivial⟩

theorem a69654 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1741.g69654 ⟨trivial, trivial, trivial, a69653, trivial⟩

theorem a69655 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69655 ⟨trivial, a69654, trivial⟩

theorem a69656 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1741.g69656 ⟨trivial, a69655, trivial, trivial, trivial, trivial, a69652, trivial⟩

theorem a69657 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1741.g69657 ⟨a69656, a69651, trivial, a69643, trivial⟩

theorem a69658 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69658 ⟨trivial, a69657, trivial⟩

theorem a69659 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1741.g69659 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69660 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1741.g69660 ⟨trivial, trivial, trivial, trivial, a69659, trivial⟩

theorem a69661 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1741.g69661 ⟨trivial, trivial, trivial, trivial⟩

theorem a69662 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1741.g69662 ⟨trivial, trivial, a69661, trivial⟩

theorem a69663 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1741.g69663 ⟨trivial, trivial, trivial, trivial⟩

theorem a69664 : GoodAt (mkPar 12 5) tab12 [1, 5, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69664 ⟨trivial, a69663, trivial⟩

theorem a69665 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1741.g69665 ⟨trivial, a69664, a69662, trivial⟩

theorem a69666 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1741.g69666 ⟨trivial, trivial, trivial, trivial⟩

theorem a69667 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1741.g69667 ⟨trivial, trivial, trivial, trivial⟩

theorem a69668 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1741.g69668 ⟨trivial, a69667, trivial, trivial⟩

theorem a69669 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69669 ⟨trivial, a69668, trivial⟩

theorem a69670 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1741.g69670 ⟨trivial, a69669, trivial, trivial, trivial⟩

theorem a69671 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1741.g69671 ⟨trivial, trivial, trivial, trivial⟩

theorem a69672 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1741.g69672 ⟨trivial, trivial, trivial, trivial⟩

theorem a69673 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69673 ⟨trivial, a69672, trivial⟩

theorem a69674 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1741.g69674 ⟨trivial, a69673, trivial, a69671, trivial⟩

theorem a69675 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69675 ⟨trivial, a69674, trivial⟩

theorem a69676 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1741.g69676 ⟨trivial, a69675, trivial, trivial, a69670, trivial⟩

theorem a69677 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1741.g69677 ⟨trivial, a69676, trivial⟩

theorem a69678 : GoodAt (mkPar 12 5) tab12 [5, 8, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1741.g69678 ⟨trivial, trivial, trivial⟩

theorem a69679 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1741.g69679 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69680 : GoodAt (mkPar 12 5) tab12 [7, 8, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1742.g69680 ⟨a69679, trivial⟩

theorem a69681 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 95 Block1742.g69681 ⟨a69680, trivial, a69678, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69682 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block1742.g69682 ⟨a69681, a69677, a69666, a69665, trivial, trivial, trivial, trivial, a69660, trivial⟩

theorem a69683 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1742.g69683 ⟨a69682, a69658, a69632, a69630, trivial, trivial, trivial, a69617, trivial⟩

theorem a69684 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1742.g69684 ⟨a69683, a69594, a69472, trivial, trivial, a69466, trivial⟩

theorem a69685 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1742.g69685 ⟨a69684, a69386, a69128, trivial⟩

theorem a69686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1742.g69686 ⟨trivial, trivial, trivial, trivial⟩

theorem a69687 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1742.g69687 ⟨trivial, trivial, trivial⟩

theorem a69688 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1742.g69688 ⟨a69687, trivial⟩

theorem a69689 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1742.g69689 ⟨trivial, a69688, trivial, trivial, trivial⟩

theorem a69690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1742.g69690 ⟨a69689, a69686, trivial⟩

theorem a69691 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1742.g69691 ⟨a69690, trivial⟩

theorem a69692 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1742.g69692 ⟨trivial, a69691, trivial⟩

theorem a69693 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1742.g69693 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69694 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1742.g69694 ⟨a69693, a69692, trivial⟩

theorem a69695 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1742.g69695 ⟨trivial, trivial, trivial, trivial⟩

theorem a69696 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1742.g69696 ⟨a69695, trivial⟩

theorem a69697 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1742.g69697 ⟨trivial, a69696, trivial⟩

theorem a69698 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1742.g69698 ⟨trivial, a69697, trivial⟩

theorem a69699 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1742.g69699 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69700 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1742.g69700 ⟨a69699, a69698, trivial, trivial⟩

theorem a69701 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1742.g69701 ⟨a69700, trivial, trivial⟩

theorem a69702 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1742.g69702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69703 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1742.g69703 ⟨a69702, a69701, trivial⟩

theorem a69704 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1742.g69704 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69705 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1742.g69705 ⟨a69704, a69703, trivial⟩

theorem a69706 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1742.g69706 ⟨trivial, a69705, trivial⟩

theorem a69707 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1742.g69707 ⟨trivial, trivial, trivial, trivial⟩

theorem a69708 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1742.g69708 ⟨trivial, trivial, trivial⟩

theorem a69709 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1742.g69709 ⟨trivial, trivial, a69708, trivial⟩

theorem a69710 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1742.g69710 ⟨trivial, a69709, trivial⟩

theorem a69711 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1742.g69711 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69712 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1742.g69712 ⟨a69711, a69710, trivial, trivial, trivial, a69707, trivial⟩

theorem a69713 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1742.g69713 ⟨a69712, a69706, a69694, trivial⟩

theorem a69714 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1742.g69714 ⟨trivial, trivial, trivial, trivial⟩

theorem a69715 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1742.g69715 ⟨trivial, a69714, trivial⟩

theorem a69716 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1742.g69716 ⟨a69715, a69713, trivial⟩

theorem a69717 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1742.g69717 ⟨a69716, a69685, trivial⟩

theorem a69718 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1742.g69718 ⟨trivial, trivial, trivial⟩

theorem a69719 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1742.g69719 ⟨a69718, trivial⟩

theorem a69720 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1743.g69720 ⟨trivial, trivial, trivial⟩

theorem a69721 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1743.g69721 ⟨a69720, trivial⟩

theorem a69722 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1743.g69722 ⟨trivial, a69721, trivial, a69719, trivial⟩

theorem a69723 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1743.g69723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69724 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1743.g69724 ⟨trivial, trivial, a69723, trivial⟩

theorem a69725 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1743.g69725 ⟨a69724, trivial⟩

theorem a69726 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1743.g69726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69727 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1743.g69727 ⟨trivial, trivial, trivial, trivial, a69726, trivial⟩

theorem a69728 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1743.g69728 ⟨trivial, a69727, trivial⟩

theorem a69729 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1743.g69729 ⟨trivial, a69728, trivial, trivial, trivial, trivial⟩

theorem a69730 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1743.g69730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69731 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1743.g69731 ⟨a69730, trivial, a69729, trivial⟩

theorem a69732 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1743.g69732 ⟨a69731, trivial⟩

theorem a69733 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block1743.g69733 ⟨trivial, a69732, a69725, trivial, trivial, trivial⟩

theorem a69734 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1743.g69734 ⟨a69733, a69722, trivial⟩

theorem a69735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1743.g69735 ⟨a69734, trivial⟩

theorem a69736 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1743.g69736 ⟨trivial, trivial, trivial⟩

theorem a69737 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1743.g69737 ⟨trivial, a69736, trivial, trivial, trivial, trivial⟩

theorem a69738 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1743.g69738 ⟨a69737, trivial, trivial⟩

theorem a69739 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1743.g69739 ⟨a69738, a69735, trivial⟩

theorem a69740 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1743.g69740 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69741 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1743.g69741 ⟨a69740, trivial, trivial⟩

theorem a69742 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1743.g69742 ⟨trivial, a69741, trivial⟩

theorem a69743 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1743.g69743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69744 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1743.g69744 ⟨a69743, trivial, trivial⟩

theorem a69745 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1743.g69745 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69746 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1743.g69746 ⟨a69745, a69744, trivial⟩

theorem a69747 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1743.g69747 ⟨trivial, a69746, trivial⟩

theorem a69748 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1743.g69748 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69749 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1743.g69749 ⟨trivial, trivial, trivial, trivial⟩

theorem a69750 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1743.g69750 ⟨trivial, a69749, trivial⟩

theorem a69751 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1743.g69751 ⟨trivial, a69750, trivial, trivial⟩

theorem a69752 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1743.g69752 ⟨trivial, trivial, a69751, trivial⟩

theorem a69753 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1743.g69753 ⟨trivial, a69752, trivial⟩

theorem a69754 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1743.g69754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69755 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 23 Block1743.g69755 ⟨a69754, a69753, trivial, a69748, trivial, trivial, trivial, trivial⟩

theorem a69756 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1743.g69756 ⟨a69755, a69747, trivial, trivial, a69742, trivial⟩

theorem a69757 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1743.g69757 ⟨a69756, a69739, trivial⟩

theorem a69758 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1743.g69758 ⟨trivial, trivial, trivial, trivial⟩

theorem a69759 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 0, 5, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1743.g69759 ⟨a69758, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
