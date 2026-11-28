module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0816
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0817
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0818
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0819
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0203

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a32640 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0816.g32640 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32641 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0816.g32641 ⟨a32640, trivial, trivial⟩

theorem a32642 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0816.g32642 ⟨trivial, a32641, trivial⟩

theorem a32643 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0816.g32643 ⟨a32642, trivial⟩

theorem a32644 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0816.g32644 ⟨trivial, trivial, trivial, trivial⟩

theorem a32645 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0816.g32645 ⟨trivial, trivial, a32644, trivial, trivial, trivial, trivial, trivial⟩

theorem a32646 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0816.g32646 ⟨a32645, a32643, a32639, a32636, trivial⟩

theorem a32647 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0816.g32647 ⟨trivial, trivial, trivial⟩

theorem a32648 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0816.g32648 ⟨trivial, a32647, trivial, trivial, trivial⟩

theorem a32649 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0816.g32649 ⟨trivial, a32648, trivial⟩

theorem a32650 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0816.g32650 ⟨a32649, trivial⟩

theorem a32651 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0816.g32651 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32652 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0816.g32652 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32653 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0816.g32653 ⟨trivial, a32652, trivial⟩

theorem a32654 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0816.g32654 ⟨trivial, a32653, a32651, trivial⟩

theorem a32655 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0816.g32655 ⟨a32654, a32650, a32646, trivial⟩

theorem a32656 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0816.g32656 ⟨trivial, trivial, trivial, trivial⟩

theorem a32657 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0816.g32657 ⟨trivial, trivial, trivial, trivial⟩

theorem a32658 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0816.g32658 ⟨trivial, a32657, trivial⟩

theorem a32659 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0816.g32659 ⟨trivial, a32658, trivial⟩

theorem a32660 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0816.g32660 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32661 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0816.g32661 ⟨a32660, a32659, a32656, trivial⟩

theorem a32662 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0816.g32662 ⟨trivial, trivial, trivial, trivial⟩

theorem a32663 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0816.g32663 ⟨a32662, trivial, a32661, trivial⟩

theorem a32664 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0816.g32664 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32665 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0816.g32665 ⟨a32664, a32663, trivial⟩

theorem a32666 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0816.g32666 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32667 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0816.g32667 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32668 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0816.g32668 ⟨trivial, trivial, a32667, trivial⟩

theorem a32669 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0816.g32669 ⟨trivial, trivial, a32668, trivial, trivial⟩

theorem a32670 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0816.g32670 ⟨trivial, trivial, trivial, trivial⟩

theorem a32671 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0816.g32671 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32672 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0816.g32672 ⟨trivial, trivial, a32671, trivial⟩

theorem a32673 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0816.g32673 ⟨trivial, a32672, trivial⟩

theorem a32674 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0816.g32674 ⟨trivial, a32673, a32670, trivial⟩

theorem a32675 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0816.g32675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32676 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0816.g32676 ⟨a32675, a32674, a32669, a32666, trivial, trivial⟩

theorem a32677 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0816.g32677 ⟨a32676, a32665, trivial, trivial⟩

theorem a32678 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0816.g32678 ⟨trivial, trivial, trivial⟩

theorem a32679 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0816.g32679 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32680 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0817.g32680 ⟨a32679, a32678, trivial, trivial⟩

theorem a32681 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32681 ⟨trivial, a32680, trivial⟩

theorem a32682 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32682 ⟨trivial, a32681, trivial⟩

theorem a32683 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0817.g32683 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32684 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32684 ⟨trivial, a32683, trivial⟩

theorem a32685 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32685 ⟨trivial, a32684, trivial⟩

theorem a32686 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0817.g32686 ⟨trivial, trivial, a32685, trivial, trivial, trivial, trivial, trivial⟩

theorem a32687 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0817.g32687 ⟨a32686, a32682, trivial, trivial⟩

theorem a32688 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0817.g32688 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32689 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0817.g32689 ⟨a32688, trivial, trivial, trivial, trivial⟩

theorem a32690 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0817.g32690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32691 ⟨trivial, a32690, trivial⟩

theorem a32692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32692 ⟨trivial, a32691, trivial⟩

theorem a32693 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0817.g32693 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32694 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0817.g32694 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32695 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32695 ⟨trivial, a32694, trivial⟩

theorem a32696 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0817.g32696 ⟨trivial, a32695, trivial, trivial, trivial, trivial, a32693, trivial⟩

theorem a32697 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0817.g32697 ⟨a32696, a32692, a32689, trivial⟩

theorem a32698 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32698 ⟨trivial, a32697, trivial⟩

theorem a32699 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0817.g32699 ⟨trivial, trivial, trivial, trivial⟩

theorem a32700 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0817.g32700 ⟨a32699, a32698, trivial⟩

theorem a32701 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0817.g32701 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32702 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0817.g32702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32703 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32703 ⟨trivial, a32702, trivial⟩

theorem a32704 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32704 ⟨trivial, a32703, trivial⟩

theorem a32705 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0817.g32705 ⟨trivial, trivial, trivial, trivial⟩

theorem a32706 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32706 ⟨trivial, a32705, trivial⟩

theorem a32707 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0817.g32707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32708 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0817.g32708 ⟨a32707, a32706, a32704, trivial, trivial, trivial, a32701, trivial⟩

theorem a32709 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0817.g32709 ⟨a32708, a32700, trivial, trivial⟩

theorem a32710 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0817.g32710 ⟨trivial, a32709, trivial⟩

theorem a32711 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0817.g32711 ⟨trivial, trivial, trivial, trivial⟩

theorem a32712 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0817.g32712 ⟨a32711, a32710, a32687, trivial⟩

theorem a32713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0817.g32713 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32714 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0817.g32714 ⟨trivial, trivial, a32713, trivial⟩

theorem a32715 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0817.g32715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32716 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0817.g32716 ⟨a32715, a32714, trivial, trivial⟩

theorem a32717 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0817.g32717 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32718 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0817.g32718 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32719 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0817.g32719 ⟨trivial, trivial, trivial, trivial⟩

theorem a32720 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0818.g32720 ⟨trivial, trivial, trivial, trivial⟩

theorem a32721 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32721 ⟨trivial, a32720, trivial⟩

theorem a32722 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0818.g32722 ⟨trivial, a32721, a32719, trivial, trivial⟩

theorem a32723 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32723 ⟨trivial, a32722, trivial⟩

theorem a32724 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0818.g32724 ⟨trivial, a32723, a32718, trivial⟩

theorem a32725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0818.g32725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32726 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0818.g32726 ⟨trivial, trivial, a32725, trivial⟩

theorem a32727 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0818.g32727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32728 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0818.g32728 ⟨a32727, a32726, trivial, trivial⟩

theorem a32729 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32729 ⟨trivial, a32728, trivial⟩

theorem a32730 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0818.g32730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32731 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0818.g32731 ⟨a32730, a32729, a32724, a32717, trivial, trivial, a32716, trivial⟩

theorem a32732 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0818.g32732 ⟨a32731, a32712, a32677, trivial⟩

theorem a32733 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0818.g32733 ⟨trivial, trivial, trivial, trivial⟩

theorem a32734 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32734 ⟨trivial, a32733, trivial⟩

theorem a32735 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0818.g32735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32736 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0818.g32736 ⟨a32735, a32734, trivial, trivial⟩

theorem a32737 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0818.g32737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32738 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0818.g32738 ⟨a32737, a32736, trivial⟩

theorem a32739 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0818.g32739 ⟨trivial, trivial, a32738, trivial⟩

theorem a32740 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0818.g32740 ⟨trivial, trivial, trivial⟩

theorem a32741 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32741 ⟨trivial, a32740, trivial⟩

theorem a32742 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0818.g32742 ⟨trivial, a32741, a32739, trivial, trivial⟩

theorem a32743 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0818.g32743 ⟨trivial, trivial, trivial, trivial⟩

theorem a32744 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0818.g32744 ⟨trivial, trivial, trivial, trivial⟩

theorem a32745 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32745 ⟨trivial, a32744, trivial⟩

theorem a32746 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32746 ⟨trivial, a32745, trivial⟩

theorem a32747 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0818.g32747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32748 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0818.g32748 ⟨a32747, a32746, trivial, trivial⟩

theorem a32749 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32749 ⟨trivial, a32748, trivial⟩

theorem a32750 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0818.g32750 ⟨trivial, a32749, a32743, trivial⟩

theorem a32751 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0818.g32751 ⟨trivial, trivial, trivial, trivial⟩

theorem a32752 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0818.g32752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32753 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0818.g32753 ⟨trivial, a32752, trivial⟩

theorem a32754 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0818.g32754 ⟨trivial, a32753, trivial, trivial⟩

theorem a32755 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0818.g32755 ⟨trivial, trivial, trivial, trivial⟩

theorem a32756 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0818.g32756 ⟨a32755, trivial⟩

theorem a32757 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 78 Block0818.g32757 ⟨trivial, a32756, a32754, trivial, trivial, trivial, a32751, trivial⟩

theorem a32758 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0818.g32758 ⟨a32757, a32750, trivial, trivial⟩

theorem a32759 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0818.g32759 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32760 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0819.g32760 ⟨a32759, trivial, trivial, trivial⟩

theorem a32761 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0819.g32761 ⟨a32760, trivial⟩

theorem a32762 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32762 ⟨trivial, a32761, trivial⟩

theorem a32763 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0819.g32763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0819.g32764 ⟨a32763, a32762, trivial, trivial⟩

theorem a32765 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0819.g32765 ⟨a32764, trivial⟩

theorem a32766 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0819.g32766 ⟨trivial, trivial, trivial, trivial⟩

theorem a32767 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32767 ⟨trivial, a32766, trivial⟩

theorem a32768 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0819.g32768 ⟨trivial, a32767, trivial, trivial, trivial⟩

theorem a32769 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0819.g32769 ⟨trivial, trivial, trivial, trivial⟩

theorem a32770 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0819.g32770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32771 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0819.g32771 ⟨a32770, trivial⟩

theorem a32772 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 38 Block0819.g32772 ⟨trivial, a32771, a32769, trivial, trivial, a32768, trivial⟩

theorem a32773 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0819.g32773 ⟨a32772, a32765, a32758, trivial⟩

theorem a32774 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0819.g32774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32775 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0819.g32775 ⟨a32774, trivial, trivial, trivial⟩

theorem a32776 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0819.g32776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32777 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0819.g32777 ⟨a32776, trivial, trivial, trivial, trivial⟩

theorem a32778 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0819.g32778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32779 ⟨trivial, a32778, trivial⟩

theorem a32780 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32780 ⟨trivial, a32779, trivial⟩

theorem a32781 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0819.g32781 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32782 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0819.g32782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32783 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32783 ⟨trivial, a32782, trivial⟩

theorem a32784 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0819.g32784 ⟨trivial, a32783, trivial, trivial, trivial, trivial, a32781, trivial⟩

theorem a32785 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0819.g32785 ⟨a32784, a32780, a32777, trivial⟩

theorem a32786 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32786 ⟨trivial, a32785, trivial⟩

theorem a32787 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0819.g32787 ⟨trivial, trivial, trivial, trivial⟩

theorem a32788 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0819.g32788 ⟨a32787, a32786, a32775, trivial⟩

theorem a32789 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0819.g32789 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32790 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0819.g32790 ⟨trivial, trivial, trivial, trivial⟩

theorem a32791 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0819.g32791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32792 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0819.g32792 ⟨a32791, a32790, a32789, trivial⟩

theorem a32793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0819.g32793 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32794 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32794 ⟨trivial, a32793, trivial⟩

theorem a32795 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0819.g32795 ⟨trivial, a32794, trivial, trivial, trivial⟩

theorem a32796 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32796 ⟨trivial, a32795, trivial⟩

theorem a32797 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0819.g32797 ⟨trivial, a32796, trivial, trivial⟩

theorem a32798 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0819.g32798 ⟨trivial, trivial, trivial, trivial⟩

theorem a32799 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0819.g32799 ⟨trivial, a32798, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
