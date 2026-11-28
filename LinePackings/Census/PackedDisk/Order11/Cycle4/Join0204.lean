module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0816
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0817
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0818
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0819
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0202
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0203

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a32640 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0816.g32640 ⟨a32639, a32379, trivial, trivial⟩

theorem a32641 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0816.g32641 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32642 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0816.g32642 ⟨a32641, trivial, trivial⟩

theorem a32643 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0816.g32643 ⟨trivial, a32642, trivial⟩

theorem a32644 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0816.g32644 ⟨trivial, a32643, trivial, trivial⟩

theorem a32645 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0816.g32645 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32646 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0816.g32646 ⟨a32645, a32644, trivial⟩

theorem a32647 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0816.g32647 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32648 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0816.g32648 ⟨a32647, trivial, trivial, trivial⟩

theorem a32649 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0816.g32649 ⟨a32648, trivial⟩

theorem a32650 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0816.g32650 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32651 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0816.g32651 ⟨trivial, a32650, trivial⟩

theorem a32652 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0816.g32652 ⟨trivial, a32651, a32649, trivial⟩

theorem a32653 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0816.g32653 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32654 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0816.g32654 ⟨a32653, trivial⟩

theorem a32655 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0816.g32655 ⟨trivial, trivial, trivial, trivial⟩

theorem a32656 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0816.g32656 ⟨trivial, a32655, a32654, trivial⟩

theorem a32657 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0816.g32657 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32658 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0816.g32658 ⟨trivial, a32657, trivial⟩

theorem a32659 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0816.g32659 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32660 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0816.g32660 ⟨a32659, a32658, trivial, trivial, trivial, trivial, a32656, trivial⟩

theorem a32661 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0816.g32661 ⟨a32660, a32652, trivial⟩

theorem a32662 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0816.g32662 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32663 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0816.g32663 ⟨trivial, trivial, a32662, trivial⟩

theorem a32664 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0816.g32664 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32665 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0816.g32665 ⟨a32664, trivial, trivial, trivial⟩

theorem a32666 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0816.g32666 ⟨trivial, a32665, trivial⟩

theorem a32667 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0816.g32667 ⟨trivial, a32666, trivial, trivial⟩

theorem a32668 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0816.g32668 ⟨trivial, trivial, trivial, trivial⟩

theorem a32669 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0816.g32669 ⟨trivial, a32668, trivial⟩

theorem a32670 : GoodAt (mkPar 11 4) tab11 [3, 3, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0816.g32670 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32671 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0816.g32671 ⟨a32670, a32669, trivial, a32667, trivial⟩

theorem a32672 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0816.g32672 ⟨trivial, trivial, trivial⟩

theorem a32673 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0816.g32673 ⟨trivial, a32672, trivial⟩

theorem a32674 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0816.g32674 ⟨trivial, a32673, trivial, trivial⟩

theorem a32675 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0816.g32675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32676 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0816.g32676 ⟨a32675, trivial, trivial, trivial⟩

theorem a32677 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0816.g32677 ⟨trivial, trivial, a32676, trivial⟩

theorem a32678 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0816.g32678 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32679 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0816.g32679 ⟨trivial, a32678, trivial⟩

theorem a32680 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0817.g32680 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32681 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0817.g32681 ⟨a32680, a32679, a32677, trivial⟩

theorem a32682 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0817.g32682 ⟨trivial, trivial, trivial, trivial⟩

theorem a32683 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0817.g32683 ⟨trivial, trivial, a32682, trivial⟩

theorem a32684 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0817.g32684 ⟨trivial, a32683, trivial⟩

theorem a32685 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0817.g32685 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32686 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0817.g32686 ⟨trivial, trivial, a32685, trivial⟩

theorem a32687 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0817.g32687 ⟨trivial, trivial, trivial, trivial⟩

theorem a32688 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0817.g32688 ⟨trivial, a32687, a32686, trivial⟩

theorem a32689 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0817.g32689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32690 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0817.g32690 ⟨trivial, a32689, trivial⟩

theorem a32691 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0817.g32691 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32692 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0817.g32692 ⟨a32691, a32690, trivial, trivial, trivial, trivial, a32688, trivial⟩

theorem a32693 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0817.g32693 ⟨a32692, a32684, a32681, trivial⟩

theorem a32694 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0817.g32694 ⟨trivial, a32693, trivial⟩

theorem a32695 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0817.g32695 ⟨trivial, trivial, trivial, trivial⟩

theorem a32696 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0817.g32696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32697 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0817.g32697 ⟨a32696, trivial, a32695, trivial⟩

theorem a32698 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0817.g32698 ⟨trivial, trivial, trivial, trivial⟩

theorem a32699 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0817.g32699 ⟨trivial, trivial, trivial, a32698, trivial⟩

theorem a32700 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0817.g32700 ⟨trivial, trivial, trivial, trivial⟩

theorem a32701 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0817.g32701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32702 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0817.g32702 ⟨trivial, trivial, a32701, trivial⟩

theorem a32703 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0817.g32703 ⟨trivial, trivial, trivial, trivial⟩

theorem a32704 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0817.g32704 ⟨trivial, a32703, a32702, trivial⟩

theorem a32705 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0817.g32705 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32706 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0817.g32706 ⟨trivial, trivial, a32705, trivial⟩

theorem a32707 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0817.g32707 ⟨trivial, trivial, a32706, trivial⟩

theorem a32708 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0817.g32708 ⟨trivial, a32707, trivial⟩

theorem a32709 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0817.g32709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32710 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0817.g32710 ⟨a32709, a32708, trivial, a32704, trivial⟩

theorem a32711 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0817.g32711 ⟨trivial, a32710, trivial⟩

theorem a32712 : GoodAt (mkPar 11 4) tab11 [0, 7, 8, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0817.g32712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32713 : GoodAt (mkPar 11 4) tab11 [7, 8, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0817.g32713 ⟨a32712, trivial⟩

theorem a32714 : GoodAt (mkPar 11 4) tab11 [8, 6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 127 Block0817.g32714 ⟨a32713, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32715 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 9 78 Block0817.g32715 ⟨a32714, a32711, trivial, a32700, a32699, trivial, trivial, trivial, a32697, trivial⟩

theorem a32716 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 2 Block0817.g32716 ⟨a32715, a32694, a32674, a32671, a32663, trivial, a32661, trivial⟩

theorem a32717 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0817.g32717 ⟨a32716, a32646, trivial, trivial⟩

theorem a32718 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0817.g32718 ⟨trivial, trivial, trivial⟩

theorem a32719 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0817.g32719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32720 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0818.g32720 ⟨a32719, trivial, trivial, trivial, trivial, trivial⟩

theorem a32721 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0818.g32721 ⟨a32720, a32718, trivial, trivial⟩

theorem a32722 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0818.g32722 ⟨trivial, trivial, trivial⟩

theorem a32723 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0818.g32723 ⟨trivial, trivial, trivial, trivial⟩

theorem a32724 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0818.g32724 ⟨trivial, trivial, trivial⟩

theorem a32725 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0818.g32725 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32724, trivial⟩

theorem a32726 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0818.g32726 ⟨a32725, a32723, a32722, trivial⟩

theorem a32727 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0818.g32727 ⟨trivial, trivial, trivial⟩

theorem a32728 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0818.g32728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32729 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0818.g32729 ⟨a32728, trivial, trivial, trivial, trivial⟩

theorem a32730 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0818.g32730 ⟨trivial, a32729, trivial⟩

theorem a32731 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0818.g32731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32732 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0818.g32732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32731, trivial⟩

theorem a32733 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 6 Block0818.g32733 ⟨a32732, a32730, a32727, trivial, trivial, a32726, trivial⟩

theorem a32734 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0818.g32734 ⟨a32733, a32721, trivial⟩

theorem a32735 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0818.g32735 ⟨trivial, trivial, trivial⟩

theorem a32736 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0818.g32736 ⟨a32735, a32734, trivial⟩

theorem a32737 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0818.g32737 ⟨trivial, trivial, trivial, trivial⟩

theorem a32738 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0818.g32738 ⟨trivial, trivial, trivial, trivial⟩

theorem a32739 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0818.g32739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32738, trivial⟩

theorem a32740 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0818.g32740 ⟨a32739, a32737, trivial⟩

theorem a32741 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0818.g32741 ⟨trivial, trivial, trivial, trivial⟩

theorem a32742 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0818.g32742 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32743 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0818.g32743 ⟨a32742, trivial, trivial, trivial⟩

theorem a32744 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0818.g32744 ⟨trivial, a32743, trivial⟩

theorem a32745 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0818.g32745 ⟨trivial, trivial, trivial, trivial⟩

theorem a32746 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0818.g32746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32745, trivial⟩

theorem a32747 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0818.g32747 ⟨a32746, a32744, a32741, trivial⟩

theorem a32748 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0818.g32748 ⟨trivial, a32747, trivial⟩

theorem a32749 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0818.g32749 ⟨trivial, trivial, trivial, trivial⟩

theorem a32750 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0818.g32750 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32751 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0818.g32751 ⟨trivial, a32750, trivial⟩

theorem a32752 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0818.g32752 ⟨trivial, a32751, trivial, trivial, trivial, trivial, a32749, trivial⟩

theorem a32753 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0818.g32753 ⟨a32752, a32748, trivial, trivial, trivial, a32740, trivial⟩

theorem a32754 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0818.g32754 ⟨a32753, a32736, trivial, trivial⟩

theorem a32755 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0818.g32755 ⟨trivial, trivial, trivial⟩

theorem a32756 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0818.g32756 ⟨trivial, a32755, trivial, trivial⟩

theorem a32757 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0818.g32757 ⟨trivial, a32756, trivial⟩

theorem a32758 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0818.g32758 ⟨a32757, a32754, trivial⟩

theorem a32759 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0818.g32759 ⟨trivial, trivial, trivial⟩

theorem a32760 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32760 ⟨trivial, a32759, trivial⟩

theorem a32761 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0819.g32761 ⟨trivial, a32760, trivial, trivial⟩

theorem a32762 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32762 ⟨trivial, a32761, trivial⟩

theorem a32763 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0819.g32763 ⟨trivial, a32762, trivial, trivial⟩

theorem a32764 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0819.g32764 ⟨a32763, a32758, trivial⟩

theorem a32765 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0819.g32765 ⟨trivial, trivial, trivial⟩

theorem a32766 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0819.g32766 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32767 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0819.g32767 ⟨a32766, trivial, trivial⟩

theorem a32768 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32768 ⟨trivial, a32767, trivial⟩

theorem a32769 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0819.g32769 ⟨trivial, trivial, trivial, trivial⟩

theorem a32770 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0819.g32770 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32771 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0819.g32771 ⟨a32770, a32769, trivial⟩

theorem a32772 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0819.g32772 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32773 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0819.g32773 ⟨trivial, trivial, a32772, trivial⟩

theorem a32774 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0819.g32774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32773, trivial⟩

theorem a32775 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0819.g32775 ⟨a32774, trivial, trivial, trivial, trivial⟩

theorem a32776 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0819.g32776 ⟨a32775, a32771, a32768, trivial⟩

theorem a32777 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0819.g32777 ⟨trivial, trivial, trivial⟩

theorem a32778 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0819.g32778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32779 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0819.g32779 ⟨a32778, a32777, trivial, trivial⟩

theorem a32780 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32780 ⟨trivial, a32779, trivial⟩

theorem a32781 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0819.g32781 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32782 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0819.g32782 ⟨a32781, trivial, trivial, trivial⟩

theorem a32783 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0819.g32783 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32784 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32784 ⟨trivial, a32783, trivial⟩

theorem a32785 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0819.g32785 ⟨trivial, trivial, trivial, trivial⟩

theorem a32786 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32786 ⟨trivial, a32785, trivial⟩

theorem a32787 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0819.g32787 ⟨trivial, a32786, trivial, trivial, trivial, a32784, trivial⟩

theorem a32788 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0819.g32788 ⟨a32787, a32782, a32780, trivial⟩

theorem a32789 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0819.g32789 ⟨trivial, trivial, trivial⟩

theorem a32790 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0819.g32790 ⟨trivial, trivial, trivial⟩

theorem a32791 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32791 ⟨trivial, a32790, trivial⟩

theorem a32792 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0819.g32792 ⟨trivial, trivial, trivial⟩

theorem a32793 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0819.g32793 ⟨trivial, a32792, a32791, trivial⟩

theorem a32794 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0819.g32794 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32795 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0819.g32795 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32796 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32796 ⟨trivial, a32795, trivial⟩

theorem a32797 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0819.g32797 ⟨trivial, a32796, trivial⟩

theorem a32798 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 9 Block0819.g32798 ⟨trivial, a32797, a32794, trivial, trivial⟩

theorem a32799 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0819.g32799 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
