module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1816
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1817
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1818
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1819
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0452
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0453

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a72640 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1816.g72640 ⟨trivial, trivial, trivial, trivial⟩

theorem a72641 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 239 Block1816.g72641 ⟨trivial, trivial, trivial, a72640, trivial, trivial, trivial, trivial, trivial⟩

theorem a72642 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1816.g72642 ⟨a72641, a72639, trivial, trivial, a72636, trivial⟩

theorem a72643 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1816.g72643 ⟨a72642, a72635, trivial⟩

theorem a72644 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72644 ⟨trivial, a72643, trivial⟩

theorem a72645 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1816.g72645 ⟨trivial, trivial, trivial⟩

theorem a72646 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1816.g72646 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72647 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1816.g72647 ⟨a72646, a72645, trivial, trivial⟩

theorem a72648 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1816.g72648 ⟨trivial, trivial, trivial⟩

theorem a72649 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1816.g72649 ⟨trivial, trivial, trivial⟩

theorem a72650 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72650 ⟨trivial, a72649, trivial⟩

theorem a72651 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1816.g72651 ⟨trivial, trivial, trivial, trivial⟩

theorem a72652 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72652 ⟨trivial, a72651, trivial⟩

theorem a72653 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1816.g72653 ⟨trivial, a72652, trivial, trivial, trivial, trivial, trivial⟩

theorem a72654 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1816.g72654 ⟨a72653, a72650, a72648, trivial⟩

theorem a72655 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72655 ⟨trivial, a72654, trivial⟩

theorem a72656 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1816.g72656 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72657 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1816.g72657 ⟨a72656, a72655, trivial, trivial, trivial, a72647, trivial⟩

theorem a72658 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1816.g72658 ⟨a72657, a72644, a72631, trivial⟩

theorem a72659 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1816.g72659 ⟨trivial, trivial, trivial, trivial⟩

theorem a72660 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72660 ⟨trivial, a72659, trivial⟩

theorem a72661 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1816.g72661 ⟨a72660, a72658, trivial⟩

theorem a72662 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1816.g72662 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72663 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1816.g72663 ⟨a72662, trivial⟩

theorem a72664 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72664 ⟨trivial, a72663, trivial⟩

theorem a72665 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1816.g72665 ⟨trivial, a72664, trivial, trivial, trivial⟩

theorem a72666 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1816.g72666 ⟨trivial, trivial, a72665, trivial⟩

theorem a72667 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1816.g72667 ⟨trivial, trivial, a72666, trivial⟩

theorem a72668 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72668 ⟨trivial, a72667, trivial⟩

theorem a72669 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72669 ⟨trivial, a72668, trivial⟩

theorem a72670 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72670 ⟨trivial, a72669, trivial⟩

theorem a72671 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1816.g72671 ⟨trivial, trivial, trivial, trivial⟩

theorem a72672 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72672 ⟨trivial, a72671, trivial⟩

theorem a72673 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1816.g72673 ⟨trivial, a72672, trivial, trivial, trivial, trivial, trivial⟩

theorem a72674 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1816.g72674 ⟨a72673, a72670, trivial, trivial⟩

theorem a72675 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1816.g72675 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72676 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1816.g72676 ⟨a72675, trivial, trivial, trivial⟩

theorem a72677 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1816.g72677 ⟨trivial, a72676, trivial⟩

theorem a72678 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1816.g72678 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72679 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1816.g72679 ⟨a72678, a72677, trivial, a72674, trivial⟩

theorem a72680 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1817.g72680 ⟨trivial, trivial, trivial, trivial⟩

theorem a72681 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72681 ⟨trivial, a72680, trivial⟩

theorem a72682 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1817.g72682 ⟨trivial, trivial, trivial, trivial⟩

theorem a72683 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72683 ⟨trivial, a72682, trivial⟩

theorem a72684 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72684 ⟨trivial, a72683, trivial⟩

theorem a72685 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1817.g72685 ⟨trivial, a72684, trivial, a72681, trivial⟩

theorem a72686 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1817.g72686 ⟨trivial, trivial, trivial, trivial⟩

theorem a72687 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72687 ⟨trivial, a72686, trivial⟩

theorem a72688 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72688 ⟨trivial, a72687, trivial⟩

theorem a72689 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1817.g72689 ⟨trivial, a72688, trivial, a72685, trivial⟩

theorem a72690 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1817.g72690 ⟨trivial, trivial, trivial, trivial⟩

theorem a72691 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72691 ⟨trivial, a72690, trivial⟩

theorem a72692 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1817.g72692 ⟨trivial, a72691, trivial, trivial, trivial⟩

theorem a72693 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1817.g72693 ⟨trivial, trivial, trivial, trivial⟩

theorem a72694 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1817.g72694 ⟨trivial, trivial, a72693, trivial⟩

theorem a72695 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72695 ⟨trivial, a72694, trivial⟩

theorem a72696 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72696 ⟨trivial, a72695, trivial⟩

theorem a72697 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72697 ⟨trivial, a72696, trivial⟩

theorem a72698 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1817.g72698 ⟨trivial, trivial, trivial, trivial⟩

theorem a72699 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72699 ⟨trivial, a72698, trivial⟩

theorem a72700 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1817.g72700 ⟨trivial, a72699, trivial, trivial, trivial, trivial, trivial⟩

theorem a72701 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1817.g72701 ⟨a72700, a72697, trivial, trivial⟩

theorem a72702 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1817.g72702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72703 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1817.g72703 ⟨a72702, trivial, trivial, trivial⟩

theorem a72704 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72704 ⟨trivial, a72703, trivial⟩

theorem a72705 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1817.g72705 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72706 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1817.g72706 ⟨a72705, a72704, trivial, a72701, trivial⟩

theorem a72707 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72707 ⟨trivial, a72706, trivial⟩

theorem a72708 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1817.g72708 ⟨trivial, trivial, trivial⟩

theorem a72709 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72709 ⟨trivial, a72708, trivial⟩

theorem a72710 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72710 ⟨trivial, a72709, trivial⟩

theorem a72711 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1817.g72711 ⟨trivial, a72710, trivial, trivial, trivial⟩

theorem a72712 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1817.g72712 ⟨trivial, trivial, trivial, trivial, a72711, trivial⟩

theorem a72713 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1817.g72713 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72714 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72714 ⟨trivial, a72713, trivial⟩

theorem a72715 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1817.g72715 ⟨trivial, a72714, trivial, trivial⟩

theorem a72716 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1817.g72716 ⟨a72715, trivial⟩

theorem a72717 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1817.g72717 ⟨trivial, a72716, trivial, trivial, trivial⟩

theorem a72718 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1817.g72718 ⟨trivial, trivial, trivial, trivial⟩

theorem a72719 : GoodAt (mkPar 12 5) tab12 [2, 5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1817.g72719 ⟨trivial, a72718, trivial⟩

theorem a72720 : GoodAt (mkPar 12 5) tab12 [5, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1818.g72720 ⟨trivial, a72719, trivial, a72717, trivial⟩

theorem a72721 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1818.g72721 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72722 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1818.g72722 ⟨trivial, trivial, trivial⟩

theorem a72723 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72723 ⟨trivial, a72722, trivial⟩

theorem a72724 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1818.g72724 ⟨trivial, a72723, trivial, trivial, trivial⟩

theorem a72725 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1818.g72725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72726 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72726 ⟨trivial, a72725, trivial⟩

theorem a72727 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1818.g72727 ⟨trivial, a72726, trivial, trivial, a72724, trivial⟩

theorem a72728 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72728 ⟨trivial, a72727, trivial⟩

theorem a72729 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1818.g72729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72730 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 10 158 Block1818.g72730 ⟨a72729, a72728, trivial, a72721, a72720, trivial, trivial, trivial, trivial, a72712, trivial⟩

theorem a72731 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block1818.g72731 ⟨a72730, a72707, trivial, a72692, a72689, trivial, trivial, trivial, a72679, trivial⟩

theorem a72732 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1818.g72732 ⟨a72731, a72661, trivial, a72608, trivial, trivial, a72602, trivial⟩

theorem a72733 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1818.g72733 ⟨a72732, a72562, a72458, trivial⟩

theorem a72734 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1818.g72734 ⟨trivial, trivial, trivial, trivial⟩

theorem a72735 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72735 ⟨trivial, a72734, trivial⟩

theorem a72736 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1818.g72736 ⟨a72735, trivial⟩

theorem a72737 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72737 ⟨trivial, a72736, trivial⟩

theorem a72738 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1818.g72738 ⟨a72737, trivial⟩

theorem a72739 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1818.g72739 ⟨a72738, trivial⟩

theorem a72740 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1818.g72740 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72741 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1818.g72741 ⟨a72740, trivial, trivial⟩

theorem a72742 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72742 ⟨trivial, a72741, trivial⟩

theorem a72743 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1818.g72743 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72744 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1818.g72744 ⟨a72743, a72742, trivial⟩

theorem a72745 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72745 ⟨trivial, a72744, trivial⟩

theorem a72746 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1818.g72746 ⟨trivial, trivial, trivial, trivial⟩

theorem a72747 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72747 ⟨trivial, a72746, trivial⟩

theorem a72748 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1818.g72748 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72749 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1818.g72749 ⟨a72748, trivial⟩

theorem a72750 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1818.g72750 ⟨trivial, a72749, trivial, trivial, trivial, trivial⟩

theorem a72751 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1818.g72751 ⟨a72750, a72747, trivial, trivial, trivial, trivial⟩

theorem a72752 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1818.g72752 ⟨a72751, a72745, trivial, trivial⟩

theorem a72753 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1818.g72753 ⟨a72752, a72739, trivial⟩

theorem a72754 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1818.g72754 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72755 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1818.g72755 ⟨a72754, trivial, trivial⟩

theorem a72756 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1818.g72756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72757 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1818.g72757 ⟨trivial, a72756, trivial⟩

theorem a72758 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1818.g72758 ⟨trivial, a72757, trivial, trivial, trivial, trivial⟩

theorem a72759 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1818.g72759 ⟨a72758, trivial, trivial, a72755, trivial⟩

theorem a72760 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1819.g72760 ⟨a72759, a72753, trivial⟩

theorem a72761 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1819.g72761 ⟨trivial, trivial, trivial⟩

theorem a72762 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72762 ⟨trivial, a72761, trivial⟩

theorem a72763 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1819.g72763 ⟨trivial, trivial, trivial⟩

theorem a72764 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72764 ⟨trivial, a72763, trivial⟩

theorem a72765 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1819.g72765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72766 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1819.g72766 ⟨a72765, a72764, trivial, trivial, trivial, a72762, trivial⟩

theorem a72767 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1819.g72767 ⟨a72766, trivial, trivial⟩

theorem a72768 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1819.g72768 ⟨trivial, trivial, trivial⟩

theorem a72769 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1819.g72769 ⟨trivial, trivial, trivial, trivial⟩

theorem a72770 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1819.g72770 ⟨trivial, trivial, trivial⟩

theorem a72771 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1819.g72771 ⟨trivial, a72770, trivial, trivial, trivial, a72769, trivial⟩

theorem a72772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1819.g72772 ⟨a72771, a72768, a72767, trivial⟩

theorem a72773 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1819.g72773 ⟨trivial, trivial, trivial⟩

theorem a72774 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1819.g72774 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72775 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1819.g72775 ⟨a72774, a72773, trivial⟩

theorem a72776 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72776 ⟨trivial, a72775, trivial⟩

theorem a72777 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1819.g72777 ⟨trivial, trivial, trivial⟩

theorem a72778 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1819.g72778 ⟨trivial, trivial, trivial, trivial⟩

theorem a72779 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72779 ⟨trivial, a72778, trivial⟩

theorem a72780 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1819.g72780 ⟨trivial, a72779, trivial, trivial, trivial, a72777, trivial⟩

theorem a72781 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1819.g72781 ⟨a72780, a72776, trivial, trivial⟩

theorem a72782 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1819.g72782 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72783 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1819.g72783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a72784 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72784 ⟨trivial, a72783, trivial⟩

theorem a72785 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1819.g72785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72786 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1819.g72786 ⟨a72785, a72784, trivial, trivial, a72782, trivial⟩

theorem a72787 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1819.g72787 ⟨a72786, a72781, trivial⟩

theorem a72788 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72788 ⟨trivial, a72787, trivial⟩

theorem a72789 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1819.g72789 ⟨trivial, trivial, trivial⟩

theorem a72790 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72790 ⟨trivial, a72789, trivial⟩

theorem a72791 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1819.g72791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a72792 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1819.g72792 ⟨a72791, a72790, trivial, trivial⟩

theorem a72793 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1819.g72793 ⟨trivial, trivial, trivial, trivial⟩

theorem a72794 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72794 ⟨trivial, a72793, trivial⟩

theorem a72795 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1819.g72795 ⟨trivial, a72794, trivial, a72792, trivial⟩

theorem a72796 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1819.g72796 ⟨trivial, trivial, trivial⟩

theorem a72797 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1819.g72797 ⟨trivial, a72796, trivial⟩

theorem a72798 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1819.g72798 ⟨trivial, a72797, trivial, trivial, trivial⟩

theorem a72799 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1819.g72799 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
