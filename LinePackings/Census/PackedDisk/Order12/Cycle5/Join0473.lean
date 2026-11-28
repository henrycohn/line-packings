module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1892
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1893
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1894
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1895
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0472

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a75680 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1892.g75680 ⟨trivial, a75679, trivial⟩

theorem a75681 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1892.g75681 ⟨trivial, a75680, trivial, trivial, trivial⟩

theorem a75682 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1892.g75682 ⟨trivial, a75681, trivial⟩

theorem a75683 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1892.g75683 ⟨a75682, trivial⟩

theorem a75684 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1892.g75684 ⟨a75683, a75677, a75653, trivial⟩

theorem a75685 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1892.g75685 ⟨a75684, trivial⟩

theorem a75686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1892.g75686 ⟨a75685, trivial⟩

theorem a75687 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1892.g75687 ⟨trivial, trivial, trivial, trivial⟩

theorem a75688 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1892.g75688 ⟨trivial, trivial, trivial, trivial⟩

theorem a75689 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1892.g75689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a75688, trivial⟩

theorem a75690 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 5 Block1892.g75690 ⟨a75689, trivial, a75687, trivial, trivial⟩

theorem a75691 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1892.g75691 ⟨trivial, a75690, trivial⟩

theorem a75692 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1892.g75692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75693 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1892.g75693 ⟨trivial, a75692, trivial⟩

theorem a75694 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1892.g75694 ⟨trivial, a75693, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75695 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1892.g75695 ⟨a75694, a75691, trivial, trivial, trivial, trivial⟩

theorem a75696 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1892.g75696 ⟨a75695, trivial, trivial, trivial⟩

theorem a75697 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1892.g75697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75698 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block1892.g75698 ⟨a75697, trivial, trivial, trivial, trivial, trivial⟩

theorem a75699 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1892.g75699 ⟨a75698, a75696, trivial⟩

theorem a75700 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1892.g75700 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75701 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1892.g75701 ⟨a75700, trivial, trivial, trivial⟩

theorem a75702 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1892.g75702 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75703 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1892.g75703 ⟨a75702, trivial, a75701, trivial⟩

theorem a75704 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1892.g75704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75705 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1892.g75705 ⟨a75704, trivial, trivial, trivial, trivial⟩

theorem a75706 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1892.g75706 ⟨trivial, a75705, trivial⟩

theorem a75707 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1892.g75707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75708 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1892.g75708 ⟨a75707, a75706, trivial, trivial, trivial⟩

theorem a75709 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1892.g75709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75710 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1892.g75710 ⟨a75709, a75708, trivial⟩

theorem a75711 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1892.g75711 ⟨trivial, a75710, trivial⟩

theorem a75712 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1892.g75712 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75713 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1892.g75713 ⟨trivial, trivial, trivial, trivial⟩

theorem a75714 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1892.g75714 ⟨trivial, a75713, trivial⟩

theorem a75715 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1892.g75715 ⟨trivial, a75714, trivial, trivial, trivial, trivial, trivial, a75712, trivial⟩

theorem a75716 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1892.g75716 ⟨a75715, a75711, trivial, trivial, a75703, trivial⟩

theorem a75717 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1892.g75717 ⟨a75716, a75699, trivial⟩

theorem a75718 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1892.g75718 ⟨trivial, trivial, trivial⟩

theorem a75719 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1892.g75719 ⟨trivial, a75718, trivial⟩

theorem a75720 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1893.g75720 ⟨a75719, a75717, trivial⟩

theorem a75721 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1893.g75721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75722 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1893.g75722 ⟨a75721, trivial, trivial, trivial⟩

theorem a75723 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1893.g75723 ⟨trivial, a75722, trivial⟩

theorem a75724 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1893.g75724 ⟨trivial, trivial, trivial⟩

theorem a75725 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1893.g75725 ⟨trivial, a75724, trivial⟩

theorem a75726 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1893.g75726 ⟨trivial, a75725, trivial, trivial, trivial, trivial⟩

theorem a75727 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1893.g75727 ⟨a75726, a75723, trivial⟩

theorem a75728 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1893.g75728 ⟨trivial, trivial, trivial, trivial⟩

theorem a75729 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1893.g75729 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75730 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1893.g75730 ⟨a75729, trivial, trivial, trivial⟩

theorem a75731 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1893.g75731 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75732 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1893.g75732 ⟨a75731, a75730, trivial⟩

theorem a75733 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1893.g75733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75734 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1893.g75734 ⟨a75733, trivial, trivial, trivial⟩

theorem a75735 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1893.g75735 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75736 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1893.g75736 ⟨a75735, a75734, trivial⟩

theorem a75737 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1893.g75737 ⟨trivial, a75736, trivial⟩

theorem a75738 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1893.g75738 ⟨trivial, trivial, trivial, trivial⟩

theorem a75739 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1893.g75739 ⟨trivial, a75738, trivial⟩

theorem a75740 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1893.g75740 ⟨trivial, a75739, trivial, trivial, trivial, trivial, trivial⟩

theorem a75741 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1893.g75741 ⟨a75740, a75737, a75732, trivial⟩

theorem a75742 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1893.g75742 ⟨trivial, a75741, trivial⟩

theorem a75743 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1893.g75743 ⟨trivial, trivial, trivial, trivial⟩

theorem a75744 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1893.g75744 ⟨trivial, trivial, trivial, trivial⟩

theorem a75745 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1893.g75745 ⟨a75744, trivial⟩

theorem a75746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1893.g75746 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75747 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1893.g75747 ⟨trivial, a75746, trivial⟩

theorem a75748 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1893.g75748 ⟨trivial, a75747, trivial, trivial⟩

theorem a75749 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1893.g75749 ⟨trivial, trivial, trivial, trivial⟩

theorem a75750 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1893.g75750 ⟨trivial, a75749, trivial, trivial, trivial⟩

theorem a75751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1893.g75751 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75752 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1893.g75752 ⟨trivial, a75751, trivial⟩

theorem a75753 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1893.g75753 ⟨trivial, a75752, a75750, trivial⟩

theorem a75754 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1893.g75754 ⟨trivial, a75753, trivial⟩

theorem a75755 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1893.g75755 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75756 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1893.g75756 ⟨a75755, a75754, trivial, a75748, trivial⟩

theorem a75757 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1893.g75757 ⟨a75756, trivial⟩

theorem a75758 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 38 Block1893.g75758 ⟨trivial, a75757, a75745, trivial, trivial, a75743, trivial⟩

theorem a75759 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1893.g75759 ⟨a75758, a75742, a75728, trivial, a75727, trivial⟩

theorem a75760 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1894.g75760 ⟨a75759, a75720, trivial, trivial⟩

theorem a75761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1894.g75761 ⟨a75760, a75686, trivial⟩

theorem a75762 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1894.g75762 ⟨trivial, trivial, trivial, trivial⟩

theorem a75763 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1894.g75763 ⟨a75762, trivial, trivial⟩

theorem a75764 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1894.g75764 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75765 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1894.g75765 ⟨a75764, trivial, trivial, trivial⟩

theorem a75766 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1894.g75766 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75767 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1894.g75767 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75768 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1894.g75768 ⟨a75767, trivial, trivial, a75766, trivial⟩

theorem a75769 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1894.g75769 ⟨a75768, trivial, trivial, a75765, trivial⟩

theorem a75770 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1894.g75770 ⟨a75769, a75763, trivial⟩

theorem a75771 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1894.g75771 ⟨a75770, trivial⟩

theorem a75772 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1894.g75772 ⟨trivial, trivial, trivial⟩

theorem a75773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1894.g75773 ⟨a75772, trivial⟩

theorem a75774 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1894.g75774 ⟨a75773, a75771, trivial⟩

theorem a75775 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1894.g75775 ⟨trivial, trivial, trivial⟩

theorem a75776 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1894.g75776 ⟨a75775, trivial⟩

theorem a75777 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1894.g75777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75778 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1894.g75778 ⟨trivial, a75777, trivial⟩

theorem a75779 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1894.g75779 ⟨trivial, a75778, trivial⟩

theorem a75780 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1894.g75780 ⟨trivial, a75779, trivial⟩

theorem a75781 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1894.g75781 ⟨a75780, trivial⟩

theorem a75782 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1894.g75782 ⟨a75781, a75776, trivial, trivial⟩

theorem a75783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1894.g75783 ⟨a75782, a75774, trivial⟩

theorem a75784 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1894.g75784 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75785 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1894.g75785 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75786 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1894.g75786 ⟨trivial, trivial, trivial, trivial, a75785, trivial⟩

theorem a75787 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1894.g75787 ⟨a75786, trivial, a75784, trivial⟩

theorem a75788 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1894.g75788 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75789 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1894.g75789 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75790 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1894.g75790 ⟨trivial, a75789, trivial⟩

theorem a75791 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1894.g75791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75792 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1894.g75792 ⟨a75791, a75790, trivial, a75788, trivial⟩

theorem a75793 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1894.g75793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75794 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1894.g75794 ⟨trivial, a75793, trivial⟩

theorem a75795 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1894.g75795 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75796 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1894.g75796 ⟨trivial, trivial, trivial, trivial, trivial, a75795, trivial⟩

theorem a75797 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1894.g75797 ⟨a75796, a75794, trivial, trivial, a75792, trivial⟩

theorem a75798 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1894.g75798 ⟨a75797, a75787, trivial⟩

theorem a75799 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1894.g75799 ⟨a75798, trivial⟩

theorem a75800 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1895.g75800 ⟨trivial, a75799, trivial⟩

theorem a75801 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1895.g75801 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75802 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1895.g75802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75803 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1895.g75803 ⟨a75802, trivial, trivial, trivial, a75801, trivial⟩

theorem a75804 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1895.g75804 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75805 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1895.g75805 ⟨trivial, a75804, trivial⟩

theorem a75806 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1895.g75806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75807 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1895.g75807 ⟨trivial, trivial, trivial, trivial, trivial, a75806, trivial⟩

theorem a75808 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1895.g75808 ⟨a75807, a75805, a75803, trivial⟩

theorem a75809 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1895.g75809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75810 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1895.g75810 ⟨trivial, trivial, trivial⟩

theorem a75811 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1895.g75811 ⟨trivial, a75810, trivial, trivial, a75809, trivial⟩

theorem a75812 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1895.g75812 ⟨a75811, a75808, trivial⟩

theorem a75813 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1895.g75813 ⟨a75812, trivial⟩

theorem a75814 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1895.g75814 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75815 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1895.g75815 ⟨trivial, trivial, a75814, trivial⟩

theorem a75816 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1895.g75816 ⟨trivial, a75815, trivial⟩

theorem a75817 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1895.g75817 ⟨a75816, trivial⟩

theorem a75818 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1895.g75818 ⟨a75817, a75813, trivial, trivial, trivial⟩

theorem a75819 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1895.g75819 ⟨a75818, a75800, trivial, trivial⟩

theorem a75820 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1895.g75820 ⟨a75819, a75783, trivial⟩

theorem a75821 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1895.g75821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a75822 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1895.g75822 ⟨a75821, trivial, trivial⟩

theorem a75823 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1895.g75823 ⟨trivial, trivial, trivial, trivial⟩

theorem a75824 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1895.g75824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75825 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1895.g75825 ⟨a75824, trivial, trivial, trivial, a75823, trivial⟩

theorem a75826 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1895.g75826 ⟨a75825, trivial, a75822, trivial⟩

theorem a75827 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1895.g75827 ⟨trivial, a75826, trivial⟩

theorem a75828 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1895.g75828 ⟨trivial, trivial, trivial⟩

theorem a75829 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1895.g75829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75830 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1895.g75830 ⟨a75829, trivial, trivial, a75828, trivial⟩

theorem a75831 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1895.g75831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a75832 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1895.g75832 ⟨a75831, trivial, trivial, trivial, trivial⟩

theorem a75833 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1895.g75833 ⟨trivial, a75832, trivial⟩

theorem a75834 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1895.g75834 ⟨trivial, trivial, trivial⟩

theorem a75835 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1895.g75835 ⟨trivial, a75834, trivial, trivial, trivial, trivial, trivial⟩

theorem a75836 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1895.g75836 ⟨a75835, a75833, trivial, trivial, trivial, a75830, trivial⟩

theorem a75837 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1895.g75837 ⟨a75836, a75827, trivial, trivial, trivial⟩

theorem a75838 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1895.g75838 ⟨a75837, trivial⟩

theorem a75839 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1895.g75839 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
