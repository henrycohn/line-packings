module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1192
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1193
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1194
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1195
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0297

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a47680 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1192.g47680 ⟨a47679, a47675, trivial⟩

theorem a47681 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1192.g47681 ⟨trivial, trivial, trivial⟩

theorem a47682 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1192.g47682 ⟨a47681, trivial⟩

theorem a47683 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1192.g47683 ⟨trivial, a47682, trivial⟩

theorem a47684 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1192.g47684 ⟨a47683, trivial⟩

theorem a47685 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1192.g47685 ⟨a47684, trivial⟩

theorem a47686 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1192.g47686 ⟨a47685, trivial⟩

theorem a47687 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1192.g47687 ⟨trivial, trivial, trivial, trivial⟩

theorem a47688 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1192.g47688 ⟨a47687, a47686, trivial⟩

theorem a47689 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1192.g47689 ⟨trivial, trivial, trivial, trivial⟩

theorem a47690 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1192.g47690 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47691 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1192.g47691 ⟨a47690, trivial, trivial⟩

theorem a47692 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1192.g47692 ⟨trivial, a47691, trivial⟩

theorem a47693 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1192.g47693 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47694 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1192.g47694 ⟨a47693, a47692, trivial, a47689, trivial⟩

theorem a47695 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1192.g47695 ⟨a47694, a47688, trivial⟩

theorem a47696 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1192.g47696 ⟨trivial, a47695, trivial⟩

theorem a47697 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1192.g47697 ⟨trivial, trivial, trivial, trivial⟩

theorem a47698 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1192.g47698 ⟨a47697, a47696, a47680, trivial⟩

theorem a47699 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1192.g47699 ⟨a47698, a47670, trivial⟩

theorem a47700 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1192.g47700 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47701 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1192.g47701 ⟨a47700, trivial, trivial⟩

theorem a47702 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1192.g47702 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47703 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1192.g47703 ⟨trivial, trivial, trivial, trivial, a47702, trivial⟩

theorem a47704 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1192.g47704 ⟨a47703, trivial, a47701, trivial⟩

theorem a47705 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1192.g47705 ⟨trivial, a47704, trivial⟩

theorem a47706 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1192.g47706 ⟨trivial, trivial, trivial, trivial⟩

theorem a47707 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1192.g47707 ⟨a47706, a47705, trivial⟩

theorem a47708 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1192.g47708 ⟨trivial, trivial, trivial⟩

theorem a47709 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1192.g47709 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47710 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1192.g47710 ⟨a47709, trivial, a47708, trivial⟩

theorem a47711 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1192.g47711 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47712 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1192.g47712 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a47711, trivial⟩

theorem a47713 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1192.g47713 ⟨a47712, trivial, trivial, a47710, trivial⟩

theorem a47714 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1192.g47714 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47715 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1192.g47715 ⟨a47714, trivial, trivial, trivial, trivial⟩

theorem a47716 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1192.g47716 ⟨trivial, a47715, trivial⟩

theorem a47717 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1192.g47717 ⟨trivial, a47716, trivial⟩

theorem a47718 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1192.g47718 ⟨trivial, trivial, trivial⟩

theorem a47719 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1192.g47719 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47720 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1193.g47720 ⟨a47719, trivial, a47718, trivial⟩

theorem a47721 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1193.g47721 ⟨trivial, a47720, trivial⟩

theorem a47722 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1193.g47722 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47723 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1193.g47723 ⟨trivial, trivial, trivial, trivial, a47722, trivial⟩

theorem a47724 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1193.g47724 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47725 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1193.g47725 ⟨trivial, a47724, trivial⟩

theorem a47726 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1193.g47726 ⟨trivial, a47725, trivial, trivial, trivial, trivial, a47723, trivial⟩

theorem a47727 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1193.g47727 ⟨a47726, a47721, a47717, trivial, trivial, trivial, a47713, trivial⟩

theorem a47728 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1193.g47728 ⟨a47727, a47707, trivial, trivial, trivial⟩

theorem a47729 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1193.g47729 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47730 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1193.g47730 ⟨trivial, a47729, trivial⟩

theorem a47731 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1193.g47731 ⟨a47730, a47728, trivial⟩

theorem a47732 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1193.g47732 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47733 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1193.g47733 ⟨trivial, trivial, a47732, trivial⟩

theorem a47734 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1193.g47734 ⟨trivial, trivial, trivial, trivial⟩

theorem a47735 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1193.g47735 ⟨trivial, trivial, trivial, a47734, trivial⟩

theorem a47736 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1193.g47736 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a47735, trivial⟩

theorem a47737 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1193.g47737 ⟨a47736, a47733, trivial, trivial, trivial⟩

theorem a47738 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1193.g47738 ⟨trivial, trivial, trivial, trivial⟩

theorem a47739 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1193.g47739 ⟨trivial, trivial, trivial⟩

theorem a47740 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1193.g47740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47741 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1193.g47741 ⟨a47740, trivial, a47739, trivial⟩

theorem a47742 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1193.g47742 ⟨trivial, a47741, trivial⟩

theorem a47743 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1193.g47743 ⟨trivial, trivial, trivial, trivial⟩

theorem a47744 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1193.g47744 ⟨trivial, trivial, trivial, a47743, trivial⟩

theorem a47745 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1193.g47745 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47746 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1193.g47746 ⟨trivial, a47745, trivial⟩

theorem a47747 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1193.g47747 ⟨trivial, a47746, trivial, trivial, trivial, trivial, trivial, a47744, trivial⟩

theorem a47748 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block1193.g47748 ⟨a47747, a47742, a47738, trivial, trivial, trivial⟩

theorem a47749 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1193.g47749 ⟨trivial, a47748, trivial⟩

theorem a47750 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1193.g47750 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47751 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1193.g47751 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47752 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1193.g47752 ⟨trivial, a47751, trivial⟩

theorem a47753 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1193.g47753 ⟨trivial, a47752, trivial, trivial, trivial, trivial, trivial, a47750, trivial⟩

theorem a47754 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1193.g47754 ⟨a47753, a47749, trivial, trivial, trivial, trivial, a47737, trivial⟩

theorem a47755 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1193.g47755 ⟨a47754, a47731, trivial, trivial⟩

theorem a47756 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1193.g47756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47757 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1193.g47757 ⟨trivial, a47756, trivial⟩

theorem a47758 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1193.g47758 ⟨trivial, a47757, trivial, trivial⟩

theorem a47759 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1193.g47759 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47760 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47760 ⟨trivial, a47759, trivial⟩

theorem a47761 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1194.g47761 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47762 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 254 Block1194.g47762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a47761, trivial⟩

theorem a47763 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1194.g47763 ⟨a47762, a47760, trivial, trivial, trivial⟩

theorem a47764 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47764 ⟨trivial, a47763, trivial⟩

theorem a47765 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1194.g47765 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47766 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47766 ⟨trivial, a47765, trivial⟩

theorem a47767 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1194.g47767 ⟨trivial, a47766, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47768 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1194.g47768 ⟨a47767, a47764, a47758, trivial, trivial⟩

theorem a47769 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1194.g47769 ⟨trivial, trivial, trivial⟩

theorem a47770 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1194.g47770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47771 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 11 Block1194.g47771 ⟨a47770, trivial, a47769, trivial, trivial, trivial⟩

theorem a47772 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47772 ⟨trivial, a47771, trivial⟩

theorem a47773 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1194.g47773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47774 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47774 ⟨trivial, a47773, trivial⟩

theorem a47775 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1194.g47775 ⟨trivial, a47774, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47776 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1194.g47776 ⟨a47775, a47772, trivial, trivial, trivial⟩

theorem a47777 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47777 ⟨trivial, a47776, trivial⟩

theorem a47778 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1194.g47778 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47779 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1194.g47779 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47780 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47780 ⟨trivial, a47779, trivial⟩

theorem a47781 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1194.g47781 ⟨trivial, a47780, trivial, trivial, trivial, trivial⟩

theorem a47782 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47782 ⟨trivial, a47781, trivial⟩

theorem a47783 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1194.g47783 ⟨trivial, a47782, trivial, trivial, trivial, trivial, trivial, a47778, trivial⟩

theorem a47784 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1194.g47784 ⟨a47783, a47777, trivial, trivial, a47768, trivial⟩

theorem a47785 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1194.g47785 ⟨a47784, a47755, trivial⟩

theorem a47786 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1194.g47786 ⟨a47785, trivial⟩

theorem a47787 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1194.g47787 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47788 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1194.g47788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47789 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1194.g47789 ⟨a47788, trivial, trivial, a47787, trivial⟩

theorem a47790 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47790 ⟨trivial, a47789, trivial⟩

theorem a47791 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47791 ⟨trivial, a47790, trivial⟩

theorem a47792 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1194.g47792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47793 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1194.g47793 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47794 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47794 ⟨trivial, a47793, trivial⟩

theorem a47795 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47795 ⟨trivial, a47794, trivial⟩

theorem a47796 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1194.g47796 ⟨trivial, trivial, trivial⟩

theorem a47797 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 158 Block1194.g47797 ⟨trivial, a47796, a47795, trivial, trivial, trivial, trivial, a47792, trivial⟩

theorem a47798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1194.g47798 ⟨a47797, a47791, trivial, trivial, trivial⟩

theorem a47799 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1194.g47799 ⟨trivial, a47798, trivial⟩

theorem a47800 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1195.g47800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47801 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1195.g47801 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47802 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47802 ⟨trivial, a47801, trivial⟩

theorem a47803 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1195.g47803 ⟨trivial, a47802, trivial, trivial, trivial, trivial, a47800, trivial⟩

theorem a47804 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1195.g47804 ⟨a47803, a47799, trivial, trivial⟩

theorem a47805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1195.g47805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47806 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1195.g47806 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47807 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47807 ⟨trivial, a47806, trivial⟩

theorem a47808 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1195.g47808 ⟨trivial, a47807, trivial, trivial, a47805, trivial⟩

theorem a47809 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1195.g47809 ⟨a47808, a47804, trivial⟩

theorem a47810 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1195.g47810 ⟨a47809, trivial⟩

theorem a47811 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1195.g47811 ⟨a47810, a47786, trivial⟩

theorem a47812 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1195.g47812 ⟨a47811, trivial⟩

theorem a47813 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1195.g47813 ⟨a47812, trivial⟩

theorem a47814 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1195.g47814 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47815 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1195.g47815 ⟨trivial, trivial, a47814, trivial⟩

theorem a47816 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47816 ⟨trivial, a47815, trivial⟩

theorem a47817 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1195.g47817 ⟨trivial, a47816, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47818 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1195.g47818 ⟨a47817, trivial, trivial, trivial⟩

theorem a47819 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47819 ⟨trivial, a47818, trivial⟩

theorem a47820 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1195.g47820 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47821 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1195.g47821 ⟨trivial, trivial, a47820, trivial⟩

theorem a47822 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47822 ⟨trivial, a47821, trivial⟩

theorem a47823 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1195.g47823 ⟨trivial, a47822, trivial, trivial, trivial⟩

theorem a47824 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47824 ⟨trivial, a47823, trivial⟩

theorem a47825 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1195.g47825 ⟨trivial, a47824, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1195.g47826 ⟨a47825, a47819, trivial, trivial, trivial⟩

theorem a47827 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1195.g47827 ⟨a47826, trivial, trivial⟩

theorem a47828 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47828 ⟨trivial, a47827, trivial⟩

theorem a47829 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1195.g47829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47830 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1195.g47830 ⟨a47829, trivial, trivial⟩

theorem a47831 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1195.g47831 ⟨trivial, trivial, a47830, trivial⟩

theorem a47832 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1195.g47832 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47833 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1195.g47833 ⟨a47832, trivial, trivial, trivial⟩

theorem a47834 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47834 ⟨trivial, a47833, trivial⟩

theorem a47835 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1195.g47835 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47836 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1195.g47836 ⟨a47835, a47834, trivial, trivial⟩

theorem a47837 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1195.g47837 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47838 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1195.g47838 ⟨a47837, a47836, trivial⟩

theorem a47839 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1195.g47839 ⟨trivial, a47838, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
