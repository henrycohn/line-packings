module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1292
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1293
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1294
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1295
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0322

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a51680 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51680 ⟨trivial, a51679, trivial⟩

theorem a51681 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51681 ⟨trivial, a51680, trivial⟩

theorem a51682 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1292.g51682 ⟨trivial, trivial, trivial, trivial⟩

theorem a51683 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1292.g51683 ⟨a51682, trivial⟩

theorem a51684 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1292.g51684 ⟨trivial, trivial, trivial, trivial⟩

theorem a51685 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1292.g51685 ⟨a51684, trivial⟩

theorem a51686 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51686 ⟨trivial, a51685, trivial⟩

theorem a51687 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1292.g51687 ⟨trivial, a51686, trivial, trivial⟩

theorem a51688 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1292.g51688 ⟨trivial, trivial, trivial, trivial⟩

theorem a51689 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51689 ⟨trivial, a51688, trivial⟩

theorem a51690 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1292.g51690 ⟨trivial, a51689, trivial, trivial, trivial⟩

theorem a51691 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1292.g51691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51692 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51692 ⟨trivial, a51691, trivial⟩

theorem a51693 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1292.g51693 ⟨trivial, a51692, a51690, trivial⟩

theorem a51694 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51694 ⟨trivial, a51693, trivial⟩

theorem a51695 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51695 ⟨trivial, a51694, trivial⟩

theorem a51696 : GoodAt (mkPar 12 5) tab12 [8, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1292.g51696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51697 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 175 Block1292.g51697 ⟨a51696, trivial, a51695, trivial, a51687, trivial, trivial, trivial, trivial, trivial⟩

theorem a51698 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1292.g51698 ⟨a51697, a51683, a51681, trivial, trivial, trivial, a51674, trivial⟩

theorem a51699 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1292.g51699 ⟨a51698, a51669, trivial, trivial, a51662, trivial⟩

theorem a51700 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1292.g51700 ⟨a51699, a51652, trivial⟩

theorem a51701 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1292.g51701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51702 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1292.g51702 ⟨a51701, trivial, trivial⟩

theorem a51703 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1292.g51703 ⟨a51702, trivial, trivial⟩

theorem a51704 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51704 ⟨trivial, a51703, trivial⟩

theorem a51705 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1292.g51705 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51706 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1292.g51706 ⟨a51705, a51704, trivial⟩

theorem a51707 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1292.g51707 ⟨trivial, a51706, trivial⟩

theorem a51708 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1292.g51708 ⟨a51707, a51700, trivial⟩

theorem a51709 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1292.g51709 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51710 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1292.g51710 ⟨trivial, trivial, a51709, trivial, trivial, trivial, trivial⟩

theorem a51711 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1292.g51711 ⟨a51710, trivial, trivial⟩

theorem a51712 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1292.g51712 ⟨a51711, trivial, trivial⟩

theorem a51713 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1292.g51713 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51714 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1292.g51714 ⟨a51713, trivial, trivial, trivial, trivial, trivial⟩

theorem a51715 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1292.g51715 ⟨a51714, a51712, trivial⟩

theorem a51716 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1292.g51716 ⟨trivial, trivial, trivial, trivial⟩

theorem a51717 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1292.g51717 ⟨a51716, trivial⟩

theorem a51718 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1292.g51718 ⟨trivial, a51717, trivial, trivial⟩

theorem a51719 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1292.g51719 ⟨trivial, trivial, a51718, trivial⟩

theorem a51720 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1293.g51720 ⟨trivial, trivial, a51719, trivial, trivial, trivial, trivial, trivial⟩

theorem a51721 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1293.g51721 ⟨a51720, trivial, trivial, trivial, trivial⟩

theorem a51722 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1293.g51722 ⟨a51721, trivial, trivial⟩

theorem a51723 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1293.g51723 ⟨trivial, trivial, trivial, trivial⟩

theorem a51724 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1293.g51724 ⟨trivial, trivial, trivial, trivial, a51723, trivial⟩

theorem a51725 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1293.g51725 ⟨a51724, a51722, trivial⟩

theorem a51726 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51726 ⟨trivial, a51725, trivial⟩

theorem a51727 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1293.g51727 ⟨trivial, trivial, trivial, trivial⟩

theorem a51728 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1293.g51728 ⟨trivial, trivial, trivial⟩

theorem a51729 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1293.g51729 ⟨trivial, trivial, a51728, trivial⟩

theorem a51730 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51730 ⟨trivial, a51729, trivial⟩

theorem a51731 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1293.g51731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51732 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51732 ⟨trivial, a51731, trivial⟩

theorem a51733 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1293.g51733 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51734 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 127 Block1293.g51734 ⟨a51733, a51732, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51735 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1293.g51735 ⟨a51734, a51730, trivial, trivial, trivial, trivial, a51727, trivial⟩

theorem a51736 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1293.g51736 ⟨a51735, a51726, a51715, trivial⟩

theorem a51737 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1293.g51737 ⟨trivial, trivial, trivial⟩

theorem a51738 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51738 ⟨trivial, a51737, trivial⟩

theorem a51739 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1293.g51739 ⟨trivial, a51738, trivial, trivial⟩

theorem a51740 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1293.g51740 ⟨a51739, trivial, trivial⟩

theorem a51741 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51741 ⟨trivial, a51740, trivial⟩

theorem a51742 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1293.g51742 ⟨trivial, trivial, trivial, trivial⟩

theorem a51743 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51743 ⟨trivial, a51742, trivial⟩

theorem a51744 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51744 ⟨trivial, a51743, trivial⟩

theorem a51745 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1293.g51745 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51746 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1293.g51746 ⟨a51745, a51744, trivial, trivial, trivial, trivial⟩

theorem a51747 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1293.g51747 ⟨a51746, a51741, trivial⟩

theorem a51748 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1293.g51748 ⟨trivial, trivial, trivial, trivial⟩

theorem a51749 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1293.g51749 ⟨a51748, trivial⟩

theorem a51750 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1293.g51750 ⟨trivial, a51749, trivial, trivial, trivial⟩

theorem a51751 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1293.g51751 ⟨a51750, trivial, trivial⟩

theorem a51752 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1293.g51752 ⟨a51751, trivial⟩

theorem a51753 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1293.g51753 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51754 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1293.g51754 ⟨a51753, trivial, trivial⟩

theorem a51755 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51755 ⟨trivial, a51754, trivial⟩

theorem a51756 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1293.g51756 ⟨trivial, trivial, trivial, trivial⟩

theorem a51757 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1293.g51757 ⟨trivial, a51756, trivial⟩

theorem a51758 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1293.g51758 ⟨trivial, a51757, trivial, trivial, trivial, trivial, trivial⟩

theorem a51759 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1293.g51759 ⟨a51758, a51755, trivial, trivial⟩

theorem a51760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1294.g51760 ⟨a51759, a51752, trivial⟩

theorem a51761 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51761 ⟨trivial, a51760, trivial⟩

theorem a51762 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1294.g51762 ⟨trivial, trivial, trivial⟩

theorem a51763 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51763 ⟨trivial, a51762, trivial⟩

theorem a51764 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1294.g51764 ⟨trivial, a51763, trivial, trivial⟩

theorem a51765 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51765 ⟨trivial, a51764, trivial⟩

theorem a51766 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51766 ⟨trivial, a51765, trivial⟩

theorem a51767 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1294.g51767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51768 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1294.g51768 ⟨a51767, a51766, trivial, trivial, trivial, trivial⟩

theorem a51769 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1294.g51769 ⟨a51768, a51761, trivial⟩

theorem a51770 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51770 ⟨trivial, a51769, trivial⟩

theorem a51771 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1294.g51771 ⟨trivial, a51770, a51747, trivial⟩

theorem a51772 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1294.g51772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51773 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1294.g51773 ⟨trivial, trivial, a51772, trivial⟩

theorem a51774 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1294.g51774 ⟨a51773, trivial⟩

theorem a51775 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1294.g51775 ⟨trivial, a51774, trivial, trivial, trivial⟩

theorem a51776 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1294.g51776 ⟨a51775, trivial, trivial⟩

theorem a51777 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1294.g51777 ⟨a51776, trivial⟩

theorem a51778 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1294.g51778 ⟨trivial, trivial, trivial, trivial⟩

theorem a51779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1294.g51779 ⟨trivial, trivial, trivial, trivial⟩

theorem a51780 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51780 ⟨trivial, a51779, trivial⟩

theorem a51781 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1294.g51781 ⟨trivial, a51780, trivial, trivial⟩

theorem a51782 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51782 ⟨trivial, a51781, trivial⟩

theorem a51783 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1294.g51783 ⟨trivial, a51782, a51778, trivial, trivial, trivial, trivial⟩

theorem a51784 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1294.g51784 ⟨a51783, trivial, trivial⟩

theorem a51785 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1294.g51785 ⟨a51784, a51777, trivial⟩

theorem a51786 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1294.g51786 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51787 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1294.g51787 ⟨a51786, a51785, trivial⟩

theorem a51788 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1294.g51788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1294.g51789 ⟨a51788, trivial, trivial, trivial⟩

theorem a51790 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1294.g51790 ⟨a51789, trivial, trivial⟩

theorem a51791 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1294.g51791 ⟨trivial, trivial, trivial, trivial⟩

theorem a51792 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1294.g51792 ⟨a51791, trivial⟩

theorem a51793 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51793 ⟨trivial, a51792, trivial⟩

theorem a51794 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1294.g51794 ⟨trivial, a51793, trivial⟩

theorem a51795 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1294.g51795 ⟨trivial, trivial, a51794, trivial, trivial, trivial, trivial, trivial⟩

theorem a51796 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1294.g51796 ⟨a51795, trivial, trivial, trivial, trivial⟩

theorem a51797 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1294.g51797 ⟨a51796, a51790, trivial⟩

theorem a51798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1294.g51798 ⟨trivial, trivial, trivial, trivial⟩

theorem a51799 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1294.g51799 ⟨trivial, trivial, trivial, trivial, a51798, trivial⟩

theorem a51800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1295.g51800 ⟨a51799, a51797, trivial⟩

theorem a51801 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51801 ⟨trivial, a51800, trivial⟩

theorem a51802 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1295.g51802 ⟨trivial, trivial, trivial, trivial⟩

theorem a51803 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1295.g51803 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51804 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1295.g51804 ⟨a51803, trivial, trivial⟩

theorem a51805 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1295.g51805 ⟨trivial, trivial, a51804, trivial⟩

theorem a51806 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51806 ⟨trivial, a51805, trivial⟩

theorem a51807 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1295.g51807 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51808 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51808 ⟨trivial, a51807, trivial⟩

theorem a51809 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1295.g51809 ⟨trivial, a51808, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51810 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1295.g51810 ⟨a51809, a51806, trivial, trivial, trivial, a51802, trivial⟩

theorem a51811 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1295.g51811 ⟨a51810, a51801, a51787, trivial⟩

theorem a51812 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51812 ⟨trivial, a51811, trivial⟩

theorem a51813 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1295.g51813 ⟨trivial, trivial, trivial⟩

theorem a51814 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1295.g51814 ⟨trivial, a51813, trivial, trivial⟩

theorem a51815 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1295.g51815 ⟨trivial, trivial, trivial⟩

theorem a51816 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1295.g51816 ⟨trivial, trivial, a51815, trivial⟩

theorem a51817 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51817 ⟨trivial, a51816, trivial⟩

theorem a51818 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1295.g51818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a51819 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51819 ⟨trivial, a51818, trivial⟩

theorem a51820 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1295.g51820 ⟨trivial, a51819, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51821 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1295.g51821 ⟨a51820, a51817, trivial, a51814, trivial⟩

theorem a51822 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1295.g51822 ⟨trivial, trivial, trivial, trivial⟩

theorem a51823 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1295.g51823 ⟨trivial, trivial, a51822, trivial, trivial⟩

theorem a51824 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1295.g51824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51825 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1295.g51825 ⟨a51824, trivial, trivial, trivial⟩

theorem a51826 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1295.g51826 ⟨trivial, trivial, trivial⟩

theorem a51827 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51827 ⟨trivial, a51826, trivial⟩

theorem a51828 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1295.g51828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a51829 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1295.g51829 ⟨a51828, trivial, trivial⟩

theorem a51830 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51830 ⟨trivial, a51829, trivial⟩

theorem a51831 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51831 ⟨trivial, a51830, trivial⟩

theorem a51832 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1295.g51832 ⟨trivial, trivial, trivial, trivial⟩

theorem a51833 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51833 ⟨trivial, a51832, trivial⟩

theorem a51834 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1295.g51834 ⟨trivial, a51833, trivial, trivial, trivial, trivial, trivial⟩

theorem a51835 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1295.g51835 ⟨a51834, a51831, a51827, trivial⟩

theorem a51836 : GoodAt (mkPar 12 5) tab12 [1, 6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1295.g51836 ⟨trivial, a51835, trivial⟩

theorem a51837 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1295.g51837 ⟨trivial, a51836, a51825, trivial⟩

theorem a51838 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1295.g51838 ⟨trivial, trivial, trivial, trivial⟩

theorem a51839 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 2, 0, 2, 0, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1295.g51839 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
