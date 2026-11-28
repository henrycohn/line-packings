module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1092
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1093
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1094
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1095
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0272

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a43680 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43680 ⟨trivial, a43679, trivial⟩

theorem a43681 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1092.g43681 ⟨trivial, a43680, trivial, trivial⟩

theorem a43682 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1092.g43682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43683 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1092.g43683 ⟨a43682, trivial, trivial⟩

theorem a43684 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43684 ⟨trivial, a43683, trivial⟩

theorem a43685 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43685 ⟨trivial, a43684, trivial⟩

theorem a43686 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43686 ⟨trivial, a43685, trivial⟩

theorem a43687 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1092.g43687 ⟨trivial, trivial, trivial, trivial⟩

theorem a43688 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43688 ⟨trivial, a43687, trivial⟩

theorem a43689 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1092.g43689 ⟨trivial, a43688, trivial, trivial⟩

theorem a43690 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block1092.g43690 ⟨trivial, trivial, a43689, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43691 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1092.g43691 ⟨a43690, a43686, a43681, trivial, trivial, a43678, trivial⟩

theorem a43692 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1092.g43692 ⟨a43691, trivial, trivial⟩

theorem a43693 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43693 ⟨trivial, a43692, trivial⟩

theorem a43694 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1092.g43694 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43695 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1092.g43695 ⟨a43694, trivial, trivial⟩

theorem a43696 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1092.g43696 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43697 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1092.g43697 ⟨a43696, trivial, trivial⟩

theorem a43698 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43698 ⟨trivial, a43697, trivial⟩

theorem a43699 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43699 ⟨trivial, a43698, trivial⟩

theorem a43700 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43700 ⟨trivial, a43699, trivial⟩

theorem a43701 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1092.g43701 ⟨trivial, a43700, trivial, trivial⟩

theorem a43702 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43702 ⟨trivial, a43701, trivial⟩

theorem a43703 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1092.g43703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43704 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1092.g43704 ⟨a43703, a43702, trivial, trivial, trivial, trivial, a43695, trivial⟩

theorem a43705 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1092.g43705 ⟨a43704, a43693, a43674, a43673, trivial⟩

theorem a43706 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1092.g43706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43707 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1092.g43707 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43708 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1092.g43708 ⟨a43707, trivial, trivial, trivial⟩

theorem a43709 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1092.g43709 ⟨trivial, trivial, a43708, trivial⟩

theorem a43710 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1092.g43710 ⟨trivial, trivial, trivial⟩

theorem a43711 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43711 ⟨trivial, a43710, trivial⟩

theorem a43712 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1092.g43712 ⟨trivial, trivial, trivial⟩

theorem a43713 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43713 ⟨trivial, a43712, trivial⟩

theorem a43714 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1092.g43714 ⟨trivial, a43713, trivial, trivial⟩

theorem a43715 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1092.g43715 ⟨trivial, trivial, trivial⟩

theorem a43716 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43716 ⟨trivial, a43715, trivial⟩

theorem a43717 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43717 ⟨trivial, a43716, trivial⟩

theorem a43718 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1092.g43718 ⟨trivial, trivial, trivial, trivial⟩

theorem a43719 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1092.g43719 ⟨trivial, a43718, trivial⟩

theorem a43720 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1093.g43720 ⟨trivial, a43719, trivial, trivial⟩

theorem a43721 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1093.g43721 ⟨trivial, trivial, a43720, trivial, trivial, trivial, trivial, trivial⟩

theorem a43722 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1093.g43722 ⟨a43721, a43717, a43714, trivial, trivial, a43711, trivial⟩

theorem a43723 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1093.g43723 ⟨a43722, trivial, trivial⟩

theorem a43724 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1093.g43724 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43725 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1093.g43725 ⟨a43724, trivial, trivial⟩

theorem a43726 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1093.g43726 ⟨trivial, a43725, trivial⟩

theorem a43727 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1093.g43727 ⟨trivial, a43726, trivial, trivial⟩

theorem a43728 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1093.g43728 ⟨trivial, trivial, trivial⟩

theorem a43729 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1093.g43729 ⟨trivial, a43728, trivial, trivial⟩

theorem a43730 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1093.g43730 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43731 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 23 Block1093.g43731 ⟨a43730, trivial, a43729, trivial, trivial, trivial, trivial⟩

theorem a43732 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1093.g43732 ⟨a43731, trivial, trivial⟩

theorem a43733 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1093.g43733 ⟨trivial, a43732, trivial⟩

theorem a43734 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1093.g43734 ⟨trivial, trivial, trivial, trivial⟩

theorem a43735 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1093.g43735 ⟨trivial, trivial, trivial, trivial⟩

theorem a43736 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1093.g43736 ⟨trivial, a43735, trivial⟩

theorem a43737 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1093.g43737 ⟨trivial, a43736, trivial, trivial⟩

theorem a43738 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1093.g43738 ⟨trivial, trivial, trivial⟩

theorem a43739 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1093.g43739 ⟨trivial, a43738, trivial, trivial⟩

theorem a43740 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1093.g43740 ⟨trivial, a43739, trivial⟩

theorem a43741 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1093.g43741 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43742 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1093.g43742 ⟨a43741, a43740, a43737, trivial, trivial, trivial, a43734, trivial⟩

theorem a43743 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1093.g43743 ⟨a43742, a43733, a43727, a43723, trivial⟩

theorem a43744 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1093.g43744 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43745 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1093.g43745 ⟨trivial, a43744, trivial⟩

theorem a43746 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1093.g43746 ⟨a43745, a43743, trivial⟩

theorem a43747 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1093.g43747 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43748 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1093.g43748 ⟨a43747, trivial, trivial⟩

theorem a43749 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1093.g43749 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43750 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1093.g43750 ⟨a43749, trivial, trivial⟩

theorem a43751 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1093.g43751 ⟨trivial, a43750, trivial⟩

theorem a43752 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1093.g43752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43753 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1093.g43753 ⟨a43752, a43751, trivial, trivial, a43748, trivial⟩

theorem a43754 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1093.g43754 ⟨trivial, trivial, trivial, trivial⟩

theorem a43755 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1093.g43755 ⟨trivial, trivial, trivial, a43754, trivial⟩

theorem a43756 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1093.g43756 ⟨trivial, trivial, a43755, trivial⟩

theorem a43757 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1093.g43757 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43758 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1093.g43758 ⟨trivial, a43757, trivial⟩

theorem a43759 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1093.g43759 ⟨trivial, a43758, trivial⟩

theorem a43760 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1094.g43760 ⟨trivial, a43759, trivial⟩

theorem a43761 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1094.g43761 ⟨trivial, a43760, trivial⟩

theorem a43762 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1094.g43762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43763 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1094.g43763 ⟨a43762, a43761, trivial, trivial⟩

theorem a43764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1094.g43764 ⟨trivial, trivial, trivial⟩

theorem a43765 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1094.g43765 ⟨trivial, a43764, trivial⟩

theorem a43766 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1094.g43766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43767 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1094.g43767 ⟨a43766, a43765, trivial, trivial⟩

theorem a43768 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1094.g43768 ⟨trivial, a43767, trivial⟩

theorem a43769 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1094.g43769 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43770 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1094.g43770 ⟨a43769, a43768, trivial, trivial, a43763, trivial⟩

theorem a43771 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1094.g43771 ⟨trivial, a43770, trivial⟩

theorem a43772 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1094.g43772 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43773 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1094.g43773 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43774 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1094.g43774 ⟨trivial, trivial, trivial, trivial, trivial, a43773, trivial⟩

theorem a43775 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1094.g43775 ⟨trivial, a43774, trivial⟩

theorem a43776 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 766 Block1094.g43776 ⟨trivial, a43775, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a43772, trivial⟩

theorem a43777 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1094.g43777 ⟨a43776, a43771, a43756, trivial, trivial, trivial, trivial, a43753, trivial⟩

theorem a43778 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1094.g43778 ⟨a43777, a43746, a43709, a43706, a43705, trivial⟩

theorem a43779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1094.g43779 ⟨trivial, trivial, trivial, trivial⟩

theorem a43780 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1094.g43780 ⟨trivial, a43779, trivial⟩

theorem a43781 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1094.g43781 ⟨trivial, a43780, trivial, trivial⟩

theorem a43782 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1094.g43782 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43783 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1094.g43783 ⟨a43782, a43781, trivial⟩

theorem a43784 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1094.g43784 ⟨a43783, trivial⟩

theorem a43785 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1094.g43785 ⟨a43784, trivial, trivial⟩

theorem a43786 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1094.g43786 ⟨trivial, trivial, trivial⟩

theorem a43787 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1094.g43787 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43788 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1094.g43788 ⟨a43787, a43786, trivial, trivial⟩

theorem a43789 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1094.g43789 ⟨trivial, a43788, trivial⟩

theorem a43790 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1094.g43790 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43791 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1094.g43791 ⟨a43790, a43789, trivial, trivial⟩

theorem a43792 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1094.g43792 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43793 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1094.g43793 ⟨a43792, a43791, trivial⟩

theorem a43794 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1094.g43794 ⟨a43793, trivial⟩

theorem a43795 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1094.g43795 ⟨trivial, a43794, trivial, trivial⟩

theorem a43796 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1094.g43796 ⟨a43795, a43785, trivial⟩

theorem a43797 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1094.g43797 ⟨trivial, trivial, trivial, trivial⟩

theorem a43798 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1094.g43798 ⟨a43797, trivial⟩

theorem a43799 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1094.g43799 ⟨a43798, trivial⟩

theorem a43800 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1095.g43800 ⟨trivial, trivial, trivial, trivial⟩

theorem a43801 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1095.g43801 ⟨a43800, a43799, trivial⟩

theorem a43802 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1095.g43802 ⟨trivial, trivial, trivial, trivial⟩

theorem a43803 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1095.g43803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43804 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1095.g43804 ⟨a43803, trivial, trivial, trivial⟩

theorem a43805 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43805 ⟨trivial, a43804, trivial⟩

theorem a43806 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1095.g43806 ⟨trivial, trivial, trivial, trivial⟩

theorem a43807 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1095.g43807 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43808 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43808 ⟨trivial, a43807, trivial⟩

theorem a43809 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43809 ⟨trivial, a43808, trivial⟩

theorem a43810 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1095.g43810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43811 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1095.g43811 ⟨a43810, a43809, trivial, trivial, trivial, a43806, trivial⟩

theorem a43812 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1095.g43812 ⟨a43811, a43805, trivial⟩

theorem a43813 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43813 ⟨trivial, a43812, trivial⟩

theorem a43814 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1095.g43814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43815 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1095.g43815 ⟨trivial, trivial, trivial, trivial⟩

theorem a43816 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43816 ⟨trivial, a43815, trivial⟩

theorem a43817 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 43 Block1095.g43817 ⟨trivial, a43816, trivial, a43814, trivial, trivial, trivial⟩

theorem a43818 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1095.g43818 ⟨a43817, a43813, a43802, trivial, trivial⟩

theorem a43819 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1095.g43819 ⟨a43818, trivial, trivial⟩

theorem a43820 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1095.g43820 ⟨trivial, trivial, trivial, trivial⟩

theorem a43821 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43821 ⟨trivial, a43820, trivial⟩

theorem a43822 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1095.g43822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43823 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1095.g43823 ⟨a43822, trivial, a43821, trivial⟩

theorem a43824 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1095.g43824 ⟨trivial, trivial, trivial⟩

theorem a43825 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1095.g43825 ⟨trivial, trivial, trivial, trivial⟩

theorem a43826 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43826 ⟨trivial, a43825, trivial⟩

theorem a43827 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43827 ⟨trivial, a43826, trivial⟩

theorem a43828 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1095.g43828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43829 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1095.g43829 ⟨a43828, a43827, a43824, trivial⟩

theorem a43830 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43830 ⟨trivial, a43829, trivial⟩

theorem a43831 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43831 ⟨trivial, a43830, trivial⟩

theorem a43832 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1095.g43832 ⟨trivial, trivial, trivial, trivial⟩

theorem a43833 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43833 ⟨trivial, a43832, trivial⟩

theorem a43834 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1095.g43834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43835 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1095.g43835 ⟨a43834, a43833, trivial⟩

theorem a43836 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43836 ⟨trivial, a43835, trivial⟩

theorem a43837 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1095.g43837 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43838 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43838 ⟨trivial, a43837, trivial⟩

theorem a43839 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1095.g43839 ⟨trivial, a43838, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
