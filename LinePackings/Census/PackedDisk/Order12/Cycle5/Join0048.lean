module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0192
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0193
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0194
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0195
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0047

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a7680 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7680 ⟨trivial, a7679, trivial⟩

theorem a7681 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0192.g7681 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7682 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0192.g7682 ⟨a7681, a7680, a7678, trivial⟩

theorem a7683 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7683 ⟨trivial, trivial, trivial, trivial⟩

theorem a7684 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0192.g7684 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7685 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7685 ⟨trivial, a7684, trivial⟩

theorem a7686 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7686 ⟨trivial, trivial, trivial, trivial⟩

theorem a7687 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0192.g7687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7686, trivial⟩

theorem a7688 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 4 Block0192.g7688 ⟨a7687, trivial, a7685, a7683, trivial⟩

theorem a7689 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7689 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7690 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0192.g7690 ⟨trivial, trivial, trivial, a7689, trivial⟩

theorem a7691 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7692 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7692 ⟨trivial, trivial, trivial, trivial⟩

theorem a7693 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0192.g7693 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7694 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0192.g7694 ⟨a7693, trivial, a7692, trivial⟩

theorem a7695 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7695 ⟨trivial, a7694, trivial⟩

theorem a7696 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7696 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7697 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0192.g7697 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a7696, trivial⟩

theorem a7698 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0192.g7698 ⟨a7697, a7695, a7691, a7690, trivial, trivial, trivial, a7688, trivial⟩

theorem a7699 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0192.g7699 ⟨a7698, a7682, trivial, trivial⟩

theorem a7700 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7700 ⟨trivial, a7699, trivial⟩

theorem a7701 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0192.g7701 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7702 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0192.g7702 ⟨trivial, trivial, trivial, a7701, trivial⟩

theorem a7703 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7703 ⟨trivial, trivial, trivial, trivial⟩

theorem a7704 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0192.g7704 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7705 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7705 ⟨trivial, a7704, trivial⟩

theorem a7706 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0192.g7706 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7707 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0192.g7707 ⟨a7706, a7705, a7703, trivial⟩

theorem a7708 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7708 ⟨trivial, a7707, trivial⟩

theorem a7709 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7709 ⟨trivial, trivial, trivial, trivial⟩

theorem a7710 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0192.g7710 ⟨a7709, trivial⟩

theorem a7711 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 127 Block0192.g7711 ⟨a7710, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7712 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0192.g7712 ⟨a7711, a7708, a7702, trivial, trivial⟩

theorem a7713 : GoodAt (mkPar 12 5) tab12 [3, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7713 ⟨trivial, trivial, trivial, trivial⟩

theorem a7714 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0192.g7714 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7715 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0192.g7715 ⟨trivial, trivial, a7714, trivial⟩

theorem a7716 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0192.g7716 ⟨trivial, trivial, a7715, trivial⟩

theorem a7717 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0192.g7717 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7718 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0192.g7718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7719 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0192.g7719 ⟨a7718, trivial, trivial, trivial, trivial⟩

theorem a7720 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7720 ⟨trivial, a7719, trivial⟩

theorem a7721 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 5, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0193.g7721 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7722 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0193.g7722 ⟨a7721, a7720, trivial, trivial, trivial, trivial⟩

theorem a7723 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7723 ⟨trivial, a7722, trivial⟩

theorem a7724 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0193.g7724 ⟨trivial, a7723, a7717, trivial⟩

theorem a7725 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7725 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7726 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7726 ⟨trivial, trivial, trivial, trivial⟩

theorem a7727 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7727 ⟨trivial, a7726, trivial⟩

theorem a7728 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0193.g7728 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7729 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0193.g7729 ⟨a7728, a7727, a7725, trivial, trivial⟩

theorem a7730 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7730 ⟨trivial, a7729, trivial⟩

theorem a7731 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7732 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0193.g7732 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7731, trivial⟩

theorem a7733 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0193.g7733 ⟨a7732, a7730, a7724, a7716, a7713, trivial, trivial, a7712, trivial⟩

theorem a7734 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0193.g7734 ⟨a7733, a7700, a7672, a7626, trivial, trivial, a7613, trivial⟩

theorem a7735 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0193.g7735 ⟨a7734, a7574, trivial, trivial⟩

theorem a7736 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0193.g7736 ⟨trivial, trivial, trivial⟩

theorem a7737 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0193.g7737 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7738 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0193.g7738 ⟨a7737, trivial, trivial, trivial, a7736, trivial⟩

theorem a7739 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0193.g7739 ⟨a7738, trivial, trivial, trivial⟩

theorem a7740 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0193.g7740 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7741 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0193.g7741 ⟨a7740, trivial, trivial, trivial, trivial⟩

theorem a7742 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0193.g7742 ⟨trivial, trivial, trivial⟩

theorem a7743 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0193.g7743 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7744 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0193.g7744 ⟨a7743, a7742, trivial, trivial, trivial, a7741, trivial⟩

theorem a7745 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0193.g7745 ⟨a7744, trivial, a7739, trivial⟩

theorem a7746 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0193.g7746 ⟨trivial, trivial, trivial⟩

theorem a7747 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0193.g7747 ⟨a7746, a7745, trivial⟩

theorem a7748 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7748 ⟨trivial, trivial, trivial, trivial⟩

theorem a7749 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0193.g7749 ⟨a7748, a7747, trivial⟩

theorem a7750 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0193.g7750 ⟨trivial, trivial, trivial⟩

theorem a7751 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7751 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7752 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7752 ⟨trivial, a7751, trivial⟩

theorem a7753 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0193.g7753 ⟨trivial, trivial, trivial, trivial, trivial, a7752, trivial⟩

theorem a7754 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0193.g7754 ⟨a7753, a7750, trivial, trivial⟩

theorem a7755 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7756 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7756 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7757 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7757 ⟨trivial, a7756, trivial⟩

theorem a7758 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0193.g7758 ⟨trivial, a7757, trivial, trivial, trivial, trivial, trivial, a7755, trivial⟩

theorem a7759 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0193.g7759 ⟨a7758, trivial, trivial, a7754, trivial⟩

theorem a7760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7761 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7761 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7762 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7762 ⟨trivial, a7761, trivial⟩

theorem a7763 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0194.g7763 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7764 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0194.g7764 ⟨a7763, a7762, trivial, a7760, trivial⟩

theorem a7765 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7765 ⟨trivial, a7764, trivial⟩

theorem a7766 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7766 ⟨trivial, a7765, trivial⟩

theorem a7767 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0194.g7767 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7768 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0194.g7768 ⟨a7767, trivial, trivial, trivial⟩

theorem a7769 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7769 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7770 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0194.g7770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7769, trivial⟩

theorem a7771 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0194.g7771 ⟨a7770, trivial, a7768, trivial⟩

theorem a7772 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7772 ⟨trivial, a7771, trivial⟩

theorem a7773 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7773 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7774 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0194.g7774 ⟨trivial, trivial, trivial, trivial, a7773, trivial⟩

theorem a7775 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0194.g7775 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7776 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7776 ⟨trivial, a7775, trivial⟩

theorem a7777 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7777 ⟨trivial, a7776, trivial⟩

theorem a7778 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7778 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7779 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7779 ⟨trivial, a7778, trivial⟩

theorem a7780 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0194.g7780 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7781 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 30 Block0194.g7781 ⟨a7780, a7779, a7777, trivial, trivial, trivial, trivial, a7774, trivial⟩

theorem a7782 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0194.g7782 ⟨a7781, a7772, a7766, trivial, trivial, trivial, a7759, trivial⟩

theorem a7783 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0194.g7783 ⟨a7782, a7749, trivial, trivial⟩

theorem a7784 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0194.g7784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7785 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0194.g7785 ⟨a7784, trivial, trivial, trivial⟩

theorem a7786 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7786 ⟨trivial, a7785, trivial⟩

theorem a7787 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0194.g7787 ⟨a7786, a7783, trivial⟩

theorem a7788 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0194.g7788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7789 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0194.g7789 ⟨a7788, trivial, trivial, trivial⟩

theorem a7790 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0194.g7790 ⟨trivial, trivial, trivial⟩

theorem a7791 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0194.g7791 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7792 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0194.g7792 ⟨a7791, a7790, trivial, trivial⟩

theorem a7793 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0194.g7793 ⟨a7792, trivial⟩

theorem a7794 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0194.g7794 ⟨trivial, a7793, a7789, trivial⟩

theorem a7795 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0194.g7795 ⟨a7794, a7787, trivial⟩

theorem a7796 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7796 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7797 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7797 ⟨trivial, a7796, trivial⟩

theorem a7798 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7799 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7799 ⟨trivial, a7798, trivial⟩

theorem a7800 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0195.g7800 ⟨trivial, a7799, trivial, trivial⟩

theorem a7801 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0195.g7801 ⟨trivial, trivial, trivial, a7800, trivial⟩

theorem a7802 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0195.g7802 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7803 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7803 ⟨trivial, a7802, trivial⟩

theorem a7804 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0195.g7804 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7805 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7805 ⟨trivial, trivial, trivial, trivial⟩

theorem a7806 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0195.g7806 ⟨trivial, trivial, trivial, a7805, trivial⟩

theorem a7807 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7807 ⟨trivial, a7806, trivial⟩

theorem a7808 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0195.g7808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7809 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0195.g7809 ⟨a7808, a7807, a7804, a7803, trivial, trivial, trivial, a7801, trivial⟩

theorem a7810 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0195.g7810 ⟨a7809, trivial, a7797, trivial, trivial⟩

theorem a7811 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0195.g7811 ⟨trivial, trivial, trivial⟩

theorem a7812 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7812 ⟨trivial, trivial, trivial, trivial⟩

theorem a7813 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0195.g7813 ⟨trivial, trivial, a7812, trivial⟩

theorem a7814 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0195.g7814 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7815 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0195.g7815 ⟨a7814, trivial, trivial, trivial⟩

theorem a7816 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0195.g7816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7817 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0195.g7817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7816, trivial⟩

theorem a7818 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0195.g7818 ⟨a7817, trivial, a7815, trivial⟩

theorem a7819 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7819 ⟨trivial, a7818, trivial⟩

theorem a7820 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0195.g7820 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7821 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7821 ⟨trivial, trivial, trivial, trivial⟩

theorem a7822 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0195.g7822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7823 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7823 ⟨trivial, a7822, trivial⟩

theorem a7824 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0195.g7824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7825 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0195.g7825 ⟨a7824, a7823, trivial, a7821, trivial, trivial, trivial, a7820, trivial⟩

theorem a7826 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0195.g7826 ⟨a7825, a7819, a7813, trivial, trivial⟩

theorem a7827 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7827 ⟨trivial, a7826, trivial⟩

theorem a7828 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7828 ⟨trivial, trivial, trivial, trivial⟩

theorem a7829 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0195.g7829 ⟨a7828, a7827, trivial⟩

theorem a7830 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0195.g7830 ⟨trivial, trivial, trivial⟩

theorem a7831 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0195.g7831 ⟨trivial, a7830, trivial, trivial, trivial⟩

theorem a7832 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0195.g7832 ⟨trivial, trivial, a7831, trivial⟩

theorem a7833 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7833 ⟨trivial, trivial, trivial, trivial⟩

theorem a7834 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0195.g7834 ⟨trivial, trivial, trivial, a7833, trivial⟩

theorem a7835 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7835 ⟨trivial, trivial, trivial, trivial⟩

theorem a7836 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7836 ⟨trivial, trivial, trivial, trivial⟩

theorem a7837 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7837 ⟨trivial, a7836, trivial⟩

theorem a7838 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0195.g7838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7839 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 2, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0195.g7839 ⟨a7838, a7837, trivial, a7835, trivial, trivial, trivial, a7834, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
