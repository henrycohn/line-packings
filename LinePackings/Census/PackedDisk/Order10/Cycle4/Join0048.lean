module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0192
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0193
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0194
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0195
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0047

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a7680 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0192.g7680 ⟨trivial, a7679, trivial⟩

theorem a7681 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0192.g7681 ⟨trivial, a7680, trivial, trivial, trivial, trivial, a7678, trivial⟩

theorem a7682 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0192.g7682 ⟨a7681, a7676, trivial, trivial, trivial, a7673, trivial⟩

theorem a7683 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0192.g7683 ⟨a7682, a7664, a7659, trivial⟩

theorem a7684 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0192.g7684 ⟨trivial, trivial, trivial, trivial⟩

theorem a7685 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0192.g7685 ⟨trivial, a7684, trivial⟩

theorem a7686 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0192.g7686 ⟨a7685, a7683, trivial⟩

theorem a7687 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0192.g7687 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7688 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0192.g7688 ⟨a7687, trivial, trivial, trivial⟩

theorem a7689 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0192.g7689 ⟨a7688, trivial⟩

theorem a7690 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0192.g7690 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7691 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0192.g7691 ⟨a7690, trivial, trivial⟩

theorem a7692 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0192.g7692 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7693 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0192.g7693 ⟨a7692, trivial⟩

theorem a7694 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0192.g7694 ⟨trivial, trivial, trivial, trivial, trivial, a7693, trivial⟩

theorem a7695 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0192.g7695 ⟨a7694, a7691, a7689, trivial⟩

theorem a7696 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0192.g7696 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7697 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0192.g7697 ⟨a7696, trivial, trivial, trivial, trivial⟩

theorem a7698 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0192.g7698 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7699 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0192.g7699 ⟨a7698, a7697, trivial⟩

theorem a7700 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0192.g7700 ⟨trivial, trivial, trivial, trivial⟩

theorem a7701 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0192.g7701 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7702 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0192.g7702 ⟨trivial, a7701, trivial⟩

theorem a7703 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0192.g7703 ⟨trivial, a7702, trivial⟩

theorem a7704 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0192.g7704 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7705 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0192.g7705 ⟨trivial, trivial, a7704, trivial⟩

theorem a7706 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0192.g7706 ⟨trivial, trivial, trivial, trivial⟩

theorem a7707 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0192.g7707 ⟨trivial, a7706, trivial⟩

theorem a7708 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0192.g7708 ⟨trivial, a7707, trivial, trivial, trivial, trivial, a7705, trivial⟩

theorem a7709 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0192.g7709 ⟨a7708, a7703, a7700, a7699, trivial⟩

theorem a7710 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0192.g7710 ⟨trivial, a7709, trivial⟩

theorem a7711 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0192.g7711 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7712 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0192.g7712 ⟨trivial, trivial, trivial, trivial⟩

theorem a7713 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0192.g7713 ⟨trivial, trivial, trivial, trivial⟩

theorem a7714 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0192.g7714 ⟨trivial, a7713, trivial⟩

theorem a7715 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0192.g7715 ⟨trivial, a7714, trivial, trivial, a7712, trivial⟩

theorem a7716 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0192.g7716 ⟨trivial, a7715, trivial⟩

theorem a7717 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0192.g7717 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7718 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0192.g7718 ⟨a7717, a7716, trivial, trivial, trivial, a7711, trivial⟩

theorem a7719 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0192.g7719 ⟨a7718, a7710, trivial, trivial, trivial, a7695, trivial⟩

theorem a7720 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0193.g7720 ⟨a7719, a7686, trivial, trivial⟩

theorem a7721 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0193.g7721 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7722 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0193.g7722 ⟨a7721, trivial, trivial, trivial⟩

theorem a7723 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7723 ⟨trivial, a7722, trivial⟩

theorem a7724 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0193.g7724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7725 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0193.g7725 ⟨a7724, a7723, trivial, trivial, trivial⟩

theorem a7726 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0193.g7726 ⟨trivial, trivial, trivial⟩

theorem a7727 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0193.g7727 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7728 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0193.g7728 ⟨a7727, trivial, trivial, a7726, trivial⟩

theorem a7729 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7729 ⟨trivial, a7728, trivial⟩

theorem a7730 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0193.g7730 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7731 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7731 ⟨trivial, a7730, trivial⟩

theorem a7732 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0193.g7732 ⟨trivial, a7731, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7733 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0193.g7733 ⟨a7732, a7729, trivial, trivial, trivial⟩

theorem a7734 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7734 ⟨trivial, a7733, trivial⟩

theorem a7735 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0193.g7735 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7736 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7736 ⟨trivial, a7735, trivial⟩

theorem a7737 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0193.g7737 ⟨trivial, a7736, trivial, trivial, trivial, trivial⟩

theorem a7738 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7738 ⟨trivial, a7737, trivial⟩

theorem a7739 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0193.g7739 ⟨trivial, a7738, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7740 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0193.g7740 ⟨a7739, a7734, trivial, trivial, a7725, trivial⟩

theorem a7741 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0193.g7741 ⟨a7740, a7720, trivial⟩

theorem a7742 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0193.g7742 ⟨trivial, trivial, trivial, trivial⟩

theorem a7743 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7743 ⟨trivial, a7742, trivial⟩

theorem a7744 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0193.g7744 ⟨trivial, a7743, trivial, trivial⟩

theorem a7745 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7745 ⟨trivial, a7744, trivial⟩

theorem a7746 : GoodAt (mkPar 10 4) tab10 [1, 3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7746 ⟨trivial, a7745, trivial⟩

theorem a7747 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0193.g7747 ⟨a7746, a7741, trivial⟩

theorem a7748 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0193.g7748 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7749 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0193.g7749 ⟨a7748, trivial, trivial, trivial, trivial⟩

theorem a7750 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0193.g7750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7751 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0193.g7751 ⟨a7750, a7749, trivial⟩

theorem a7752 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0193.g7752 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7753 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0193.g7753 ⟨a7752, trivial, trivial⟩

theorem a7754 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0193.g7754 ⟨trivial, trivial, trivial, trivial⟩

theorem a7755 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0193.g7755 ⟨trivial, trivial, trivial, trivial, trivial, a7754, trivial⟩

theorem a7756 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0193.g7756 ⟨a7755, a7753, a7751, trivial⟩

theorem a7757 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0193.g7757 ⟨trivial, a7756, trivial⟩

theorem a7758 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0193.g7758 ⟨trivial, trivial, trivial, trivial⟩

theorem a7759 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0193.g7759 ⟨trivial, trivial, trivial⟩

theorem a7760 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0194.g7760 ⟨trivial, trivial, trivial, a7759, trivial⟩

theorem a7761 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7761 ⟨trivial, a7760, trivial⟩

theorem a7762 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0194.g7762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7763 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0194.g7763 ⟨a7762, a7761, trivial, trivial, trivial, trivial, a7758, trivial⟩

theorem a7764 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0194.g7764 ⟨a7763, a7757, trivial, trivial⟩

theorem a7765 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0194.g7765 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7766 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0194.g7766 ⟨a7765, trivial, trivial, trivial, trivial⟩

theorem a7767 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7767 ⟨trivial, a7766, trivial⟩

theorem a7768 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0194.g7768 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7769 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0194.g7769 ⟨a7768, trivial, a7767, trivial⟩

theorem a7770 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7770 ⟨trivial, a7769, trivial⟩

theorem a7771 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0194.g7771 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7772 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7772 ⟨trivial, a7771, trivial⟩

theorem a7773 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0194.g7773 ⟨trivial, a7772, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7774 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0194.g7774 ⟨a7773, a7770, trivial, trivial⟩

theorem a7775 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7775 ⟨trivial, a7774, trivial⟩

theorem a7776 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0194.g7776 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7777 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0194.g7777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7778 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7778 ⟨trivial, a7777, trivial⟩

theorem a7779 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0194.g7779 ⟨trivial, a7778, trivial, trivial, trivial, trivial, a7776, trivial⟩

theorem a7780 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0194.g7780 ⟨a7779, a7775, trivial, a7764, trivial⟩

theorem a7781 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0194.g7781 ⟨trivial, trivial, trivial⟩

theorem a7782 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0194.g7782 ⟨trivial, trivial, trivial, trivial⟩

theorem a7783 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7783 ⟨trivial, a7782, trivial⟩

theorem a7784 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0194.g7784 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7785 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0194.g7785 ⟨a7784, a7783, trivial, trivial, trivial⟩

theorem a7786 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0194.g7786 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7787 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7787 ⟨trivial, a7786, trivial⟩

theorem a7788 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0194.g7788 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7789 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0194.g7789 ⟨a7788, a7787, a7785, trivial⟩

theorem a7790 : GoodAt (mkPar 10 4) tab10 [1, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0194.g7790 ⟨trivial, a7789, trivial⟩

theorem a7791 : GoodAt (mkPar 10 4) tab10 [2, 3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0194.g7791 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7792 : GoodAt (mkPar 10 4) tab10 [3, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0194.g7792 ⟨a7791, a7790, a7781, trivial⟩

theorem a7793 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0194.g7793 ⟨trivial, trivial, trivial, trivial⟩

theorem a7794 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0194.g7794 ⟨trivial, trivial, a7793, trivial⟩

theorem a7795 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0194.g7795 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7796 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0194.g7796 ⟨a7795, trivial, trivial, trivial, trivial⟩

theorem a7797 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0194.g7797 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7798 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0194.g7798 ⟨a7797, a7796, trivial⟩

theorem a7799 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0194.g7799 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7800 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0195.g7800 ⟨a7799, trivial, trivial, trivial⟩

theorem a7801 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0195.g7801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7802 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0195.g7802 ⟨trivial, trivial, a7801, trivial⟩

theorem a7803 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0195.g7803 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7804 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 62 Block0195.g7804 ⟨a7803, trivial, trivial, trivial, trivial, trivial, a7802, trivial⟩

theorem a7805 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0195.g7805 ⟨a7804, a7800, a7798, trivial⟩

theorem a7806 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7806 ⟨trivial, a7805, trivial⟩

theorem a7807 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0195.g7807 ⟨trivial, trivial, trivial, trivial⟩

theorem a7808 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0195.g7808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7809 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7809 ⟨trivial, a7808, trivial⟩

theorem a7810 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0195.g7810 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7811 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0195.g7811 ⟨a7810, a7809, trivial, trivial, trivial, trivial, a7807, trivial⟩

theorem a7812 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0195.g7812 ⟨a7811, a7806, a7794, trivial, trivial⟩

theorem a7813 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0195.g7813 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7814 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0195.g7814 ⟨a7813, trivial, trivial, trivial⟩

theorem a7815 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7815 ⟨trivial, a7814, trivial⟩

theorem a7816 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7816 ⟨trivial, a7815, trivial⟩

theorem a7817 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0195.g7817 ⟨trivial, trivial, trivial⟩

theorem a7818 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0195.g7818 ⟨trivial, trivial, trivial, trivial⟩

theorem a7819 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0195.g7819 ⟨trivial, trivial, trivial, trivial, trivial, a7818, trivial⟩

theorem a7820 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0195.g7820 ⟨a7819, trivial, a7817, trivial⟩

theorem a7821 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7821 ⟨trivial, a7820, trivial⟩

theorem a7822 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0195.g7822 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7823 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7823 ⟨trivial, a7822, trivial⟩

theorem a7824 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7824 ⟨trivial, a7823, trivial⟩

theorem a7825 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0195.g7825 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7826 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7826 ⟨trivial, a7825, trivial⟩

theorem a7827 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block0195.g7827 ⟨trivial, a7826, a7824, trivial, trivial, trivial, trivial, trivial⟩

theorem a7828 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0195.g7828 ⟨a7827, a7821, a7816, trivial, trivial⟩

theorem a7829 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7829 ⟨trivial, a7828, trivial⟩

theorem a7830 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0195.g7830 ⟨trivial, trivial, trivial, trivial⟩

theorem a7831 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7831 ⟨trivial, a7830, trivial⟩

theorem a7832 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0195.g7832 ⟨trivial, a7831, trivial, trivial, trivial, trivial⟩

theorem a7833 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0195.g7833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7834 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7834 ⟨trivial, a7833, trivial⟩

theorem a7835 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0195.g7835 ⟨trivial, a7834, trivial, trivial, trivial, trivial⟩

theorem a7836 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0195.g7836 ⟨trivial, a7835, trivial⟩

theorem a7837 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0195.g7837 ⟨trivial, a7836, trivial, trivial, trivial, a7832, trivial⟩

theorem a7838 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0195.g7838 ⟨a7837, a7829, a7812, trivial⟩

theorem a7839 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 4, 1, 0, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0195.g7839 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
