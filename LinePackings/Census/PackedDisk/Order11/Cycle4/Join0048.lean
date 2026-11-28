module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0192
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0193
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0194
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0195
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0047

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a7680 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0192.g7680 ⟨trivial, trivial, a7679, trivial⟩

theorem a7681 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0192.g7681 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7682 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0192.g7682 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7683 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0192.g7683 ⟨a7682, trivial, a7681, trivial⟩

theorem a7684 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7684 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7685 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7685 ⟨trivial, a7684, trivial⟩

theorem a7686 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0192.g7686 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7687 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0192.g7687 ⟨a7686, a7685, trivial, trivial, trivial, trivial⟩

theorem a7688 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0192.g7688 ⟨a7687, a7683, a7680, trivial⟩

theorem a7689 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0192.g7689 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7690 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0192.g7690 ⟨trivial, trivial, a7689, trivial⟩

theorem a7691 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7691 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7692 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0192.g7692 ⟨trivial, a7691, a7690, trivial⟩

theorem a7693 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7693 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7694 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7694 ⟨trivial, a7693, trivial⟩

theorem a7695 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0192.g7695 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7696 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0192.g7696 ⟨a7695, a7694, trivial, trivial, trivial, a7692, trivial⟩

theorem a7697 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0192.g7697 ⟨a7696, a7688, trivial⟩

theorem a7698 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7698 ⟨trivial, a7697, trivial⟩

theorem a7699 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7699 ⟨trivial, trivial, trivial, trivial⟩

theorem a7700 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0192.g7700 ⟨trivial, trivial, a7699, trivial⟩

theorem a7701 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7701 ⟨trivial, trivial, trivial, trivial⟩

theorem a7702 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7702 ⟨trivial, a7701, trivial⟩

theorem a7703 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0192.g7703 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7704 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0192.g7704 ⟨a7703, a7702, a7700, trivial⟩

theorem a7705 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7705 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7706 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7706 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7707 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0192.g7707 ⟨trivial, trivial, a7706, trivial⟩

theorem a7708 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0192.g7708 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7709 : GoodAt (mkPar 11 4) tab11 [2, 3, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7709 ⟨trivial, a7708, trivial⟩

theorem a7710 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0192.g7710 ⟨trivial, a7709, a7707, trivial, trivial⟩

theorem a7711 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7711 ⟨trivial, trivial, trivial, trivial⟩

theorem a7712 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7712 ⟨trivial, trivial, trivial, trivial⟩

theorem a7713 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0192.g7713 ⟨trivial, trivial, trivial, trivial⟩

theorem a7714 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7714 ⟨trivial, a7713, trivial⟩

theorem a7715 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0192.g7715 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7716 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0192.g7716 ⟨a7715, a7714, a7712, trivial⟩

theorem a7717 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0192.g7717 ⟨trivial, a7716, trivial⟩

theorem a7718 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0192.g7718 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7719 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0192.g7719 ⟨a7718, a7717, a7711, a7710, a7705, trivial, a7704, trivial⟩

theorem a7720 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 1 Block0193.g7720 ⟨a7719, a7698, a7677, a7674, a7664, trivial, trivial⟩

theorem a7721 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0193.g7721 ⟨a7720, a7661, trivial, trivial⟩

theorem a7722 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7722 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7723 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0193.g7723 ⟨a7722, trivial, trivial, trivial⟩

theorem a7724 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0193.g7724 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7725 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0193.g7725 ⟨a7724, trivial, trivial, trivial, trivial⟩

theorem a7726 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0193.g7726 ⟨a7725, a7723, trivial⟩

theorem a7727 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7727 ⟨trivial, a7726, trivial⟩

theorem a7728 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7728 ⟨trivial, a7727, trivial⟩

theorem a7729 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7729 ⟨trivial, trivial, trivial, trivial⟩

theorem a7730 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0193.g7730 ⟨a7729, a7728, trivial⟩

theorem a7731 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7732 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7732 ⟨trivial, a7731, trivial⟩

theorem a7733 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7733 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7734 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0193.g7734 ⟨a7733, a7732, trivial, trivial⟩

theorem a7735 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7735 ⟨trivial, trivial, trivial, trivial⟩

theorem a7736 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7736 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7737 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7737 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7738 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7738 ⟨trivial, a7737, trivial⟩

theorem a7739 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0193.g7739 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7740 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0193.g7740 ⟨a7739, a7738, a7736, trivial, trivial, a7735, trivial⟩

theorem a7741 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0193.g7741 ⟨a7740, a7734, trivial⟩

theorem a7742 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7742 ⟨trivial, trivial, trivial, trivial⟩

theorem a7743 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0193.g7743 ⟨trivial, trivial, a7742, trivial⟩

theorem a7744 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7744 ⟨trivial, trivial, trivial, trivial⟩

theorem a7745 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7745 ⟨trivial, a7744, trivial⟩

theorem a7746 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0193.g7746 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7747 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0193.g7747 ⟨a7746, a7745, trivial, trivial⟩

theorem a7748 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7748 ⟨trivial, a7747, trivial⟩

theorem a7749 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7749 ⟨trivial, a7748, trivial⟩

theorem a7750 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7750 ⟨trivial, trivial, trivial, trivial⟩

theorem a7751 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7751 ⟨trivial, a7750, trivial⟩

theorem a7752 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0193.g7752 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7753 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0193.g7753 ⟨a7752, a7751, a7749, trivial⟩

theorem a7754 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7754 ⟨trivial, trivial, trivial, trivial⟩

theorem a7755 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0193.g7755 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7756 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0193.g7756 ⟨a7755, a7754, trivial⟩

theorem a7757 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7757 ⟨trivial, a7756, trivial⟩

theorem a7758 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0193.g7758 ⟨trivial, a7757, trivial⟩

theorem a7759 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0193.g7759 ⟨trivial, trivial, trivial, trivial⟩

theorem a7760 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0194.g7760 ⟨trivial, trivial, trivial⟩

theorem a7761 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0194.g7761 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7762 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0194.g7762 ⟨a7761, a7760, a7759, trivial⟩

theorem a7763 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0194.g7763 ⟨trivial, trivial, trivial, trivial⟩

theorem a7764 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7764 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7765 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7765 ⟨trivial, a7764, trivial⟩

theorem a7766 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0194.g7766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7767 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0194.g7767 ⟨a7766, a7765, trivial, trivial, trivial, a7763, trivial⟩

theorem a7768 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0194.g7768 ⟨a7767, a7762, trivial⟩

theorem a7769 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7769 ⟨trivial, a7768, trivial⟩

theorem a7770 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0194.g7770 ⟨trivial, trivial, trivial, trivial⟩

theorem a7771 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0194.g7771 ⟨trivial, trivial, a7770, trivial⟩

theorem a7772 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7772 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7773 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7773 ⟨trivial, a7772, trivial⟩

theorem a7774 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7774 ⟨trivial, a7773, trivial⟩

theorem a7775 : GoodAt (mkPar 11 4) tab11 [4, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0194.g7775 ⟨trivial, trivial, a7774, trivial⟩

theorem a7776 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0194.g7776 ⟨trivial, trivial, trivial, trivial⟩

theorem a7777 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7777 ⟨trivial, a7776, trivial⟩

theorem a7778 : GoodAt (mkPar 11 4) tab11 [5, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7778 ⟨trivial, a7777, trivial⟩

theorem a7779 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0194.g7779 ⟨trivial, trivial, trivial, trivial⟩

theorem a7780 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0194.g7780 ⟨trivial, trivial, trivial, trivial⟩

theorem a7781 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7781 ⟨trivial, a7780, trivial⟩

theorem a7782 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0194.g7782 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7783 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0194.g7783 ⟨a7782, a7781, a7779, trivial⟩

theorem a7784 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7784 ⟨trivial, a7783, trivial⟩

theorem a7785 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0194.g7785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7786 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0194.g7786 ⟨a7785, a7784, a7778, a7775, trivial, trivial, trivial, a7771, trivial⟩

theorem a7787 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0194.g7787 ⟨a7786, a7769, a7758, a7753, a7743, trivial, a7741, trivial⟩

theorem a7788 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0194.g7788 ⟨a7787, a7730, trivial, trivial⟩

theorem a7789 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0194.g7789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7790 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0194.g7790 ⟨a7789, trivial, trivial, trivial⟩

theorem a7791 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7791 ⟨trivial, a7790, trivial⟩

theorem a7792 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0194.g7792 ⟨a7791, a7788, trivial⟩

theorem a7793 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7793 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7794 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0194.g7794 ⟨trivial, trivial, a7793, trivial⟩

theorem a7795 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0194.g7795 ⟨trivial, trivial, trivial, trivial⟩

theorem a7796 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0194.g7796 ⟨trivial, a7795, trivial⟩

theorem a7797 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0194.g7797 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7798 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0194.g7798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7799 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0194.g7799 ⟨trivial, trivial, trivial, trivial⟩

theorem a7800 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0195.g7800 ⟨trivial, trivial, a7799, trivial⟩

theorem a7801 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7801 ⟨trivial, a7800, trivial⟩

theorem a7802 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0195.g7802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7803 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 22 Block0195.g7803 ⟨a7802, a7801, a7798, trivial, a7797, trivial, trivial, a7796, trivial⟩

theorem a7804 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0195.g7804 ⟨a7803, a7794, trivial, trivial⟩

theorem a7805 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0195.g7805 ⟨trivial, trivial, trivial⟩

theorem a7806 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0195.g7806 ⟨trivial, a7805, trivial, trivial⟩

theorem a7807 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0195.g7807 ⟨trivial, trivial, a7806, trivial⟩

theorem a7808 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0195.g7808 ⟨trivial, trivial, trivial⟩

theorem a7809 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7809 ⟨trivial, a7808, trivial⟩

theorem a7810 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0195.g7810 ⟨trivial, a7809, trivial, trivial⟩

theorem a7811 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7811 ⟨trivial, a7810, trivial⟩

theorem a7812 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0195.g7812 ⟨trivial, a7811, a7807, trivial⟩

theorem a7813 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0195.g7813 ⟨trivial, trivial, trivial⟩

theorem a7814 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7814 ⟨trivial, a7813, trivial⟩

theorem a7815 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0195.g7815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7816 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0195.g7816 ⟨a7815, a7814, trivial, trivial, trivial⟩

theorem a7817 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0195.g7817 ⟨trivial, trivial, a7816, trivial⟩

theorem a7818 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7818 ⟨trivial, trivial, trivial, trivial⟩

theorem a7819 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0195.g7819 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7820 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7820 ⟨trivial, a7819, trivial⟩

theorem a7821 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0195.g7821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7822 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0195.g7822 ⟨a7821, a7820, trivial, trivial⟩

theorem a7823 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7823 ⟨trivial, trivial, trivial, trivial⟩

theorem a7824 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0195.g7824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7825 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0195.g7825 ⟨a7824, trivial, trivial, trivial, trivial, a7823, trivial⟩

theorem a7826 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0195.g7826 ⟨a7825, a7822, trivial⟩

theorem a7827 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7827 ⟨trivial, a7826, trivial⟩

theorem a7828 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7828 ⟨trivial, trivial, trivial, trivial⟩

theorem a7829 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7829 ⟨trivial, a7828, trivial⟩

theorem a7830 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0195.g7830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7831 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0195.g7831 ⟨trivial, trivial, trivial, trivial⟩

theorem a7832 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7832 ⟨trivial, a7831, trivial⟩

theorem a7833 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0195.g7833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7834 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0195.g7834 ⟨a7833, a7832, trivial, trivial, a7830, trivial, trivial, a7829, trivial⟩

theorem a7835 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0195.g7835 ⟨a7834, a7827, a7818, trivial, trivial⟩

theorem a7836 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7836 ⟨trivial, a7835, trivial⟩

theorem a7837 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0195.g7837 ⟨trivial, trivial, trivial⟩

theorem a7838 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0195.g7838 ⟨trivial, a7837, trivial⟩

theorem a7839 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0195.g7839 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
