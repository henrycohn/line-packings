module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1768
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1769
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1770
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1771
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0441

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a70720 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1768.g70720 ⟨a70719, trivial⟩

theorem a70721 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1768.g70721 ⟨a70720, trivial⟩

theorem a70722 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1768.g70722 ⟨trivial, a70721, trivial⟩

theorem a70723 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1768.g70723 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70724 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1768.g70724 ⟨a70723, trivial, trivial, trivial, trivial⟩

theorem a70725 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1768.g70725 ⟨a70724, a70722, trivial⟩

theorem a70726 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1768.g70726 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70727 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1768.g70727 ⟨a70726, trivial, trivial, trivial⟩

theorem a70728 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1768.g70728 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70729 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1768.g70729 ⟨a70728, trivial, trivial⟩

theorem a70730 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1768.g70730 ⟨trivial, a70729, trivial⟩

theorem a70731 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1768.g70731 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70732 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1768.g70732 ⟨trivial, trivial, trivial, trivial⟩

theorem a70733 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1768.g70733 ⟨trivial, a70732, trivial⟩

theorem a70734 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1768.g70734 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70735 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1768.g70735 ⟨a70734, a70733, trivial, trivial, trivial, trivial, a70731, trivial⟩

theorem a70736 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1768.g70736 ⟨a70735, a70730, trivial, trivial, a70727, trivial⟩

theorem a70737 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1768.g70737 ⟨a70736, a70725, trivial⟩

theorem a70738 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1768.g70738 ⟨trivial, trivial, trivial⟩

theorem a70739 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1768.g70739 ⟨trivial, a70738, trivial⟩

theorem a70740 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1768.g70740 ⟨a70739, a70737, trivial⟩

theorem a70741 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1768.g70741 ⟨a70740, trivial⟩

theorem a70742 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1768.g70742 ⟨trivial, trivial, trivial⟩

theorem a70743 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1768.g70743 ⟨a70742, trivial⟩

theorem a70744 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1768.g70744 ⟨a70743, trivial⟩

theorem a70745 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1768.g70745 ⟨trivial, a70744, trivial⟩

theorem a70746 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1768.g70746 ⟨trivial, trivial, trivial⟩

theorem a70747 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1768.g70747 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70748 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1768.g70748 ⟨a70747, trivial, trivial, a70746, trivial⟩

theorem a70749 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1768.g70749 ⟨a70748, a70745, trivial⟩

theorem a70750 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1768.g70750 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70751 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1768.g70751 ⟨a70750, trivial, trivial, trivial⟩

theorem a70752 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1768.g70752 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70753 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1768.g70753 ⟨a70752, trivial, trivial⟩

theorem a70754 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1768.g70754 ⟨a70753, trivial⟩

theorem a70755 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1768.g70755 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70756 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1768.g70756 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70757 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block1768.g70757 ⟨a70756, trivial, trivial, trivial, trivial, trivial, a70755, trivial⟩

theorem a70758 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1768.g70758 ⟨a70757, a70754, trivial, trivial, a70751, trivial⟩

theorem a70759 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1768.g70759 ⟨a70758, a70749, trivial⟩

theorem a70760 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1769.g70760 ⟨trivial, trivial, trivial⟩

theorem a70761 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1769.g70761 ⟨a70760, trivial⟩

theorem a70762 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1769.g70762 ⟨trivial, a70761, trivial⟩

theorem a70763 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1769.g70763 ⟨a70762, trivial⟩

theorem a70764 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1769.g70764 ⟨a70763, trivial⟩

theorem a70765 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1769.g70765 ⟨trivial, a70764, trivial⟩

theorem a70766 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1769.g70766 ⟨trivial, trivial, trivial⟩

theorem a70767 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1769.g70767 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70768 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1769.g70768 ⟨a70767, trivial, trivial, a70766, trivial⟩

theorem a70769 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1769.g70769 ⟨a70768, a70765, trivial⟩

theorem a70770 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1769.g70770 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70771 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1769.g70771 ⟨a70770, trivial, trivial, trivial⟩

theorem a70772 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1769.g70772 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70773 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1769.g70773 ⟨a70772, trivial, trivial⟩

theorem a70774 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1769.g70774 ⟨a70773, trivial⟩

theorem a70775 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1769.g70775 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70776 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1769.g70776 ⟨trivial, trivial, trivial, trivial⟩

theorem a70777 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1769.g70777 ⟨a70776, trivial⟩

theorem a70778 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1769.g70778 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70779 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1769.g70779 ⟨a70778, a70777, trivial, trivial, trivial, trivial, a70775, trivial⟩

theorem a70780 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1769.g70780 ⟨a70779, a70774, trivial, trivial, a70771, trivial⟩

theorem a70781 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1769.g70781 ⟨a70780, a70769, trivial⟩

theorem a70782 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1769.g70782 ⟨trivial, trivial, trivial⟩

theorem a70783 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1769.g70783 ⟨a70782, a70781, trivial⟩

theorem a70784 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1769.g70784 ⟨trivial, trivial, trivial⟩

theorem a70785 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1769.g70785 ⟨trivial, trivial, trivial⟩

theorem a70786 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1769.g70786 ⟨trivial, a70785, trivial⟩

theorem a70787 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1769.g70787 ⟨trivial, a70786, a70784, trivial⟩

theorem a70788 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1769.g70788 ⟨a70787, a70783, a70759, trivial⟩

theorem a70789 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1769.g70789 ⟨a70788, a70741, a70715, trivial⟩

theorem a70790 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1769.g70790 ⟨trivial, trivial, trivial⟩

theorem a70791 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1769.g70791 ⟨trivial, a70790, trivial⟩

theorem a70792 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1769.g70792 ⟨trivial, trivial, trivial⟩

theorem a70793 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1769.g70793 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70794 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1769.g70794 ⟨a70793, trivial, a70792, trivial⟩

theorem a70795 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1769.g70795 ⟨trivial, trivial, trivial⟩

theorem a70796 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1769.g70796 ⟨trivial, a70795, trivial⟩

theorem a70797 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1769.g70797 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70798 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1769.g70798 ⟨trivial, trivial, trivial, trivial, trivial, a70797, trivial⟩

theorem a70799 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1769.g70799 ⟨a70798, a70796, trivial, trivial, trivial, a70794, trivial⟩

theorem a70800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1770.g70800 ⟨a70799, a70791, trivial, trivial⟩

theorem a70801 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70801 ⟨trivial, a70800, trivial⟩

theorem a70802 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70803 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1770.g70803 ⟨a70802, trivial, trivial, trivial⟩

theorem a70804 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1770.g70804 ⟨trivial, trivial, trivial⟩

theorem a70805 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70805 ⟨trivial, a70804, trivial⟩

theorem a70806 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70807 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1770.g70807 ⟨a70806, a70805, trivial, trivial, trivial⟩

theorem a70808 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70808 ⟨trivial, a70807, trivial⟩

theorem a70809 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70810 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1770.g70810 ⟨a70809, a70808, trivial, trivial, trivial, a70803, trivial⟩

theorem a70811 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1770.g70811 ⟨a70810, a70801, trivial, trivial⟩

theorem a70812 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1770.g70813 ⟨a70812, trivial, trivial, trivial⟩

theorem a70814 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70814 ⟨trivial, a70813, trivial⟩

theorem a70815 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1770.g70815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70816 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1770.g70816 ⟨a70815, a70814, trivial, trivial, trivial⟩

theorem a70817 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70817 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70818 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1770.g70818 ⟨a70817, trivial, trivial, trivial, trivial⟩

theorem a70819 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70819 ⟨trivial, a70818, trivial⟩

theorem a70820 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1770.g70820 ⟨trivial, a70819, trivial, trivial, trivial⟩

theorem a70821 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70821 ⟨trivial, a70820, trivial⟩

theorem a70822 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70823 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1770.g70823 ⟨a70822, a70821, trivial, trivial, a70816, trivial⟩

theorem a70824 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1770.g70824 ⟨a70823, a70811, trivial⟩

theorem a70825 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1770.g70825 ⟨a70824, trivial⟩

theorem a70826 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70827 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1770.g70827 ⟨a70826, trivial, trivial, trivial, trivial⟩

theorem a70828 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1770.g70828 ⟨trivial, trivial, trivial, trivial⟩

theorem a70829 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block1770.g70829 ⟨trivial, trivial, trivial, trivial, trivial, a70828, trivial⟩

theorem a70830 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70830 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70831 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1770.g70831 ⟨a70830, trivial, trivial, a70829, trivial⟩

theorem a70832 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70832 ⟨trivial, a70831, trivial⟩

theorem a70833 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70833 ⟨trivial, a70832, trivial⟩

theorem a70834 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70835 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1770.g70835 ⟨trivial, trivial, trivial, trivial, a70834, trivial⟩

theorem a70836 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1770.g70836 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70837 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70837 ⟨trivial, a70836, trivial⟩

theorem a70838 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1770.g70838 ⟨trivial, a70837, trivial⟩

theorem a70839 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1770.g70839 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70840 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1771.g70840 ⟨trivial, trivial, trivial, a70839, trivial⟩

theorem a70841 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70841 ⟨trivial, a70840, trivial⟩

theorem a70842 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1771.g70842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70843 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1771.g70843 ⟨a70842, a70841, a70838, trivial, trivial, trivial, trivial, a70835, trivial⟩

theorem a70844 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1771.g70844 ⟨a70843, a70833, a70827, trivial, trivial⟩

theorem a70845 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70845 ⟨trivial, a70844, trivial⟩

theorem a70846 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1771.g70846 ⟨trivial, trivial, trivial, trivial⟩

theorem a70847 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1771.g70847 ⟨trivial, a70846, trivial, trivial, trivial⟩

theorem a70848 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1771.g70848 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70849 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1771.g70849 ⟨trivial, trivial, trivial, a70848, trivial⟩

theorem a70850 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70850 ⟨trivial, a70849, trivial⟩

theorem a70851 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1771.g70851 ⟨trivial, a70850, trivial, trivial, trivial, trivial⟩

theorem a70852 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70852 ⟨trivial, a70851, trivial⟩

theorem a70853 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1771.g70853 ⟨trivial, a70852, trivial, trivial, trivial, trivial, a70847, trivial⟩

theorem a70854 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1771.g70854 ⟨a70853, a70845, trivial, trivial⟩

theorem a70855 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1771.g70855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70856 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70856 ⟨trivial, a70855, trivial⟩

theorem a70857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1771.g70857 ⟨trivial, a70856, trivial, trivial, trivial⟩

theorem a70858 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1771.g70858 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70859 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70859 ⟨trivial, a70858, trivial⟩

theorem a70860 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1771.g70860 ⟨trivial, a70859, trivial, trivial, trivial⟩

theorem a70861 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70861 ⟨trivial, a70860, trivial⟩

theorem a70862 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1771.g70862 ⟨trivial, a70861, trivial, trivial, a70857, trivial⟩

theorem a70863 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1771.g70863 ⟨a70862, a70854, trivial⟩

theorem a70864 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1771.g70864 ⟨a70863, trivial⟩

theorem a70865 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1771.g70865 ⟨a70864, a70825, trivial⟩

theorem a70866 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1771.g70866 ⟨a70865, trivial⟩

theorem a70867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1771.g70867 ⟨a70866, trivial⟩

theorem a70868 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1771.g70868 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70869 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1771.g70869 ⟨a70868, trivial, trivial, trivial⟩

theorem a70870 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70870 ⟨trivial, a70869, trivial⟩

theorem a70871 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1771.g70871 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70872 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1771.g70872 ⟨trivial, trivial, a70871, trivial⟩

theorem a70873 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70873 ⟨trivial, a70872, trivial⟩

theorem a70874 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1771.g70874 ⟨trivial, a70873, trivial, trivial, trivial⟩

theorem a70875 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70875 ⟨trivial, a70874, trivial⟩

theorem a70876 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1771.g70876 ⟨trivial, a70875, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1771.g70877 ⟨a70876, a70870, trivial, trivial, trivial⟩

theorem a70878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1771.g70878 ⟨a70877, trivial, trivial⟩

theorem a70879 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1771.g70879 ⟨trivial, a70878, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
