module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1144
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1145
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1146
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1147
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0285

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a45760 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1144.g45760 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45761 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1144.g45761 ⟨a45760, trivial, trivial, trivial⟩

theorem a45762 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1144.g45762 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45763 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1144.g45763 ⟨a45762, trivial, trivial⟩

theorem a45764 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45764 ⟨trivial, a45763, trivial⟩

theorem a45765 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1144.g45765 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45766 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1144.g45766 ⟨a45765, a45764, trivial, trivial, a45761, trivial⟩

theorem a45767 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1144.g45767 ⟨a45766, a45759, trivial⟩

theorem a45768 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1144.g45768 ⟨trivial, trivial, trivial⟩

theorem a45769 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1144.g45769 ⟨a45768, a45767, trivial⟩

theorem a45770 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1144.g45770 ⟨trivial, trivial, trivial, trivial⟩

theorem a45771 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45771 ⟨trivial, a45770, trivial⟩

theorem a45772 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45772 ⟨trivial, a45771, trivial⟩

theorem a45773 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1144.g45773 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45774 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1144.g45774 ⟨a45773, a45772, trivial, trivial, trivial, trivial⟩

theorem a45775 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1144.g45775 ⟨a45774, trivial, trivial⟩

theorem a45776 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1144.g45776 ⟨trivial, trivial, trivial⟩

theorem a45777 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45777 ⟨trivial, a45776, trivial⟩

theorem a45778 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1144.g45778 ⟨trivial, a45777, trivial, trivial, trivial⟩

theorem a45779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1144.g45779 ⟨a45778, trivial, trivial⟩

theorem a45780 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45780 ⟨trivial, a45779, trivial⟩

theorem a45781 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1144.g45781 ⟨trivial, trivial, trivial, trivial⟩

theorem a45782 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45782 ⟨trivial, a45781, trivial⟩

theorem a45783 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1144.g45783 ⟨trivial, a45782, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45784 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1144.g45784 ⟨a45783, a45780, a45775, trivial⟩

theorem a45785 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1144.g45785 ⟨trivial, trivial, trivial, trivial⟩

theorem a45786 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1144.g45786 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45787 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1144.g45787 ⟨a45786, a45785, trivial⟩

theorem a45788 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45788 ⟨trivial, a45787, trivial⟩

theorem a45789 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1144.g45789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45790 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1144.g45790 ⟨a45789, a45788, trivial, trivial, trivial, trivial⟩

theorem a45791 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1144.g45791 ⟨a45790, trivial, trivial⟩

theorem a45792 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1144.g45792 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45793 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1144.g45793 ⟨a45792, trivial, trivial⟩

theorem a45794 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45794 ⟨trivial, a45793, trivial⟩

theorem a45795 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1144.g45795 ⟨trivial, trivial, trivial, trivial⟩

theorem a45796 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45796 ⟨trivial, a45795, trivial⟩

theorem a45797 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1144.g45797 ⟨trivial, a45796, trivial, trivial, trivial, trivial, trivial⟩

theorem a45798 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1144.g45798 ⟨a45797, a45794, a45791, trivial⟩

theorem a45799 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1144.g45799 ⟨trivial, a45798, trivial⟩

theorem a45800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1145.g45800 ⟨trivial, trivial, trivial⟩

theorem a45801 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45801 ⟨trivial, a45800, trivial⟩

theorem a45802 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1145.g45802 ⟨trivial, a45801, trivial, trivial⟩

theorem a45803 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1145.g45803 ⟨trivial, trivial, trivial, trivial⟩

theorem a45804 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45804 ⟨trivial, a45803, trivial⟩

theorem a45805 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1145.g45805 ⟨trivial, a45804, trivial, a45802, trivial⟩

theorem a45806 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1145.g45806 ⟨trivial, trivial, trivial, trivial⟩

theorem a45807 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45807 ⟨trivial, a45806, trivial⟩

theorem a45808 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45808 ⟨trivial, a45807, trivial⟩

theorem a45809 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1145.g45809 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45810 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1145.g45810 ⟨a45809, a45808, trivial, trivial⟩

theorem a45811 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1145.g45811 ⟨trivial, trivial, trivial⟩

theorem a45812 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45812 ⟨trivial, a45811, trivial⟩

theorem a45813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1145.g45813 ⟨trivial, a45812, trivial, trivial⟩

theorem a45814 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45814 ⟨trivial, a45813, trivial⟩

theorem a45815 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1145.g45815 ⟨trivial, a45814, trivial, a45810, trivial⟩

theorem a45816 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45816 ⟨trivial, a45815, trivial⟩

theorem a45817 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1145.g45817 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45818 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1145.g45818 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45819 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45819 ⟨trivial, a45818, trivial⟩

theorem a45820 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 766 Block1145.g45820 ⟨trivial, a45819, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a45817, trivial⟩

theorem a45821 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1145.g45821 ⟨a45820, a45816, trivial, trivial, trivial, trivial, trivial, a45805, trivial⟩

theorem a45822 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1145.g45822 ⟨a45821, a45799, trivial, trivial, trivial, a45784, trivial⟩

theorem a45823 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1145.g45823 ⟨a45822, a45769, a45748, trivial⟩

theorem a45824 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1145.g45824 ⟨trivial, trivial, trivial⟩

theorem a45825 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1145.g45825 ⟨trivial, trivial, a45824, trivial⟩

theorem a45826 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1145.g45826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45827 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1145.g45827 ⟨a45826, a45825, trivial⟩

theorem a45828 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1145.g45828 ⟨trivial, trivial, trivial⟩

theorem a45829 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1145.g45829 ⟨trivial, trivial, a45828, trivial⟩

theorem a45830 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1145.g45830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45831 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1145.g45831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45832 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1145.g45832 ⟨a45831, a45830, trivial⟩

theorem a45833 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1145.g45833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45834 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1145.g45834 ⟨a45833, trivial, a45832, trivial⟩

theorem a45835 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45835 ⟨trivial, a45834, trivial⟩

theorem a45836 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1145.g45836 ⟨trivial, trivial, trivial, trivial⟩

theorem a45837 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1145.g45837 ⟨trivial, trivial, trivial, a45836, trivial⟩

theorem a45838 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1145.g45838 ⟨trivial, a45837, trivial⟩

theorem a45839 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1145.g45839 ⟨trivial, a45838, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45840 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1146.g45840 ⟨a45839, a45835, a45829, trivial⟩

theorem a45841 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1146.g45841 ⟨trivial, a45840, trivial⟩

theorem a45842 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1146.g45842 ⟨trivial, trivial, trivial, trivial⟩

theorem a45843 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1146.g45843 ⟨trivial, trivial, trivial, trivial⟩

theorem a45844 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1146.g45844 ⟨trivial, trivial, trivial, a45843, trivial⟩

theorem a45845 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1146.g45845 ⟨trivial, a45844, trivial⟩

theorem a45846 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1146.g45846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45847 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1146.g45847 ⟨a45846, a45845, trivial, trivial, trivial⟩

theorem a45848 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1146.g45848 ⟨a45847, trivial⟩

theorem a45849 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1146.g45849 ⟨trivial, a45848, trivial, trivial, trivial, a45842, trivial⟩

theorem a45850 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1146.g45850 ⟨a45849, a45841, trivial, trivial, a45827, trivial⟩

theorem a45851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1146.g45851 ⟨a45850, trivial, trivial⟩

theorem a45852 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1146.g45852 ⟨a45851, trivial, trivial⟩

theorem a45853 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1146.g45853 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1146.g45854 ⟨a45853, trivial, trivial⟩

theorem a45855 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1146.g45855 ⟨trivial, trivial, trivial, trivial⟩

theorem a45856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1146.g45856 ⟨trivial, trivial, trivial, trivial⟩

theorem a45857 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1146.g45857 ⟨trivial, a45856, trivial⟩

theorem a45858 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1146.g45858 ⟨trivial, a45857, trivial, trivial⟩

theorem a45859 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1146.g45859 ⟨trivial, a45858, trivial⟩

theorem a45860 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1146.g45860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45861 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1146.g45861 ⟨a45860, a45859, trivial, trivial, a45855, trivial⟩

theorem a45862 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1146.g45862 ⟨a45861, trivial, trivial, a45854, trivial⟩

theorem a45863 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1146.g45863 ⟨a45862, a45852, trivial⟩

theorem a45864 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1146.g45864 ⟨trivial, trivial, trivial⟩

theorem a45865 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1146.g45865 ⟨trivial, a45864, trivial⟩

theorem a45866 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1146.g45866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45867 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1146.g45867 ⟨a45866, a45865, trivial, trivial, trivial, trivial⟩

theorem a45868 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1146.g45868 ⟨a45867, trivial, trivial⟩

theorem a45869 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1146.g45869 ⟨trivial, trivial, trivial⟩

theorem a45870 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1146.g45870 ⟨trivial, a45869, trivial⟩

theorem a45871 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1146.g45871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45872 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1146.g45872 ⟨a45871, a45870, a45868, trivial⟩

theorem a45873 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1146.g45873 ⟨trivial, trivial, trivial, trivial⟩

theorem a45874 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1146.g45874 ⟨trivial, a45873, trivial⟩

theorem a45875 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1146.g45875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45876 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1146.g45876 ⟨a45875, a45874, trivial, trivial⟩

theorem a45877 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1146.g45877 ⟨trivial, a45876, trivial⟩

theorem a45878 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1146.g45878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45879 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1146.g45879 ⟨a45878, a45877, trivial, trivial, trivial, trivial⟩

theorem a45880 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1147.g45880 ⟨a45879, trivial, trivial⟩

theorem a45881 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1147.g45881 ⟨trivial, trivial, trivial, trivial⟩

theorem a45882 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45882 ⟨trivial, a45881, trivial⟩

theorem a45883 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1147.g45883 ⟨trivial, a45882, trivial, trivial, trivial, trivial⟩

theorem a45884 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1147.g45884 ⟨a45883, a45880, trivial⟩

theorem a45885 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45885 ⟨trivial, a45884, trivial⟩

theorem a45886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1147.g45886 ⟨trivial, trivial, trivial⟩

theorem a45887 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45887 ⟨trivial, a45886, trivial⟩

theorem a45888 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1147.g45888 ⟨trivial, a45887, trivial, trivial⟩

theorem a45889 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1147.g45889 ⟨trivial, trivial, trivial⟩

theorem a45890 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1147.g45890 ⟨trivial, a45889, trivial, a45888, trivial⟩

theorem a45891 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1147.g45891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1147.g45892 ⟨a45891, trivial, trivial⟩

theorem a45893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45893 ⟨trivial, a45892, trivial⟩

theorem a45894 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1147.g45894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45895 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1147.g45895 ⟨a45894, a45893, trivial, trivial⟩

theorem a45896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1147.g45896 ⟨trivial, trivial, trivial, trivial⟩

theorem a45897 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45897 ⟨trivial, a45896, trivial⟩

theorem a45898 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1147.g45898 ⟨trivial, a45897, a45895, trivial⟩

theorem a45899 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45899 ⟨trivial, a45898, trivial⟩

theorem a45900 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1147.g45900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a45901 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1147.g45901 ⟨trivial, trivial, trivial, a45900, trivial⟩

theorem a45902 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45902 ⟨trivial, a45901, trivial⟩

theorem a45903 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1147.g45903 ⟨trivial, a45902, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45904 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1147.g45904 ⟨a45903, a45899, trivial, trivial, trivial, trivial, a45890, trivial⟩

theorem a45905 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1147.g45905 ⟨a45904, a45885, trivial, trivial, a45872, trivial⟩

theorem a45906 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1147.g45906 ⟨a45905, a45863, trivial⟩

theorem a45907 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1147.g45907 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45908 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1147.g45908 ⟨a45907, trivial, trivial⟩

theorem a45909 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45909 ⟨trivial, a45908, trivial⟩

theorem a45910 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1147.g45910 ⟨a45909, a45906, trivial⟩

theorem a45911 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1147.g45911 ⟨trivial, trivial, trivial⟩

theorem a45912 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1147.g45912 ⟨trivial, trivial, a45911, trivial⟩

theorem a45913 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1147.g45913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45914 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1147.g45914 ⟨a45913, a45912, trivial⟩

theorem a45915 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45915 ⟨trivial, a45914, trivial⟩

theorem a45916 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1147.g45916 ⟨trivial, trivial, trivial, trivial⟩

theorem a45917 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1147.g45917 ⟨trivial, a45916, trivial⟩

theorem a45918 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1147.g45918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a45919 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1147.g45919 ⟨a45918, a45917, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
