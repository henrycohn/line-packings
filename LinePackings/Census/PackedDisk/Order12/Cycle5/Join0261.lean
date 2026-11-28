module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1044
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1045
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1046
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1047
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0260

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a41760 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41760 ⟨trivial, a41759, trivial⟩

theorem a41761 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1044.g41761 ⟨trivial, trivial, trivial, trivial⟩

theorem a41762 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1044.g41762 ⟨trivial, trivial, a41761, trivial⟩

theorem a41763 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41763 ⟨trivial, a41762, trivial⟩

theorem a41764 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1044.g41764 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41765 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 31 Block1044.g41765 ⟨a41764, a41763, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41766 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1044.g41766 ⟨a41765, a41760, trivial, trivial, a41753, trivial⟩

theorem a41767 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1044.g41767 ⟨a41766, trivial, trivial⟩

theorem a41768 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41768 ⟨trivial, a41767, trivial⟩

theorem a41769 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1044.g41769 ⟨trivial, trivial, trivial, trivial⟩

theorem a41770 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1044.g41770 ⟨a41769, trivial⟩

theorem a41771 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41771 ⟨trivial, a41770, trivial⟩

theorem a41772 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1044.g41772 ⟨trivial, trivial, a41771, trivial, trivial, trivial, trivial, trivial⟩

theorem a41773 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1044.g41773 ⟨a41772, trivial, trivial, trivial⟩

theorem a41774 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1044.g41774 ⟨a41773, trivial, trivial⟩

theorem a41775 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41775 ⟨trivial, a41774, trivial⟩

theorem a41776 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1044.g41776 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41777 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1044.g41777 ⟨a41776, trivial, trivial, trivial, trivial, trivial⟩

theorem a41778 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1044.g41778 ⟨a41777, a41775, trivial⟩

theorem a41779 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41779 ⟨trivial, a41778, trivial⟩

theorem a41780 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1044.g41780 ⟨trivial, trivial, trivial⟩

theorem a41781 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1044.g41781 ⟨trivial, trivial, a41780, trivial⟩

theorem a41782 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41782 ⟨trivial, a41781, trivial⟩

theorem a41783 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1044.g41783 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41784 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1044.g41784 ⟨a41783, a41782, trivial, trivial, trivial, trivial, trivial⟩

theorem a41785 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1044.g41785 ⟨a41784, a41779, trivial, trivial⟩

theorem a41786 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1044.g41786 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41787 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41787 ⟨trivial, a41786, trivial⟩

theorem a41788 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41788 ⟨trivial, a41787, trivial⟩

theorem a41789 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1044.g41789 ⟨trivial, a41788, trivial⟩

theorem a41790 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1044.g41790 ⟨trivial, trivial, trivial⟩

theorem a41791 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1044.g41791 ⟨trivial, trivial, a41790, trivial, trivial, trivial, trivial, trivial⟩

theorem a41792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1044.g41792 ⟨a41791, a41789, trivial, trivial, trivial⟩

theorem a41793 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1044.g41793 ⟨a41792, trivial, trivial⟩

theorem a41794 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1044.g41794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41795 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1044.g41795 ⟨a41794, trivial, trivial, trivial, trivial, trivial⟩

theorem a41796 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1044.g41796 ⟨a41795, a41793, trivial⟩

theorem a41797 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1044.g41797 ⟨trivial, trivial, trivial, trivial⟩

theorem a41798 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1044.g41798 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41799 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1044.g41799 ⟨a41798, trivial, trivial, trivial, a41797, trivial⟩

theorem a41800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1045.g41800 ⟨a41799, a41796, trivial⟩

theorem a41801 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41801 ⟨trivial, a41800, trivial⟩

theorem a41802 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1045.g41802 ⟨trivial, trivial, trivial, trivial⟩

theorem a41803 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1045.g41803 ⟨trivial, trivial, trivial, trivial⟩

theorem a41804 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1045.g41804 ⟨trivial, trivial, a41803, trivial⟩

theorem a41805 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41805 ⟨trivial, a41804, trivial⟩

theorem a41806 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1045.g41806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41807 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1045.g41807 ⟨a41806, a41805, trivial, trivial, trivial, a41802, trivial⟩

theorem a41808 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1045.g41808 ⟨a41807, a41801, trivial, trivial⟩

theorem a41809 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41809 ⟨trivial, a41808, trivial⟩

theorem a41810 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1045.g41810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41811 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1045.g41811 ⟨a41810, trivial, trivial⟩

theorem a41812 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41812 ⟨trivial, a41811, trivial⟩

theorem a41813 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1045.g41813 ⟨trivial, trivial, a41812, trivial⟩

theorem a41814 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41814 ⟨trivial, a41813, trivial⟩

theorem a41815 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1045.g41815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41816 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1045.g41816 ⟨a41815, a41814, trivial, trivial, trivial⟩

theorem a41817 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1045.g41817 ⟨trivial, trivial, trivial, trivial⟩

theorem a41818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1045.g41818 ⟨trivial, trivial, a41817, trivial⟩

theorem a41819 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41819 ⟨trivial, a41818, trivial⟩

theorem a41820 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1045.g41820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41821 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1045.g41821 ⟨a41820, a41819, trivial, trivial⟩

theorem a41822 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1045.g41822 ⟨a41821, trivial⟩

theorem a41823 : GoodAt (mkPar 12 5) tab12 [3, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1045.g41823 ⟨trivial, a41822, trivial, trivial⟩

theorem a41824 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1045.g41824 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41825 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1045.g41825 ⟨a41824, trivial, trivial⟩

theorem a41826 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1045.g41826 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41827 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1045.g41827 ⟨a41826, a41825, trivial⟩

theorem a41828 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1045.g41828 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41829 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1045.g41829 ⟨a41828, trivial, a41827, trivial⟩

theorem a41830 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41830 ⟨trivial, a41829, trivial⟩

theorem a41831 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1045.g41831 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41832 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1045.g41832 ⟨a41831, a41830, trivial, trivial, trivial⟩

theorem a41833 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41833 ⟨trivial, a41832, trivial⟩

theorem a41834 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1045.g41834 ⟨trivial, trivial, trivial, trivial⟩

theorem a41835 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1045.g41835 ⟨trivial, trivial, trivial, a41834, trivial⟩

theorem a41836 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1045.g41836 ⟨trivial, a41835, trivial⟩

theorem a41837 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1045.g41837 ⟨trivial, a41836, trivial, trivial, trivial, trivial⟩

theorem a41838 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1045.g41838 ⟨a41837, trivial⟩

theorem a41839 : GoodAt (mkPar 12 5) tab12 [6, 5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1045.g41839 ⟨trivial, a41838, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41840 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1046.g41840 ⟨a41839, a41833, trivial, a41823, trivial, trivial, a41816, trivial⟩

theorem a41841 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1046.g41841 ⟨a41840, a41809, trivial, trivial, trivial, a41785, trivial⟩

theorem a41842 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1046.g41842 ⟨a41841, a41768, trivial, trivial, a41751, trivial⟩

theorem a41843 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1046.g41843 ⟨a41842, a41718, trivial⟩

theorem a41844 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1046.g41844 ⟨trivial, trivial, trivial⟩

theorem a41845 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1046.g41845 ⟨trivial, trivial, trivial⟩

theorem a41846 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1046.g41846 ⟨trivial, a41845, trivial⟩

theorem a41847 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1046.g41847 ⟨trivial, trivial, trivial, trivial⟩

theorem a41848 : GoodAt (mkPar 12 5) tab12 [6, 5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1046.g41848 ⟨trivial, a41847, trivial⟩

theorem a41849 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1046.g41849 ⟨trivial, a41848, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41850 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1046.g41850 ⟨a41849, a41846, trivial, trivial, trivial, trivial, trivial⟩

theorem a41851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1046.g41851 ⟨a41850, trivial, trivial, a41844, trivial⟩

theorem a41852 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1046.g41852 ⟨a41851, trivial, trivial⟩

theorem a41853 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1046.g41853 ⟨trivial, trivial, trivial, trivial⟩

theorem a41854 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1046.g41854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41855 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1046.g41855 ⟨a41854, trivial, trivial, trivial, a41853, trivial⟩

theorem a41856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1046.g41856 ⟨a41855, a41852, trivial⟩

theorem a41857 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1046.g41857 ⟨trivial, trivial, trivial⟩

theorem a41858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1046.g41858 ⟨trivial, a41857, trivial, trivial, trivial, trivial⟩

theorem a41859 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1046.g41859 ⟨a41858, trivial, trivial⟩

theorem a41860 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1046.g41860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41861 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1046.g41861 ⟨a41860, trivial, a41859, trivial⟩

theorem a41862 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1046.g41862 ⟨trivial, trivial, trivial, trivial⟩

theorem a41863 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1046.g41863 ⟨trivial, a41862, trivial⟩

theorem a41864 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1046.g41864 ⟨trivial, a41863, trivial, trivial, trivial, trivial⟩

theorem a41865 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1046.g41865 ⟨a41864, trivial, trivial⟩

theorem a41866 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1046.g41866 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41867 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1046.g41867 ⟨a41866, a41865, trivial⟩

theorem a41868 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1046.g41868 ⟨trivial, a41867, trivial⟩

theorem a41869 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1046.g41869 ⟨trivial, trivial, trivial⟩

theorem a41870 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1046.g41870 ⟨trivial, a41869, trivial⟩

theorem a41871 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1046.g41871 ⟨trivial, a41870, trivial⟩

theorem a41872 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1046.g41872 ⟨trivial, a41871, trivial, trivial⟩

theorem a41873 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1046.g41873 ⟨trivial, trivial, trivial, trivial⟩

theorem a41874 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1046.g41874 ⟨trivial, a41873, trivial⟩

theorem a41875 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1046.g41875 ⟨trivial, a41874, trivial, a41872, trivial⟩

theorem a41876 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1046.g41876 ⟨trivial, trivial, trivial⟩

theorem a41877 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1046.g41877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41878 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1046.g41878 ⟨a41877, a41876, trivial⟩

theorem a41879 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1046.g41879 ⟨trivial, a41878, trivial⟩

theorem a41880 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1047.g41880 ⟨trivial, trivial, trivial, trivial⟩

theorem a41881 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1047.g41881 ⟨trivial, a41880, trivial⟩

theorem a41882 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1047.g41882 ⟨trivial, a41881, trivial, trivial, trivial, trivial, trivial⟩

theorem a41883 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1047.g41883 ⟨a41882, a41879, trivial, trivial⟩

theorem a41884 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1047.g41884 ⟨trivial, trivial, trivial⟩

theorem a41885 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1047.g41885 ⟨trivial, a41884, trivial⟩

theorem a41886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1047.g41886 ⟨trivial, a41885, trivial, trivial⟩

theorem a41887 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1047.g41887 ⟨trivial, a41886, trivial⟩

theorem a41888 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1047.g41888 ⟨trivial, a41887, a41883, trivial⟩

theorem a41889 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1047.g41889 ⟨trivial, a41888, trivial⟩

theorem a41890 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1047.g41890 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41891 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1047.g41891 ⟨trivial, trivial, trivial, trivial⟩

theorem a41892 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1047.g41892 ⟨trivial, a41891, trivial⟩

theorem a41893 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1047.g41893 ⟨trivial, a41892, trivial, trivial, trivial⟩

theorem a41894 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1047.g41894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41895 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1047.g41895 ⟨trivial, a41894, trivial⟩

theorem a41896 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1047.g41896 ⟨trivial, a41895, trivial, a41893, trivial⟩

theorem a41897 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1047.g41897 ⟨a41896, trivial⟩

theorem a41898 : GoodAt (mkPar 12 5) tab12 [6, 4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1047.g41898 ⟨trivial, a41897, trivial, trivial, trivial, trivial, a41890, trivial⟩

theorem a41899 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1047.g41899 ⟨a41898, a41889, trivial, trivial, trivial, trivial, a41875, trivial⟩

theorem a41900 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1047.g41900 ⟨a41899, a41868, trivial, trivial, a41861, trivial⟩

theorem a41901 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1047.g41901 ⟨a41900, trivial, trivial, a41856, trivial⟩

theorem a41902 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1047.g41902 ⟨a41901, trivial, trivial⟩

theorem a41903 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1047.g41903 ⟨trivial, trivial, trivial⟩

theorem a41904 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1047.g41904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41905 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1047.g41905 ⟨a41904, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41906 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1047.g41906 ⟨a41905, trivial, trivial, a41903, trivial⟩

theorem a41907 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1047.g41907 ⟨a41906, trivial, trivial⟩

theorem a41908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1047.g41908 ⟨trivial, trivial, trivial, trivial⟩

theorem a41909 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1047.g41909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41910 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1047.g41910 ⟨a41909, trivial, trivial, trivial, a41908, trivial⟩

theorem a41911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1047.g41911 ⟨a41910, a41907, trivial⟩

theorem a41912 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1047.g41912 ⟨trivial, a41911, trivial⟩

theorem a41913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1047.g41913 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41914 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1047.g41914 ⟨a41913, trivial, trivial⟩

theorem a41915 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1047.g41915 ⟨trivial, trivial, a41914, trivial⟩

theorem a41916 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1047.g41916 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41917 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1047.g41917 ⟨a41916, trivial, trivial⟩

theorem a41918 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1047.g41918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41919 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1047.g41919 ⟨a41918, trivial, a41917, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
