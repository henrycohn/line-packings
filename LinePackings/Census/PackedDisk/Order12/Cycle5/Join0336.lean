module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1344
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1345
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1346
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1347
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0335

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a53760 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1344.g53760 ⟨trivial, trivial, trivial, trivial⟩

theorem a53761 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53761 ⟨trivial, a53760, trivial⟩

theorem a53762 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1344.g53762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53763 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1344.g53763 ⟨a53762, a53761, a53759, trivial⟩

theorem a53764 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53764 ⟨trivial, a53763, trivial⟩

theorem a53765 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1344.g53765 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53766 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53766 ⟨trivial, a53765, trivial⟩

theorem a53767 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1344.g53767 ⟨trivial, a53766, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53768 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1344.g53768 ⟨a53767, a53764, trivial, trivial, trivial, a53758, trivial⟩

theorem a53769 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1344.g53769 ⟨a53768, a53757, a53753, trivial⟩

theorem a53770 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1344.g53770 ⟨trivial, trivial, trivial, trivial⟩

theorem a53771 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53771 ⟨trivial, a53770, trivial⟩

theorem a53772 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1344.g53772 ⟨a53771, trivial⟩

theorem a53773 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1344.g53773 ⟨trivial, trivial, trivial, trivial⟩

theorem a53774 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1344.g53774 ⟨trivial, trivial, trivial⟩

theorem a53775 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1344.g53775 ⟨trivial, a53774, a53773, trivial⟩

theorem a53776 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1344.g53776 ⟨a53775, a53772, a53769, trivial⟩

theorem a53777 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1344.g53777 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53778 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53778 ⟨trivial, a53777, trivial⟩

theorem a53779 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1344.g53779 ⟨a53778, trivial⟩

theorem a53780 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1344.g53780 ⟨trivial, a53779, trivial, trivial, trivial⟩

theorem a53781 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1344.g53781 ⟨a53780, trivial⟩

theorem a53782 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1344.g53782 ⟨a53781, trivial⟩

theorem a53783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1344.g53783 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53784 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53784 ⟨trivial, a53783, trivial⟩

theorem a53785 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1344.g53785 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53786 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1344.g53786 ⟨a53785, a53784, trivial⟩

theorem a53787 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53787 ⟨trivial, a53786, trivial⟩

theorem a53788 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1344.g53788 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53789 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1344.g53789 ⟨trivial, trivial, trivial, trivial⟩

theorem a53790 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53790 ⟨trivial, a53789, trivial⟩

theorem a53791 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 43 Block1344.g53791 ⟨trivial, a53790, trivial, a53788, trivial, trivial, trivial⟩

theorem a53792 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1344.g53792 ⟨a53791, a53787, trivial, trivial⟩

theorem a53793 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1344.g53793 ⟨a53792, a53782, trivial⟩

theorem a53794 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1344.g53794 ⟨trivial, trivial, trivial⟩

theorem a53795 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53795 ⟨trivial, a53794, trivial⟩

theorem a53796 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1344.g53796 ⟨trivial, trivial, trivial⟩

theorem a53797 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1344.g53797 ⟨a53796, trivial⟩

theorem a53798 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1344.g53798 ⟨trivial, a53797, trivial⟩

theorem a53799 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1344.g53799 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53800 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53800 ⟨trivial, a53799, trivial⟩

theorem a53801 : GoodAt (mkPar 12 5) tab12 [3, 3, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1345.g53801 ⟨a53800, trivial⟩

theorem a53802 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1345.g53802 ⟨trivial, a53801, trivial, trivial, trivial, trivial⟩

theorem a53803 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1345.g53803 ⟨a53802, a53798, trivial, trivial, trivial⟩

theorem a53804 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1345.g53804 ⟨a53803, a53795, trivial, trivial⟩

theorem a53805 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1345.g53805 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53806 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1345.g53806 ⟨a53805, trivial⟩

theorem a53807 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53807 ⟨trivial, a53806, trivial⟩

theorem a53808 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53808 ⟨trivial, a53807, trivial⟩

theorem a53809 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1345.g53809 ⟨trivial, trivial, trivial⟩

theorem a53810 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1345.g53810 ⟨trivial, a53809, trivial, trivial, trivial, trivial, trivial⟩

theorem a53811 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1345.g53811 ⟨a53810, a53808, trivial, trivial, trivial⟩

theorem a53812 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1345.g53812 ⟨a53811, a53804, trivial⟩

theorem a53813 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1345.g53813 ⟨trivial, trivial, trivial⟩

theorem a53814 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1345.g53814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53815 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1345.g53815 ⟨a53814, trivial⟩

theorem a53816 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53816 ⟨trivial, a53815, trivial⟩

theorem a53817 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53817 ⟨trivial, a53816, trivial⟩

theorem a53818 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1345.g53818 ⟨trivial, trivial, a53817, trivial, trivial, trivial, trivial, trivial⟩

theorem a53819 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block1345.g53819 ⟨a53818, trivial, trivial, a53813, trivial⟩

theorem a53820 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1345.g53820 ⟨a53819, a53812, trivial⟩

theorem a53821 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1345.g53821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53822 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1345.g53822 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53823 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1345.g53823 ⟨a53822, a53821, trivial⟩

theorem a53824 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1345.g53824 ⟨trivial, trivial, trivial⟩

theorem a53825 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53825 ⟨trivial, a53824, trivial⟩

theorem a53826 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1345.g53826 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53827 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1345.g53827 ⟨a53826, a53825, a53823, trivial⟩

theorem a53828 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1345.g53828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53829 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53829 ⟨trivial, a53828, trivial⟩

theorem a53830 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1345.g53830 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53831 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1345.g53831 ⟨a53830, a53829, trivial⟩

theorem a53832 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53832 ⟨trivial, a53831, trivial⟩

theorem a53833 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1345.g53833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53834 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1345.g53834 ⟨trivial, trivial, trivial⟩

theorem a53835 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1345.g53835 ⟨trivial, a53834, trivial, trivial⟩

theorem a53836 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53836 ⟨trivial, a53835, trivial⟩

theorem a53837 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53837 ⟨trivial, a53836, trivial⟩

theorem a53838 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1345.g53838 ⟨trivial, a53837, trivial⟩

theorem a53839 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1345.g53839 ⟨trivial, trivial, trivial⟩

theorem a53840 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53840 ⟨trivial, a53839, trivial⟩

theorem a53841 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53841 ⟨trivial, a53840, trivial⟩

theorem a53842 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1346.g53842 ⟨trivial, trivial, trivial, trivial⟩

theorem a53843 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53843 ⟨trivial, a53842, trivial⟩

theorem a53844 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1346.g53844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53845 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1346.g53845 ⟨a53844, a53843, a53841, a53838, trivial, trivial, trivial, a53833, trivial⟩

theorem a53846 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1346.g53846 ⟨a53845, a53832, trivial, trivial, a53827, trivial⟩

theorem a53847 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1346.g53847 ⟨a53846, a53820, trivial⟩

theorem a53848 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1346.g53848 ⟨trivial, trivial, trivial⟩

theorem a53849 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53849 ⟨trivial, a53848, trivial⟩

theorem a53850 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1346.g53850 ⟨a53849, a53847, trivial⟩

theorem a53851 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1346.g53851 ⟨trivial, trivial, trivial⟩

theorem a53852 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1346.g53852 ⟨trivial, a53851, trivial, trivial⟩

theorem a53853 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53853 ⟨trivial, a53852, trivial⟩

theorem a53854 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53854 ⟨trivial, a53853, trivial⟩

theorem a53855 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1346.g53855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53856 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1346.g53856 ⟨a53855, a53854, trivial⟩

theorem a53857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1346.g53857 ⟨trivial, trivial, trivial, trivial⟩

theorem a53858 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53858 ⟨trivial, a53857, trivial⟩

theorem a53859 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1346.g53859 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53860 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1346.g53860 ⟨a53859, a53858, trivial⟩

theorem a53861 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1346.g53861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53862 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53862 ⟨trivial, a53861, trivial⟩

theorem a53863 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1346.g53863 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53864 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1346.g53864 ⟨a53863, a53862, trivial⟩

theorem a53865 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53865 ⟨trivial, a53864, trivial⟩

theorem a53866 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1346.g53866 ⟨trivial, trivial, trivial, trivial⟩

theorem a53867 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1346.g53867 ⟨trivial, trivial, trivial, trivial⟩

theorem a53868 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53868 ⟨trivial, a53867, trivial⟩

theorem a53869 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1346.g53869 ⟨trivial, a53868, trivial, trivial, trivial, a53866, trivial⟩

theorem a53870 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1346.g53870 ⟨a53869, a53865, a53860, trivial⟩

theorem a53871 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53871 ⟨trivial, a53870, trivial⟩

theorem a53872 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1346.g53872 ⟨trivial, trivial, trivial, trivial⟩

theorem a53873 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1346.g53873 ⟨trivial, trivial, trivial, trivial⟩

theorem a53874 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1346.g53874 ⟨trivial, trivial, trivial, trivial⟩

theorem a53875 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53875 ⟨trivial, a53874, trivial⟩

theorem a53876 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1346.g53876 ⟨trivial, a53875, trivial, a53873, trivial⟩

theorem a53877 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1346.g53877 ⟨trivial, a53876, trivial⟩

theorem a53878 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1346.g53878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53879 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1346.g53879 ⟨a53878, a53877, trivial, trivial, trivial, trivial, a53872, trivial⟩

theorem a53880 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1347.g53880 ⟨a53879, a53871, trivial, trivial, trivial, a53856, trivial⟩

theorem a53881 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1347.g53881 ⟨a53880, a53850, a53793, trivial⟩

theorem a53882 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1347.g53882 ⟨trivial, trivial, trivial⟩

theorem a53883 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53883 ⟨trivial, a53882, trivial⟩

theorem a53884 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1347.g53884 ⟨trivial, trivial, a53883, trivial⟩

theorem a53885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1347.g53885 ⟨trivial, trivial, trivial⟩

theorem a53886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1347.g53886 ⟨a53885, trivial⟩

theorem a53887 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53887 ⟨trivial, a53886, trivial⟩

theorem a53888 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1347.g53888 ⟨trivial, a53887, trivial, trivial⟩

theorem a53889 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1347.g53889 ⟨a53888, trivial⟩

theorem a53890 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1347.g53890 ⟨trivial, trivial, trivial, trivial⟩

theorem a53891 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1347.g53891 ⟨trivial, trivial, a53890, trivial, trivial, trivial, trivial⟩

theorem a53892 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1347.g53892 ⟨a53891, trivial, trivial⟩

theorem a53893 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1347.g53893 ⟨a53892, a53889, trivial⟩

theorem a53894 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1347.g53894 ⟨trivial, trivial, trivial⟩

theorem a53895 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53895 ⟨trivial, a53894, trivial⟩

theorem a53896 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1347.g53896 ⟨trivial, trivial, trivial⟩

theorem a53897 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53897 ⟨trivial, a53896, trivial⟩

theorem a53898 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1347.g53898 ⟨trivial, trivial, trivial, trivial⟩

theorem a53899 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1347.g53899 ⟨a53898, trivial⟩

theorem a53900 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1347.g53900 ⟨trivial, a53899, trivial, trivial⟩

theorem a53901 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1347.g53901 ⟨trivial, trivial, a53900, trivial⟩

theorem a53902 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 119 Block1347.g53902 ⟨trivial, trivial, trivial, a53901, trivial, trivial, trivial, trivial⟩

theorem a53903 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1347.g53903 ⟨a53902, a53897, trivial, trivial, a53895, trivial⟩

theorem a53904 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1347.g53904 ⟨a53903, a53893, trivial⟩

theorem a53905 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1347.g53905 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53906 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1347.g53906 ⟨a53905, trivial⟩

theorem a53907 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53907 ⟨trivial, a53906, trivial⟩

theorem a53908 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53908 ⟨trivial, a53907, trivial⟩

theorem a53909 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1347.g53909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53910 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1347.g53910 ⟨a53909, a53908, trivial, trivial, trivial⟩

theorem a53911 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1347.g53911 ⟨a53910, trivial, trivial⟩

theorem a53912 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1347.g53912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1347.g53913 ⟨a53912, trivial, trivial, trivial, trivial⟩

theorem a53914 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1347.g53914 ⟨a53913, a53911, trivial⟩

theorem a53915 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1347.g53915 ⟨trivial, trivial, trivial, trivial⟩

theorem a53916 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1347.g53916 ⟨trivial, trivial, trivial, trivial⟩

theorem a53917 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53917 ⟨trivial, a53916, trivial⟩

theorem a53918 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53918 ⟨trivial, a53917, trivial⟩

theorem a53919 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 2, 0, 5, 3, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1347.g53919 ⟨trivial, a53918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
