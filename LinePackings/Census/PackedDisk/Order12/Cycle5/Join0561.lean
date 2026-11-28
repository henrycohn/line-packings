module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2244
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2245
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2246
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2247
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0560

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a89760 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2244.g89760 ⟨trivial, trivial, trivial, trivial⟩

theorem a89761 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2244.g89761 ⟨trivial, trivial, trivial, trivial⟩

theorem a89762 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2244.g89762 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89763 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2244.g89763 ⟨a89762, a89761, trivial, trivial, a89760, trivial⟩

theorem a89764 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2244.g89764 ⟨a89763, a89759, trivial⟩

theorem a89765 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2244.g89765 ⟨a89764, trivial⟩

theorem a89766 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2244.g89766 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89767 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2244.g89767 ⟨a89766, trivial, trivial, trivial⟩

theorem a89768 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2244.g89768 ⟨trivial, trivial, trivial, trivial⟩

theorem a89769 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2244.g89769 ⟨trivial, trivial, trivial, trivial⟩

theorem a89770 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2244.g89770 ⟨trivial, a89769, trivial⟩

theorem a89771 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2244.g89771 ⟨trivial, a89770, a89768, trivial⟩

theorem a89772 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2244.g89772 ⟨trivial, trivial, trivial, trivial⟩

theorem a89773 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2244.g89773 ⟨a89772, trivial⟩

theorem a89774 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2244.g89774 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89775 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2244.g89775 ⟨a89774, a89773, a89771, trivial, trivial, trivial, a89767, trivial⟩

theorem a89776 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2244.g89776 ⟨a89775, a89765, a89752, a89743, trivial⟩

theorem a89777 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2244.g89777 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89778 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2244.g89778 ⟨trivial, a89777, trivial⟩

theorem a89779 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2244.g89779 ⟨a89778, a89776, trivial⟩

theorem a89780 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2244.g89780 ⟨a89779, a89727, trivial⟩

theorem a89781 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2244.g89781 ⟨trivial, trivial, trivial, trivial⟩

theorem a89782 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2244.g89782 ⟨a89781, trivial⟩

theorem a89783 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2244.g89783 ⟨a89782, trivial⟩

theorem a89784 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2244.g89784 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89785 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2244.g89785 ⟨trivial, trivial, trivial, trivial⟩

theorem a89786 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2244.g89786 ⟨trivial, a89785, trivial⟩

theorem a89787 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2244.g89787 ⟨a89786, trivial⟩

theorem a89788 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2244.g89788 ⟨trivial, a89787, trivial, trivial, trivial⟩

theorem a89789 : GoodAt (mkPar 12 5) tab12 [5, 1, 1, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2244.g89789 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89790 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 19 Block2244.g89790 ⟨a89789, trivial, a89788, a89784, trivial, trivial, trivial⟩

theorem a89791 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2244.g89791 ⟨a89790, trivial, trivial⟩

theorem a89792 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2244.g89792 ⟨a89791, a89783, trivial⟩

theorem a89793 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2244.g89793 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89794 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2244.g89794 ⟨trivial, a89793, trivial⟩

theorem a89795 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2244.g89795 ⟨trivial, a89794, trivial⟩

theorem a89796 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2244.g89796 ⟨trivial, a89795, trivial⟩

theorem a89797 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2244.g89797 ⟨a89796, trivial⟩

theorem a89798 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2244.g89798 ⟨trivial, a89797, trivial, trivial, trivial⟩

theorem a89799 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2244.g89799 ⟨trivial, trivial, a89798, trivial⟩

theorem a89800 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2245.g89800 ⟨trivial, trivial, trivial, trivial⟩

theorem a89801 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2245.g89801 ⟨a89800, trivial⟩

theorem a89802 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2245.g89802 ⟨trivial, a89801, trivial, trivial⟩

theorem a89803 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2245.g89803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89804 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2245.g89804 ⟨a89803, a89802, trivial⟩

theorem a89805 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2245.g89805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89806 : GoodAt (mkPar 12 5) tab12 [4, 3, 2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2245.g89806 ⟨a89805, trivial⟩

theorem a89807 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2245.g89807 ⟨a89806, trivial, trivial, trivial, trivial, trivial⟩

theorem a89808 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2245.g89808 ⟨a89807, trivial, trivial, trivial, trivial⟩

theorem a89809 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2245.g89809 ⟨a89808, a89804, a89799, trivial⟩

theorem a89810 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2245.g89810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89811 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2245.g89811 ⟨a89810, a89809, trivial⟩

theorem a89812 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2245.g89812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89813 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2245.g89813 ⟨a89812, a89811, trivial⟩

theorem a89814 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2245.g89814 ⟨trivial, trivial, trivial⟩

theorem a89815 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2245.g89815 ⟨trivial, trivial, a89814, trivial⟩

theorem a89816 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2245.g89816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89817 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2245.g89817 ⟨a89816, trivial, trivial, trivial, a89815, trivial⟩

theorem a89818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2245.g89818 ⟨a89817, a89813, trivial⟩

theorem a89819 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2245.g89819 ⟨trivial, trivial, trivial⟩

theorem a89820 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 3, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2245.g89820 ⟨trivial, trivial, trivial⟩

theorem a89821 : GoodAt (mkPar 12 5) tab12 [2, 1, 3, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2245.g89821 ⟨trivial, a89820, trivial⟩

theorem a89822 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2245.g89822 ⟨trivial, a89821, trivial, a89819, trivial⟩

theorem a89823 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2245.g89823 ⟨trivial, trivial, trivial⟩

theorem a89824 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2245.g89824 ⟨trivial, a89823, trivial⟩

theorem a89825 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2245.g89825 ⟨trivial, a89824, trivial, a89822, trivial, trivial⟩

theorem a89826 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2245.g89826 ⟨trivial, trivial, trivial⟩

theorem a89827 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2245.g89827 ⟨trivial, a89826, trivial⟩

theorem a89828 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2245.g89828 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89829 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2245.g89829 ⟨a89828, trivial, trivial⟩

theorem a89830 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2245.g89830 ⟨trivial, a89829, trivial⟩

theorem a89831 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2245.g89831 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89832 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2245.g89832 ⟨a89831, a89830, trivial⟩

theorem a89833 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2245.g89833 ⟨trivial, a89832, trivial⟩

theorem a89834 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2245.g89834 ⟨trivial, a89833, trivial, a89827, trivial⟩

theorem a89835 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2245.g89835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89836 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2245.g89836 ⟨trivial, trivial, a89835, trivial⟩

theorem a89837 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2245.g89837 ⟨trivial, trivial, trivial, trivial⟩

theorem a89838 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2245.g89838 ⟨a89837, trivial⟩

theorem a89839 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2245.g89839 ⟨trivial, a89838, trivial, trivial⟩

theorem a89840 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89840 ⟨trivial, a89839, trivial⟩

theorem a89841 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 2, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2246.g89841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89842 : GoodAt (mkPar 12 5) tab12 [4, 3, 2, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2246.g89842 ⟨a89841, trivial⟩

theorem a89843 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2246.g89843 ⟨a89842, trivial, trivial, trivial, trivial, trivial⟩

theorem a89844 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2246.g89844 ⟨a89843, trivial, trivial, trivial, trivial⟩

theorem a89845 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2246.g89845 ⟨a89844, a89840, a89836, trivial⟩

theorem a89846 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2246.g89846 ⟨trivial, trivial, trivial, trivial⟩

theorem a89847 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2246.g89847 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89848 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2246.g89848 ⟨a89847, trivial⟩

theorem a89849 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block2246.g89849 ⟨a89848, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89850 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2246.g89850 ⟨a89849, a89846, trivial, trivial, trivial⟩

theorem a89851 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2246.g89851 ⟨a89850, a89845, trivial⟩

theorem a89852 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2246.g89852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89853 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2246.g89853 ⟨a89852, trivial, trivial, trivial, trivial⟩

theorem a89854 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2246.g89854 ⟨a89853, a89851, trivial⟩

theorem a89855 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2246.g89855 ⟨trivial, trivial, trivial⟩

theorem a89856 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2246.g89856 ⟨trivial, trivial, a89855, trivial⟩

theorem a89857 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2246.g89857 ⟨trivial, trivial, trivial⟩

theorem a89858 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89858 ⟨trivial, a89857, trivial⟩

theorem a89859 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2246.g89859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89860 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2246.g89860 ⟨a89859, a89858, trivial, trivial, a89856, trivial⟩

theorem a89861 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2246.g89861 ⟨a89860, a89854, trivial⟩

theorem a89862 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89862 ⟨trivial, a89861, trivial⟩

theorem a89863 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2246.g89863 ⟨trivial, trivial, trivial⟩

theorem a89864 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2246.g89864 ⟨trivial, a89863, trivial, trivial⟩

theorem a89865 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89865 ⟨trivial, a89864, trivial⟩

theorem a89866 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89866 ⟨trivial, a89865, trivial⟩

theorem a89867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2246.g89867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89868 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89868 ⟨trivial, a89867, trivial⟩

theorem a89869 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89869 ⟨trivial, a89868, trivial⟩

theorem a89870 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89870 ⟨trivial, a89869, trivial⟩

theorem a89871 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2246.g89871 ⟨trivial, a89870, a89866, trivial⟩

theorem a89872 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 4, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2246.g89872 ⟨trivial, trivial, trivial, trivial⟩

theorem a89873 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 4, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2246.g89873 ⟨trivial, trivial, trivial, trivial⟩

theorem a89874 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 4, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2246.g89874 ⟨trivial, a89873, trivial⟩

theorem a89875 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2246.g89875 ⟨trivial, a89874, a89872, trivial⟩

theorem a89876 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2246.g89876 ⟨a89875, trivial⟩

theorem a89877 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2246.g89877 ⟨trivial, a89876, trivial, trivial, trivial⟩

theorem a89878 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 29 Block2246.g89878 ⟨trivial, trivial, trivial, a89877, trivial, trivial⟩

theorem a89879 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2246.g89879 ⟨trivial, trivial, trivial, trivial⟩

theorem a89880 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89880 ⟨trivial, a89879, trivial⟩

theorem a89881 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2247.g89881 ⟨trivial, a89880, trivial, trivial, trivial⟩

theorem a89882 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2247.g89882 ⟨trivial, trivial, trivial, trivial⟩

theorem a89883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89883 ⟨trivial, a89882, trivial⟩

theorem a89884 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89884 ⟨trivial, a89883, trivial⟩

theorem a89885 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2247.g89885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89886 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89886 ⟨trivial, a89885, trivial⟩

theorem a89887 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89887 ⟨trivial, a89886, trivial⟩

theorem a89888 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89888 ⟨trivial, a89887, trivial⟩

theorem a89889 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2247.g89889 ⟨trivial, a89888, a89884, trivial⟩

theorem a89890 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89890 ⟨trivial, a89889, trivial⟩

theorem a89891 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2247.g89891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89892 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 78 Block2247.g89892 ⟨a89891, a89890, trivial, a89881, a89878, trivial, trivial, trivial, a89871, trivial⟩

theorem a89893 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2247.g89893 ⟨a89892, a89862, a89834, a89825, trivial, trivial, a89818, trivial⟩

theorem a89894 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2247.g89894 ⟨a89893, a89792, trivial⟩

theorem a89895 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2247.g89895 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2247.g89896 ⟨a89895, trivial, trivial⟩

theorem a89897 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2247.g89897 ⟨trivial, trivial, trivial⟩

theorem a89898 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89898 ⟨trivial, a89897, trivial⟩

theorem a89899 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2247.g89899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89900 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2247.g89900 ⟨a89899, a89898, trivial⟩

theorem a89901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2247.g89901 ⟨trivial, trivial, trivial⟩

theorem a89902 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2247.g89902 ⟨a89901, trivial⟩

theorem a89903 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89903 ⟨trivial, a89902, trivial⟩

theorem a89904 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89904 ⟨trivial, a89903, trivial⟩

theorem a89905 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2247.g89905 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89906 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2247.g89906 ⟨a89905, a89904, trivial⟩

theorem a89907 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89907 ⟨trivial, a89906, trivial⟩

theorem a89908 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2247.g89908 ⟨trivial, a89907, trivial, a89900, trivial⟩

theorem a89909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2247.g89909 ⟨trivial, trivial, trivial⟩

theorem a89910 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2247.g89910 ⟨a89909, trivial⟩

theorem a89911 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89911 ⟨trivial, a89910, trivial⟩

theorem a89912 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89912 ⟨trivial, a89911, trivial⟩

theorem a89913 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2247.g89913 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89914 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2247.g89914 ⟨a89913, a89912, trivial⟩

theorem a89915 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2247.g89915 ⟨trivial, a89914, trivial⟩

theorem a89916 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2247.g89916 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89917 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 4 Block2247.g89917 ⟨a89916, a89915, trivial, a89908, a89896, trivial⟩

theorem a89918 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2247.g89918 ⟨trivial, trivial, trivial, trivial⟩

theorem a89919 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 2, 0, 4, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2247.g89919 ⟨a89918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
