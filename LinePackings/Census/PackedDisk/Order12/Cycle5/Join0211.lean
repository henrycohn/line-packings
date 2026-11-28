module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0844
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0845
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0846
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0847
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0210

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a33760 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0844.g33760 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33761 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0844.g33761 ⟨a33760, a33759, trivial, trivial, trivial, trivial, trivial, a33756, trivial⟩

theorem a33762 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0844.g33762 ⟨a33761, a33754, trivial, trivial⟩

theorem a33763 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33763 ⟨trivial, a33762, trivial⟩

theorem a33764 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0844.g33764 ⟨trivial, trivial, trivial⟩

theorem a33765 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33765 ⟨trivial, a33764, trivial⟩

theorem a33766 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0844.g33766 ⟨trivial, a33765, trivial, trivial⟩

theorem a33767 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0844.g33767 ⟨trivial, trivial, trivial, trivial⟩

theorem a33768 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0844.g33768 ⟨trivial, trivial, a33767, trivial⟩

theorem a33769 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33769 ⟨trivial, a33768, trivial⟩

theorem a33770 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0844.g33770 ⟨trivial, a33769, trivial, trivial, trivial⟩

theorem a33771 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0844.g33771 ⟨a33770, trivial⟩

theorem a33772 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0844.g33772 ⟨trivial, a33771, trivial, trivial, trivial, a33766, trivial⟩

theorem a33773 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0844.g33773 ⟨a33772, a33763, trivial, trivial, trivial, a33746, trivial⟩

theorem a33774 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0844.g33774 ⟨a33773, a33738, a33685, trivial, trivial⟩

theorem a33775 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0844.g33775 ⟨a33774, trivial, trivial⟩

theorem a33776 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0844.g33776 ⟨trivial, trivial, trivial, trivial⟩

theorem a33777 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0844.g33777 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33778 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 62 Block0844.g33778 ⟨a33777, trivial, trivial, trivial, trivial, trivial, a33776, trivial⟩

theorem a33779 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0844.g33779 ⟨a33778, trivial, trivial, trivial⟩

theorem a33780 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0844.g33780 ⟨trivial, trivial, trivial⟩

theorem a33781 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0844.g33781 ⟨trivial, a33780, trivial, trivial⟩

theorem a33782 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33782 ⟨trivial, a33781, trivial⟩

theorem a33783 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0844.g33783 ⟨trivial, a33782, trivial, trivial⟩

theorem a33784 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33784 ⟨trivial, a33783, trivial⟩

theorem a33785 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0844.g33785 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33786 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0844.g33786 ⟨a33785, trivial, trivial⟩

theorem a33787 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33787 ⟨trivial, a33786, trivial⟩

theorem a33788 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0844.g33788 ⟨trivial, a33787, trivial, trivial⟩

theorem a33789 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0844.g33789 ⟨trivial, trivial, trivial⟩

theorem a33790 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0844.g33790 ⟨trivial, trivial, a33789, trivial⟩

theorem a33791 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0844.g33791 ⟨trivial, trivial, trivial, trivial⟩

theorem a33792 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33792 ⟨trivial, a33791, trivial⟩

theorem a33793 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33793 ⟨trivial, a33792, trivial⟩

theorem a33794 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0844.g33794 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33795 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0844.g33795 ⟨a33794, a33793, trivial, trivial, trivial, trivial, a33790, trivial⟩

theorem a33796 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0844.g33796 ⟨a33795, trivial, trivial⟩

theorem a33797 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0844.g33797 ⟨trivial, a33796, trivial⟩

theorem a33798 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0844.g33798 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33799 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0844.g33799 ⟨trivial, trivial, trivial⟩

theorem a33800 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33800 ⟨trivial, a33799, trivial⟩

theorem a33801 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0845.g33801 ⟨trivial, a33800, trivial, trivial⟩

theorem a33802 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33802 ⟨trivial, a33801, trivial⟩

theorem a33803 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 10 766 Block0845.g33803 ⟨trivial, a33802, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a33798, trivial⟩

theorem a33804 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0845.g33804 ⟨a33803, a33797, a33788, a33784, trivial, trivial, a33779, trivial⟩

theorem a33805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0845.g33805 ⟨a33804, trivial, trivial⟩

theorem a33806 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0845.g33806 ⟨trivial, trivial, trivial, trivial⟩

theorem a33807 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33807 ⟨trivial, a33806, trivial⟩

theorem a33808 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0845.g33808 ⟨trivial, trivial, trivial, trivial⟩

theorem a33809 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0845.g33809 ⟨trivial, trivial, trivial, trivial, a33808, trivial⟩

theorem a33810 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0845.g33810 ⟨a33809, a33807, trivial⟩

theorem a33811 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0845.g33811 ⟨trivial, trivial, trivial, trivial⟩

theorem a33812 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0845.g33812 ⟨trivial, trivial, trivial, trivial, trivial, a33811, trivial⟩

theorem a33813 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0845.g33813 ⟨a33812, trivial, a33810, trivial⟩

theorem a33814 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0845.g33814 ⟨trivial, trivial, trivial⟩

theorem a33815 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33815 ⟨trivial, a33814, trivial⟩

theorem a33816 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33816 ⟨trivial, a33815, trivial⟩

theorem a33817 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33817 ⟨trivial, a33816, trivial⟩

theorem a33818 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0845.g33818 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33819 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0845.g33819 ⟨a33818, trivial, trivial⟩

theorem a33820 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0845.g33820 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33821 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0845.g33821 ⟨a33820, a33819, trivial⟩

theorem a33822 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33822 ⟨trivial, a33821, trivial⟩

theorem a33823 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0845.g33823 ⟨trivial, trivial, trivial, trivial⟩

theorem a33824 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0845.g33824 ⟨trivial, trivial, a33823, trivial⟩

theorem a33825 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0845.g33825 ⟨trivial, trivial, trivial, a33824, trivial⟩

theorem a33826 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0845.g33826 ⟨trivial, trivial, trivial, trivial⟩

theorem a33827 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0845.g33827 ⟨trivial, trivial, a33826, trivial⟩

theorem a33828 : GoodAt (mkPar 12 5) tab12 [6, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33828 ⟨trivial, a33827, trivial⟩

theorem a33829 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0845.g33829 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33830 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0845.g33830 ⟨a33829, a33828, trivial, trivial, trivial, trivial, trivial, a33825, trivial⟩

theorem a33831 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0845.g33831 ⟨a33830, a33822, a33817, trivial, trivial, trivial, a33813, trivial⟩

theorem a33832 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0845.g33832 ⟨a33831, trivial, trivial⟩

theorem a33833 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0845.g33833 ⟨trivial, a33832, trivial⟩

theorem a33834 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0845.g33834 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33835 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0845.g33835 ⟨a33834, trivial, trivial, trivial⟩

theorem a33836 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0845.g33836 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33837 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0845.g33837 ⟨a33836, trivial, trivial⟩

theorem a33838 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0845.g33838 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33839 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0845.g33839 ⟨a33838, a33837, trivial⟩

theorem a33840 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33840 ⟨trivial, a33839, trivial⟩

theorem a33841 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0846.g33841 ⟨trivial, trivial, trivial⟩

theorem a33842 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0846.g33842 ⟨trivial, trivial, a33841, trivial⟩

theorem a33843 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0846.g33843 ⟨trivial, trivial, trivial, trivial⟩

theorem a33844 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0846.g33844 ⟨trivial, trivial, a33843, trivial⟩

theorem a33845 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33845 ⟨trivial, a33844, trivial⟩

theorem a33846 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0846.g33846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33847 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0846.g33847 ⟨a33846, a33845, trivial, trivial, trivial, trivial, trivial, a33842, trivial⟩

theorem a33848 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0846.g33848 ⟨a33847, a33840, trivial, trivial⟩

theorem a33849 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33849 ⟨trivial, a33848, trivial⟩

theorem a33850 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0846.g33850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33851 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33851 ⟨trivial, a33850, trivial⟩

theorem a33852 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0846.g33852 ⟨trivial, a33851, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33853 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0846.g33853 ⟨a33852, a33849, trivial, trivial, trivial, trivial, a33835, trivial⟩

theorem a33854 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0846.g33854 ⟨a33853, a33833, trivial, trivial⟩

theorem a33855 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0846.g33855 ⟨trivial, trivial, trivial, trivial⟩

theorem a33856 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33856 ⟨trivial, a33855, trivial⟩

theorem a33857 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0846.g33857 ⟨a33856, a33854, trivial⟩

theorem a33858 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0846.g33858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33859 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0846.g33859 ⟨a33858, trivial, trivial⟩

theorem a33860 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33860 ⟨trivial, a33859, trivial⟩

theorem a33861 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0846.g33861 ⟨trivial, trivial, trivial, trivial⟩

theorem a33862 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33862 ⟨trivial, a33861, trivial⟩

theorem a33863 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0846.g33863 ⟨trivial, a33862, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33864 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0846.g33864 ⟨a33863, a33860, trivial, trivial⟩

theorem a33865 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0846.g33865 ⟨trivial, trivial, trivial, trivial⟩

theorem a33866 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0846.g33866 ⟨trivial, trivial, trivial⟩

theorem a33867 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0846.g33867 ⟨trivial, trivial, a33866, trivial⟩

theorem a33868 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0846.g33868 ⟨trivial, trivial, trivial, trivial⟩

theorem a33869 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0846.g33869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33870 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 94 Block0846.g33870 ⟨a33869, trivial, a33868, trivial, trivial, trivial, trivial, a33867, trivial⟩

theorem a33871 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0846.g33871 ⟨a33870, trivial, trivial, trivial⟩

theorem a33872 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33872 ⟨trivial, a33871, trivial⟩

theorem a33873 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0846.g33873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33874 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33874 ⟨trivial, a33873, trivial⟩

theorem a33875 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0846.g33875 ⟨trivial, a33874, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33876 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0846.g33876 ⟨a33875, a33872, a33865, trivial, trivial⟩

theorem a33877 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33877 ⟨trivial, a33876, trivial⟩

theorem a33878 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0846.g33878 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33879 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0846.g33879 ⟨trivial, a33878, trivial⟩

theorem a33880 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0847.g33880 ⟨trivial, a33879, trivial, trivial, trivial, trivial⟩

theorem a33881 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33881 ⟨trivial, a33880, trivial⟩

theorem a33882 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0847.g33882 ⟨trivial, a33881, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33883 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0847.g33883 ⟨a33882, a33877, trivial, trivial, trivial, a33864, trivial⟩

theorem a33884 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0847.g33884 ⟨a33883, a33857, trivial, trivial, a33805, trivial⟩

theorem a33885 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0847.g33885 ⟨a33884, a33775, trivial⟩

theorem a33886 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0847.g33886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33887 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0847.g33887 ⟨a33886, trivial, trivial⟩

theorem a33888 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0847.g33888 ⟨trivial, trivial, trivial, trivial⟩

theorem a33889 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33889 ⟨trivial, a33888, trivial⟩

theorem a33890 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0847.g33890 ⟨trivial, a33889, trivial, trivial⟩

theorem a33891 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33891 ⟨trivial, a33890, trivial⟩

theorem a33892 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0847.g33892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33893 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0847.g33893 ⟨a33892, trivial, trivial⟩

theorem a33894 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33894 ⟨trivial, a33893, trivial⟩

theorem a33895 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0847.g33895 ⟨trivial, a33894, trivial, trivial⟩

theorem a33896 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0847.g33896 ⟨trivial, trivial, trivial⟩

theorem a33897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0847.g33897 ⟨trivial, trivial, a33896, trivial⟩

theorem a33898 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0847.g33898 ⟨trivial, trivial, trivial⟩

theorem a33899 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33899 ⟨trivial, a33898, trivial⟩

theorem a33900 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33900 ⟨trivial, a33899, trivial⟩

theorem a33901 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0847.g33901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33902 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0847.g33902 ⟨a33901, a33900, trivial, trivial, trivial, trivial, a33897, trivial⟩

theorem a33903 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0847.g33903 ⟨a33902, trivial, trivial⟩

theorem a33904 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33904 ⟨trivial, a33903, trivial⟩

theorem a33905 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0847.g33905 ⟨trivial, trivial, trivial⟩

theorem a33906 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0847.g33906 ⟨trivial, a33905, trivial, trivial⟩

theorem a33907 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33907 ⟨trivial, a33906, trivial⟩

theorem a33908 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block0847.g33908 ⟨trivial, a33907, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33909 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block0847.g33909 ⟨a33908, a33904, a33895, a33891, trivial, trivial, a33887, trivial⟩

theorem a33910 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0847.g33910 ⟨a33909, trivial, trivial⟩

theorem a33911 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0847.g33911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33912 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0847.g33912 ⟨a33911, trivial, trivial, trivial⟩

theorem a33913 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0847.g33913 ⟨trivial, trivial, trivial, trivial⟩

theorem a33914 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33914 ⟨trivial, a33913, trivial⟩

theorem a33915 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0847.g33915 ⟨trivial, a33914, trivial, trivial⟩

theorem a33916 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33916 ⟨trivial, a33915, trivial⟩

theorem a33917 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0847.g33917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33918 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0847.g33918 ⟨a33917, trivial, trivial⟩

theorem a33919 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0847.g33919 ⟨trivial, a33918, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
