module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0820
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0821
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0822
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0823
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0204

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a32800 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0820.g32800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32801 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0820.g32801 ⟨a32800, a32799, a32797, trivial, trivial, trivial, a32792, trivial⟩

theorem a32802 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0820.g32802 ⟨a32801, a32788, trivial, trivial⟩

theorem a32803 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0820.g32803 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32804 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0820.g32804 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32805 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32805 ⟨trivial, a32804, trivial⟩

theorem a32806 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32806 ⟨trivial, a32805, trivial⟩

theorem a32807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0820.g32807 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32808 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0820.g32808 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32807, trivial⟩

theorem a32809 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0820.g32809 ⟨a32808, a32806, a32803, trivial⟩

theorem a32810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32810 ⟨trivial, a32809, trivial⟩

theorem a32811 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32811 ⟨trivial, a32810, trivial⟩

theorem a32812 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0820.g32812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32813 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0820.g32813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32814 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32814 ⟨trivial, a32813, trivial⟩

theorem a32815 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32815 ⟨trivial, a32814, trivial⟩

theorem a32816 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0820.g32816 ⟨trivial, trivial, trivial, trivial⟩

theorem a32817 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0820.g32817 ⟨a32816, trivial⟩

theorem a32818 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 78 Block0820.g32818 ⟨trivial, a32817, a32815, trivial, trivial, trivial, a32812, trivial⟩

theorem a32819 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0820.g32819 ⟨a32818, a32811, trivial, trivial⟩

theorem a32820 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32820 ⟨trivial, a32819, trivial⟩

theorem a32821 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0820.g32821 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32822 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0820.g32822 ⟨trivial, trivial, trivial, a32821, trivial⟩

theorem a32823 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0820.g32823 ⟨trivial, trivial, trivial⟩

theorem a32824 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0820.g32824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32825 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0820.g32825 ⟨a32824, a32823, trivial, trivial⟩

theorem a32826 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32826 ⟨trivial, a32825, trivial⟩

theorem a32827 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0820.g32827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32828 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0820.g32828 ⟨a32827, a32826, a32822, trivial, trivial⟩

theorem a32829 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0820.g32829 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32830 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32830 ⟨trivial, a32829, trivial⟩

theorem a32831 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0820.g32831 ⟨trivial, a32830, trivial, trivial, trivial⟩

theorem a32832 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32832 ⟨trivial, a32831, trivial⟩

theorem a32833 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0820.g32833 ⟨trivial, a32832, trivial, trivial⟩

theorem a32834 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0820.g32834 ⟨trivial, trivial, trivial, trivial⟩

theorem a32835 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0820.g32835 ⟨trivial, trivial, trivial, trivial⟩

theorem a32836 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32836 ⟨trivial, a32835, trivial⟩

theorem a32837 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0820.g32837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32838 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0820.g32838 ⟨a32837, a32836, a32834, trivial, trivial⟩

theorem a32839 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0820.g32839 ⟨trivial, a32838, trivial⟩

theorem a32840 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0821.g32840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32841 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0821.g32841 ⟨a32840, a32839, a32833, trivial, trivial, a32828, trivial⟩

theorem a32842 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0821.g32842 ⟨a32841, a32820, a32802, trivial⟩

theorem a32843 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0821.g32843 ⟨trivial, trivial, trivial, trivial⟩

theorem a32844 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0821.g32844 ⟨trivial, a32843, trivial⟩

theorem a32845 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0821.g32845 ⟨a32844, a32842, trivial⟩

theorem a32846 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0821.g32846 ⟨trivial, trivial, trivial, trivial⟩

theorem a32847 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0821.g32847 ⟨trivial, trivial, a32846, trivial⟩

theorem a32848 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0821.g32848 ⟨trivial, trivial, trivial, trivial⟩

theorem a32849 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0821.g32849 ⟨trivial, trivial, a32848, trivial⟩

theorem a32850 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0821.g32850 ⟨trivial, a32849, trivial⟩

theorem a32851 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0821.g32851 ⟨trivial, a32850, a32847, trivial⟩

theorem a32852 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0821.g32852 ⟨a32851, a32845, a32773, trivial⟩

theorem a32853 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0821.g32853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32854 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0821.g32854 ⟨a32853, trivial, trivial, trivial⟩

theorem a32855 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0821.g32855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32856 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0821.g32856 ⟨a32855, trivial, trivial, trivial, trivial⟩

theorem a32857 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0821.g32857 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32858 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0821.g32858 ⟨trivial, a32857, trivial⟩

theorem a32859 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0821.g32859 ⟨trivial, a32858, trivial⟩

theorem a32860 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0821.g32860 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32861 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0821.g32861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32860, trivial⟩

theorem a32862 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0821.g32862 ⟨a32861, a32859, a32856, trivial⟩

theorem a32863 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0821.g32863 ⟨trivial, trivial, trivial, trivial⟩

theorem a32864 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0821.g32864 ⟨a32863, trivial, a32862, trivial⟩

theorem a32865 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0821.g32865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32866 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0821.g32866 ⟨a32865, a32864, a32854, trivial⟩

theorem a32867 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0821.g32867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32868 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0821.g32868 ⟨trivial, trivial, trivial, trivial⟩

theorem a32869 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0821.g32869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32870 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0821.g32870 ⟨a32869, a32868, a32867, trivial⟩

theorem a32871 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0821.g32871 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32872 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0821.g32872 ⟨trivial, trivial, trivial, a32871, trivial⟩

theorem a32873 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0821.g32873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32874 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0821.g32874 ⟨trivial, trivial, a32873, trivial⟩

theorem a32875 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0821.g32875 ⟨trivial, trivial, a32874, trivial, trivial⟩

theorem a32876 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0821.g32876 ⟨trivial, trivial, trivial, trivial⟩

theorem a32877 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0821.g32877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32878 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0821.g32878 ⟨trivial, trivial, a32877, trivial⟩

theorem a32879 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0821.g32879 ⟨trivial, a32878, trivial⟩

theorem a32880 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0822.g32880 ⟨trivial, a32879, a32876, trivial⟩

theorem a32881 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0822.g32881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32882 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0822.g32882 ⟨a32881, a32880, a32875, a32872, trivial, trivial, a32870, trivial⟩

theorem a32883 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0822.g32883 ⟨a32882, a32866, trivial, trivial⟩

theorem a32884 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0822.g32884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32885 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0822.g32885 ⟨a32884, trivial, trivial, trivial, trivial⟩

theorem a32886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0822.g32886 ⟨trivial, trivial, trivial⟩

theorem a32887 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32887 ⟨trivial, a32886, trivial⟩

theorem a32888 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0822.g32888 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32889 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0822.g32889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a32888, trivial⟩

theorem a32890 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0822.g32890 ⟨a32889, a32887, a32885, trivial⟩

theorem a32891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32891 ⟨trivial, a32890, trivial⟩

theorem a32892 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32892 ⟨trivial, a32891, trivial⟩

theorem a32893 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0822.g32893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32894 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0822.g32894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32895 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32895 ⟨trivial, a32894, trivial⟩

theorem a32896 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32896 ⟨trivial, a32895, trivial⟩

theorem a32897 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0822.g32897 ⟨trivial, trivial, trivial, trivial⟩

theorem a32898 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0822.g32898 ⟨a32897, trivial⟩

theorem a32899 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0822.g32899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32900 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0822.g32900 ⟨a32899, a32898, a32896, trivial, trivial, trivial, a32893, trivial⟩

theorem a32901 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0822.g32901 ⟨a32900, a32892, trivial, trivial⟩

theorem a32902 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0822.g32902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32903 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0822.g32903 ⟨a32902, trivial, trivial, trivial, trivial⟩

theorem a32904 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0822.g32904 ⟨trivial, trivial, trivial⟩

theorem a32905 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0822.g32905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32906 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0822.g32906 ⟨a32905, a32904, a32903, trivial⟩

theorem a32907 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32907 ⟨trivial, a32906, trivial⟩

theorem a32908 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32908 ⟨trivial, a32907, trivial⟩

theorem a32909 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0822.g32909 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32910 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0822.g32910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32911 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32911 ⟨trivial, a32910, trivial⟩

theorem a32912 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32912 ⟨trivial, a32911, trivial⟩

theorem a32913 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0822.g32913 ⟨trivial, trivial, trivial, trivial⟩

theorem a32914 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32914 ⟨trivial, a32913, trivial⟩

theorem a32915 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 78 Block0822.g32915 ⟨trivial, a32914, a32912, trivial, trivial, trivial, a32909, trivial⟩

theorem a32916 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0822.g32916 ⟨a32915, a32908, trivial, trivial⟩

theorem a32917 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0822.g32917 ⟨trivial, a32916, trivial⟩

theorem a32918 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0822.g32918 ⟨trivial, trivial, trivial, trivial⟩

theorem a32919 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0822.g32919 ⟨a32918, a32917, a32901, trivial⟩

theorem a32920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0823.g32920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32921 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0823.g32921 ⟨trivial, trivial, trivial, a32920, trivial⟩

theorem a32922 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0823.g32922 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32923 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0823.g32923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32924 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0823.g32924 ⟨a32923, trivial, a32922, trivial⟩

theorem a32925 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0823.g32925 ⟨trivial, a32924, trivial⟩

theorem a32926 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0823.g32926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32927 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0823.g32927 ⟨a32926, a32925, a32921, trivial, trivial⟩

theorem a32928 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0823.g32928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32929 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0823.g32929 ⟨trivial, a32928, trivial⟩

theorem a32930 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0823.g32930 ⟨trivial, a32929, trivial, trivial, trivial⟩

theorem a32931 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0823.g32931 ⟨trivial, trivial, a32930, trivial⟩

theorem a32932 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0823.g32932 ⟨trivial, trivial, a32931, trivial, trivial⟩

theorem a32933 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0823.g32933 ⟨trivial, trivial, trivial, trivial⟩

theorem a32934 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0823.g32934 ⟨trivial, a32933, trivial⟩

theorem a32935 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0823.g32935 ⟨trivial, a32934, trivial, trivial, trivial⟩

theorem a32936 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0823.g32936 ⟨trivial, trivial, trivial, trivial⟩

theorem a32937 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0823.g32937 ⟨trivial, trivial, trivial, trivial⟩

theorem a32938 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0823.g32938 ⟨trivial, a32937, trivial⟩

theorem a32939 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0823.g32939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32940 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0823.g32940 ⟨a32939, a32938, a32936, trivial, trivial⟩

theorem a32941 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0823.g32941 ⟨trivial, a32940, trivial⟩

theorem a32942 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0823.g32942 ⟨trivial, a32941, a32935, trivial⟩

theorem a32943 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0823.g32943 ⟨trivial, trivial, trivial, trivial⟩

theorem a32944 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0823.g32944 ⟨trivial, a32943, trivial, trivial⟩

theorem a32945 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0823.g32945 ⟨a32944, trivial⟩

theorem a32946 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0823.g32946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32947 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0823.g32947 ⟨a32946, a32945, a32942, a32932, trivial, trivial, a32927, trivial⟩

theorem a32948 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0823.g32948 ⟨a32947, a32919, a32883, trivial⟩

theorem a32949 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0823.g32949 ⟨trivial, trivial, trivial, trivial⟩

theorem a32950 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0823.g32950 ⟨trivial, trivial, trivial, trivial⟩

theorem a32951 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0823.g32951 ⟨trivial, a32950, a32949, trivial⟩

theorem a32952 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0823.g32952 ⟨trivial, a32951, trivial⟩

theorem a32953 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0823.g32953 ⟨a32952, a32948, trivial⟩

theorem a32954 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0823.g32954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0823.g32955 ⟨trivial, trivial, a32954, trivial, trivial⟩

theorem a32956 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0823.g32956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32957 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0823.g32957 ⟨a32956, a32955, trivial, trivial⟩

theorem a32958 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0823.g32958 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32959 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0823.g32959 ⟨trivial, trivial, trivial, a32958, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
