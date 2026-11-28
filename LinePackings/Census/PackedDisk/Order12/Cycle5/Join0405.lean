module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1620
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1621
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1622
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1623
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0369
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0379
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0390
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0394
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0399
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0400
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0403
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0404

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a64800 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1620.g64800 ⟨trivial, trivial, a64799, trivial⟩

theorem a64801 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1620.g64801 ⟨trivial, trivial, trivial⟩

theorem a64802 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64802 ⟨trivial, a64801, trivial⟩

theorem a64803 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64803 ⟨trivial, a64802, trivial⟩

theorem a64804 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1620.g64804 ⟨trivial, a64803, trivial, trivial, trivial, trivial⟩

theorem a64805 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1620.g64805 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64806 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1620.g64806 ⟨trivial, trivial, trivial⟩

theorem a64807 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64807 ⟨trivial, a64806, trivial⟩

theorem a64808 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 19 Block1620.g64808 ⟨trivial, a64807, a64805, trivial, trivial, trivial⟩

theorem a64809 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64809 ⟨trivial, a64808, trivial⟩

theorem a64810 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1620.g64810 ⟨trivial, a64809, trivial, trivial, a64804, trivial⟩

theorem a64811 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64811 ⟨trivial, a64810, trivial⟩

theorem a64812 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1620.g64812 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64813 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1620.g64813 ⟨a64812, a64811, a64800, a64798, trivial, trivial, trivial, a64797, trivial⟩

theorem a64814 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 0 Block1620.g64814 ⟨a64813, a64787, a64708, a64703, a64700, trivial⟩

theorem a64815 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1620.g64815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64816 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64816 ⟨trivial, a64815, trivial⟩

theorem a64817 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1620.g64817 ⟨trivial, a64816, trivial, trivial, trivial⟩

theorem a64818 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1620.g64818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64819 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64819 ⟨trivial, a64818, trivial⟩

theorem a64820 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 22 Block1620.g64820 ⟨trivial, a64819, trivial, trivial, a64817, trivial⟩

theorem a64821 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1620.g64821 ⟨a64820, trivial⟩

theorem a64822 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1620.g64822 ⟨a64821, a64814, trivial⟩

theorem a64823 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1620.g64823 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64824 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1620.g64824 ⟨trivial, trivial, trivial⟩

theorem a64825 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64825 ⟨trivial, a64824, trivial⟩

theorem a64826 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64826 ⟨trivial, a64825, trivial⟩

theorem a64827 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1620.g64827 ⟨trivial, a64826, trivial, trivial⟩

theorem a64828 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1620.g64828 ⟨trivial, a64827, trivial, trivial, trivial⟩

theorem a64829 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64829 ⟨trivial, a64828, trivial⟩

theorem a64830 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1620.g64830 ⟨trivial, a64829, trivial, trivial, trivial, a64823, trivial⟩

theorem a64831 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1620.g64831 ⟨trivial, trivial, trivial⟩

theorem a64832 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64832 ⟨trivial, a64831, trivial⟩

theorem a64833 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1620.g64833 ⟨trivial, a64832, trivial, trivial⟩

theorem a64834 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1620.g64834 ⟨trivial, a64833, trivial, trivial, trivial⟩

theorem a64835 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1620.g64835 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64836 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1620.g64836 ⟨trivial, a64835, trivial⟩

theorem a64837 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1620.g64837 ⟨trivial, a64836, trivial, trivial⟩

theorem a64838 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1620.g64838 ⟨trivial, trivial, trivial, trivial⟩

theorem a64839 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1620.g64839 ⟨trivial, a64838, trivial, trivial, trivial⟩

theorem a64840 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1621.g64840 ⟨trivial, a64839, trivial⟩

theorem a64841 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 38 Block1621.g64841 ⟨trivial, a64840, a64837, trivial, trivial, a64834, trivial⟩

theorem a64842 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1621.g64842 ⟨trivial, a64841, trivial⟩

theorem a64843 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1621.g64843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64844 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1621.g64844 ⟨a64843, a64842, trivial, trivial, trivial, trivial, a64830, trivial⟩

theorem a64845 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64845 ⟨trivial, trivial, trivial, trivial⟩

theorem a64846 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 27 Block1621.g64846 ⟨trivial, trivial, a64845, trivial, trivial, trivial⟩

theorem a64847 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1621.g64847 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64848 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1621.g64848 ⟨trivial, trivial, a64847, trivial⟩

theorem a64849 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1621.g64849 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64850 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64850 ⟨trivial, trivial, trivial, trivial⟩

theorem a64851 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64851 ⟨trivial, trivial, trivial, trivial⟩

theorem a64852 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64852 ⟨trivial, trivial, trivial, trivial⟩

theorem a64853 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1621.g64853 ⟨trivial, a64852, a64851, trivial⟩

theorem a64854 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1621.g64854 ⟨trivial, a64853, trivial⟩

theorem a64855 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1621.g64855 ⟨trivial, a64854, a64850, trivial⟩

theorem a64856 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1621.g64856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64857 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 3 Block1621.g64857 ⟨a64856, a64855, a64849, trivial, trivial, trivial⟩

theorem a64858 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1621.g64858 ⟨trivial, a64857, trivial⟩

theorem a64859 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1621.g64859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64860 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1621.g64860 ⟨a64859, a64858, a64848, trivial, a64846, trivial⟩

theorem a64861 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1621.g64861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64862 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1621.g64862 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64863 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1621.g64863 ⟨trivial, trivial, a64862, trivial⟩

theorem a64864 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1621.g64864 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64865 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64865 ⟨trivial, trivial, trivial, trivial⟩

theorem a64866 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64866 ⟨trivial, trivial, trivial, trivial⟩

theorem a64867 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64867 ⟨trivial, trivial, trivial, trivial⟩

theorem a64868 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1621.g64868 ⟨trivial, a64867, a64866, trivial⟩

theorem a64869 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1621.g64869 ⟨trivial, a64868, trivial⟩

theorem a64870 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1621.g64870 ⟨trivial, a64869, a64865, trivial⟩

theorem a64871 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1621.g64871 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64872 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 3 Block1621.g64872 ⟨a64871, a64870, a64864, trivial, trivial, trivial⟩

theorem a64873 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1621.g64873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64874 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64874 ⟨trivial, trivial, trivial, trivial⟩

theorem a64875 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1621.g64875 ⟨a64874, trivial⟩

theorem a64876 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1621.g64876 ⟨trivial, a64875, trivial, trivial, trivial, trivial⟩

theorem a64877 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1621.g64877 ⟨trivial, trivial, trivial, trivial⟩

theorem a64878 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1621.g64878 ⟨trivial, a64877, trivial⟩

theorem a64879 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1621.g64879 ⟨trivial, a64878, trivial, trivial⟩

theorem a64880 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1622.g64880 ⟨trivial, trivial, trivial, trivial⟩

theorem a64881 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1622.g64881 ⟨trivial, trivial, a64880, trivial⟩

theorem a64882 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1622.g64882 ⟨trivial, a64881, trivial⟩

theorem a64883 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 19 Block1622.g64883 ⟨trivial, a64882, a64879, trivial, trivial, trivial⟩

theorem a64884 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1622.g64884 ⟨trivial, a64883, trivial⟩

theorem a64885 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1622.g64885 ⟨trivial, a64884, a64876, trivial⟩

theorem a64886 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1622.g64886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64887 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1622.g64887 ⟨trivial, trivial, trivial, trivial⟩

theorem a64888 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1622.g64888 ⟨trivial, trivial, trivial, trivial⟩

theorem a64889 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1622.g64889 ⟨trivial, trivial, a64888, trivial⟩

theorem a64890 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1622.g64890 ⟨trivial, a64889, trivial⟩

theorem a64891 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 4 Block1622.g64891 ⟨trivial, a64890, a64887, trivial⟩

theorem a64892 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1622.g64892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64893 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 3 Block1622.g64893 ⟨a64892, a64891, a64886, trivial, trivial, trivial⟩

theorem a64894 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1622.g64894 ⟨trivial, a64893, trivial⟩

theorem a64895 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1622.g64895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64896 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 0 Block1622.g64896 ⟨a64895, a64894, a64885, a64873, a64872, trivial⟩

theorem a64897 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1622.g64897 ⟨trivial, a64896, trivial⟩

theorem a64898 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1622.g64898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64899 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1622.g64899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64900 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1622.g64900 ⟨a64899, trivial⟩

theorem a64901 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 126 Block1622.g64901 ⟨a64900, trivial, trivial, trivial, trivial, trivial, trivial, a64898, trivial⟩

theorem a64902 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 2 Block1622.g64902 ⟨a64901, a64897, a64863, a64861, trivial, a64860, trivial⟩

theorem a64903 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1622.g64903 ⟨a64902, trivial⟩

theorem a64904 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 7, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1622.g64904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64905 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1622.g64905 ⟨a64904, trivial⟩

theorem a64906 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 63 Block1622.g64906 ⟨a64905, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64907 : GoodAt (mkPar 12 5) tab12 [7, 7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1622.g64907 ⟨a64906, trivial⟩

theorem a64908 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1622.g64908 ⟨a64907, a64903, trivial, trivial, trivial, trivial, trivial, a64844, trivial⟩

theorem a64909 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1622.g64909 ⟨a64908, a64822, trivial, trivial, trivial, trivial, trivial, a64634, trivial⟩

theorem a64910 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 14 Block1622.g64910 ⟨a64909, a64565, a64123, a64118, trivial, trivial, trivial, a64098, trivial⟩

theorem a64911 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 4 Block1622.g64911 ⟨a64910, a63926, a63171, a63160, trivial, a63146, a63144, trivial⟩

theorem a64912 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 0 Block1622.g64912 ⟨a64911, a62469, a60789, a60783, a60780, trivial⟩

theorem a64913 : GoodAt (mkPar 12 5) tab12 [0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1622.g64913 ⟨a64912, a59090, trivial⟩

theorem a64914 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1622.g64914 ⟨trivial, trivial, trivial⟩

theorem a64915 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1622.g64915 ⟨trivial, a64914, trivial⟩

theorem a64916 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1622.g64916 ⟨trivial, trivial, trivial⟩

theorem a64917 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1622.g64917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64918 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1622.g64918 ⟨a64917, trivial, a64916, trivial⟩

theorem a64919 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1622.g64919 ⟨trivial, trivial, trivial⟩

theorem a64920 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64920 ⟨trivial, a64919, trivial⟩

theorem a64921 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1623.g64921 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a64922 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1623.g64922 ⟨trivial, trivial, trivial, trivial, trivial, a64921, trivial⟩

theorem a64923 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1623.g64923 ⟨a64922, a64920, trivial, trivial, trivial, a64918, trivial⟩

theorem a64924 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1623.g64924 ⟨a64923, a64915, trivial, trivial⟩

theorem a64925 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64925 ⟨trivial, a64924, trivial⟩

theorem a64926 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1623.g64926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64927 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1623.g64927 ⟨a64926, trivial, trivial, trivial⟩

theorem a64928 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1623.g64928 ⟨trivial, trivial, trivial⟩

theorem a64929 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64929 ⟨trivial, a64928, trivial⟩

theorem a64930 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1623.g64930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64931 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1623.g64931 ⟨a64930, a64929, trivial, trivial, trivial⟩

theorem a64932 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64932 ⟨trivial, a64931, trivial⟩

theorem a64933 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1623.g64933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64934 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1623.g64934 ⟨a64933, a64932, trivial, trivial, trivial, a64927, trivial⟩

theorem a64935 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1623.g64935 ⟨a64934, a64925, trivial, trivial⟩

theorem a64936 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1623.g64936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64937 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1623.g64937 ⟨a64936, trivial, trivial, trivial⟩

theorem a64938 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64938 ⟨trivial, a64937, trivial⟩

theorem a64939 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1623.g64939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1623.g64940 ⟨a64939, a64938, trivial, trivial, trivial⟩

theorem a64941 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1623.g64941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64942 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1623.g64942 ⟨a64941, trivial, trivial, trivial, trivial⟩

theorem a64943 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64943 ⟨trivial, a64942, trivial⟩

theorem a64944 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1623.g64944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64945 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1623.g64945 ⟨a64944, a64943, trivial, trivial, trivial⟩

theorem a64946 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64946 ⟨trivial, a64945, trivial⟩

theorem a64947 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1623.g64947 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64948 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1623.g64948 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64949 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64949 ⟨trivial, a64948, trivial⟩

theorem a64950 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1623.g64950 ⟨trivial, a64949, trivial, trivial, trivial, trivial, a64947, trivial⟩

theorem a64951 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1623.g64951 ⟨a64950, a64946, trivial, trivial, a64940, trivial⟩

theorem a64952 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1623.g64952 ⟨a64951, a64935, trivial⟩

theorem a64953 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1623.g64953 ⟨a64952, trivial⟩

theorem a64954 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1623.g64954 ⟨trivial, trivial, trivial, trivial⟩

theorem a64955 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64955 ⟨trivial, a64954, trivial⟩

theorem a64956 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64956 ⟨trivial, a64955, trivial⟩

theorem a64957 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1623.g64957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a64958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1623.g64958 ⟨a64957, a64956, trivial, trivial⟩

theorem a64959 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1623.g64959 ⟨trivial, a64958, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
