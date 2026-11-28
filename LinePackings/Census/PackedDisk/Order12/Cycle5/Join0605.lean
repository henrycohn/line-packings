module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2420
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2421
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2422
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2423
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0604

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a96800 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2420.g96800 ⟨a96799, a96798, a96796, trivial⟩

theorem a96801 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96801 ⟨trivial, a96800, trivial⟩

theorem a96802 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2420.g96802 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96803 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96803 ⟨trivial, a96802, trivial⟩

theorem a96804 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2420.g96804 ⟨trivial, a96803, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96805 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2420.g96805 ⟨a96804, a96801, trivial, trivial, trivial, a96795, trivial⟩

theorem a96806 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2420.g96806 ⟨a96805, a96792, trivial, trivial⟩

theorem a96807 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2420.g96807 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96808 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2420.g96808 ⟨a96807, trivial, trivial⟩

theorem a96809 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96809 ⟨trivial, a96808, trivial⟩

theorem a96810 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2420.g96810 ⟨trivial, a96809, trivial, trivial, trivial⟩

theorem a96811 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2420.g96811 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96812 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2420.g96812 ⟨a96811, trivial, trivial, trivial⟩

theorem a96813 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96813 ⟨trivial, a96812, trivial⟩

theorem a96814 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2420.g96814 ⟨trivial, a96813, trivial, trivial, trivial⟩

theorem a96815 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96815 ⟨trivial, a96814, trivial⟩

theorem a96816 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2420.g96816 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96817 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2420.g96817 ⟨a96816, a96815, trivial, trivial, a96810, trivial⟩

theorem a96818 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2420.g96818 ⟨a96817, a96806, trivial⟩

theorem a96819 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2420.g96819 ⟨trivial, trivial, trivial, trivial⟩

theorem a96820 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96820 ⟨trivial, a96819, trivial⟩

theorem a96821 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96821 ⟨trivial, a96820, trivial⟩

theorem a96822 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2420.g96822 ⟨a96821, a96818, trivial⟩

theorem a96823 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2420.g96823 ⟨trivial, trivial, trivial, trivial⟩

theorem a96824 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96824 ⟨trivial, a96823, trivial⟩

theorem a96825 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2420.g96825 ⟨trivial, trivial, trivial, trivial⟩

theorem a96826 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96826 ⟨trivial, a96825, trivial⟩

theorem a96827 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96827 ⟨trivial, a96826, trivial⟩

theorem a96828 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2420.g96828 ⟨trivial, a96827, a96824, trivial⟩

theorem a96829 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2420.g96829 ⟨a96828, a96822, a96772, trivial⟩

theorem a96830 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2420.g96830 ⟨trivial, trivial, trivial, trivial⟩

theorem a96831 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2420.g96831 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96832 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2420.g96832 ⟨a96831, a96830, trivial⟩

theorem a96833 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2420.g96833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96834 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2420.g96834 ⟨a96833, a96832, trivial⟩

theorem a96835 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2420.g96835 ⟨trivial, trivial, trivial, trivial⟩

theorem a96836 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2420.g96836 ⟨trivial, trivial, trivial⟩

theorem a96837 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2420.g96837 ⟨trivial, a96836, trivial⟩

theorem a96838 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2420.g96838 ⟨trivial, a96837, a96835, trivial⟩

theorem a96839 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2420.g96839 ⟨trivial, trivial, trivial, trivial⟩

theorem a96840 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2421.g96840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96841 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2421.g96841 ⟨a96840, a96839, trivial⟩

theorem a96842 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2421.g96842 ⟨trivial, trivial, trivial, trivial⟩

theorem a96843 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2421.g96843 ⟨trivial, trivial, trivial, trivial⟩

theorem a96844 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96844 ⟨trivial, a96843, trivial⟩

theorem a96845 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2421.g96845 ⟨trivial, a96844, trivial, trivial, trivial, a96842, trivial⟩

theorem a96846 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2421.g96846 ⟨a96845, a96841, trivial⟩

theorem a96847 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96847 ⟨trivial, a96846, trivial⟩

theorem a96848 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2421.g96848 ⟨trivial, trivial, trivial, trivial⟩

theorem a96849 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2421.g96849 ⟨trivial, trivial, trivial, trivial⟩

theorem a96850 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2421.g96850 ⟨trivial, trivial, trivial, trivial⟩

theorem a96851 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96851 ⟨trivial, a96850, trivial⟩

theorem a96852 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2421.g96852 ⟨trivial, a96851, a96849, trivial⟩

theorem a96853 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96853 ⟨trivial, a96852, trivial⟩

theorem a96854 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 175 Block2421.g96854 ⟨trivial, a96853, trivial, a96848, trivial, trivial, trivial, trivial, trivial⟩

theorem a96855 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2421.g96855 ⟨a96854, a96847, a96838, trivial, trivial, a96834, trivial⟩

theorem a96856 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2421.g96856 ⟨a96855, trivial, trivial⟩

theorem a96857 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2421.g96857 ⟨trivial, trivial, trivial, trivial⟩

theorem a96858 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2421.g96858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96859 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2421.g96859 ⟨a96858, trivial, trivial⟩

theorem a96860 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96860 ⟨trivial, a96859, trivial⟩

theorem a96861 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96861 ⟨trivial, a96860, trivial⟩

theorem a96862 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96862 ⟨trivial, a96861, trivial⟩

theorem a96863 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2421.g96863 ⟨trivial, trivial, trivial⟩

theorem a96864 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2421.g96864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96865 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2421.g96865 ⟨a96864, a96863, trivial⟩

theorem a96866 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96866 ⟨trivial, a96865, trivial⟩

theorem a96867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2421.g96867 ⟨trivial, trivial, trivial, trivial⟩

theorem a96868 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96868 ⟨trivial, a96867, trivial⟩

theorem a96869 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96869 ⟨trivial, a96868, trivial⟩

theorem a96870 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96870 ⟨trivial, a96869, trivial⟩

theorem a96871 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2421.g96871 ⟨trivial, trivial, trivial, trivial⟩

theorem a96872 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96872 ⟨trivial, a96871, trivial⟩

theorem a96873 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 351 Block2421.g96873 ⟨trivial, a96872, trivial, a96870, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96874 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2421.g96874 ⟨a96873, a96866, a96862, trivial, trivial, a96857, trivial⟩

theorem a96875 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2421.g96875 ⟨a96874, trivial, trivial⟩

theorem a96876 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2421.g96876 ⟨trivial, a96875, trivial⟩

theorem a96877 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2421.g96877 ⟨trivial, trivial, trivial⟩

theorem a96878 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2421.g96878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96879 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2421.g96879 ⟨a96878, a96877, trivial⟩

theorem a96880 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2422.g96880 ⟨trivial, a96879, trivial⟩

theorem a96881 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2422.g96881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96882 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2422.g96882 ⟨a96881, a96880, trivial, trivial⟩

theorem a96883 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2422.g96883 ⟨trivial, trivial, trivial⟩

theorem a96884 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2422.g96884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96885 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2422.g96885 ⟨a96884, a96883, trivial⟩

theorem a96886 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2422.g96886 ⟨trivial, a96885, trivial⟩

theorem a96887 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2422.g96887 ⟨trivial, trivial, trivial, trivial⟩

theorem a96888 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2422.g96888 ⟨trivial, a96887, trivial⟩

theorem a96889 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2422.g96889 ⟨trivial, a96888, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96890 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2422.g96890 ⟨a96889, a96886, trivial, trivial⟩

theorem a96891 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2422.g96891 ⟨trivial, a96890, trivial⟩

theorem a96892 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2422.g96892 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96893 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2422.g96893 ⟨a96892, a96891, trivial, trivial, trivial, a96882, trivial⟩

theorem a96894 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2422.g96894 ⟨a96893, a96876, a96856, trivial⟩

theorem a96895 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2422.g96895 ⟨trivial, trivial, trivial, trivial⟩

theorem a96896 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2422.g96896 ⟨trivial, a96895, trivial⟩

theorem a96897 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2422.g96897 ⟨a96896, a96894, trivial⟩

theorem a96898 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2422.g96898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96899 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2422.g96899 ⟨trivial, trivial, a96898, trivial⟩

theorem a96900 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2422.g96900 ⟨trivial, trivial, trivial⟩

theorem a96901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2422.g96901 ⟨trivial, a96900, a96899, trivial⟩

theorem a96902 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2422.g96902 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96903 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2422.g96903 ⟨a96902, a96901, trivial⟩

theorem a96904 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2422.g96904 ⟨trivial, trivial, trivial, trivial⟩

theorem a96905 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2422.g96905 ⟨trivial, trivial, trivial, trivial⟩

theorem a96906 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2422.g96906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96907 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 22 Block2422.g96907 ⟨a96906, trivial, a96905, trivial, trivial, a96904, trivial⟩

theorem a96908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2422.g96908 ⟨a96907, a96903, trivial⟩

theorem a96909 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2422.g96909 ⟨trivial, a96908, trivial⟩

theorem a96910 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2422.g96910 ⟨trivial, trivial, trivial⟩

theorem a96911 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2422.g96911 ⟨trivial, trivial, trivial⟩

theorem a96912 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2422.g96912 ⟨trivial, trivial, a96911, trivial⟩

theorem a96913 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2422.g96913 ⟨trivial, a96912, trivial⟩

theorem a96914 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2422.g96914 ⟨trivial, a96913, trivial, trivial, trivial, trivial, a96910, trivial⟩

theorem a96915 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2422.g96915 ⟨a96914, a96909, trivial, trivial⟩

theorem a96916 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2422.g96916 ⟨trivial, trivial, trivial⟩

theorem a96917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2422.g96917 ⟨trivial, a96916, trivial, trivial⟩

theorem a96918 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2422.g96918 ⟨trivial, a96917, trivial⟩

theorem a96919 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2422.g96919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2423.g96920 ⟨a96919, a96918, trivial⟩

theorem a96921 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96921 ⟨trivial, a96920, trivial⟩

theorem a96922 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2423.g96922 ⟨trivial, trivial, trivial, trivial⟩

theorem a96923 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96923 ⟨trivial, a96922, trivial⟩

theorem a96924 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2423.g96924 ⟨trivial, a96923, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96925 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2423.g96925 ⟨a96924, a96921, trivial, trivial⟩

theorem a96926 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96926 ⟨trivial, a96925, trivial⟩

theorem a96927 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2423.g96927 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96928 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2423.g96928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96929 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96929 ⟨trivial, a96928, trivial⟩

theorem a96930 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2423.g96930 ⟨trivial, a96929, trivial, trivial, trivial, trivial, trivial, a96927, trivial⟩

theorem a96931 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2423.g96931 ⟨a96930, a96926, trivial, a96915, trivial⟩

theorem a96932 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2423.g96932 ⟨trivial, trivial, trivial, trivial⟩

theorem a96933 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96933 ⟨trivial, a96932, trivial⟩

theorem a96934 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2423.g96934 ⟨trivial, a96933, trivial, trivial⟩

theorem a96935 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96935 ⟨trivial, a96934, trivial⟩

theorem a96936 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2423.g96936 ⟨trivial, trivial, a96935, trivial⟩

theorem a96937 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2423.g96937 ⟨trivial, trivial, trivial, trivial⟩

theorem a96938 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96938 ⟨trivial, a96937, trivial⟩

theorem a96939 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96939 ⟨trivial, a96938, trivial⟩

theorem a96940 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2423.g96940 ⟨trivial, a96939, a96936, trivial⟩

theorem a96941 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2423.g96941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96942 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2423.g96942 ⟨a96941, trivial, trivial⟩

theorem a96943 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96943 ⟨trivial, a96942, trivial⟩

theorem a96944 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2423.g96944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96945 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2423.g96945 ⟨a96944, a96943, trivial, trivial, trivial⟩

theorem a96946 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2423.g96946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a96947 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96947 ⟨trivial, a96946, trivial⟩

theorem a96948 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2423.g96948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96949 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2423.g96949 ⟨a96948, a96947, a96945, trivial⟩

theorem a96950 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2423.g96950 ⟨trivial, trivial, trivial, trivial⟩

theorem a96951 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2423.g96951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96952 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2423.g96952 ⟨a96951, trivial, trivial⟩

theorem a96953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2423.g96953 ⟨trivial, trivial, trivial, trivial⟩

theorem a96954 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2423.g96954 ⟨trivial, trivial, trivial, trivial⟩

theorem a96955 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2423.g96955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96956 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block2423.g96956 ⟨a96955, trivial, a96954, trivial, trivial, trivial, a96953, trivial⟩

theorem a96957 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2423.g96957 ⟨a96956, a96952, trivial⟩

theorem a96958 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2423.g96958 ⟨trivial, a96957, trivial⟩

theorem a96959 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2423.g96959 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
