module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0020
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0021
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0022
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0023
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0004

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a800 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0020.g800 ⟨trivial, trivial, trivial⟩

theorem a801 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g801 ⟨trivial, a800, trivial⟩

theorem a802 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0020.g802 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a803 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0020.g803 ⟨a802, a801, trivial, trivial, trivial⟩

theorem a804 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0020.g804 ⟨trivial, trivial, trivial⟩

theorem a805 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g805 ⟨trivial, a804, trivial⟩

theorem a806 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0020.g806 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a807 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0020.g807 ⟨a806, a805, trivial, trivial, trivial⟩

theorem a808 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g808 ⟨trivial, a807, trivial⟩

theorem a809 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a810 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0020.g810 ⟨a809, a808, trivial, a803, trivial⟩

theorem a811 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0020.g811 ⟨trivial, trivial, trivial⟩

theorem a812 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g812 ⟨trivial, a811, trivial⟩

theorem a813 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0020.g813 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a814 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0020.g814 ⟨a813, a812, trivial, trivial, trivial⟩

theorem a815 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g815 ⟨trivial, a814, trivial⟩

theorem a816 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g816 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a817 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0020.g817 ⟨trivial, trivial, trivial, trivial, a816, trivial⟩

theorem a818 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0020.g818 ⟨a817, a815, a810, trivial⟩

theorem a819 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g819 ⟨trivial, trivial, trivial, trivial⟩

theorem a820 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0020.g820 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a821 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0020.g821 ⟨a820, a819, trivial, trivial⟩

theorem a822 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g822 ⟨trivial, trivial, trivial, trivial⟩

theorem a823 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g823 ⟨trivial, trivial, trivial, trivial⟩

theorem a824 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0020.g824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a823, trivial⟩

theorem a825 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0020.g825 ⟨a824, a822, trivial, trivial⟩

theorem a826 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g826 ⟨trivial, a825, trivial⟩

theorem a827 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0020.g827 ⟨trivial, a826, trivial, a821, trivial⟩

theorem a828 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a829 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g829 ⟨trivial, a828, trivial⟩

theorem a830 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g830 ⟨trivial, a829, trivial⟩

theorem a831 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g831 ⟨trivial, a830, trivial⟩

theorem a832 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0020.g832 ⟨trivial, trivial, trivial, trivial, a831, trivial⟩

theorem a833 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a834 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g834 ⟨trivial, a833, trivial⟩

theorem a835 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g835 ⟨trivial, a834, trivial⟩

theorem a836 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g836 ⟨trivial, a835, trivial⟩

theorem a837 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g837 ⟨trivial, a836, trivial⟩

theorem a838 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0020.g838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a839 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0020.g839 ⟨a838, a837, a832, trivial⟩

theorem a840 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a841 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a842 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g842 ⟨trivial, a841, trivial⟩

theorem a843 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0021.g843 ⟨trivial, a842, trivial, trivial, a840, trivial⟩

theorem a844 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g844 ⟨trivial, a843, trivial⟩

theorem a845 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0021.g845 ⟨trivial, trivial, a844, trivial⟩

theorem a846 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0021.g846 ⟨trivial, trivial, trivial, trivial⟩

theorem a847 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0021.g847 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a848 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0021.g848 ⟨trivial, trivial, a847, trivial⟩

theorem a849 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g849 ⟨trivial, a848, trivial⟩

theorem a850 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g850 ⟨trivial, a849, trivial⟩

theorem a851 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0021.g851 ⟨trivial, trivial, trivial, trivial⟩

theorem a852 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0021.g852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a851, trivial⟩

theorem a853 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 22 Block0021.g853 ⟨a852, a850, trivial, a846, trivial, trivial, a845, trivial⟩

theorem a854 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0021.g854 ⟨a853, a839, trivial, trivial⟩

theorem a855 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g855 ⟨trivial, a854, trivial⟩

theorem a856 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a857 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g857 ⟨trivial, a856, trivial⟩

theorem a858 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g858 ⟨trivial, a857, trivial⟩

theorem a859 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g859 ⟨trivial, a858, trivial⟩

theorem a860 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0021.g860 ⟨trivial, trivial, trivial, trivial, trivial, a859, trivial⟩

theorem a861 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0021.g861 ⟨trivial, trivial, a860, trivial⟩

theorem a862 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0021.g862 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a863 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0021.g863 ⟨trivial, trivial, trivial, a862, trivial⟩

theorem a864 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g864 ⟨trivial, a863, trivial⟩

theorem a865 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0021.g865 ⟨trivial, trivial, a864, trivial⟩

theorem a866 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g866 ⟨trivial, a865, trivial⟩

theorem a867 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a868 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0021.g868 ⟨a867, trivial⟩

theorem a869 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0021.g869 ⟨trivial, trivial, a868, trivial⟩

theorem a870 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0021.g870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a869, trivial⟩

theorem a871 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0021.g871 ⟨a870, a866, trivial, a861, trivial, trivial⟩

theorem a872 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0021.g872 ⟨trivial, trivial, trivial⟩

theorem a873 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0021.g873 ⟨trivial, a872, trivial, trivial, trivial⟩

theorem a874 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0021.g874 ⟨trivial, trivial, a873, trivial⟩

theorem a875 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a876 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g876 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a877 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g877 ⟨trivial, a876, trivial⟩

theorem a878 : GoodAt (mkPar 12 5) tab12 [6, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0021.g878 ⟨trivial, a877, trivial, a875, trivial⟩

theorem a879 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g879 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a880 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0022.g880 ⟨trivial, trivial, trivial, a879, trivial⟩

theorem a881 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g881 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a882 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g882 ⟨trivial, a881, trivial⟩

theorem a883 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g883 ⟨trivial, a882, trivial⟩

theorem a884 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g884 ⟨trivial, a883, trivial⟩

theorem a885 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a886 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0022.g886 ⟨a885, a884, a880, trivial, trivial⟩

theorem a887 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g887 ⟨trivial, a886, trivial⟩

theorem a888 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g888 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a889 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g889 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a890 : GoodAt (mkPar 12 5) tab12 [8, 9, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0022.g890 ⟨a889, trivial⟩

theorem a891 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0022.g891 ⟨a890, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a888, trivial⟩

theorem a892 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 10 158 Block0022.g892 ⟨a891, a887, trivial, a878, a874, trivial, trivial, trivial, trivial, a871, trivial⟩

theorem a893 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0022.g893 ⟨a892, a855, a827, a818, a799, trivial, trivial, a795, trivial⟩

theorem a894 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0022.g894 ⟨a893, a749, trivial, trivial⟩

theorem a895 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a896 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0022.g896 ⟨a895, trivial, trivial, trivial, trivial⟩

theorem a897 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g897 ⟨trivial, a896, trivial⟩

theorem a898 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a899 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0022.g899 ⟨a898, a897, trivial, trivial, trivial⟩

theorem a900 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g900 ⟨trivial, a899, trivial⟩

theorem a901 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0022.g901 ⟨a900, trivial⟩

theorem a902 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a903 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0022.g903 ⟨a902, trivial, trivial, trivial, trivial⟩

theorem a904 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g904 ⟨trivial, a903, trivial⟩

theorem a905 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a906 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0022.g906 ⟨a905, a904, trivial, trivial, trivial⟩

theorem a907 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g907 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a908 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0022.g908 ⟨a907, trivial, trivial, trivial, trivial⟩

theorem a909 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g909 ⟨trivial, a908, trivial⟩

theorem a910 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a911 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0022.g911 ⟨a910, a909, trivial, trivial, trivial⟩

theorem a912 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g912 ⟨trivial, a911, trivial⟩

theorem a913 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0022.g913 ⟨trivial, a912, a906, trivial⟩

theorem a914 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0022.g914 ⟨a913, a901, trivial⟩

theorem a915 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0022.g915 ⟨trivial, trivial, trivial⟩

theorem a916 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g916 ⟨trivial, a915, trivial⟩

theorem a917 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g917 ⟨trivial, a916, trivial⟩

theorem a918 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0022.g918 ⟨trivial, trivial, trivial⟩

theorem a919 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0022.g919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a920 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0023.g920 ⟨a919, trivial, a918, trivial⟩

theorem a921 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g921 ⟨trivial, trivial, trivial⟩

theorem a922 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g922 ⟨trivial, trivial, trivial⟩

theorem a923 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g923 ⟨trivial, a922, trivial⟩

theorem a924 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a925 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0023.g925 ⟨trivial, trivial, trivial, trivial, trivial, a924, trivial⟩

theorem a926 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0023.g926 ⟨a925, a923, a921, trivial, trivial, a920, trivial⟩

theorem a927 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0023.g927 ⟨a926, a917, trivial, trivial⟩

theorem a928 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g928 ⟨trivial, trivial, trivial, trivial⟩

theorem a929 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0023.g929 ⟨a928, trivial, a927, trivial⟩

theorem a930 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g930 ⟨trivial, trivial, trivial⟩

theorem a931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g931 ⟨trivial, a930, trivial⟩

theorem a932 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g932 ⟨trivial, a931, trivial⟩

theorem a933 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g933 ⟨trivial, trivial, trivial⟩

theorem a934 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a935 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0023.g935 ⟨a934, trivial, a933, trivial⟩

theorem a936 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g936 ⟨trivial, trivial, trivial⟩

theorem a937 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a938 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0023.g938 ⟨trivial, trivial, trivial, trivial, trivial, a937, trivial⟩

theorem a939 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 22 Block0023.g939 ⟨a938, trivial, a936, trivial, trivial, a935, trivial⟩

theorem a940 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0023.g940 ⟨a939, a932, trivial, trivial⟩

theorem a941 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g941 ⟨trivial, a940, trivial⟩

theorem a942 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g942 ⟨trivial, trivial, trivial, trivial⟩

theorem a943 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g943 ⟨trivial, trivial, trivial⟩

theorem a944 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0023.g944 ⟨trivial, a943, trivial, a942, trivial⟩

theorem a945 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0023.g945 ⟨a944, a941, a929, trivial⟩

theorem a946 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g946 ⟨trivial, trivial, trivial⟩

theorem a947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g947 ⟨trivial, a946, trivial⟩

theorem a948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g948 ⟨trivial, a947, trivial⟩

theorem a949 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g949 ⟨trivial, trivial, trivial⟩

theorem a950 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g950 ⟨trivial, a949, trivial⟩

theorem a951 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a952 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0023.g952 ⟨a951, a950, trivial, a948, trivial⟩

theorem a953 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a954 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0023.g954 ⟨a953, trivial, trivial, trivial, trivial, trivial⟩

theorem a955 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g955 ⟨trivial, a954, trivial⟩

theorem a956 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g956 ⟨trivial, a955, trivial⟩

theorem a957 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g957 ⟨trivial, a956, trivial⟩

theorem a958 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g958 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a959 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0023.g959 ⟨a958, trivial, trivial, trivial, a957, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
