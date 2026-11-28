module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0020
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0021
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0022
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0023
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0004

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a800 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0020.g800 ⟨a799, trivial, trivial, trivial, a798, trivial⟩

theorem a801 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0020.g801 ⟨a800, trivial, trivial, trivial⟩

theorem a802 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g802 ⟨trivial, a801, trivial⟩

theorem a803 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g803 ⟨trivial, trivial, trivial, trivial⟩

theorem a804 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0020.g804 ⟨a803, a802, a797, trivial⟩

theorem a805 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0020.g805 ⟨a804, a795, trivial⟩

theorem a806 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0020.g806 ⟨trivial, trivial, trivial⟩

theorem a807 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g807 ⟨trivial, a806, trivial⟩

theorem a808 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0020.g808 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a809 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0020.g809 ⟨a808, a807, trivial, trivial⟩

theorem a810 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g810 ⟨trivial, trivial, trivial, trivial⟩

theorem a811 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0020.g811 ⟨a810, trivial, a809, trivial⟩

theorem a812 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a813 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0020.g813 ⟨a812, trivial, trivial⟩

theorem a814 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g814 ⟨trivial, a813, trivial⟩

theorem a815 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0020.g815 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a816 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0020.g816 ⟨a815, a814, trivial, trivial⟩

theorem a817 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g817 ⟨trivial, a816, trivial⟩

theorem a818 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g818 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a819 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0020.g819 ⟨a818, a817, a811, trivial⟩

theorem a820 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g820 ⟨trivial, trivial, trivial, trivial⟩

theorem a821 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g821 ⟨trivial, trivial, trivial, trivial⟩

theorem a822 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0020.g822 ⟨a821, a820, trivial⟩

theorem a823 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g823 ⟨trivial, trivial, trivial, trivial⟩

theorem a824 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0020.g824 ⟨a823, a822, trivial⟩

theorem a825 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g825 ⟨trivial, a824, trivial⟩

theorem a826 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a827 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g827 ⟨trivial, a826, trivial⟩

theorem a828 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g828 ⟨trivial, a827, trivial⟩

theorem a829 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0020.g829 ⟨trivial, trivial, trivial⟩

theorem a830 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0020.g830 ⟨trivial, trivial, a829, trivial⟩

theorem a831 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g831 ⟨trivial, a830, trivial⟩

theorem a832 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g832 ⟨trivial, trivial, trivial, trivial⟩

theorem a833 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0020.g833 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a832, trivial⟩

theorem a834 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0020.g834 ⟨a833, a831, trivial, trivial, trivial, a828, trivial⟩

theorem a835 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0020.g835 ⟨a834, a825, trivial, trivial⟩

theorem a836 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g836 ⟨trivial, trivial, trivial, trivial⟩

theorem a837 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g837 ⟨trivial, a836, trivial⟩

theorem a838 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0020.g838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a839 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0020.g839 ⟨a838, a837, trivial, trivial, trivial⟩

theorem a840 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g840 ⟨trivial, a839, trivial⟩

theorem a841 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0021.g841 ⟨a840, trivial⟩

theorem a842 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0021.g842 ⟨trivial, trivial, trivial, trivial⟩

theorem a843 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0021.g843 ⟨trivial, trivial, trivial, trivial⟩

theorem a844 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g844 ⟨trivial, a843, trivial⟩

theorem a845 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a846 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0021.g846 ⟨a845, a844, trivial, trivial, trivial⟩

theorem a847 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g847 ⟨trivial, a846, trivial⟩

theorem a848 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0021.g848 ⟨trivial, a847, a842, trivial⟩

theorem a849 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0021.g849 ⟨a848, a841, a835, trivial⟩

theorem a850 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g850 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a851 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0021.g851 ⟨a850, trivial, trivial⟩

theorem a852 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g852 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a853 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0021.g853 ⟨a852, trivial, trivial⟩

theorem a854 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g854 ⟨trivial, a853, trivial⟩

theorem a855 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0021.g855 ⟨trivial, a854, trivial, a851, trivial⟩

theorem a856 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a857 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0021.g857 ⟨a856, trivial, trivial, trivial, trivial⟩

theorem a858 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0021.g858 ⟨trivial, trivial, trivial, trivial, a857, trivial⟩

theorem a859 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0021.g859 ⟨a858, trivial, trivial, trivial, trivial⟩

theorem a860 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a861 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g861 ⟨trivial, a860, trivial⟩

theorem a862 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g862 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a863 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0021.g863 ⟨a862, a861, trivial, trivial, trivial, trivial⟩

theorem a864 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0021.g864 ⟨a863, trivial, a859, trivial⟩

theorem a865 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a866 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0021.g866 ⟨a865, trivial, trivial, trivial⟩

theorem a867 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g867 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a868 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g868 ⟨trivial, a867, trivial⟩

theorem a869 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g869 ⟨trivial, a868, trivial⟩

theorem a870 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0021.g870 ⟨trivial, trivial, trivial, a869, trivial⟩

theorem a871 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0021.g871 ⟨a870, a866, trivial⟩

theorem a872 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a873 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0021.g873 ⟨a872, trivial, trivial, trivial⟩

theorem a874 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a875 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g875 ⟨trivial, a874, trivial⟩

theorem a876 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0021.g876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a877 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0021.g877 ⟨a876, a875, trivial, trivial, trivial, a873, trivial⟩

theorem a878 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0021.g878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a879 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0021.g879 ⟨a878, trivial, a877, trivial⟩

theorem a880 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g880 ⟨trivial, trivial, trivial, trivial⟩

theorem a881 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a882 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0022.g882 ⟨trivial, trivial, trivial, a881, trivial⟩

theorem a883 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g883 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a884 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g884 ⟨trivial, a883, trivial⟩

theorem a885 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0022.g885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a886 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0022.g886 ⟨a885, a884, trivial, trivial, trivial, trivial, a882, trivial⟩

theorem a887 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0022.g887 ⟨a886, a880, trivial, trivial, a879, trivial⟩

theorem a888 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0022.g888 ⟨a887, a871, a864, trivial⟩

theorem a889 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g889 ⟨trivial, trivial, trivial, trivial⟩

theorem a890 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g890 ⟨trivial, a889, trivial⟩

theorem a891 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0022.g891 ⟨a890, a888, trivial⟩

theorem a892 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a893 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g893 ⟨trivial, a892, trivial⟩

theorem a894 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g894 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a895 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0022.g895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a894, trivial⟩

theorem a896 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0022.g896 ⟨a895, a893, trivial, trivial, trivial, trivial⟩

theorem a897 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0022.g897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a898 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0022.g898 ⟨a897, trivial, a896, trivial⟩

theorem a899 : GoodAt (mkPar 11 4) tab11 [4, 0, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0022.g899 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a900 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0022.g900 ⟨a899, trivial, trivial, trivial, trivial, trivial⟩

theorem a901 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a902 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g902 ⟨trivial, a901, trivial⟩

theorem a903 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g903 ⟨trivial, a902, trivial⟩

theorem a904 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g904 ⟨trivial, a903, trivial⟩

theorem a905 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0022.g905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a906 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g906 ⟨trivial, a905, trivial⟩

theorem a907 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g907 ⟨trivial, a906, trivial⟩

theorem a908 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0022.g908 ⟨trivial, trivial, trivial, trivial, trivial, a907, trivial⟩

theorem a909 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0022.g909 ⟨a908, a904, a900, trivial⟩

theorem a910 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g910 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a911 : GoodAt (mkPar 11 4) tab11 [0, 5, 0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a912 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g912 ⟨trivial, a911, trivial⟩

theorem a913 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0022.g913 ⟨trivial, a912, trivial, trivial, trivial, trivial, a910, trivial⟩

theorem a914 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0022.g914 ⟨trivial, trivial, a913, trivial⟩

theorem a915 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a916 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0022.g916 ⟨trivial, trivial, trivial, a915, trivial⟩

theorem a917 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g917 ⟨trivial, a916, trivial⟩

theorem a918 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0022.g918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a919 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0022.g919 ⟨a918, a917, trivial, trivial, trivial, trivial, a914, trivial⟩

theorem a920 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0023.g920 ⟨a919, a909, a898, trivial⟩

theorem a921 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g921 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a922 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0023.g922 ⟨trivial, trivial, trivial, a921, trivial⟩

theorem a923 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g923 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a924 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a925 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g925 ⟨trivial, a924, trivial⟩

theorem a926 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0023.g926 ⟨trivial, a925, trivial, a923, trivial⟩

theorem a927 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a928 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0023.g928 ⟨a927, trivial, trivial, trivial, trivial, trivial⟩

theorem a929 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a930 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0023.g930 ⟨a929, trivial, a928, trivial⟩

theorem a931 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g931 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a932 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0023.g932 ⟨a931, trivial, trivial, trivial⟩

theorem a933 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a934 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0023.g934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a935 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0023.g935 ⟨a934, trivial, a933, trivial⟩

theorem a936 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g936 ⟨trivial, a935, trivial⟩

theorem a937 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0023.g937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a938 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0023.g938 ⟨trivial, trivial, a937, trivial⟩

theorem a939 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a940 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g940 ⟨trivial, a939, trivial⟩

theorem a941 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0023.g941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a942 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0023.g942 ⟨a941, a940, trivial, trivial, trivial, trivial, a938, trivial⟩

theorem a943 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0023.g943 ⟨a942, a936, a932, a930, trivial⟩

theorem a944 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g944 ⟨trivial, a943, trivial⟩

theorem a945 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a946 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0023.g946 ⟨trivial, trivial, a945, trivial⟩

theorem a947 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g947 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a948 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0023.g948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a949 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0023.g949 ⟨trivial, trivial, a948, trivial⟩

theorem a950 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g950 ⟨trivial, a949, trivial⟩

theorem a951 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0023.g951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a952 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 0 Block0023.g952 ⟨a951, a950, a947, a946, trivial⟩

theorem a953 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g953 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a954 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a955 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g955 ⟨trivial, a954, trivial⟩

theorem a956 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0023.g956 ⟨trivial, a955, trivial, trivial, trivial, trivial⟩

theorem a957 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g957 ⟨trivial, a956, trivial⟩

theorem a958 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g958 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a959 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0023.g959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a958, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
