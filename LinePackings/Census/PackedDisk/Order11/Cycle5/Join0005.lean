module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0020
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0021
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0022
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Block0023
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0003
public import LinePackings.Census.PackedDisk.Order11.Cycle5.Join0004

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5

theorem a800 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0020.g800 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a801 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0020.g801 ⟨a800, a799, trivial, trivial⟩

theorem a802 : GoodAt (mkPar 11 5) tab11 [0, 4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0020.g802 ⟨trivial, trivial, a801, trivial⟩

theorem a803 : GoodAt (mkPar 11 5) tab11 [4, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g803 ⟨trivial, a802, trivial⟩

theorem a804 : GoodAt (mkPar 11 5) tab11 [0, 6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g804 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a805 : GoodAt (mkPar 11 5) tab11 [6, 5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g805 ⟨trivial, a804, trivial⟩

theorem a806 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0020.g806 ⟨trivial, a805, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a807 : GoodAt (mkPar 11 5) tab11 [2, 0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0020.g807 ⟨a806, a803, a797, trivial, trivial, a796, trivial⟩

theorem a808 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0020.g808 ⟨a807, a793, a785, trivial⟩

theorem a809 : GoodAt (mkPar 11 5) tab11 [0, 1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g809 ⟨trivial, trivial, trivial, trivial⟩

theorem a810 : GoodAt (mkPar 11 5) tab11 [1, 5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g810 ⟨trivial, a809, trivial⟩

theorem a811 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0020.g811 ⟨a810, a808, trivial⟩

theorem a812 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g812 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a813 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g813 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a814 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g814 ⟨trivial, a813, trivial⟩

theorem a815 : GoodAt (mkPar 11 5) tab11 [4, 0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0020.g815 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a816 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0020.g816 ⟨a815, a814, trivial, trivial, a812, trivial⟩

theorem a817 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g817 ⟨trivial, trivial, trivial, trivial⟩

theorem a818 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0020.g818 ⟨trivial, trivial, trivial⟩

theorem a819 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g819 ⟨trivial, a818, trivial⟩

theorem a820 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g820 ⟨trivial, a819, trivial⟩

theorem a821 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0020.g821 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a822 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0020.g822 ⟨a821, a820, trivial, trivial⟩

theorem a823 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g823 ⟨trivial, a822, trivial⟩

theorem a824 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0020.g824 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a825 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0020.g825 ⟨a824, a823, a817, trivial⟩

theorem a826 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g826 ⟨trivial, trivial, trivial, trivial⟩

theorem a827 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0020.g827 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a828 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0020.g828 ⟨a827, a826, trivial, trivial⟩

theorem a829 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0020.g829 ⟨trivial, trivial, a828, trivial⟩

theorem a830 : GoodAt (mkPar 11 5) tab11 [2, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g830 ⟨trivial, a829, trivial⟩

theorem a831 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g831 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a832 : GoodAt (mkPar 11 5) tab11 [0, 5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a833 : GoodAt (mkPar 11 5) tab11 [5, 3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g833 ⟨trivial, a832, trivial⟩

theorem a834 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0020.g834 ⟨trivial, a833, trivial, trivial, trivial, trivial, a831, trivial⟩

theorem a835 : GoodAt (mkPar 11 5) tab11 [0, 6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0020.g835 ⟨a834, a830, trivial, a825, trivial⟩

theorem a836 : GoodAt (mkPar 11 5) tab11 [6, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g836 ⟨trivial, a835, trivial⟩

theorem a837 : GoodAt (mkPar 11 5) tab11 [0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0020.g837 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a838 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g838 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a839 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g839 ⟨trivial, a838, trivial⟩

theorem a840 : GoodAt (mkPar 11 5) tab11 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0021.g840 ⟨trivial, a839, trivial, trivial, trivial⟩

theorem a841 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g841 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a842 : GoodAt (mkPar 11 5) tab11 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g842 ⟨trivial, a841, trivial⟩

theorem a843 : GoodAt (mkPar 11 5) tab11 [0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0021.g843 ⟨trivial, a842, trivial, trivial, a840, trivial⟩

theorem a844 : GoodAt (mkPar 11 5) tab11 [6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g844 ⟨trivial, a843, trivial⟩

theorem a845 : GoodAt (mkPar 11 5) tab11 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0021.g845 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a846 : GoodAt (mkPar 11 5) tab11 [6, 7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0021.g846 ⟨a845, trivial⟩

theorem a847 : GoodAt (mkPar 11 5) tab11 [7, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 63 Block0021.g847 ⟨a846, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a848 : GoodAt (mkPar 11 5) tab11 [7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0021.g848 ⟨a847, a844, trivial, trivial, trivial, trivial, trivial, a837, trivial⟩

theorem a849 : GoodAt (mkPar 11 5) tab11 [6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0021.g849 ⟨a848, a836, trivial, trivial, trivial, trivial, trivial, a816, trivial⟩

theorem a850 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0021.g850 ⟨a849, a811, trivial, trivial, trivial, trivial, a778, trivial⟩

theorem a851 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0021.g851 ⟨a850, a749, trivial, trivial, a658, trivial⟩

theorem a852 : GoodAt (mkPar 11 5) tab11 [0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0021.g852 ⟨a851, a586, trivial⟩

theorem a853 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0021.g853 ⟨trivial, trivial, trivial, trivial⟩

theorem a854 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g854 ⟨trivial, a853, trivial⟩

theorem a855 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0021.g855 ⟨a854, trivial⟩

theorem a856 : GoodAt (mkPar 11 5) tab11 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g856 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a857 : GoodAt (mkPar 11 5) tab11 [3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0021.g857 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a856, trivial⟩

theorem a858 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0021.g858 ⟨a857, trivial, trivial, trivial, trivial⟩

theorem a859 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g859 ⟨trivial, a858, trivial⟩

theorem a860 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g860 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a861 : GoodAt (mkPar 11 5) tab11 [0, 5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0021.g861 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a862 : GoodAt (mkPar 11 5) tab11 [5, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g862 ⟨trivial, a861, trivial⟩

theorem a863 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0021.g863 ⟨trivial, a862, trivial, trivial, trivial, trivial, a860, trivial⟩

theorem a864 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0021.g864 ⟨a863, a859, trivial, trivial⟩

theorem a865 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a866 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0021.g866 ⟨trivial, trivial, trivial, trivial, a865, trivial⟩

theorem a867 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0021.g867 ⟨a866, a864, trivial⟩

theorem a868 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0021.g868 ⟨a867, trivial⟩

theorem a869 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a870 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g870 ⟨trivial, a869, trivial⟩

theorem a871 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0021.g871 ⟨trivial, a870, trivial, trivial⟩

theorem a872 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g872 ⟨trivial, a871, trivial⟩

theorem a873 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0021.g873 ⟨a872, trivial⟩

theorem a874 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0021.g874 ⟨a873, a868, a855, trivial⟩

theorem a875 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0021.g875 ⟨a874, trivial⟩

theorem a876 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0021.g876 ⟨a875, trivial⟩

theorem a877 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0021.g877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a878 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0021.g878 ⟨a877, trivial, trivial⟩

theorem a879 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g879 ⟨trivial, a878, trivial⟩

theorem a880 : GoodAt (mkPar 11 5) tab11 [1, 0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g880 ⟨trivial, a879, trivial⟩

theorem a881 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0022.g881 ⟨trivial, a880, trivial, trivial⟩

theorem a882 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g882 ⟨trivial, a881, trivial⟩

theorem a883 : GoodAt (mkPar 11 5) tab11 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g883 ⟨trivial, trivial, trivial, trivial⟩

theorem a884 : GoodAt (mkPar 11 5) tab11 [2, 0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g884 ⟨trivial, a883, trivial⟩

theorem a885 : GoodAt (mkPar 11 5) tab11 [0, 3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0022.g885 ⟨trivial, a884, trivial, trivial, trivial⟩

theorem a886 : GoodAt (mkPar 11 5) tab11 [3, 3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0022.g886 ⟨a885, trivial⟩

theorem a887 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0022.g887 ⟨trivial, a886, trivial, trivial, trivial, trivial⟩

theorem a888 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0022.g888 ⟨a887, a882, trivial, trivial, trivial⟩

theorem a889 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0022.g889 ⟨a888, trivial, trivial⟩

theorem a890 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0022.g890 ⟨a889, a876, trivial⟩

theorem a891 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a892 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0022.g892 ⟨a891, trivial, trivial, trivial, trivial⟩

theorem a893 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0022.g893 ⟨a892, trivial, trivial⟩

theorem a894 : GoodAt (mkPar 11 5) tab11 [1, 0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g894 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a895 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0022.g895 ⟨a894, a893, trivial⟩

theorem a896 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g896 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a897 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0022.g897 ⟨a896, trivial, trivial⟩

theorem a898 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a899 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0022.g899 ⟨a898, a897, trivial⟩

theorem a900 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g900 ⟨trivial, a899, trivial⟩

theorem a901 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g901 ⟨trivial, trivial, trivial, trivial⟩

theorem a902 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0022.g902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a903 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0022.g903 ⟨a902, trivial, trivial⟩

theorem a904 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g904 ⟨trivial, a903, trivial⟩

theorem a905 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g905 ⟨trivial, a904, trivial⟩

theorem a906 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0022.g906 ⟨trivial, a905, trivial, trivial⟩

theorem a907 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g907 ⟨trivial, trivial, trivial, trivial⟩

theorem a908 : GoodAt (mkPar 11 5) tab11 [1, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g908 ⟨trivial, a907, trivial⟩

theorem a909 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0022.g909 ⟨trivial, a908, a906, trivial⟩

theorem a910 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g910 ⟨trivial, a909, trivial⟩

theorem a911 : GoodAt (mkPar 11 5) tab11 [0, 5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g911 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a912 : GoodAt (mkPar 11 5) tab11 [5, 5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g912 ⟨trivial, a911, trivial⟩

theorem a913 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0022.g913 ⟨trivial, a912, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a914 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0022.g914 ⟨a913, a910, trivial, trivial, trivial, a901, trivial⟩

theorem a915 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0022.g915 ⟨a914, a900, trivial, trivial, a895, trivial⟩

theorem a916 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0022.g916 ⟨a915, a890, trivial⟩

theorem a917 : GoodAt (mkPar 11 5) tab11 [0, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0022.g917 ⟨trivial, trivial, trivial⟩

theorem a918 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g918 ⟨trivial, trivial, trivial, trivial⟩

theorem a919 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g919 ⟨trivial, trivial, trivial, trivial⟩

theorem a920 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g920 ⟨trivial, a919, trivial⟩

theorem a921 : GoodAt (mkPar 11 5) tab11 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a922 : GoodAt (mkPar 11 5) tab11 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0023.g922 ⟨a921, a920, a918, trivial⟩

theorem a923 : GoodAt (mkPar 11 5) tab11 [0, 2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0023.g923 ⟨a922, trivial⟩

theorem a924 : GoodAt (mkPar 11 5) tab11 [2, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g924 ⟨trivial, a923, trivial⟩

theorem a925 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g925 ⟨trivial, trivial, trivial⟩

theorem a926 : GoodAt (mkPar 11 5) tab11 [3, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g926 ⟨trivial, a925, trivial⟩

theorem a927 : GoodAt (mkPar 11 5) tab11 [0, 3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g927 ⟨trivial, trivial, trivial, trivial⟩

theorem a928 : GoodAt (mkPar 11 5) tab11 [3, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0023.g928 ⟨a927, trivial⟩

theorem a929 : GoodAt (mkPar 11 5) tab11 [4, 1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0023.g929 ⟨trivial, a928, trivial, trivial, trivial, trivial⟩

theorem a930 : GoodAt (mkPar 11 5) tab11 [1, 1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0023.g930 ⟨a929, a926, a924, trivial, a917, trivial⟩

theorem a931 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0023.g931 ⟨a930, trivial, trivial⟩

theorem a932 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0023.g932 ⟨a931, trivial, trivial⟩

theorem a933 : GoodAt (mkPar 11 5) tab11 [4, 3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a934 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0023.g934 ⟨a933, trivial, trivial, trivial, trivial, trivial⟩

theorem a935 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0023.g935 ⟨a934, trivial, trivial, trivial, trivial⟩

theorem a936 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0023.g936 ⟨a935, a932, trivial⟩

theorem a937 : GoodAt (mkPar 11 5) tab11 [4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0023.g937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a938 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0023.g938 ⟨a937, trivial, trivial, trivial, trivial, trivial⟩

theorem a939 : GoodAt (mkPar 11 5) tab11 [0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0023.g939 ⟨a938, trivial, trivial⟩

theorem a940 : GoodAt (mkPar 11 5) tab11 [2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0023.g940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a941 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0023.g941 ⟨a940, trivial, a939, trivial⟩

theorem a942 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g942 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a943 : GoodAt (mkPar 11 5) tab11 [0, 0, 3, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0023.g943 ⟨a942, trivial, trivial⟩

theorem a944 : GoodAt (mkPar 11 5) tab11 [1, 0, 3, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g944 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a945 : GoodAt (mkPar 11 5) tab11 [0, 3, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0023.g945 ⟨a944, a943, trivial⟩

theorem a946 : GoodAt (mkPar 11 5) tab11 [3, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g946 ⟨trivial, a945, trivial⟩

theorem a947 : GoodAt (mkPar 11 5) tab11 [0, 1, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g947 ⟨trivial, trivial, trivial⟩

theorem a948 : GoodAt (mkPar 11 5) tab11 [1, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g948 ⟨trivial, a947, trivial⟩

theorem a949 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0023.g949 ⟨trivial, a948, trivial, trivial⟩

theorem a950 : GoodAt (mkPar 11 5) tab11 [0, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0023.g950 ⟨trivial, trivial, trivial, a949, trivial⟩

theorem a951 : GoodAt (mkPar 11 5) tab11 [0, 0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g951 ⟨trivial, trivial, trivial, trivial⟩

theorem a952 : GoodAt (mkPar 11 5) tab11 [0, 0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g952 ⟨trivial, a951, trivial⟩

theorem a953 : GoodAt (mkPar 11 5) tab11 [0, 4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g953 ⟨trivial, a952, trivial⟩

theorem a954 : GoodAt (mkPar 11 5) tab11 [4, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g954 ⟨trivial, a953, trivial⟩

theorem a955 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g955 ⟨trivial, trivial, trivial, trivial⟩

theorem a956 : GoodAt (mkPar 11 5) tab11 [0, 5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0023.g956 ⟨trivial, trivial, a955, trivial⟩

theorem a957 : GoodAt (mkPar 11 5) tab11 [5, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g957 ⟨trivial, a956, trivial⟩

theorem a958 : GoodAt (mkPar 11 5) tab11 [0, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g958 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a959 : GoodAt (mkPar 11 5) tab11 [0, 0, 5, 6, 4, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g959 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5
