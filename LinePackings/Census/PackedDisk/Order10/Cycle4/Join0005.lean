module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0020
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0021
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0022
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0023
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0004

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a800 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g800 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a801 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 4, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0020.g801 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a802 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0020.g802 ⟨a801, trivial, trivial, trivial, trivial⟩

theorem a803 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g803 ⟨trivial, a802, trivial⟩

theorem a804 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0020.g804 ⟨trivial, a803, a800, trivial⟩

theorem a805 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0020.g805 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a806 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0020.g806 ⟨a805, trivial, trivial, trivial⟩

theorem a807 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0020.g807 ⟨a806, trivial⟩

theorem a808 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0020.g808 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a809 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0020.g809 ⟨trivial, trivial, a808, trivial⟩

theorem a810 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0020.g810 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a811 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g811 ⟨trivial, trivial, trivial, trivial⟩

theorem a812 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g812 ⟨trivial, a811, trivial⟩

theorem a813 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 20 Block0020.g813 ⟨trivial, a812, trivial, a810, a809, trivial⟩

theorem a814 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0020.g814 ⟨trivial, trivial, trivial, trivial⟩

theorem a815 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a816 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0020.g816 ⟨a815, trivial⟩

theorem a817 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0020.g817 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a818 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0020.g818 ⟨trivial, trivial, trivial, trivial, trivial, a817, trivial⟩

theorem a819 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0020.g819 ⟨a818, a816, a814, trivial, trivial, trivial, a813, trivial⟩

theorem a820 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0020.g820 ⟨a819, a807, a804, a799, trivial, trivial, a798, trivial⟩

theorem a821 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0020.g821 ⟨a820, a783, a772, trivial, trivial⟩

theorem a822 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0020.g822 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a823 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0020.g823 ⟨a822, trivial, trivial, trivial, trivial⟩

theorem a824 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g824 ⟨trivial, a823, trivial⟩

theorem a825 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0020.g825 ⟨a824, a821, trivial⟩

theorem a826 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g826 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a827 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g827 ⟨trivial, a826, trivial⟩

theorem a828 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g828 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a829 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0020.g829 ⟨trivial, trivial, a828, trivial, trivial⟩

theorem a830 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g830 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a831 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0020.g831 ⟨a830, trivial⟩

theorem a832 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a833 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0020.g833 ⟨trivial, trivial, a832, a831, trivial⟩

theorem a834 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g834 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a835 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0020.g835 ⟨trivial, a834, trivial⟩

theorem a836 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0020.g836 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a837 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0020.g837 ⟨trivial, trivial, trivial, trivial, trivial, a836, trivial⟩

theorem a838 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0020.g838 ⟨a837, a835, trivial, trivial, trivial, trivial, a833, trivial⟩

theorem a839 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0020.g839 ⟨a838, trivial, a829, a827, trivial, trivial⟩

theorem a840 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g840 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a841 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0021.g841 ⟨a840, trivial, trivial, trivial, trivial⟩

theorem a842 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g842 ⟨trivial, a841, trivial⟩

theorem a843 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0021.g843 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a844 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0021.g844 ⟨trivial, trivial, trivial⟩

theorem a845 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 94 Block0021.g845 ⟨trivial, a844, trivial, trivial, trivial, trivial, a843, trivial⟩

theorem a846 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0021.g846 ⟨a845, a842, trivial, trivial, trivial, trivial⟩

theorem a847 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g847 ⟨trivial, a846, trivial⟩

theorem a848 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0021.g848 ⟨trivial, trivial, trivial, trivial⟩

theorem a849 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0021.g849 ⟨a848, a847, trivial⟩

theorem a850 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0021.g850 ⟨trivial, trivial, trivial, trivial⟩

theorem a851 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g851 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a852 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0021.g852 ⟨trivial, trivial, trivial⟩

theorem a853 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a854 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0021.g854 ⟨a853, trivial, a852, trivial⟩

theorem a855 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g855 ⟨trivial, a854, trivial⟩

theorem a856 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0021.g856 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a857 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0021.g857 ⟨trivial, trivial, a856, trivial, trivial⟩

theorem a858 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a859 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g859 ⟨trivial, a858, trivial⟩

theorem a860 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0021.g860 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a861 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0021.g861 ⟨a860, a859, trivial, trivial, trivial, trivial, trivial, a857, trivial⟩

theorem a862 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0021.g862 ⟨a861, a855, a851, a850, trivial, trivial⟩

theorem a863 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g863 ⟨trivial, a862, trivial⟩

theorem a864 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0021.g864 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a865 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a866 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g866 ⟨trivial, a865, trivial⟩

theorem a867 : GoodAt (mkPar 10 4) tab10 [5, 0, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0021.g867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a868 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 11 Block0021.g868 ⟨a867, a866, trivial, a864, trivial, trivial, trivial⟩

theorem a869 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g869 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a870 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g870 ⟨trivial, a869, trivial⟩

theorem a871 : GoodAt (mkPar 10 4) tab10 [4, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g871 ⟨trivial, a870, trivial⟩

theorem a872 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 5, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0021.g872 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a873 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g873 ⟨trivial, a872, trivial⟩

theorem a874 : GoodAt (mkPar 10 4) tab10 [5, 0, 5, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0021.g874 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a875 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0021.g875 ⟨a874, a873, trivial, trivial, trivial, trivial, trivial⟩

theorem a876 : GoodAt (mkPar 10 4) tab10 [5, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0021.g876 ⟨trivial, a875, trivial⟩

theorem a877 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0021.g877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a878 : GoodAt (mkPar 10 4) tab10 [6, 6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0021.g878 ⟨trivial, trivial, trivial, trivial, trivial, a877, trivial⟩

theorem a879 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0021.g879 ⟨a878, a876, a871, trivial, trivial, trivial, a868, trivial⟩

theorem a880 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0022.g880 ⟨a879, a863, a849, trivial, trivial, trivial, a839, trivial⟩

theorem a881 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0022.g881 ⟨a880, a825, a768, trivial, trivial⟩

theorem a882 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a883 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g883 ⟨trivial, a882, trivial⟩

theorem a884 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g884 ⟨trivial, a883, trivial⟩

theorem a885 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0022.g885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a886 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0022.g886 ⟨a885, trivial, trivial, trivial, trivial⟩

theorem a887 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0022.g887 ⟨a886, trivial⟩

theorem a888 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a889 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0022.g889 ⟨a888, a887, a884, trivial, trivial⟩

theorem a890 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g890 ⟨trivial, a889, trivial⟩

theorem a891 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0022.g891 ⟨a890, a881, trivial⟩

theorem a892 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g892 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a893 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a894 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g894 ⟨trivial, a893, trivial⟩

theorem a895 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0022.g895 ⟨trivial, a894, trivial, a892, trivial⟩

theorem a896 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g896 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a897 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g897 ⟨trivial, a896, trivial⟩

theorem a898 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a899 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0022.g899 ⟨a898, a897, trivial, a895, trivial⟩

theorem a900 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0022.g900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a901 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0022.g901 ⟨a900, trivial, trivial, trivial, trivial⟩

theorem a902 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g902 ⟨trivial, trivial, trivial, trivial⟩

theorem a903 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0022.g903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a904 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0022.g904 ⟨a903, a902, trivial, trivial, trivial⟩

theorem a905 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g905 ⟨trivial, a904, trivial⟩

theorem a906 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g906 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a907 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0022.g907 ⟨a906, a905, trivial, a901, trivial⟩

theorem a908 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g908 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a909 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0022.g909 ⟨trivial, trivial, a908, trivial⟩

theorem a910 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a911 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0022.g911 ⟨trivial, trivial, a910, trivial, trivial⟩

theorem a912 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g912 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a913 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0022.g913 ⟨trivial, trivial, a912, trivial⟩

theorem a914 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0022.g914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a915 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 12 Block0022.g915 ⟨trivial, trivial, a914, a913, trivial⟩

theorem a916 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0022.g916 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a917 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0022.g917 ⟨trivial, trivial, trivial, trivial⟩

theorem a918 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0022.g918 ⟨trivial, a917, trivial⟩

theorem a919 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0022.g919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a920 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0023.g920 ⟨a919, a918, trivial, a916, trivial, trivial, trivial, a915, trivial⟩

theorem a921 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0023.g921 ⟨a920, a911, a909, trivial, trivial⟩

theorem a922 : GoodAt (mkPar 10 4) tab10 [1, 3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0023.g922 ⟨trivial, trivial, trivial⟩

theorem a923 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0023.g923 ⟨a922, a921, trivial⟩

theorem a924 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g924 ⟨trivial, trivial, trivial, trivial⟩

theorem a925 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g925 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a926 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0023.g926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a927 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0023.g927 ⟨a926, trivial, a925, a924, trivial, trivial⟩

theorem a928 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a929 : GoodAt (mkPar 10 4) tab10 [4, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0023.g929 ⟨trivial, trivial, trivial, a928, trivial⟩

theorem a930 : GoodAt (mkPar 10 4) tab10 [0, 2, 5, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g930 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a931 : GoodAt (mkPar 10 4) tab10 [2, 5, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g931 ⟨trivial, a930, trivial⟩

theorem a932 : GoodAt (mkPar 10 4) tab10 [5, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0023.g932 ⟨trivial, a931, trivial, trivial, trivial⟩

theorem a933 : GoodAt (mkPar 10 4) tab10 [1, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g933 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a934 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g934 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a935 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g935 ⟨trivial, trivial, trivial, trivial⟩

theorem a936 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g936 ⟨trivial, a935, trivial⟩

theorem a937 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0023.g937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a938 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0023.g938 ⟨a937, a936, a934, a933, trivial, trivial⟩

theorem a939 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g939 ⟨trivial, a938, trivial⟩

theorem a940 : GoodAt (mkPar 10 4) tab10 [0, 8, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g940 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a941 : GoodAt (mkPar 10 4) tab10 [0, 7, 8, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g941 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a942 : GoodAt (mkPar 10 4) tab10 [7, 8, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0023.g942 ⟨a941, trivial⟩

theorem a943 : GoodAt (mkPar 10 4) tab10 [8, 4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 126 Block0023.g943 ⟨a942, trivial, trivial, trivial, trivial, trivial, trivial, a940, trivial⟩

theorem a944 : GoodAt (mkPar 10 4) tab10 [4, 0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 78 Block0023.g944 ⟨a943, a939, trivial, a932, a929, trivial, trivial, trivial, a927, trivial⟩

theorem a945 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0023.g945 ⟨a944, a923, a907, a899, trivial, trivial⟩

theorem a946 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0023.g946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a947 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0023.g947 ⟨a946, trivial, trivial, trivial, trivial⟩

theorem a948 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g948 ⟨trivial, a947, trivial⟩

theorem a949 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0023.g949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a950 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0023.g950 ⟨a949, a948, trivial, trivial, trivial⟩

theorem a951 : GoodAt (mkPar 10 4) tab10 [2, 3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0023.g951 ⟨trivial, trivial, trivial, trivial⟩

theorem a952 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0023.g952 ⟨a951, trivial, a950, trivial⟩

theorem a953 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g953 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a954 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0023.g954 ⟨trivial, trivial, a953, trivial⟩

theorem a955 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0023.g955 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a956 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0023.g956 ⟨trivial, a955, trivial⟩

theorem a957 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0023.g957 ⟨trivial, a956, a954, trivial⟩

theorem a958 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0023.g958 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a959 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 1, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0023.g959 ⟨a958, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
