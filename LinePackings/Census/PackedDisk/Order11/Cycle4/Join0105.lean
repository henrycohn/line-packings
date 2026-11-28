module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0420
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0421
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0422
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0423
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0104

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a16800 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0420.g16800 ⟨a16799, a16792, trivial⟩

theorem a16801 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16801 ⟨trivial, a16800, trivial⟩

theorem a16802 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0420.g16802 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16803 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0420.g16803 ⟨a16802, trivial, trivial⟩

theorem a16804 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0420.g16804 ⟨trivial, trivial, trivial⟩

theorem a16805 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16805 ⟨trivial, a16804, trivial⟩

theorem a16806 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0420.g16806 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16807 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0420.g16807 ⟨a16806, a16805, a16803, trivial⟩

theorem a16808 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0420.g16808 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16809 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0420.g16809 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16810 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16810 ⟨trivial, a16809, trivial⟩

theorem a16811 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0420.g16811 ⟨trivial, a16810, trivial, trivial, trivial, trivial⟩

theorem a16812 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0420.g16812 ⟨a16811, trivial, trivial⟩

theorem a16813 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0420.g16813 ⟨trivial, trivial, trivial⟩

theorem a16814 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16814 ⟨trivial, a16813, trivial⟩

theorem a16815 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0420.g16815 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16816 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0420.g16816 ⟨a16815, a16814, a16812, trivial⟩

theorem a16817 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16817 ⟨trivial, a16816, trivial⟩

theorem a16818 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16818 ⟨trivial, a16817, trivial⟩

theorem a16819 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0420.g16819 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16820 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0420.g16820 ⟨a16819, trivial⟩

theorem a16821 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0420.g16821 ⟨trivial, trivial, trivial, trivial⟩

theorem a16822 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16822 ⟨trivial, a16821, trivial⟩

theorem a16823 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0420.g16823 ⟨trivial, a16822, trivial, trivial, trivial, trivial⟩

theorem a16824 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0420.g16824 ⟨a16823, a16820, trivial⟩

theorem a16825 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0420.g16825 ⟨trivial, trivial, trivial⟩

theorem a16826 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0420.g16826 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16827 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0420.g16827 ⟨a16826, a16825, trivial⟩

theorem a16828 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16828 ⟨trivial, a16827, trivial⟩

theorem a16829 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0420.g16829 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16830 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0420.g16830 ⟨a16829, a16828, a16824, trivial⟩

theorem a16831 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16831 ⟨trivial, a16830, trivial⟩

theorem a16832 : GoodAt (mkPar 11 4) tab11 [0, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0420.g16832 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16833 : GoodAt (mkPar 11 4) tab11 [3, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0420.g16833 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16834 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 5, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0420.g16834 ⟨trivial, trivial, trivial, trivial⟩

theorem a16835 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16835 ⟨trivial, a16834, trivial⟩

theorem a16836 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0420.g16836 ⟨trivial, a16835, trivial, trivial, trivial⟩

theorem a16837 : GoodAt (mkPar 11 4) tab11 [0, 5, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16837 ⟨trivial, a16836, trivial⟩

theorem a16838 : GoodAt (mkPar 11 4) tab11 [5, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0420.g16838 ⟨trivial, a16837, trivial⟩

theorem a16839 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0420.g16839 ⟨trivial, trivial, trivial, trivial⟩

theorem a16840 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0421.g16840 ⟨trivial, a16839, trivial⟩

theorem a16841 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0421.g16841 ⟨trivial, a16840, trivial, trivial, trivial⟩

theorem a16842 : GoodAt (mkPar 11 4) tab11 [6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0421.g16842 ⟨trivial, a16841, trivial⟩

theorem a16843 : GoodAt (mkPar 11 4) tab11 [7, 7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0421.g16843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16844 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block0421.g16844 ⟨a16843, a16842, a16838, trivial, a16833, trivial, trivial, a16832, trivial⟩

theorem a16845 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 22 Block0421.g16845 ⟨a16844, a16831, a16818, trivial, a16808, trivial, trivial, a16807, trivial⟩

theorem a16846 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block0421.g16846 ⟨a16845, a16801, a16777, trivial, a16767, trivial⟩

theorem a16847 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0421.g16847 ⟨a16846, a16739, trivial⟩

theorem a16848 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0421.g16848 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16849 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0421.g16849 ⟨a16848, trivial, trivial⟩

theorem a16850 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0421.g16850 ⟨a16849, trivial⟩

theorem a16851 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0421.g16851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16852 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0421.g16852 ⟨a16851, trivial, trivial⟩

theorem a16853 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0421.g16853 ⟨a16852, a16850, trivial⟩

theorem a16854 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0421.g16854 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16855 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0421.g16855 ⟨a16854, a16853, trivial⟩

theorem a16856 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0421.g16856 ⟨trivial, a16855, trivial⟩

theorem a16857 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0421.g16857 ⟨a16856, a16847, trivial⟩

theorem a16858 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0421.g16858 ⟨trivial, trivial, trivial, trivial⟩

theorem a16859 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0421.g16859 ⟨trivial, trivial, trivial, trivial⟩

theorem a16860 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0421.g16860 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16861 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 19 Block0421.g16861 ⟨a16860, trivial, a16859, a16858, trivial, trivial, trivial⟩

theorem a16862 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0421.g16862 ⟨a16861, trivial, trivial⟩

theorem a16863 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0421.g16863 ⟨a16862, trivial⟩

theorem a16864 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0421.g16864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16865 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0421.g16865 ⟨a16864, trivial, trivial⟩

theorem a16866 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0421.g16866 ⟨trivial, a16865, trivial⟩

theorem a16867 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0421.g16867 ⟨trivial, a16866, trivial⟩

theorem a16868 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0421.g16868 ⟨trivial, trivial, trivial, trivial⟩

theorem a16869 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0421.g16869 ⟨trivial, a16868, trivial⟩

theorem a16870 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0421.g16870 ⟨trivial, a16869, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16871 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0421.g16871 ⟨a16870, a16867, trivial, trivial⟩

theorem a16872 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0421.g16872 ⟨a16871, a16863, trivial⟩

theorem a16873 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0421.g16873 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16874 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0421.g16874 ⟨a16873, trivial, trivial⟩

theorem a16875 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0421.g16875 ⟨trivial, a16874, trivial⟩

theorem a16876 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0421.g16876 ⟨trivial, trivial, trivial⟩

theorem a16877 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0421.g16877 ⟨trivial, a16876, trivial⟩

theorem a16878 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0421.g16878 ⟨trivial, a16877, trivial, trivial, trivial⟩

theorem a16879 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0421.g16879 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16880 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0422.g16880 ⟨a16879, trivial, trivial⟩

theorem a16881 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0422.g16881 ⟨trivial, trivial, trivial⟩

theorem a16882 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16882 ⟨trivial, a16881, trivial⟩

theorem a16883 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0422.g16883 ⟨trivial, a16882, a16880, trivial⟩

theorem a16884 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16884 ⟨trivial, a16883, trivial⟩

theorem a16885 : GoodAt (mkPar 11 4) tab11 [0, 8, 5, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0422.g16885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16886 : GoodAt (mkPar 11 4) tab11 [8, 5, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16886 ⟨trivial, a16885, trivial⟩

theorem a16887 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 10 767 Block0422.g16887 ⟨trivial, a16886, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16888 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0422.g16888 ⟨a16887, a16884, a16878, trivial, trivial, a16875, trivial⟩

theorem a16889 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0422.g16889 ⟨a16888, a16872, trivial⟩

theorem a16890 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0422.g16890 ⟨trivial, trivial, trivial⟩

theorem a16891 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16891 ⟨trivial, a16890, trivial⟩

theorem a16892 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0422.g16892 ⟨trivial, trivial, a16891, trivial⟩

theorem a16893 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0422.g16893 ⟨trivial, trivial, a16892, trivial⟩

theorem a16894 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0422.g16894 ⟨trivial, trivial, trivial⟩

theorem a16895 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0422.g16895 ⟨trivial, trivial, a16894, trivial⟩

theorem a16896 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0422.g16896 ⟨trivial, trivial, trivial⟩

theorem a16897 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16897 ⟨trivial, a16896, trivial⟩

theorem a16898 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16898 ⟨trivial, a16897, trivial⟩

theorem a16899 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 8 Block0422.g16899 ⟨trivial, a16898, a16895, a16893, trivial⟩

theorem a16900 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0422.g16900 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16901 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0422.g16901 ⟨a16900, trivial, trivial⟩

theorem a16902 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0422.g16902 ⟨a16901, trivial⟩

theorem a16903 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0422.g16903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16904 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0422.g16904 ⟨a16903, trivial, trivial, trivial⟩

theorem a16905 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0422.g16905 ⟨a16904, a16902, trivial⟩

theorem a16906 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0422.g16906 ⟨trivial, trivial, trivial⟩

theorem a16907 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16907 ⟨trivial, a16906, trivial⟩

theorem a16908 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16908 ⟨trivial, a16907, trivial⟩

theorem a16909 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0422.g16909 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16910 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0422.g16910 ⟨a16909, a16908, a16905, trivial⟩

theorem a16911 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0422.g16911 ⟨trivial, trivial, trivial, trivial⟩

theorem a16912 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0422.g16912 ⟨a16911, trivial, a16910, trivial⟩

theorem a16913 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0422.g16913 ⟨trivial, trivial, trivial, trivial⟩

theorem a16914 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0422.g16914 ⟨trivial, trivial, trivial, trivial⟩

theorem a16915 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0422.g16915 ⟨trivial, trivial, trivial, trivial⟩

theorem a16916 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16916 ⟨trivial, a16915, trivial⟩

theorem a16917 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0422.g16917 ⟨trivial, a16916, trivial, trivial⟩

theorem a16918 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0422.g16918 ⟨trivial, a16917, trivial⟩

theorem a16919 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0422.g16919 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16920 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 11 Block0423.g16920 ⟨a16919, a16918, trivial, a16914, trivial, trivial, trivial⟩

theorem a16921 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0423.g16921 ⟨a16920, a16913, trivial⟩

theorem a16922 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0423.g16922 ⟨a16921, trivial⟩

theorem a16923 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0423.g16923 ⟨trivial, trivial, trivial⟩

theorem a16924 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16924 ⟨trivial, a16923, trivial⟩

theorem a16925 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16925 ⟨trivial, a16924, trivial⟩

theorem a16926 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0423.g16926 ⟨trivial, trivial, trivial, trivial⟩

theorem a16927 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16927 ⟨trivial, a16926, trivial⟩

theorem a16928 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0423.g16928 ⟨trivial, a16927, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16929 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0423.g16929 ⟨a16928, a16925, trivial, trivial⟩

theorem a16930 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0423.g16930 ⟨a16929, a16922, trivial⟩

theorem a16931 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0423.g16931 ⟨trivial, trivial, trivial, trivial⟩

theorem a16932 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0423.g16932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16933 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0423.g16933 ⟨a16932, a16931, trivial, trivial⟩

theorem a16934 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0423.g16934 ⟨a16933, trivial⟩

theorem a16935 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0423.g16935 ⟨trivial, trivial, trivial, trivial⟩

theorem a16936 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0423.g16936 ⟨trivial, trivial, trivial⟩

theorem a16937 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16937 ⟨trivial, a16936, trivial⟩

theorem a16938 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0423.g16938 ⟨trivial, trivial, trivial, trivial⟩

theorem a16939 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16939 ⟨trivial, a16938, trivial⟩

theorem a16940 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0423.g16940 ⟨trivial, a16939, trivial, trivial⟩

theorem a16941 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16941 ⟨trivial, a16940, trivial⟩

theorem a16942 : GoodAt (mkPar 11 4) tab11 [6, 2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0423.g16942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16943 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 7 Block0423.g16943 ⟨a16942, a16941, a16937, a16935, trivial, trivial, trivial, trivial⟩

theorem a16944 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0423.g16944 ⟨a16943, trivial, trivial, trivial⟩

theorem a16945 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0423.g16945 ⟨a16944, a16934, trivial⟩

theorem a16946 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0423.g16946 ⟨trivial, trivial, trivial⟩

theorem a16947 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16947 ⟨trivial, a16946, trivial⟩

theorem a16948 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0423.g16948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16949 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0423.g16949 ⟨a16948, a16947, trivial, trivial, trivial⟩

theorem a16950 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0423.g16950 ⟨a16949, a16945, trivial⟩

theorem a16951 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16951 ⟨trivial, a16950, trivial⟩

theorem a16952 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0423.g16952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16953 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0423.g16953 ⟨a16952, trivial, trivial⟩

theorem a16954 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0423.g16954 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16955 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0423.g16955 ⟨a16954, a16953, trivial⟩

theorem a16956 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0423.g16956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16957 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0423.g16957 ⟨a16956, trivial, trivial⟩

theorem a16958 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0423.g16958 ⟨trivial, trivial, trivial⟩

theorem a16959 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0423.g16959 ⟨trivial, a16958, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
