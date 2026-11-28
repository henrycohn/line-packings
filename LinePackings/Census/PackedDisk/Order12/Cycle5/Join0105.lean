module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0420
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0421
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0422
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0423
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0104

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a16800 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0420.g16800 ⟨a16799, a16798, trivial⟩

theorem a16801 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16801 ⟨trivial, a16800, trivial⟩

theorem a16802 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0420.g16802 ⟨trivial, a16801, trivial, trivial⟩

theorem a16803 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0420.g16803 ⟨trivial, trivial, trivial, trivial⟩

theorem a16804 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16804 ⟨trivial, a16803, trivial⟩

theorem a16805 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0420.g16805 ⟨trivial, a16804, trivial, trivial⟩

theorem a16806 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0420.g16806 ⟨trivial, trivial, a16805, trivial, trivial, trivial, trivial, trivial⟩

theorem a16807 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0420.g16807 ⟨a16806, a16802, trivial, trivial⟩

theorem a16808 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16808 ⟨trivial, a16807, trivial⟩

theorem a16809 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0420.g16809 ⟨trivial, trivial, trivial, trivial⟩

theorem a16810 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0420.g16810 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16811 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16811 ⟨trivial, a16810, trivial⟩

theorem a16812 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0420.g16812 ⟨trivial, a16811, trivial, trivial, trivial, trivial, trivial, a16809, trivial⟩

theorem a16813 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0420.g16813 ⟨a16812, a16808, trivial, trivial, a16792, trivial⟩

theorem a16814 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0420.g16814 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16815 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0420.g16815 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16816 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0420.g16816 ⟨trivial, trivial, a16815, trivial⟩

theorem a16817 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0420.g16817 ⟨trivial, trivial, trivial⟩

theorem a16818 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16818 ⟨trivial, a16817, trivial⟩

theorem a16819 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0420.g16819 ⟨trivial, trivial, trivial⟩

theorem a16820 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0420.g16820 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16821 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0420.g16821 ⟨a16820, a16819, trivial⟩

theorem a16822 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16822 ⟨trivial, a16821, trivial⟩

theorem a16823 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16823 ⟨trivial, a16822, trivial⟩

theorem a16824 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0420.g16824 ⟨trivial, a16823, a16818, trivial⟩

theorem a16825 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0420.g16825 ⟨trivial, trivial, trivial, trivial⟩

theorem a16826 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0420.g16826 ⟨trivial, trivial, a16825, trivial, trivial, trivial, trivial, trivial⟩

theorem a16827 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0420.g16827 ⟨a16826, a16824, trivial, trivial⟩

theorem a16828 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0420.g16828 ⟨trivial, trivial, trivial, trivial⟩

theorem a16829 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0420.g16829 ⟨trivial, trivial, trivial⟩

theorem a16830 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16830 ⟨trivial, a16829, trivial⟩

theorem a16831 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0420.g16831 ⟨trivial, a16830, trivial, trivial⟩

theorem a16832 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16832 ⟨trivial, a16831, trivial⟩

theorem a16833 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0420.g16833 ⟨trivial, a16832, a16828, trivial⟩

theorem a16834 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0420.g16834 ⟨trivial, trivial, trivial⟩

theorem a16835 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16835 ⟨trivial, a16834, trivial⟩

theorem a16836 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0420.g16836 ⟨trivial, a16835, trivial⟩

theorem a16837 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0420.g16837 ⟨trivial, a16836, trivial, trivial⟩

theorem a16838 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0420.g16838 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16839 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0420.g16839 ⟨a16838, a16837, trivial, trivial⟩

theorem a16840 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16840 ⟨trivial, a16839, trivial⟩

theorem a16841 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0421.g16841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16842 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0421.g16842 ⟨a16841, a16840, a16833, trivial, a16827, trivial⟩

theorem a16843 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16843 ⟨trivial, a16842, trivial⟩

theorem a16844 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0421.g16844 ⟨trivial, trivial, trivial, trivial⟩

theorem a16845 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0421.g16845 ⟨trivial, trivial, trivial, trivial, trivial, a16844, trivial⟩

theorem a16846 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0421.g16846 ⟨trivial, trivial, trivial, trivial⟩

theorem a16847 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16847 ⟨trivial, a16846, trivial⟩

theorem a16848 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16848 ⟨trivial, a16847, trivial⟩

theorem a16849 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16849 ⟨trivial, a16848, trivial⟩

theorem a16850 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0421.g16850 ⟨trivial, a16849, trivial, trivial, trivial⟩

theorem a16851 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0421.g16851 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16852 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16852 ⟨trivial, a16851, trivial⟩

theorem a16853 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0421.g16853 ⟨trivial, a16852, trivial, trivial, trivial, a16850, trivial⟩

theorem a16854 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16854 ⟨trivial, a16853, trivial⟩

theorem a16855 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0421.g16855 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16856 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0421.g16856 ⟨a16855, a16854, trivial, trivial, trivial, trivial, trivial, trivial, a16845, trivial⟩

theorem a16857 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0421.g16857 ⟨a16856, a16843, a16816, a16814, trivial, a16813, trivial⟩

theorem a16858 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0421.g16858 ⟨trivial, trivial, trivial⟩

theorem a16859 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0421.g16859 ⟨trivial, trivial, a16858, trivial⟩

theorem a16860 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0421.g16860 ⟨trivial, trivial, trivial⟩

theorem a16861 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16861 ⟨trivial, a16860, trivial⟩

theorem a16862 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0421.g16862 ⟨trivial, a16861, a16859, trivial⟩

theorem a16863 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0421.g16863 ⟨trivial, trivial, trivial, trivial⟩

theorem a16864 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0421.g16864 ⟨a16863, trivial, trivial⟩

theorem a16865 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0421.g16865 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16866 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0421.g16866 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16867 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16867 ⟨trivial, a16866, trivial⟩

theorem a16868 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16868 ⟨trivial, a16867, trivial⟩

theorem a16869 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16869 ⟨trivial, a16868, trivial⟩

theorem a16870 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 43 Block0421.g16870 ⟨trivial, a16869, trivial, a16865, trivial, trivial, trivial⟩

theorem a16871 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0421.g16871 ⟨a16870, a16864, a16862, trivial, trivial⟩

theorem a16872 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0421.g16872 ⟨trivial, trivial, trivial⟩

theorem a16873 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16873 ⟨trivial, a16872, trivial⟩

theorem a16874 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0421.g16874 ⟨trivial, a16873, trivial⟩

theorem a16875 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0421.g16875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16876 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0421.g16876 ⟨a16875, a16874, trivial, trivial⟩

theorem a16877 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0421.g16877 ⟨trivial, trivial, a16876, trivial⟩

theorem a16878 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0421.g16878 ⟨trivial, trivial, trivial⟩

theorem a16879 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0421.g16879 ⟨trivial, trivial, a16878, trivial⟩

theorem a16880 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0422.g16880 ⟨trivial, trivial, trivial⟩

theorem a16881 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16881 ⟨trivial, a16880, trivial⟩

theorem a16882 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0422.g16882 ⟨trivial, a16881, a16879, trivial⟩

theorem a16883 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0422.g16883 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16884 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0422.g16884 ⟨a16883, trivial, trivial⟩

theorem a16885 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0422.g16885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16886 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0422.g16886 ⟨a16885, a16884, trivial⟩

theorem a16887 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0422.g16887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16888 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0422.g16888 ⟨a16887, trivial, trivial, trivial, trivial⟩

theorem a16889 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0422.g16889 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16890 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0422.g16890 ⟨a16889, a16888, trivial⟩

theorem a16891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0422.g16891 ⟨trivial, trivial, trivial, trivial⟩

theorem a16892 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0422.g16892 ⟨trivial, trivial, trivial, trivial⟩

theorem a16893 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0422.g16893 ⟨trivial, trivial, trivial⟩

theorem a16894 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16894 ⟨trivial, a16893, trivial⟩

theorem a16895 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0422.g16895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16896 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0422.g16896 ⟨a16895, a16894, a16892, trivial, trivial, a16891, trivial⟩

theorem a16897 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0422.g16897 ⟨a16896, a16890, trivial⟩

theorem a16898 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16898 ⟨trivial, a16897, trivial⟩

theorem a16899 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0422.g16899 ⟨trivial, a16898, a16886, trivial⟩

theorem a16900 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0422.g16900 ⟨trivial, trivial, trivial, trivial⟩

theorem a16901 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0422.g16901 ⟨trivial, trivial, trivial, trivial⟩

theorem a16902 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0422.g16902 ⟨trivial, trivial, trivial, trivial⟩

theorem a16903 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16903 ⟨trivial, a16902, trivial⟩

theorem a16904 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0422.g16904 ⟨trivial, a16903, trivial, trivial⟩

theorem a16905 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0422.g16905 ⟨trivial, trivial, trivial⟩

theorem a16906 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16906 ⟨trivial, a16905, trivial⟩

theorem a16907 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16907 ⟨trivial, a16906, trivial⟩

theorem a16908 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0422.g16908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16909 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0422.g16909 ⟨a16908, a16907, a16904, a16901, trivial, trivial, trivial, a16900, trivial⟩

theorem a16910 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0422.g16910 ⟨a16909, a16899, a16882, trivial, trivial⟩

theorem a16911 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0422.g16911 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16912 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16912 ⟨trivial, a16911, trivial⟩

theorem a16913 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0422.g16913 ⟨a16912, a16910, trivial⟩

theorem a16914 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0422.g16914 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16915 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0422.g16915 ⟨trivial, a16914, trivial, trivial, trivial⟩

theorem a16916 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0422.g16916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16917 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0422.g16917 ⟨trivial, trivial, trivial⟩

theorem a16918 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16918 ⟨trivial, a16917, trivial⟩

theorem a16919 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0422.g16919 ⟨trivial, a16918, trivial⟩

theorem a16920 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0423.g16920 ⟨trivial, a16919, a16916, trivial, trivial, trivial⟩

theorem a16921 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0423.g16921 ⟨trivial, a16920, trivial⟩

theorem a16922 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0423.g16922 ⟨trivial, a16921, trivial, trivial, trivial, trivial, a16915, trivial⟩

theorem a16923 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0423.g16923 ⟨a16922, a16913, a16877, a16871, trivial⟩

theorem a16924 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0423.g16924 ⟨trivial, trivial, trivial⟩

theorem a16925 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0423.g16925 ⟨trivial, trivial, a16924, trivial⟩

theorem a16926 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0423.g16926 ⟨trivial, trivial, a16925, trivial, trivial⟩

theorem a16927 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0423.g16927 ⟨trivial, trivial, trivial, trivial⟩

theorem a16928 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0423.g16928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16929 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0423.g16929 ⟨a16928, a16927, trivial, trivial⟩

theorem a16930 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0423.g16930 ⟨trivial, trivial, a16929, trivial⟩

theorem a16931 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0423.g16931 ⟨trivial, trivial, a16930, trivial⟩

theorem a16932 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0423.g16932 ⟨trivial, trivial, trivial, trivial⟩

theorem a16933 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0423.g16933 ⟨trivial, trivial, a16932, trivial, trivial⟩

theorem a16934 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0423.g16934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16935 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0423.g16935 ⟨a16934, trivial, trivial⟩

theorem a16936 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0423.g16936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16937 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0423.g16937 ⟨a16936, a16935, trivial⟩

theorem a16938 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0423.g16938 ⟨trivial, trivial, trivial, trivial⟩

theorem a16939 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0423.g16939 ⟨trivial, trivial, trivial, trivial⟩

theorem a16940 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0423.g16940 ⟨trivial, a16939, trivial, trivial, trivial, trivial, trivial⟩

theorem a16941 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0423.g16941 ⟨a16940, a16938, trivial⟩

theorem a16942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0423.g16942 ⟨trivial, trivial, trivial, trivial⟩

theorem a16943 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0423.g16943 ⟨trivial, trivial, trivial, trivial⟩

theorem a16944 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 54 Block0423.g16944 ⟨trivial, trivial, a16943, trivial, trivial, a16942, trivial⟩

theorem a16945 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0423.g16945 ⟨a16944, a16941, trivial⟩

theorem a16946 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0423.g16946 ⟨trivial, a16945, trivial⟩

theorem a16947 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0423.g16947 ⟨trivial, a16946, a16937, trivial⟩

theorem a16948 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0423.g16948 ⟨trivial, trivial, trivial⟩

theorem a16949 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0423.g16949 ⟨trivial, a16948, trivial⟩

theorem a16950 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0423.g16950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16951 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0423.g16951 ⟨trivial, trivial, trivial, trivial⟩

theorem a16952 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0423.g16952 ⟨trivial, a16951, trivial⟩

theorem a16953 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0423.g16953 ⟨trivial, a16952, trivial, trivial⟩

theorem a16954 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0423.g16954 ⟨trivial, trivial, trivial⟩

theorem a16955 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0423.g16955 ⟨trivial, a16954, trivial⟩

theorem a16956 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0423.g16956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16957 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0423.g16957 ⟨a16956, a16955, a16953, a16950, trivial, trivial, trivial, a16949, trivial⟩

theorem a16958 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0423.g16958 ⟨a16957, a16947, a16933, trivial, trivial⟩

theorem a16959 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0423.g16959 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
