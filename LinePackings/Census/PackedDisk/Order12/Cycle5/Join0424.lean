module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1696
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1697
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1698
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1699
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0423

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a67840 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67840 ⟨trivial, a67839, trivial⟩

theorem a67841 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1696.g67841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67842 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1696.g67842 ⟨a67841, a67840, trivial, a67833, trivial⟩

theorem a67843 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67843 ⟨trivial, a67842, trivial⟩

theorem a67844 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1696.g67844 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67845 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1696.g67845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67846 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67846 ⟨trivial, a67845, trivial⟩

theorem a67847 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1696.g67847 ⟨trivial, a67846, trivial, trivial, trivial, trivial⟩

theorem a67848 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67848 ⟨trivial, a67847, trivial⟩

theorem a67849 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block1696.g67849 ⟨trivial, a67848, trivial, trivial, trivial, trivial, trivial, trivial, a67844, trivial⟩

theorem a67850 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1696.g67850 ⟨a67849, a67843, trivial, trivial, trivial, trivial, a67826, trivial⟩

theorem a67851 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1696.g67851 ⟨a67850, a67819, a67796, a67791, trivial⟩

theorem a67852 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1696.g67852 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67853 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67853 ⟨trivial, a67852, trivial⟩

theorem a67854 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1696.g67854 ⟨trivial, a67853, trivial, trivial, trivial⟩

theorem a67855 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1696.g67855 ⟨a67854, trivial⟩

theorem a67856 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67856 ⟨trivial, a67855, trivial⟩

theorem a67857 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67857 ⟨trivial, a67856, trivial⟩

theorem a67858 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1696.g67858 ⟨a67857, trivial⟩

theorem a67859 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1696.g67859 ⟨trivial, trivial, trivial, trivial⟩

theorem a67860 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1696.g67860 ⟨a67859, trivial, trivial⟩

theorem a67861 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1696.g67861 ⟨trivial, trivial, trivial⟩

theorem a67862 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67862 ⟨trivial, a67861, trivial⟩

theorem a67863 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1696.g67863 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67864 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1696.g67864 ⟨a67863, a67862, trivial⟩

theorem a67865 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67865 ⟨trivial, a67864, trivial⟩

theorem a67866 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1696.g67866 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67867 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1696.g67867 ⟨a67866, a67865, trivial, trivial, trivial, trivial⟩

theorem a67868 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1696.g67868 ⟨a67867, a67860, trivial, trivial⟩

theorem a67869 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1696.g67869 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67870 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1696.g67870 ⟨a67869, trivial, trivial⟩

theorem a67871 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1696.g67871 ⟨trivial, trivial, trivial, trivial⟩

theorem a67872 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1696.g67872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67873 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1696.g67873 ⟨a67872, trivial, trivial, trivial, a67871, trivial⟩

theorem a67874 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1696.g67874 ⟨a67873, a67870, trivial⟩

theorem a67875 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67875 ⟨trivial, a67874, trivial⟩

theorem a67876 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1696.g67876 ⟨trivial, trivial, trivial, trivial⟩

theorem a67877 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1696.g67877 ⟨a67876, a67875, trivial⟩

theorem a67878 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1696.g67878 ⟨trivial, trivial, trivial⟩

theorem a67879 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1696.g67879 ⟨trivial, a67878, trivial⟩

theorem a67880 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1697.g67880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67881 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1697.g67881 ⟨a67880, trivial, a67879, trivial⟩

theorem a67882 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1697.g67882 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67883 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1697.g67883 ⟨a67882, trivial, trivial, trivial⟩

theorem a67884 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67884 ⟨trivial, a67883, trivial⟩

theorem a67885 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67885 ⟨trivial, a67884, trivial⟩

theorem a67886 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1697.g67886 ⟨trivial, trivial, trivial⟩

theorem a67887 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1697.g67887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67888 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1697.g67888 ⟨a67887, a67886, trivial⟩

theorem a67889 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67889 ⟨trivial, a67888, trivial⟩

theorem a67890 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1697.g67890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67891 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1697.g67891 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67892 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67892 ⟨trivial, a67891, trivial⟩

theorem a67893 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67893 ⟨trivial, a67892, trivial⟩

theorem a67894 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block1697.g67894 ⟨trivial, trivial, a67893, trivial, trivial, trivial, trivial, a67890, trivial⟩

theorem a67895 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block1697.g67895 ⟨a67894, a67889, a67885, trivial, trivial, trivial, a67881, trivial⟩

theorem a67896 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1697.g67896 ⟨a67895, a67877, trivial, trivial⟩

theorem a67897 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1697.g67897 ⟨trivial, trivial, trivial, trivial⟩

theorem a67898 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67898 ⟨trivial, a67897, trivial⟩

theorem a67899 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1697.g67899 ⟨a67898, a67896, trivial⟩

theorem a67900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1697.g67900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67901 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1697.g67901 ⟨trivial, trivial, a67900, trivial⟩

theorem a67902 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1697.g67902 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67903 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1697.g67903 ⟨a67902, a67901, trivial, trivial⟩

theorem a67904 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1697.g67904 ⟨trivial, trivial, trivial, trivial⟩

theorem a67905 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1697.g67905 ⟨trivial, trivial, trivial⟩

theorem a67906 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1697.g67906 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1697.g67907 ⟨a67906, a67905, trivial⟩

theorem a67908 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67908 ⟨trivial, a67907, trivial⟩

theorem a67909 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1697.g67909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67910 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1697.g67910 ⟨a67909, a67908, a67904, trivial, trivial⟩

theorem a67911 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67911 ⟨trivial, a67910, trivial⟩

theorem a67912 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1697.g67912 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67913 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1697.g67913 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67914 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1697.g67914 ⟨trivial, a67913, trivial⟩

theorem a67915 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1697.g67915 ⟨trivial, a67914, trivial, trivial, trivial, trivial, a67912, trivial⟩

theorem a67916 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1697.g67916 ⟨a67915, a67911, trivial, trivial, trivial, a67903, trivial⟩

theorem a67917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1697.g67917 ⟨a67916, a67899, a67868, trivial⟩

theorem a67918 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1697.g67918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67919 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1697.g67919 ⟨a67918, trivial, trivial, trivial⟩

theorem a67920 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1698.g67920 ⟨trivial, trivial, trivial, trivial⟩

theorem a67921 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67921 ⟨trivial, a67920, trivial⟩

theorem a67922 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1698.g67922 ⟨trivial, a67921, trivial, trivial⟩

theorem a67923 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1698.g67923 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67924 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67924 ⟨trivial, a67923, trivial⟩

theorem a67925 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1698.g67925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67926 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1698.g67926 ⟨a67925, a67924, trivial, trivial⟩

theorem a67927 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67927 ⟨trivial, a67926, trivial⟩

theorem a67928 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1698.g67928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67929 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1698.g67929 ⟨a67928, a67927, a67922, a67919, trivial⟩

theorem a67930 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1698.g67930 ⟨trivial, trivial, trivial⟩

theorem a67931 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67931 ⟨trivial, a67930, trivial⟩

theorem a67932 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1698.g67932 ⟨trivial, a67931, trivial, trivial, trivial⟩

theorem a67933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1698.g67933 ⟨trivial, trivial, trivial, trivial⟩

theorem a67934 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67934 ⟨trivial, a67933, trivial⟩

theorem a67935 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1698.g67935 ⟨trivial, trivial, trivial⟩

theorem a67936 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67936 ⟨trivial, a67935, trivial⟩

theorem a67937 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1698.g67937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67938 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1698.g67938 ⟨a67937, a67936, a67934, trivial, trivial⟩

theorem a67939 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67939 ⟨trivial, a67938, trivial⟩

theorem a67940 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1698.g67940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67941 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1698.g67941 ⟨a67940, a67939, trivial, a67932, trivial⟩

theorem a67942 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67942 ⟨trivial, a67941, trivial⟩

theorem a67943 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1698.g67943 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67944 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1698.g67944 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67945 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67945 ⟨trivial, a67944, trivial⟩

theorem a67946 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1698.g67946 ⟨trivial, a67945, trivial, trivial, trivial, trivial, a67943, trivial⟩

theorem a67947 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1698.g67947 ⟨a67946, a67942, trivial, trivial, a67929, trivial⟩

theorem a67948 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1698.g67948 ⟨a67947, a67917, trivial⟩

theorem a67949 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1698.g67949 ⟨trivial, trivial, trivial, trivial⟩

theorem a67950 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67950 ⟨trivial, a67949, trivial⟩

theorem a67951 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1698.g67951 ⟨trivial, a67950, trivial, trivial⟩

theorem a67952 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1698.g67952 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1698.g67953 ⟨a67952, a67951, trivial⟩

theorem a67954 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67954 ⟨trivial, a67953, trivial⟩

theorem a67955 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1698.g67955 ⟨a67954, a67948, trivial⟩

theorem a67956 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1698.g67956 ⟨trivial, trivial, trivial, trivial⟩

theorem a67957 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1698.g67957 ⟨trivial, a67956, trivial⟩

theorem a67958 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1698.g67958 ⟨trivial, a67957, trivial, trivial⟩

theorem a67959 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1698.g67959 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67960 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1699.g67960 ⟨a67959, a67958, trivial⟩

theorem a67961 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1699.g67961 ⟨trivial, trivial, trivial, trivial⟩

theorem a67962 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67962 ⟨trivial, a67961, trivial⟩

theorem a67963 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1699.g67963 ⟨trivial, a67962, trivial, trivial⟩

theorem a67964 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1699.g67964 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67965 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1699.g67965 ⟨a67964, a67963, trivial⟩

theorem a67966 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67966 ⟨trivial, a67965, trivial⟩

theorem a67967 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1699.g67967 ⟨trivial, a67966, a67960, trivial⟩

theorem a67968 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1699.g67968 ⟨a67967, a67955, trivial⟩

theorem a67969 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1699.g67969 ⟨trivial, trivial, trivial, trivial⟩

theorem a67970 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1699.g67970 ⟨trivial, trivial, a67969, trivial⟩

theorem a67971 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1699.g67971 ⟨trivial, trivial, trivial⟩

theorem a67972 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1699.g67972 ⟨trivial, trivial, a67971, trivial⟩

theorem a67973 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1699.g67973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67974 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1699.g67974 ⟨a67973, trivial, trivial, trivial, trivial⟩

theorem a67975 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67975 ⟨trivial, a67974, trivial⟩

theorem a67976 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1699.g67976 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a67977 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1699.g67977 ⟨a67976, a67975, trivial⟩

theorem a67978 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1699.g67978 ⟨trivial, trivial, trivial, trivial⟩

theorem a67979 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1699.g67979 ⟨trivial, trivial, trivial, trivial, a67978, trivial⟩

theorem a67980 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1699.g67980 ⟨a67979, a67977, trivial⟩

theorem a67981 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67981 ⟨trivial, a67980, trivial⟩

theorem a67982 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1699.g67982 ⟨trivial, trivial, trivial⟩

theorem a67983 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1699.g67983 ⟨trivial, trivial, trivial, trivial⟩

theorem a67984 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67984 ⟨trivial, a67983, trivial⟩

theorem a67985 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1699.g67985 ⟨trivial, a67984, trivial, trivial, trivial, trivial, a67982, trivial⟩

theorem a67986 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 1 Block1699.g67986 ⟨a67985, a67981, a67972, a67970, trivial, trivial⟩

theorem a67987 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1699.g67987 ⟨a67986, trivial, trivial⟩

theorem a67988 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1699.g67988 ⟨trivial, trivial, trivial⟩

theorem a67989 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67989 ⟨trivial, a67988, trivial⟩

theorem a67990 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1699.g67990 ⟨trivial, a67989, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1699.g67991 ⟨a67990, trivial, trivial⟩

theorem a67992 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1699.g67992 ⟨trivial, trivial, trivial⟩

theorem a67993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67993 ⟨trivial, a67992, trivial⟩

theorem a67994 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67994 ⟨trivial, a67993, trivial⟩

theorem a67995 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67995 ⟨trivial, a67994, trivial⟩

theorem a67996 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1699.g67996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a67997 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1699.g67997 ⟨a67996, a67995, trivial, trivial⟩

theorem a67998 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1699.g67998 ⟨trivial, a67997, trivial⟩

theorem a67999 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1699.g67999 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
