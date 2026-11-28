module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0796
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0797
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0798
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0799
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0198

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a31840 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0796.g31840 ⟨a31839, a31838, trivial, trivial, trivial, trivial⟩

theorem a31841 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0796.g31841 ⟨a31840, a31835, trivial, trivial⟩

theorem a31842 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0796.g31842 ⟨trivial, trivial, trivial, trivial⟩

theorem a31843 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0796.g31843 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31844 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0796.g31844 ⟨a31843, trivial, trivial, a31842, trivial⟩

theorem a31845 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0796.g31845 ⟨a31844, a31841, trivial⟩

theorem a31846 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0796.g31846 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31847 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0796.g31847 ⟨a31846, trivial, trivial, trivial⟩

theorem a31848 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0796.g31848 ⟨a31847, trivial⟩

theorem a31849 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0796.g31849 ⟨a31848, trivial⟩

theorem a31850 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0796.g31850 ⟨trivial, trivial, trivial⟩

theorem a31851 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0796.g31851 ⟨trivial, trivial, trivial⟩

theorem a31852 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0796.g31852 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31853 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0796.g31853 ⟨a31852, a31851, trivial, trivial⟩

theorem a31854 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0796.g31854 ⟨a31853, trivial⟩

theorem a31855 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0796.g31855 ⟨trivial, a31854, a31850, trivial⟩

theorem a31856 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0796.g31856 ⟨a31855, a31849, a31845, trivial⟩

theorem a31857 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0796.g31857 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31858 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0796.g31858 ⟨a31857, trivial, trivial, trivial⟩

theorem a31859 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0796.g31859 ⟨trivial, trivial, trivial⟩

theorem a31860 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0796.g31860 ⟨trivial, a31859, trivial⟩

theorem a31861 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0796.g31861 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31862 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0796.g31862 ⟨trivial, a31861, trivial⟩

theorem a31863 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0796.g31863 ⟨trivial, a31862, trivial⟩

theorem a31864 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0796.g31864 ⟨trivial, trivial, trivial, trivial, a31863, trivial⟩

theorem a31865 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0796.g31865 ⟨a31864, a31860, trivial, a31858, trivial⟩

theorem a31866 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0796.g31866 ⟨trivial, trivial, trivial, trivial⟩

theorem a31867 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0796.g31867 ⟨trivial, a31866, trivial⟩

theorem a31868 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0796.g31868 ⟨trivial, a31867, trivial, trivial⟩

theorem a31869 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0796.g31869 ⟨trivial, trivial, trivial, trivial⟩

theorem a31870 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0796.g31870 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31871 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0796.g31871 ⟨a31870, trivial, trivial, trivial, trivial, trivial⟩

theorem a31872 : GoodAt (mkPar 11 4) tab11 [5, 0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0796.g31872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31873 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 30 Block0796.g31873 ⟨a31872, trivial, trivial, trivial, trivial, a31871, trivial⟩

theorem a31874 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0796.g31874 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31875 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0796.g31875 ⟨trivial, a31874, trivial⟩

theorem a31876 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0796.g31876 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31877 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0796.g31877 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31876, trivial⟩

theorem a31878 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0796.g31878 ⟨a31877, a31875, trivial, a31873, trivial⟩

theorem a31879 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0796.g31879 ⟨trivial, a31878, trivial⟩

theorem a31880 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0797.g31880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31881 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0797.g31881 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a31880, trivial⟩

theorem a31882 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0797.g31882 ⟨trivial, trivial, trivial, a31881, trivial⟩

theorem a31883 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0797.g31883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31884 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0797.g31884 ⟨trivial, trivial, trivial, trivial, a31883, trivial⟩

theorem a31885 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0797.g31885 ⟨trivial, a31884, trivial⟩

theorem a31886 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0797.g31886 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31887 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0797.g31887 ⟨a31886, a31885, trivial, trivial, trivial, trivial, a31882, trivial⟩

theorem a31888 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 11 Block0797.g31888 ⟨a31887, a31879, trivial, a31869, trivial, trivial, trivial⟩

theorem a31889 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0797.g31889 ⟨a31888, a31868, a31865, trivial, trivial⟩

theorem a31890 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0797.g31890 ⟨trivial, trivial, trivial⟩

theorem a31891 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0797.g31891 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31892 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0797.g31892 ⟨a31891, a31890, trivial, trivial, trivial, trivial⟩

theorem a31893 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0797.g31893 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31894 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0797.g31894 ⟨trivial, trivial, a31893, trivial⟩

theorem a31895 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0797.g31895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31896 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0797.g31896 ⟨trivial, trivial, trivial, a31895, trivial⟩

theorem a31897 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0797.g31897 ⟨trivial, a31896, trivial⟩

theorem a31898 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0797.g31898 ⟨trivial, a31897, trivial, trivial, trivial, trivial, trivial, a31894, trivial⟩

theorem a31899 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0797.g31899 ⟨a31898, trivial, a31892, trivial, trivial⟩

theorem a31900 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0797.g31900 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31901 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0797.g31901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31902 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0797.g31902 ⟨trivial, a31901, trivial⟩

theorem a31903 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0797.g31903 ⟨trivial, a31902, trivial, trivial⟩

theorem a31904 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0797.g31904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31905 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0797.g31905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31906 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0797.g31906 ⟨trivial, trivial, a31905, trivial⟩

theorem a31907 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0797.g31907 ⟨trivial, a31906, trivial⟩

theorem a31908 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0797.g31908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31909 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 5 Block0797.g31909 ⟨a31908, a31907, trivial, a31904, trivial, trivial⟩

theorem a31910 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0797.g31910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31911 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0797.g31911 ⟨trivial, trivial, trivial, a31910, trivial⟩

theorem a31912 : GoodAt (mkPar 11 4) tab11 [4, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0797.g31912 ⟨trivial, a31911, trivial⟩

theorem a31913 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0797.g31913 ⟨trivial, a31912, trivial, trivial, trivial, trivial, trivial⟩

theorem a31914 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0797.g31914 ⟨trivial, a31913, trivial⟩

theorem a31915 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0797.g31915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31916 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0797.g31916 ⟨a31915, a31914, trivial, trivial, trivial, trivial, trivial, a31909, trivial⟩

theorem a31917 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0797.g31917 ⟨a31916, a31903, a31900, trivial, a31899, trivial⟩

theorem a31918 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0797.g31918 ⟨a31917, a31889, trivial⟩

theorem a31919 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0797.g31919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31920 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0798.g31920 ⟨a31919, trivial, trivial, trivial, trivial⟩

theorem a31921 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0798.g31921 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31922 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0798.g31922 ⟨a31921, a31920, trivial⟩

theorem a31923 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0798.g31923 ⟨trivial, a31922, trivial⟩

theorem a31924 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0798.g31924 ⟨a31923, a31918, trivial⟩

theorem a31925 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0798.g31925 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31926 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0798.g31926 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31927 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0798.g31927 ⟨trivial, a31926, trivial⟩

theorem a31928 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0798.g31928 ⟨trivial, a31927, trivial⟩

theorem a31929 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0798.g31929 ⟨trivial, a31928, trivial⟩

theorem a31930 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0798.g31930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31931 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0798.g31931 ⟨a31930, a31929, trivial, trivial, a31925, trivial⟩

theorem a31932 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0798.g31932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31933 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0798.g31933 ⟨trivial, trivial, trivial, a31932, trivial⟩

theorem a31934 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0798.g31934 ⟨trivial, a31933, trivial⟩

theorem a31935 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0798.g31935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31936 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0798.g31936 ⟨a31935, a31934, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31937 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0798.g31937 ⟨a31936, trivial, a31931, trivial, trivial⟩

theorem a31938 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0798.g31938 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31939 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0798.g31939 ⟨a31938, a31937, trivial⟩

theorem a31940 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0798.g31940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31941 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0798.g31941 ⟨a31940, trivial, trivial, trivial, trivial⟩

theorem a31942 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0798.g31942 ⟨a31941, trivial⟩

theorem a31943 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0798.g31943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31944 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0798.g31944 ⟨a31943, trivial, trivial, trivial, trivial⟩

theorem a31945 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0798.g31945 ⟨trivial, a31944, trivial⟩

theorem a31946 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0798.g31946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31947 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0798.g31947 ⟨a31946, a31945, trivial, trivial, trivial⟩

theorem a31948 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0798.g31948 ⟨a31947, trivial⟩

theorem a31949 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0798.g31949 ⟨trivial, a31948, a31942, trivial⟩

theorem a31950 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0798.g31950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31951 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0798.g31951 ⟨a31950, trivial, trivial, trivial, trivial⟩

theorem a31952 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0798.g31952 ⟨trivial, trivial, trivial, trivial⟩

theorem a31953 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0798.g31953 ⟨trivial, a31952, trivial⟩

theorem a31954 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0798.g31954 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31955 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0798.g31955 ⟨a31954, a31953, a31951, trivial⟩

theorem a31956 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0798.g31956 ⟨trivial, trivial, a31955, trivial⟩

theorem a31957 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0798.g31957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31958 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0798.g31958 ⟨trivial, trivial, trivial, trivial, a31957, trivial⟩

theorem a31959 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0798.g31959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31960 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0799.g31960 ⟨trivial, trivial, trivial, trivial, a31959, trivial⟩

theorem a31961 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0799.g31961 ⟨trivial, a31960, trivial⟩

theorem a31962 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0799.g31962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31963 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 31 Block0799.g31963 ⟨a31962, a31961, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31964 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 13 Block0799.g31964 ⟨a31963, trivial, trivial, a31958, trivial, trivial⟩

theorem a31965 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0799.g31965 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31966 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0799.g31966 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31967 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0799.g31967 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31968 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0799.g31968 ⟨trivial, a31967, trivial⟩

theorem a31969 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0799.g31969 ⟨trivial, a31968, trivial, trivial, trivial, trivial, trivial, a31966, trivial⟩

theorem a31970 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0799.g31970 ⟨a31969, trivial, a31965, trivial, trivial⟩

theorem a31971 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0799.g31971 ⟨trivial, a31970, trivial⟩

theorem a31972 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0799.g31972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31973 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0799.g31973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31974 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 13 Block0799.g31974 ⟨a31973, trivial, trivial, a31972, trivial, trivial⟩

theorem a31975 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0799.g31975 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31976 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0799.g31976 ⟨trivial, a31975, trivial⟩

theorem a31977 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0799.g31977 ⟨trivial, a31976, trivial, trivial, trivial, trivial, trivial⟩

theorem a31978 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0799.g31978 ⟨trivial, a31977, trivial⟩

theorem a31979 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0799.g31979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31980 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0799.g31980 ⟨a31979, a31978, trivial, trivial, trivial, trivial, a31974, trivial⟩

theorem a31981 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0799.g31981 ⟨a31980, a31971, a31964, trivial⟩

theorem a31982 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0799.g31982 ⟨trivial, trivial, trivial, trivial⟩

theorem a31983 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0799.g31983 ⟨a31982, trivial⟩

theorem a31984 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0799.g31984 ⟨a31983, a31981, trivial⟩

theorem a31985 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0799.g31985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31986 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0799.g31986 ⟨trivial, trivial, trivial, a31985, trivial, trivial⟩

theorem a31987 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0799.g31987 ⟨trivial, trivial, trivial⟩

theorem a31988 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0799.g31988 ⟨trivial, a31987, a31986, trivial⟩

theorem a31989 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0799.g31989 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a31990 : GoodAt (mkPar 11 4) tab11 [2, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0799.g31990 ⟨a31989, trivial⟩

theorem a31991 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0799.g31991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31992 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0799.g31992 ⟨trivial, trivial, trivial, trivial⟩

theorem a31993 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0799.g31993 ⟨trivial, a31992, trivial, trivial, trivial, trivial, trivial⟩

theorem a31994 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0799.g31994 ⟨trivial, a31993, trivial⟩

theorem a31995 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0799.g31995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a31996 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0799.g31996 ⟨a31995, a31994, trivial, a31991, trivial⟩

theorem a31997 : GoodAt (mkPar 11 4) tab11 [3, 4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0799.g31997 ⟨a31996, trivial⟩

theorem a31998 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 18 Block0799.g31998 ⟨trivial, a31997, a31990, trivial, a31988, trivial⟩

theorem a31999 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0799.g31999 ⟨a31998, a31984, a31956, a31949, a31939, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
