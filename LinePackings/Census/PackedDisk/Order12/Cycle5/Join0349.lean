module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1396
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1397
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1398
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1399
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0348

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a55840 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1396.g55840 ⟨trivial, a55839, trivial⟩

theorem a55841 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1396.g55841 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55842 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1396.g55842 ⟨a55841, a55840, trivial⟩

theorem a55843 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1396.g55843 ⟨trivial, a55842, trivial⟩

theorem a55844 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1396.g55844 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55845 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1396.g55845 ⟨a55844, a55843, a55838, a55829, trivial, trivial, a55827, trivial⟩

theorem a55846 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1396.g55846 ⟨a55845, a55821, a55795, trivial⟩

theorem a55847 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1396.g55847 ⟨trivial, trivial, trivial, trivial⟩

theorem a55848 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1396.g55848 ⟨trivial, a55847, trivial⟩

theorem a55849 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1396.g55849 ⟨a55848, a55846, trivial⟩

theorem a55850 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1396.g55850 ⟨trivial, trivial, trivial⟩

theorem a55851 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1396.g55851 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55852 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1396.g55852 ⟨trivial, trivial, a55851, trivial, trivial⟩

theorem a55853 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1396.g55853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55854 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1396.g55854 ⟨a55853, a55852, a55850, trivial⟩

theorem a55855 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1396.g55855 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55856 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1396.g55856 ⟨trivial, trivial, trivial, trivial⟩

theorem a55857 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1396.g55857 ⟨trivial, trivial, trivial⟩

theorem a55858 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1396.g55858 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55859 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1396.g55859 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55860 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1396.g55860 ⟨trivial, a55859, trivial⟩

theorem a55861 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1396.g55861 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55862 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1396.g55862 ⟨a55861, a55860, trivial⟩

theorem a55863 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1396.g55863 ⟨trivial, a55862, trivial⟩

theorem a55864 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1396.g55864 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55865 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1396.g55865 ⟨a55864, a55863, a55858, a55857, trivial⟩

theorem a55866 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1396.g55866 ⟨trivial, a55865, trivial⟩

theorem a55867 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1396.g55867 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55868 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1396.g55868 ⟨a55867, a55866, a55856, a55855, trivial, trivial, trivial, a55854, trivial⟩

theorem a55869 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1396.g55869 ⟨a55868, a55849, a55778, a55773, a55772, trivial⟩

theorem a55870 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1396.g55870 ⟨trivial, trivial, trivial, trivial⟩

theorem a55871 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1396.g55871 ⟨trivial, trivial, a55870, trivial⟩

theorem a55872 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1396.g55872 ⟨trivial, trivial, trivial, trivial⟩

theorem a55873 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1396.g55873 ⟨trivial, a55872, trivial⟩

theorem a55874 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1396.g55874 ⟨trivial, a55873, a55871, trivial, trivial⟩

theorem a55875 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1396.g55875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55876 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1396.g55876 ⟨a55875, trivial, trivial⟩

theorem a55877 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1396.g55877 ⟨trivial, trivial, trivial, trivial⟩

theorem a55878 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1396.g55878 ⟨trivial, trivial, trivial⟩

theorem a55879 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1396.g55879 ⟨a55878, trivial⟩

theorem a55880 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1397.g55880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55881 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1397.g55881 ⟨a55880, a55879, a55877, a55876, trivial⟩

theorem a55882 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1397.g55882 ⟨trivial, trivial, a55881, trivial⟩

theorem a55883 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1397.g55883 ⟨trivial, trivial, trivial⟩

theorem a55884 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55884 ⟨trivial, a55883, trivial⟩

theorem a55885 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1397.g55885 ⟨trivial, a55884, trivial, trivial⟩

theorem a55886 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1397.g55886 ⟨trivial, a55885, trivial, trivial, trivial⟩

theorem a55887 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1397.g55887 ⟨a55886, trivial, trivial⟩

theorem a55888 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1397.g55888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55889 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1397.g55889 ⟨a55888, trivial, trivial⟩

theorem a55890 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1397.g55890 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55891 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1397.g55891 ⟨a55890, a55889, trivial⟩

theorem a55892 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1397.g55892 ⟨trivial, trivial, trivial, trivial⟩

theorem a55893 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1397.g55893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55894 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55894 ⟨trivial, a55893, trivial⟩

theorem a55895 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55895 ⟨trivial, a55894, trivial⟩

theorem a55896 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1397.g55896 ⟨trivial, a55895, trivial, trivial, trivial, trivial, trivial⟩

theorem a55897 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1397.g55897 ⟨a55896, a55892, trivial⟩

theorem a55898 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1397.g55898 ⟨trivial, trivial, trivial, trivial⟩

theorem a55899 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1397.g55899 ⟨trivial, trivial, trivial, trivial⟩

theorem a55900 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55900 ⟨trivial, a55899, trivial⟩

theorem a55901 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55901 ⟨trivial, a55900, trivial⟩

theorem a55902 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 54 Block1397.g55902 ⟨trivial, trivial, a55901, trivial, trivial, a55898, trivial⟩

theorem a55903 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1397.g55903 ⟨a55902, a55897, trivial⟩

theorem a55904 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55904 ⟨trivial, a55903, trivial⟩

theorem a55905 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1397.g55905 ⟨trivial, a55904, a55891, trivial⟩

theorem a55906 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1397.g55906 ⟨trivial, trivial, trivial⟩

theorem a55907 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55907 ⟨trivial, a55906, trivial⟩

theorem a55908 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1397.g55908 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55909 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1397.g55909 ⟨trivial, trivial, trivial⟩

theorem a55910 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55910 ⟨trivial, a55909, trivial⟩

theorem a55911 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1397.g55911 ⟨trivial, a55910, trivial, trivial⟩

theorem a55912 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55912 ⟨trivial, a55911, trivial⟩

theorem a55913 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1397.g55913 ⟨trivial, a55912, trivial, trivial⟩

theorem a55914 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1397.g55914 ⟨trivial, trivial, trivial⟩

theorem a55915 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55915 ⟨trivial, a55914, trivial⟩

theorem a55916 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1397.g55916 ⟨trivial, a55915, trivial⟩

theorem a55917 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1397.g55917 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55918 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1397.g55918 ⟨a55917, a55916, a55913, a55908, trivial, trivial, a55907, trivial⟩

theorem a55919 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1397.g55919 ⟨a55918, a55905, a55887, trivial⟩

theorem a55920 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1398.g55920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55921 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1398.g55921 ⟨trivial, trivial, trivial⟩

theorem a55922 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1398.g55922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55923 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1398.g55923 ⟨a55922, trivial, a55921, trivial⟩

theorem a55924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1398.g55924 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1398.g55925 ⟨a55924, trivial, trivial⟩

theorem a55926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1398.g55926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55927 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1398.g55927 ⟨a55926, a55925, trivial⟩

theorem a55928 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1398.g55928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55929 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1398.g55929 ⟨a55928, trivial, trivial⟩

theorem a55930 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1398.g55930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1398.g55931 ⟨a55930, a55929, trivial⟩

theorem a55932 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1398.g55932 ⟨trivial, a55931, trivial⟩

theorem a55933 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1398.g55933 ⟨trivial, trivial, trivial, trivial⟩

theorem a55934 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1398.g55934 ⟨trivial, trivial, trivial, trivial⟩

theorem a55935 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1398.g55935 ⟨trivial, a55934, trivial⟩

theorem a55936 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1398.g55936 ⟨trivial, a55935, trivial, trivial⟩

theorem a55937 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1398.g55937 ⟨trivial, trivial, trivial, trivial⟩

theorem a55938 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1398.g55938 ⟨trivial, a55937, trivial⟩

theorem a55939 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block1398.g55939 ⟨trivial, a55938, a55936, trivial, trivial, a55933, trivial⟩

theorem a55940 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1398.g55940 ⟨a55939, a55932, a55927, trivial⟩

theorem a55941 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1398.g55941 ⟨trivial, a55940, trivial⟩

theorem a55942 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1398.g55942 ⟨trivial, a55941, a55923, trivial⟩

theorem a55943 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1398.g55943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55944 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1398.g55944 ⟨a55943, trivial, trivial⟩

theorem a55945 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1398.g55945 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55946 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1398.g55946 ⟨trivial, trivial, trivial, trivial⟩

theorem a55947 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1398.g55947 ⟨trivial, a55946, a55945, trivial, trivial, trivial, trivial⟩

theorem a55948 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1398.g55948 ⟨a55947, a55944, trivial⟩

theorem a55949 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1398.g55949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55950 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1398.g55950 ⟨a55949, trivial, trivial⟩

theorem a55951 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1398.g55951 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55952 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1398.g55952 ⟨a55951, a55950, trivial⟩

theorem a55953 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1398.g55953 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55954 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1398.g55954 ⟨a55953, trivial, trivial, trivial⟩

theorem a55955 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1398.g55955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55956 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1398.g55956 ⟨a55955, a55954, trivial⟩

theorem a55957 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1398.g55957 ⟨trivial, trivial, trivial, trivial⟩

theorem a55958 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1398.g55958 ⟨trivial, trivial, trivial, trivial⟩

theorem a55959 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1398.g55959 ⟨trivial, a55958, trivial⟩

theorem a55960 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55960 ⟨trivial, a55959, trivial⟩

theorem a55961 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 54 Block1399.g55961 ⟨trivial, trivial, a55960, trivial, trivial, a55957, trivial⟩

theorem a55962 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1399.g55962 ⟨a55961, a55956, trivial⟩

theorem a55963 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55963 ⟨trivial, a55962, trivial⟩

theorem a55964 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1399.g55964 ⟨trivial, a55963, a55952, trivial⟩

theorem a55965 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1399.g55965 ⟨trivial, trivial, trivial, trivial⟩

theorem a55966 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1399.g55966 ⟨trivial, trivial, trivial, trivial⟩

theorem a55967 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1399.g55967 ⟨trivial, trivial, a55966, trivial, trivial⟩

theorem a55968 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1399.g55968 ⟨trivial, trivial, trivial, trivial⟩

theorem a55969 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1399.g55969 ⟨trivial, trivial, trivial⟩

theorem a55970 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1399.g55970 ⟨trivial, a55969, trivial, trivial⟩

theorem a55971 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55971 ⟨trivial, a55970, trivial⟩

theorem a55972 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1399.g55972 ⟨trivial, a55971, a55968, trivial⟩

theorem a55973 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1399.g55973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55974 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 38 Block1399.g55974 ⟨a55973, trivial, a55972, a55967, trivial, trivial, a55965, trivial⟩

theorem a55975 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1399.g55975 ⟨a55974, a55964, a55948, trivial⟩

theorem a55976 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55976 ⟨trivial, a55975, trivial⟩

theorem a55977 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1399.g55977 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55978 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1399.g55978 ⟨trivial, trivial, a55977, trivial, trivial⟩

theorem a55979 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1399.g55979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55980 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1399.g55980 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55981 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1399.g55981 ⟨trivial, trivial, trivial, trivial⟩

theorem a55982 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1399.g55982 ⟨trivial, trivial, trivial, trivial⟩

theorem a55983 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55983 ⟨trivial, a55982, trivial⟩

theorem a55984 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1399.g55984 ⟨trivial, a55983, trivial, a55981, trivial⟩

theorem a55985 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55985 ⟨trivial, a55984, trivial⟩

theorem a55986 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1399.g55986 ⟨trivial, a55985, a55980, trivial⟩

theorem a55987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1399.g55987 ⟨trivial, trivial, trivial⟩

theorem a55988 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55988 ⟨trivial, a55987, trivial⟩

theorem a55989 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1399.g55989 ⟨trivial, a55988, trivial, trivial, trivial⟩

theorem a55990 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55990 ⟨trivial, a55989, trivial⟩

theorem a55991 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1399.g55991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55992 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1399.g55992 ⟨a55991, a55990, a55986, a55979, trivial, trivial, trivial, a55978, trivial⟩

theorem a55993 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1399.g55993 ⟨a55992, a55976, a55942, a55920, a55919, trivial⟩

theorem a55994 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1399.g55994 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55995 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1399.g55995 ⟨trivial, a55994, trivial⟩

theorem a55996 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1399.g55996 ⟨a55995, a55993, trivial⟩

theorem a55997 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1399.g55997 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55998 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1399.g55998 ⟨trivial, a55997, trivial, trivial⟩

theorem a55999 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 7, 8, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1399.g55999 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
