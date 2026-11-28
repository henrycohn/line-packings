module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0496
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0497
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0498
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0499
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0123

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a19840 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0496.g19840 ⟨trivial, a19839, trivial⟩

theorem a19841 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0496.g19841 ⟨trivial, trivial, trivial⟩

theorem a19842 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0496.g19842 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19843 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 11 Block0496.g19843 ⟨a19842, trivial, a19841, trivial, trivial, trivial⟩

theorem a19844 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0496.g19844 ⟨a19843, a19840, trivial, trivial⟩

theorem a19845 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0496.g19845 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19846 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0496.g19846 ⟨trivial, a19845, trivial⟩

theorem a19847 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0496.g19847 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19848 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0496.g19848 ⟨a19847, a19846, trivial, trivial, trivial, trivial⟩

theorem a19849 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0496.g19849 ⟨a19848, a19844, trivial⟩

theorem a19850 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0496.g19850 ⟨trivial, a19849, trivial⟩

theorem a19851 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0496.g19851 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19852 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0496.g19852 ⟨a19851, trivial, trivial, trivial⟩

theorem a19853 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0496.g19853 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19854 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0496.g19854 ⟨a19853, a19852, trivial⟩

theorem a19855 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0496.g19855 ⟨trivial, trivial, trivial, trivial⟩

theorem a19856 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0496.g19856 ⟨trivial, trivial, a19855, trivial⟩

theorem a19857 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0496.g19857 ⟨trivial, a19856, trivial⟩

theorem a19858 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0496.g19858 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19859 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0496.g19859 ⟨a19858, a19857, trivial, trivial, a19854, trivial⟩

theorem a19860 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0496.g19860 ⟨a19859, a19850, a19838, trivial⟩

theorem a19861 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0496.g19861 ⟨trivial, trivial, trivial, trivial⟩

theorem a19862 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0496.g19862 ⟨a19861, trivial⟩

theorem a19863 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0496.g19863 ⟨a19862, trivial⟩

theorem a19864 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0496.g19864 ⟨trivial, trivial, trivial⟩

theorem a19865 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0496.g19865 ⟨trivial, a19864, trivial, trivial⟩

theorem a19866 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0496.g19866 ⟨trivial, trivial, trivial, trivial⟩

theorem a19867 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0496.g19867 ⟨a19866, trivial⟩

theorem a19868 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0496.g19868 ⟨trivial, a19867, a19865, trivial⟩

theorem a19869 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0496.g19869 ⟨a19868, a19863, a19860, trivial⟩

theorem a19870 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0496.g19870 ⟨trivial, trivial, trivial⟩

theorem a19871 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0496.g19871 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19872 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0496.g19872 ⟨trivial, trivial, trivial, trivial⟩

theorem a19873 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0496.g19873 ⟨trivial, trivial, trivial, trivial⟩

theorem a19874 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0496.g19874 ⟨trivial, trivial, a19873, trivial⟩

theorem a19875 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0496.g19875 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19876 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0496.g19876 ⟨a19875, trivial, trivial, trivial, trivial, trivial⟩

theorem a19877 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0496.g19877 ⟨trivial, trivial, trivial, a19876, trivial⟩

theorem a19878 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0496.g19878 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19879 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0496.g19879 ⟨a19878, trivial, trivial, trivial⟩

theorem a19880 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0497.g19880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19881 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0497.g19881 ⟨trivial, trivial, trivial, a19880, trivial⟩

theorem a19882 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0497.g19882 ⟨trivial, trivial, trivial, trivial, trivial, a19881, trivial⟩

theorem a19883 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0497.g19883 ⟨a19882, a19879, a19877, trivial⟩

theorem a19884 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0497.g19884 ⟨trivial, a19883, trivial⟩

theorem a19885 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0497.g19885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19886 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0497.g19886 ⟨trivial, trivial, a19885, trivial⟩

theorem a19887 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0497.g19887 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19888 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0497.g19888 ⟨trivial, trivial, trivial⟩

theorem a19889 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0497.g19889 ⟨trivial, a19888, trivial, a19887, trivial⟩

theorem a19890 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0497.g19890 ⟨trivial, a19889, trivial⟩

theorem a19891 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0497.g19891 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19892 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0497.g19892 ⟨a19891, a19890, trivial, trivial, trivial, a19886, trivial⟩

theorem a19893 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 0 Block0497.g19893 ⟨a19892, a19884, a19874, a19872, a19871, trivial⟩

theorem a19894 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0497.g19894 ⟨a19893, a19870, trivial⟩

theorem a19895 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0497.g19895 ⟨trivial, trivial, trivial, trivial⟩

theorem a19896 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0497.g19896 ⟨trivial, trivial, a19895, trivial⟩

theorem a19897 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0497.g19897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19898 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0497.g19898 ⟨a19897, trivial, trivial, trivial, trivial⟩

theorem a19899 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0497.g19899 ⟨trivial, trivial, trivial, a19898, trivial⟩

theorem a19900 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0497.g19900 ⟨trivial, trivial, trivial, trivial⟩

theorem a19901 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0497.g19901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19902 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0497.g19902 ⟨trivial, trivial, trivial, a19901, trivial⟩

theorem a19903 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0497.g19903 ⟨trivial, trivial, trivial, trivial, trivial, a19902, trivial⟩

theorem a19904 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0497.g19904 ⟨a19903, a19900, a19899, trivial⟩

theorem a19905 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0497.g19905 ⟨trivial, a19904, trivial⟩

theorem a19906 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0497.g19906 ⟨trivial, trivial, trivial, trivial⟩

theorem a19907 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0497.g19907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19908 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0497.g19908 ⟨trivial, a19907, trivial⟩

theorem a19909 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0497.g19909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19910 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0497.g19910 ⟨a19909, a19908, trivial, trivial, trivial, trivial, trivial, a19906, trivial⟩

theorem a19911 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0497.g19911 ⟨a19910, a19905, trivial, trivial, trivial⟩

theorem a19912 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0497.g19912 ⟨trivial, a19911, trivial⟩

theorem a19913 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0497.g19913 ⟨trivial, trivial, trivial, trivial⟩

theorem a19914 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0497.g19914 ⟨trivial, a19913, trivial⟩

theorem a19915 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0497.g19915 ⟨trivial, a19914, trivial, trivial, trivial⟩

theorem a19916 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0497.g19916 ⟨trivial, trivial, trivial, trivial⟩

theorem a19917 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0497.g19917 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19918 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0497.g19918 ⟨trivial, trivial, a19917, trivial⟩

theorem a19919 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0497.g19919 ⟨trivial, a19918, trivial⟩

theorem a19920 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0498.g19920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19921 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0498.g19921 ⟨a19920, a19919, trivial, trivial, trivial, trivial⟩

theorem a19922 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0498.g19922 ⟨trivial, a19921, trivial⟩

theorem a19923 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0498.g19923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19924 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0498.g19924 ⟨a19923, a19922, a19916, trivial, trivial, trivial, a19915, trivial⟩

theorem a19925 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0498.g19925 ⟨a19924, a19912, a19896, trivial, trivial⟩

theorem a19926 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0498.g19926 ⟨a19925, a19894, trivial⟩

theorem a19927 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0498.g19927 ⟨trivial, trivial, trivial, trivial⟩

theorem a19928 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0498.g19928 ⟨trivial, trivial, a19927, trivial⟩

theorem a19929 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0498.g19929 ⟨trivial, trivial, trivial⟩

theorem a19930 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0498.g19930 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19931 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0498.g19931 ⟨trivial, trivial, a19930, trivial⟩

theorem a19932 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0498.g19932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19933 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0498.g19933 ⟨a19932, trivial, trivial, trivial, a19931, trivial⟩

theorem a19934 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0498.g19934 ⟨a19933, a19929, a19928, trivial⟩

theorem a19935 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0498.g19935 ⟨trivial, a19934, trivial⟩

theorem a19936 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0498.g19936 ⟨trivial, trivial, trivial, trivial⟩

theorem a19937 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0498.g19937 ⟨a19936, a19935, trivial⟩

theorem a19938 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0498.g19938 ⟨trivial, trivial, trivial, trivial⟩

theorem a19939 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 3, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0498.g19939 ⟨trivial, trivial, trivial, trivial⟩

theorem a19940 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0498.g19940 ⟨trivial, a19939, trivial⟩

theorem a19941 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 3, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0498.g19941 ⟨trivial, trivial, trivial, trivial⟩

theorem a19942 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0498.g19942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a19941, trivial⟩

theorem a19943 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0498.g19943 ⟨a19942, a19940, trivial, a19938, trivial⟩

theorem a19944 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0498.g19944 ⟨trivial, a19943, trivial⟩

theorem a19945 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0498.g19945 ⟨trivial, a19944, trivial⟩

theorem a19946 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0498.g19946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19947 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0498.g19947 ⟨a19946, trivial, trivial, trivial, trivial⟩

theorem a19948 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0498.g19948 ⟨trivial, trivial, a19947, trivial⟩

theorem a19949 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0498.g19949 ⟨trivial, trivial, trivial⟩

theorem a19950 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0498.g19950 ⟨trivial, trivial, trivial, trivial⟩

theorem a19951 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0498.g19951 ⟨trivial, trivial, trivial, trivial, trivial, a19950, trivial⟩

theorem a19952 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0498.g19952 ⟨a19951, a19949, a19948, trivial⟩

theorem a19953 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0498.g19953 ⟨trivial, a19952, trivial⟩

theorem a19954 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0498.g19954 ⟨trivial, trivial, trivial, trivial⟩

theorem a19955 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0498.g19955 ⟨trivial, trivial, a19954, trivial, trivial⟩

theorem a19956 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0498.g19956 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19957 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0498.g19957 ⟨trivial, a19956, trivial⟩

theorem a19958 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0498.g19958 ⟨trivial, a19957, trivial⟩

theorem a19959 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0498.g19959 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19960 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19960 ⟨trivial, a19959, trivial⟩

theorem a19961 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0499.g19961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19962 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0499.g19962 ⟨a19961, a19960, a19958, trivial, trivial, trivial, a19955, trivial⟩

theorem a19963 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 7 Block0499.g19963 ⟨a19962, a19953, a19945, trivial, trivial, trivial, trivial⟩

theorem a19964 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0499.g19964 ⟨a19963, a19937, trivial, trivial⟩

theorem a19965 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0499.g19965 ⟨trivial, trivial, trivial, trivial⟩

theorem a19966 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0499.g19966 ⟨trivial, trivial, trivial, trivial⟩

theorem a19967 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0499.g19967 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19968 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19968 ⟨trivial, a19967, trivial⟩

theorem a19969 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0499.g19969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19970 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0499.g19970 ⟨a19969, a19968, trivial, a19966, trivial, trivial, trivial, a19965, trivial⟩

theorem a19971 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0499.g19971 ⟨a19970, trivial, trivial, trivial⟩

theorem a19972 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 2, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0499.g19972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19973 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0499.g19973 ⟨a19972, trivial, trivial, trivial⟩

theorem a19974 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19974 ⟨trivial, a19973, trivial⟩

theorem a19975 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0499.g19975 ⟨trivial, trivial, trivial⟩

theorem a19976 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0499.g19976 ⟨trivial, a19975, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19977 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0499.g19977 ⟨a19976, a19974, trivial, trivial⟩

theorem a19978 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19978 ⟨trivial, a19977, trivial⟩

theorem a19979 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19979 ⟨trivial, a19978, trivial⟩

theorem a19980 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0499.g19980 ⟨trivial, trivial, trivial, trivial⟩

theorem a19981 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0499.g19981 ⟨trivial, trivial, a19980, trivial⟩

theorem a19982 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0499.g19982 ⟨trivial, trivial, trivial, trivial⟩

theorem a19983 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0499.g19983 ⟨trivial, trivial, trivial, trivial, trivial, a19982, trivial⟩

theorem a19984 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0499.g19984 ⟨a19983, trivial, a19981, trivial⟩

theorem a19985 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19985 ⟨trivial, a19984, trivial⟩

theorem a19986 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0499.g19986 ⟨trivial, trivial, trivial, trivial⟩

theorem a19987 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0499.g19987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19988 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19988 ⟨trivial, a19987, trivial⟩

theorem a19989 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0499.g19989 ⟨trivial, a19988, trivial, trivial, trivial, trivial, trivial, a19986, trivial⟩

theorem a19990 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0499.g19990 ⟨a19989, a19985, trivial, trivial, trivial⟩

theorem a19991 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19991 ⟨trivial, a19990, trivial⟩

theorem a19992 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0499.g19992 ⟨trivial, trivial, trivial, trivial⟩

theorem a19993 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19993 ⟨trivial, a19992, trivial⟩

theorem a19994 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0499.g19994 ⟨trivial, a19993, trivial, trivial, trivial⟩

theorem a19995 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 5, 4, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0499.g19995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19996 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 5, 4, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19996 ⟨trivial, a19995, trivial⟩

theorem a19997 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0499.g19997 ⟨trivial, a19996, trivial, trivial, trivial, trivial⟩

theorem a19998 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19998 ⟨trivial, a19997, trivial⟩

theorem a19999 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 4, 3, 1, 0, 0, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0499.g19999 ⟨trivial, a19998, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
