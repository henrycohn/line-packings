module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0196
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0197
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0198
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0199
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0048

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a7840 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0196.g7840 ⟨a7839, a7838, trivial, trivial, trivial⟩

theorem a7841 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0196.g7841 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7842 : GoodAt (mkPar 11 4) tab11 [2, 4, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7842 ⟨trivial, a7841, trivial⟩

theorem a7843 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0196.g7843 ⟨trivial, a7842, trivial, trivial, trivial⟩

theorem a7844 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0196.g7844 ⟨trivial, trivial, trivial, trivial⟩

theorem a7845 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 6, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0196.g7845 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7846 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0196.g7846 ⟨a7845, a7844, trivial⟩

theorem a7847 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7847 ⟨trivial, a7846, trivial⟩

theorem a7848 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0196.g7848 ⟨trivial, a7847, trivial, trivial, trivial, trivial⟩

theorem a7849 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7849 ⟨trivial, a7848, trivial⟩

theorem a7850 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0196.g7850 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7851 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0196.g7851 ⟨a7850, a7849, trivial, a7843, trivial, trivial, trivial, a7840, trivial⟩

theorem a7852 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0196.g7852 ⟨a7851, a7836, a7817, a7812, trivial, a7804, trivial⟩

theorem a7853 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0196.g7853 ⟨a7852, a7792, a7721, trivial⟩

theorem a7854 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0196.g7854 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7855 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0196.g7855 ⟨a7854, trivial, trivial, trivial⟩

theorem a7856 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0196.g7856 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7857 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0196.g7857 ⟨a7856, trivial, trivial, trivial⟩

theorem a7858 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7858 ⟨trivial, a7857, trivial⟩

theorem a7859 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0196.g7859 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7860 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0196.g7860 ⟨a7859, a7858, a7855, trivial⟩

theorem a7861 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7861 ⟨trivial, a7860, trivial⟩

theorem a7862 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0196.g7862 ⟨a7861, a7853, trivial⟩

theorem a7863 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0196.g7863 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7864 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0196.g7864 ⟨trivial, trivial, a7863, trivial⟩

theorem a7865 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0196.g7865 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7866 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 61 Block0196.g7866 ⟨trivial, trivial, trivial, trivial, a7865, trivial, trivial⟩

theorem a7867 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0196.g7867 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7868 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0196.g7868 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7869 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0196.g7869 ⟨trivial, trivial, a7868, trivial, trivial⟩

theorem a7870 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7870 ⟨trivial, a7869, trivial⟩

theorem a7871 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7871 ⟨trivial, a7870, trivial⟩

theorem a7872 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0196.g7872 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7873 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 19 Block0196.g7873 ⟨a7872, a7871, trivial, a7867, a7866, trivial, trivial, trivial⟩

theorem a7874 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0196.g7874 ⟨a7873, a7864, trivial, trivial⟩

theorem a7875 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0196.g7875 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7876 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7876 ⟨trivial, a7875, trivial⟩

theorem a7877 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0196.g7877 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7878 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0196.g7878 ⟨trivial, a7877, trivial⟩

theorem a7879 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0196.g7879 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7880 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0197.g7880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7881 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7881 ⟨trivial, a7880, trivial⟩

theorem a7882 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7882 ⟨trivial, a7881, trivial⟩

theorem a7883 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0197.g7883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7884 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0197.g7884 ⟨a7883, a7882, trivial, trivial, a7879, trivial, trivial, a7878, trivial⟩

theorem a7885 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0197.g7885 ⟨a7884, a7876, trivial, trivial⟩

theorem a7886 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7886 ⟨trivial, a7885, trivial⟩

theorem a7887 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0197.g7887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7888 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0197.g7888 ⟨a7887, trivial, trivial, trivial⟩

theorem a7889 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0197.g7889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7890 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0197.g7890 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7891 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7891 ⟨trivial, a7890, trivial⟩

theorem a7892 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7892 ⟨trivial, a7891, trivial⟩

theorem a7893 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0197.g7893 ⟨trivial, a7892, trivial, trivial, trivial⟩

theorem a7894 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7894 ⟨trivial, a7893, trivial⟩

theorem a7895 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0197.g7895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7896 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0197.g7896 ⟨a7895, a7894, trivial, a7889, trivial, trivial, a7888, trivial⟩

theorem a7897 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0197.g7897 ⟨a7896, a7886, a7874, trivial⟩

theorem a7898 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0197.g7898 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7899 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0197.g7899 ⟨a7898, trivial, trivial, trivial⟩

theorem a7900 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0197.g7900 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7901 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0197.g7901 ⟨a7900, trivial, a7899, trivial⟩

theorem a7902 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0197.g7902 ⟨trivial, trivial, a7901, trivial⟩

theorem a7903 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0197.g7903 ⟨trivial, trivial, trivial, trivial⟩

theorem a7904 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0197.g7904 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7905 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0197.g7905 ⟨a7904, trivial, a7903, trivial⟩

theorem a7906 : GoodAt (mkPar 11 4) tab11 [1, 4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7906 ⟨trivial, a7905, trivial⟩

theorem a7907 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0197.g7907 ⟨trivial, a7906, a7902, trivial⟩

theorem a7908 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0197.g7908 ⟨trivial, trivial, trivial, trivial⟩

theorem a7909 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7909 ⟨trivial, a7908, trivial⟩

theorem a7910 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0197.g7910 ⟨trivial, a7909, trivial, trivial, trivial, trivial, trivial⟩

theorem a7911 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0197.g7911 ⟨a7910, trivial, trivial, trivial⟩

theorem a7912 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0197.g7912 ⟨trivial, trivial, trivial, trivial⟩

theorem a7913 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0197.g7913 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7914 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0197.g7914 ⟨a7913, a7912, trivial, trivial⟩

theorem a7915 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7915 ⟨trivial, a7914, trivial⟩

theorem a7916 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0197.g7916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7917 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0197.g7917 ⟨trivial, a7916, trivial⟩

theorem a7918 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0197.g7918 ⟨trivial, a7917, trivial, trivial, trivial, trivial, trivial⟩

theorem a7919 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0197.g7919 ⟨a7918, a7915, trivial, a7911, trivial⟩

theorem a7920 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0198.g7920 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7921 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0198.g7921 ⟨trivial, a7920, trivial⟩

theorem a7922 : GoodAt (mkPar 11 4) tab11 [1, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0198.g7922 ⟨a7921, trivial⟩

theorem a7923 : GoodAt (mkPar 11 4) tab11 [2, 5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0198.g7923 ⟨trivial, trivial, trivial, trivial⟩

theorem a7924 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0198.g7924 ⟨a7923, a7922, a7919, trivial⟩

theorem a7925 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0198.g7925 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7926 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0198.g7926 ⟨trivial, trivial, trivial, a7925, trivial⟩

theorem a7927 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0198.g7927 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7928 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0198.g7928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7929 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0198.g7929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7930 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0198.g7930 ⟨trivial, a7929, trivial⟩

theorem a7931 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0198.g7931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7932 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0198.g7932 ⟨a7931, a7930, a7928, trivial⟩

theorem a7933 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0198.g7933 ⟨trivial, a7932, trivial⟩

theorem a7934 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0198.g7934 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7935 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 27 Block0198.g7935 ⟨a7934, a7933, trivial, trivial, a7927, trivial, trivial, trivial⟩

theorem a7936 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0198.g7936 ⟨a7935, trivial, a7926, trivial, trivial⟩

theorem a7937 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0198.g7937 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7938 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0198.g7938 ⟨a7937, trivial, trivial, trivial⟩

theorem a7939 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0198.g7939 ⟨trivial, trivial, a7938, trivial⟩

theorem a7940 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0198.g7940 ⟨trivial, trivial, trivial, trivial⟩

theorem a7941 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0198.g7941 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7942 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0198.g7942 ⟨a7941, trivial, trivial⟩

theorem a7943 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 2, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0198.g7943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7944 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0198.g7944 ⟨a7943, trivial, trivial, trivial, trivial⟩

theorem a7945 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0198.g7945 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7946 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0198.g7946 ⟨a7945, a7944, trivial⟩

theorem a7947 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0198.g7947 ⟨trivial, a7946, trivial⟩

theorem a7948 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0198.g7948 ⟨trivial, a7947, a7942, trivial⟩

theorem a7949 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0198.g7949 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7950 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0198.g7950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7951 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0198.g7951 ⟨a7950, a7949, trivial⟩

theorem a7952 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0198.g7952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7953 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0198.g7953 ⟨trivial, trivial, trivial, trivial⟩

theorem a7954 : GoodAt (mkPar 11 4) tab11 [1, 5, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0198.g7954 ⟨trivial, a7953, trivial⟩

theorem a7955 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0198.g7955 ⟨trivial, a7954, trivial, trivial⟩

theorem a7956 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0198.g7956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7957 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0198.g7957 ⟨trivial, trivial, a7956, trivial⟩

theorem a7958 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0198.g7958 ⟨trivial, a7957, trivial⟩

theorem a7959 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0198.g7959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7960 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 22 Block0199.g7960 ⟨a7959, a7958, a7955, trivial, a7952, trivial, trivial, a7951, trivial⟩

theorem a7961 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0199.g7961 ⟨a7960, a7948, a7940, trivial, trivial⟩

theorem a7962 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7962 ⟨trivial, a7961, trivial⟩

theorem a7963 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0199.g7963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7964 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0199.g7964 ⟨a7963, trivial, trivial, trivial, trivial⟩

theorem a7965 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0199.g7965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7966 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7966 ⟨trivial, a7965, trivial⟩

theorem a7967 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7967 ⟨trivial, a7966, trivial⟩

theorem a7968 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0199.g7968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7969 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0199.g7969 ⟨a7968, a7967, trivial, trivial, trivial, trivial⟩

theorem a7970 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7970 ⟨trivial, a7969, trivial⟩

theorem a7971 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0199.g7971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7972 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0199.g7972 ⟨a7971, a7970, trivial, trivial, trivial, trivial, a7964, trivial⟩

theorem a7973 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0199.g7973 ⟨a7972, a7962, a7939, a7936, trivial⟩

theorem a7974 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0199.g7974 ⟨trivial, trivial, trivial⟩

theorem a7975 : GoodAt (mkPar 11 4) tab11 [0, 1, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0199.g7975 ⟨trivial, a7974, trivial, trivial, trivial⟩

theorem a7976 : GoodAt (mkPar 11 4) tab11 [1, 6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7976 ⟨trivial, a7975, trivial⟩

theorem a7977 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0199.g7977 ⟨a7976, a7973, trivial⟩

theorem a7978 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0199.g7978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7979 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0199.g7979 ⟨a7978, trivial, trivial, trivial, trivial⟩

theorem a7980 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0199.g7980 ⟨trivial, trivial, trivial, trivial⟩

theorem a7981 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0199.g7981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7982 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0199.g7982 ⟨a7981, a7980, trivial, trivial, trivial⟩

theorem a7983 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7983 ⟨trivial, a7982, trivial⟩

theorem a7984 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0199.g7984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7985 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0199.g7985 ⟨a7984, a7983, trivial, a7979, trivial⟩

theorem a7986 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0199.g7986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7987 : GoodAt (mkPar 11 4) tab11 [0, 4, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0199.g7987 ⟨trivial, trivial, a7986, trivial⟩

theorem a7988 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0199.g7988 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7989 : GoodAt (mkPar 11 4) tab11 [1, 4, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7989 ⟨trivial, a7988, trivial⟩

theorem a7990 : GoodAt (mkPar 11 4) tab11 [4, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0199.g7990 ⟨trivial, a7989, a7987, trivial⟩

theorem a7991 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0199.g7991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7992 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7992 ⟨trivial, a7991, trivial⟩

theorem a7993 : GoodAt (mkPar 11 4) tab11 [0, 5, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0199.g7993 ⟨trivial, a7992, trivial, trivial, trivial, trivial⟩

theorem a7994 : GoodAt (mkPar 11 4) tab11 [5, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0199.g7994 ⟨trivial, trivial, a7993, trivial⟩

theorem a7995 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0199.g7995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7996 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0199.g7996 ⟨a7995, trivial, trivial, trivial, trivial, trivial⟩

theorem a7997 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0199.g7997 ⟨trivial, trivial, trivial, trivial⟩

theorem a7998 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 3, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0199.g7998 ⟨trivial, trivial, trivial, trivial⟩

theorem a7999 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 3, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0199.g7999 ⟨trivial, a7998, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
