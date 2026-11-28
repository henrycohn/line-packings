module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1072
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1073
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1074
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1075
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0266
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0267

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a42880 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1072.g42880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42881 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1072.g42881 ⟨a42880, a42879, a42876, trivial, trivial⟩

theorem a42882 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1072.g42882 ⟨trivial, a42881, trivial⟩

theorem a42883 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1072.g42883 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42884 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block1072.g42884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a42883, trivial⟩

theorem a42885 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1072.g42885 ⟨a42884, a42882, trivial, a42874, trivial⟩

theorem a42886 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1072.g42886 ⟨trivial, a42885, trivial⟩

theorem a42887 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1072.g42887 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42888 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1072.g42888 ⟨trivial, trivial, trivial, trivial, trivial, a42887, trivial⟩

theorem a42889 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1072.g42889 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42890 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1072.g42890 ⟨trivial, a42889, trivial⟩

theorem a42891 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1072.g42891 ⟨trivial, a42890, trivial, trivial, trivial, trivial⟩

theorem a42892 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1072.g42892 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42893 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1072.g42893 ⟨trivial, a42892, trivial⟩

theorem a42894 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1072.g42894 ⟨trivial, a42893, trivial, trivial, a42891, trivial⟩

theorem a42895 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1072.g42895 ⟨trivial, a42894, trivial⟩

theorem a42896 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1072.g42896 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42897 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1072.g42897 ⟨a42896, trivial⟩

theorem a42898 : GoodAt (mkPar 12 5) tab12 [7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1072.g42898 ⟨a42897, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42899 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1072.g42899 ⟨a42898, a42895, trivial, trivial, trivial, trivial, trivial, a42888, trivial⟩

theorem a42900 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1072.g42900 ⟨a42899, a42886, trivial, trivial, trivial, trivial, trivial, a42863, trivial⟩

theorem a42901 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1072.g42901 ⟨a42900, a42852, trivial, trivial, trivial, trivial, a42794, trivial⟩

theorem a42902 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1072.g42902 ⟨a42901, a42754, trivial, trivial, a42659, trivial⟩

theorem a42903 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1072.g42903 ⟨a42902, a42560, trivial⟩

theorem a42904 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1072.g42904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42905 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1072.g42905 ⟨a42904, trivial, trivial⟩

theorem a42906 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1072.g42906 ⟨a42905, trivial, trivial⟩

theorem a42907 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1072.g42907 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1072.g42908 ⟨a42907, trivial, trivial, trivial, trivial⟩

theorem a42909 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1072.g42909 ⟨a42908, a42906, trivial⟩

theorem a42910 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1072.g42910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42911 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1072.g42911 ⟨a42910, trivial, trivial, trivial⟩

theorem a42912 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1072.g42912 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42913 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1072.g42913 ⟨a42912, trivial, trivial⟩

theorem a42914 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1072.g42914 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42915 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1072.g42915 ⟨a42914, a42913, trivial⟩

theorem a42916 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1072.g42916 ⟨trivial, a42915, trivial⟩

theorem a42917 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1072.g42917 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42918 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1072.g42918 ⟨trivial, trivial, trivial, trivial⟩

theorem a42919 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1072.g42919 ⟨trivial, a42918, trivial⟩

theorem a42920 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1073.g42920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42921 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1073.g42921 ⟨a42920, a42919, trivial, trivial, trivial, a42917, trivial⟩

theorem a42922 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1073.g42922 ⟨a42921, a42916, trivial, trivial, a42911, trivial⟩

theorem a42923 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1073.g42923 ⟨a42922, a42909, trivial⟩

theorem a42924 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1073.g42924 ⟨trivial, trivial, trivial⟩

theorem a42925 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42925 ⟨trivial, a42924, trivial⟩

theorem a42926 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1073.g42926 ⟨a42925, a42923, trivial⟩

theorem a42927 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1073.g42927 ⟨a42926, a42903, trivial⟩

theorem a42928 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1073.g42928 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42929 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1073.g42929 ⟨a42928, trivial, trivial, trivial⟩

theorem a42930 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1073.g42930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42931 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1073.g42931 ⟨a42930, trivial, a42929, trivial⟩

theorem a42932 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42932 ⟨trivial, a42931, trivial⟩

theorem a42933 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1073.g42933 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42934 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42934 ⟨trivial, a42933, trivial⟩

theorem a42935 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1073.g42935 ⟨trivial, a42934, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42936 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1073.g42936 ⟨a42935, a42932, trivial, trivial, trivial, trivial⟩

theorem a42937 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1073.g42937 ⟨a42936, trivial, trivial⟩

theorem a42938 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1073.g42938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42939 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1073.g42939 ⟨a42938, trivial, trivial, trivial, trivial⟩

theorem a42940 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1073.g42940 ⟨a42939, a42937, trivial⟩

theorem a42941 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1073.g42941 ⟨trivial, trivial, trivial, trivial⟩

theorem a42942 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1073.g42942 ⟨trivial, trivial, trivial, trivial⟩

theorem a42943 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42943 ⟨trivial, a42942, trivial⟩

theorem a42944 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1073.g42944 ⟨trivial, a42943, trivial, trivial⟩

theorem a42945 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42945 ⟨trivial, a42944, trivial⟩

theorem a42946 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42946 ⟨trivial, a42945, trivial⟩

theorem a42947 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1073.g42947 ⟨trivial, trivial, trivial, trivial⟩

theorem a42948 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42948 ⟨trivial, a42947, trivial⟩

theorem a42949 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1073.g42949 ⟨trivial, a42948, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42950 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1073.g42950 ⟨a42949, a42946, trivial, trivial, a42941, trivial⟩

theorem a42951 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1073.g42951 ⟨a42950, a42940, trivial⟩

theorem a42952 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42952 ⟨trivial, a42951, trivial⟩

theorem a42953 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1073.g42953 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42954 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1073.g42954 ⟨a42953, trivial, trivial⟩

theorem a42955 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1073.g42955 ⟨trivial, a42954, trivial⟩

theorem a42956 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1073.g42956 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42957 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1073.g42957 ⟨a42956, a42955, trivial⟩

theorem a42958 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1073.g42958 ⟨trivial, trivial, trivial, trivial⟩

theorem a42959 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1073.g42959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42960 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1074.g42960 ⟨a42959, trivial, trivial⟩

theorem a42961 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1074.g42961 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42962 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1074.g42962 ⟨a42961, a42960, trivial⟩

theorem a42963 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1074.g42963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42964 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1074.g42964 ⟨a42963, trivial, trivial⟩

theorem a42965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42965 ⟨trivial, a42964, trivial⟩

theorem a42966 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42966 ⟨trivial, a42965, trivial⟩

theorem a42967 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1074.g42967 ⟨trivial, trivial, trivial, trivial⟩

theorem a42968 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42968 ⟨trivial, a42967, trivial⟩

theorem a42969 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1074.g42969 ⟨trivial, a42968, trivial, trivial, trivial, trivial, trivial⟩

theorem a42970 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1074.g42970 ⟨a42969, a42966, a42962, trivial⟩

theorem a42971 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42971 ⟨trivial, a42970, trivial⟩

theorem a42972 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1074.g42972 ⟨trivial, trivial, trivial, trivial⟩

theorem a42973 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1074.g42973 ⟨a42972, trivial⟩

theorem a42974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1074.g42974 ⟨trivial, trivial, trivial, trivial⟩

theorem a42975 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42975 ⟨trivial, a42974, trivial⟩

theorem a42976 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1074.g42976 ⟨trivial, a42975, trivial, trivial⟩

theorem a42977 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1074.g42977 ⟨trivial, trivial, trivial, trivial⟩

theorem a42978 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42978 ⟨trivial, a42977, trivial⟩

theorem a42979 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1074.g42979 ⟨trivial, a42978, trivial, a42976, trivial⟩

theorem a42980 : GoodAt (mkPar 12 5) tab12 [5, 4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1074.g42980 ⟨a42979, trivial⟩

theorem a42981 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1074.g42981 ⟨trivial, a42980, a42973, trivial, trivial, trivial, trivial, trivial⟩

theorem a42982 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1074.g42982 ⟨a42981, a42971, a42958, trivial, a42957, trivial⟩

theorem a42983 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1074.g42983 ⟨a42982, a42952, trivial, trivial⟩

theorem a42984 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1074.g42984 ⟨a42983, trivial, trivial⟩

theorem a42985 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1074.g42985 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42986 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1074.g42986 ⟨a42985, trivial, trivial, trivial⟩

theorem a42987 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1074.g42987 ⟨a42986, trivial, trivial⟩

theorem a42988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1074.g42988 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a42989 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1074.g42989 ⟨a42988, a42987, trivial⟩

theorem a42990 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1074.g42990 ⟨trivial, trivial, a42989, trivial⟩

theorem a42991 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1074.g42991 ⟨trivial, trivial, trivial⟩

theorem a42992 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42992 ⟨trivial, a42991, trivial⟩

theorem a42993 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1074.g42993 ⟨trivial, a42992, trivial, trivial, trivial, trivial⟩

theorem a42994 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1074.g42994 ⟨a42993, trivial, trivial⟩

theorem a42995 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42995 ⟨trivial, a42994, trivial⟩

theorem a42996 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1074.g42996 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a42997 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1074.g42997 ⟨a42996, a42995, trivial⟩

theorem a42998 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1074.g42998 ⟨trivial, a42997, trivial⟩

theorem a42999 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1074.g42999 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43000 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1075.g43000 ⟨trivial, trivial, trivial, trivial⟩

theorem a43001 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43001 ⟨trivial, a43000, trivial⟩

theorem a43002 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1075.g43002 ⟨trivial, a43001, trivial, trivial⟩

theorem a43003 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43003 ⟨trivial, a43002, trivial⟩

theorem a43004 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43004 ⟨trivial, a43003, trivial⟩

theorem a43005 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43005 ⟨trivial, a43004, trivial⟩

theorem a43006 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1075.g43006 ⟨trivial, trivial, trivial, trivial⟩

theorem a43007 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43007 ⟨trivial, a43006, trivial⟩

theorem a43008 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1075.g43008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43009 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1075.g43009 ⟨trivial, trivial, a43008, trivial⟩

theorem a43010 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43010 ⟨trivial, a43009, trivial⟩

theorem a43011 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43011 ⟨trivial, a43010, trivial⟩

theorem a43012 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 447 Block1075.g43012 ⟨trivial, trivial, a43011, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43013 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1075.g43013 ⟨a43012, a43007, a43005, trivial, trivial, trivial, a42999, trivial⟩

theorem a43014 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1075.g43014 ⟨a43013, a42998, trivial, trivial, a42990, trivial⟩

theorem a43015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1075.g43015 ⟨a43014, trivial, trivial⟩

theorem a43016 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43016 ⟨trivial, a43015, trivial⟩

theorem a43017 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1075.g43017 ⟨trivial, trivial, trivial, trivial⟩

theorem a43018 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1075.g43018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43019 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1075.g43019 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43020 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1075.g43020 ⟨a43019, trivial, trivial⟩

theorem a43021 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43021 ⟨trivial, a43020, trivial⟩

theorem a43022 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43022 ⟨trivial, a43021, trivial⟩

theorem a43023 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43023 ⟨trivial, a43022, trivial⟩

theorem a43024 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1075.g43024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43025 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1075.g43025 ⟨a43024, a43023, a43018, trivial, trivial, a43017, trivial⟩

theorem a43026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1075.g43026 ⟨a43025, trivial, trivial⟩

theorem a43027 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1075.g43027 ⟨trivial, trivial, trivial, trivial⟩

theorem a43028 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1075.g43028 ⟨trivial, trivial, trivial⟩

theorem a43029 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43029 ⟨trivial, a43028, trivial⟩

theorem a43030 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1075.g43030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43031 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1075.g43031 ⟨a43030, a43029, trivial, trivial, trivial⟩

theorem a43032 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1075.g43032 ⟨a43031, trivial, trivial⟩

theorem a43033 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1075.g43033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1075.g43034 ⟨a43033, trivial, trivial, trivial, trivial⟩

theorem a43035 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1075.g43035 ⟨a43034, a43032, trivial⟩

theorem a43036 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1075.g43036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43037 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1075.g43037 ⟨a43036, trivial, trivial, trivial, trivial, trivial⟩

theorem a43038 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1075.g43038 ⟨a43037, a43035, trivial⟩

theorem a43039 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1075.g43039 ⟨trivial, a43038, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
