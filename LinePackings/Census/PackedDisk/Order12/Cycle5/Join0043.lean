module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0172
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0173
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0174
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0175
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0039
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0041
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0042

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a6880 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0172.g6880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6881 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0172.g6881 ⟨a6880, a6879, trivial, trivial, trivial, trivial, trivial⟩

theorem a6882 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6882 ⟨trivial, a6881, trivial⟩

theorem a6883 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 382 Block0172.g6883 ⟨trivial, a6882, trivial, trivial, trivial, trivial, trivial, trivial, a6877, trivial⟩

theorem a6884 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0172.g6884 ⟨a6883, a6874, a6851, trivial, trivial, trivial, a6850, trivial⟩

theorem a6885 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0172.g6885 ⟨a6884, a6830, a6716, trivial, trivial⟩

theorem a6886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6886 ⟨trivial, trivial, trivial, trivial⟩

theorem a6887 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6887 ⟨trivial, a6886, trivial⟩

theorem a6888 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0172.g6888 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6889 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0172.g6889 ⟨a6888, trivial, a6887, trivial, trivial⟩

theorem a6890 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6890 ⟨trivial, a6889, trivial⟩

theorem a6891 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0172.g6891 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6892 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6892 ⟨trivial, a6891, trivial⟩

theorem a6893 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 95 Block0172.g6893 ⟨trivial, a6892, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6894 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0172.g6894 ⟨a6893, a6890, trivial, trivial, trivial⟩

theorem a6895 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6895 ⟨trivial, a6894, trivial⟩

theorem a6896 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0172.g6896 ⟨a6895, a6885, trivial⟩

theorem a6897 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6897 ⟨trivial, trivial, trivial, trivial⟩

theorem a6898 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0172.g6898 ⟨trivial, trivial, a6897, trivial⟩

theorem a6899 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6899 ⟨trivial, trivial, trivial, trivial⟩

theorem a6900 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6900 ⟨trivial, a6899, trivial⟩

theorem a6901 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0172.g6901 ⟨trivial, a6900, a6898, trivial⟩

theorem a6902 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6902 ⟨trivial, trivial, trivial, trivial⟩

theorem a6903 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0172.g6903 ⟨trivial, trivial, a6902, trivial⟩

theorem a6904 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0172.g6904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6905 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0172.g6905 ⟨a6904, trivial, trivial, trivial⟩

theorem a6906 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6906 ⟨trivial, a6905, trivial⟩

theorem a6907 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 8 Block0172.g6907 ⟨trivial, a6906, a6903, a6901, trivial⟩

theorem a6908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0172.g6908 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6909 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6909 ⟨trivial, a6908, trivial⟩

theorem a6910 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0172.g6910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6911 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0172.g6911 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6910, trivial⟩

theorem a6912 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0172.g6912 ⟨a6911, a6909, trivial, trivial⟩

theorem a6913 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0172.g6913 ⟨trivial, trivial, a6912, trivial⟩

theorem a6914 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6914 ⟨trivial, trivial, trivial, trivial⟩

theorem a6915 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6915 ⟨trivial, trivial, trivial, trivial⟩

theorem a6916 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 26 Block0172.g6916 ⟨trivial, trivial, a6915, trivial, a6914, trivial⟩

theorem a6917 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6917 ⟨trivial, trivial, trivial, trivial⟩

theorem a6918 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0172.g6918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6919 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0172.g6919 ⟨a6918, a6917, a6916, trivial⟩

theorem a6920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0173.g6920 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6921 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6921 ⟨trivial, a6920, trivial⟩

theorem a6922 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0173.g6922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6923 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0173.g6923 ⟨a6922, trivial, a6921, trivial, trivial⟩

theorem a6924 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0173.g6924 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6925 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0173.g6925 ⟨trivial, trivial, a6924, trivial⟩

theorem a6926 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0173.g6926 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6927 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0173.g6927 ⟨trivial, trivial, trivial⟩

theorem a6928 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0173.g6928 ⟨trivial, a6927, trivial, trivial⟩

theorem a6929 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6930 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6930 ⟨trivial, a6929, trivial⟩

theorem a6931 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0173.g6931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6932 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 14 Block0173.g6932 ⟨a6931, a6930, a6928, a6926, a6925, trivial, trivial, trivial, a6923, trivial⟩

theorem a6933 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0173.g6933 ⟨a6932, trivial, a6919, trivial, trivial⟩

theorem a6934 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6934 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6935 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6935 ⟨trivial, a6934, trivial⟩

theorem a6936 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0173.g6936 ⟨a6935, a6933, trivial⟩

theorem a6937 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0173.g6937 ⟨trivial, trivial, trivial, trivial⟩

theorem a6938 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0173.g6938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6939 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 13 Block0173.g6939 ⟨a6938, trivial, trivial, a6937, trivial, trivial⟩

theorem a6940 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6940 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6941 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6941 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6942 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0173.g6942 ⟨trivial, trivial, a6941, trivial⟩

theorem a6943 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6943 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6944 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6945 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6945 ⟨trivial, a6944, trivial⟩

theorem a6946 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0173.g6946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6947 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0173.g6947 ⟨a6946, a6945, trivial, a6943, trivial, trivial⟩

theorem a6948 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6948 ⟨trivial, a6947, trivial⟩

theorem a6949 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0173.g6949 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6950 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0173.g6950 ⟨a6949, a6948, a6942, trivial, a6940, trivial, trivial, trivial, a6939, trivial⟩

theorem a6951 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0173.g6951 ⟨a6950, a6936, a6913, a6907, trivial, trivial⟩

theorem a6952 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0173.g6952 ⟨trivial, trivial, trivial, trivial⟩

theorem a6953 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0173.g6953 ⟨a6952, trivial, trivial⟩

theorem a6954 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0173.g6954 ⟨trivial, trivial, trivial, trivial⟩

theorem a6955 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0173.g6955 ⟨trivial, trivial, a6954, trivial⟩

theorem a6956 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0173.g6956 ⟨trivial, trivial, trivial, trivial⟩

theorem a6957 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6957 ⟨trivial, a6956, trivial⟩

theorem a6958 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0173.g6958 ⟨trivial, a6957, a6955, trivial⟩

theorem a6959 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0173.g6959 ⟨trivial, trivial, trivial⟩

theorem a6960 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0174.g6960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6961 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0174.g6961 ⟨a6960, trivial, a6959, trivial, trivial⟩

theorem a6962 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0174.g6962 ⟨trivial, trivial, a6961, trivial⟩

theorem a6963 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0174.g6963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6964 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0174.g6964 ⟨trivial, trivial, trivial, trivial⟩

theorem a6965 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0174.g6965 ⟨trivial, a6964, a6963, trivial⟩

theorem a6966 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0174.g6966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6967 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0174.g6967 ⟨a6966, trivial, trivial, trivial⟩

theorem a6968 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0174.g6968 ⟨trivial, trivial, trivial, trivial⟩

theorem a6969 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0174.g6969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6968, trivial⟩

theorem a6970 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0174.g6970 ⟨a6969, trivial, trivial, trivial⟩

theorem a6971 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6971 ⟨trivial, a6970, trivial⟩

theorem a6972 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0174.g6972 ⟨trivial, a6971, a6967, trivial⟩

theorem a6973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0174.g6973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6974 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6974 ⟨trivial, a6973, trivial⟩

theorem a6975 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0174.g6975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6976 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0174.g6976 ⟨a6975, trivial, a6974, trivial, trivial⟩

theorem a6977 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0174.g6977 ⟨trivial, trivial, trivial, trivial⟩

theorem a6978 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0174.g6978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6979 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0174.g6979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6980 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6980 ⟨trivial, a6979, trivial⟩

theorem a6981 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0174.g6981 ⟨trivial, a6980, a6978, trivial⟩

theorem a6982 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0174.g6982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6983 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6983 ⟨trivial, a6982, trivial⟩

theorem a6984 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0174.g6984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6985 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0174.g6985 ⟨a6984, a6983, a6981, trivial, a6977, trivial, trivial, trivial, a6976, trivial⟩

theorem a6986 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0174.g6986 ⟨a6985, trivial, a6972, a6965, trivial, trivial⟩

theorem a6987 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0174.g6987 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6988 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6988 ⟨trivial, a6987, trivial⟩

theorem a6989 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0174.g6989 ⟨a6988, a6986, trivial⟩

theorem a6990 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0174.g6990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6991 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 31 Block0174.g6991 ⟨a6990, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6992 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0174.g6992 ⟨trivial, trivial, trivial, trivial⟩

theorem a6993 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0174.g6993 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6994 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6994 ⟨trivial, a6993, trivial⟩

theorem a6995 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0174.g6995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6996 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0174.g6996 ⟨a6995, a6994, trivial, trivial, trivial, trivial, trivial⟩

theorem a6997 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6997 ⟨trivial, a6996, trivial⟩

theorem a6998 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0174.g6998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6999 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 30 Block0174.g6999 ⟨a6998, a6997, a6992, trivial, trivial, trivial, trivial, a6991, trivial⟩

theorem a7000 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0175.g7000 ⟨a6999, a6989, a6962, a6958, trivial, trivial⟩

theorem a7001 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0175.g7001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7002 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7002 ⟨trivial, a7001, trivial⟩

theorem a7003 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0175.g7003 ⟨trivial, a7002, trivial, trivial, trivial, trivial⟩

theorem a7004 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7004 ⟨trivial, a7003, trivial⟩

theorem a7005 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0175.g7005 ⟨a7004, a7000, trivial⟩

theorem a7006 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0175.g7006 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7007 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7008 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0175.g7008 ⟨trivial, trivial, trivial, trivial⟩

theorem a7009 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7010 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0175.g7010 ⟨trivial, trivial, trivial, trivial⟩

theorem a7011 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0175.g7011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7012 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 9 Block0175.g7012 ⟨a7011, trivial, a7010, a7009, trivial, trivial⟩

theorem a7013 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7013 ⟨trivial, a7012, trivial⟩

theorem a7014 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0175.g7014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7015 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 1 Block0175.g7015 ⟨a7014, a7013, a7008, a7007, a7006, trivial, trivial⟩

theorem a7016 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7017 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0175.g7017 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7018 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0175.g7018 ⟨trivial, trivial, a7017, trivial⟩

theorem a7019 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0175.g7019 ⟨trivial, trivial, trivial⟩

theorem a7020 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0175.g7020 ⟨trivial, a7019, trivial, trivial⟩

theorem a7021 : GoodAt (mkPar 12 5) tab12 [5, 0, 4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0175.g7021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7022 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 23 Block0175.g7022 ⟨a7021, trivial, a7020, trivial, trivial, trivial, trivial⟩

theorem a7023 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7023 ⟨trivial, a7022, trivial⟩

theorem a7024 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0175.g7024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7025 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 3 Block0175.g7025 ⟨a7024, a7023, a7018, a7016, trivial, trivial, trivial⟩

theorem a7026 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7026 ⟨trivial, a7025, trivial⟩

theorem a7027 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0175.g7027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7028 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0175.g7028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7029 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0175.g7029 ⟨a7028, trivial⟩

theorem a7030 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 62 Block0175.g7030 ⟨a7029, trivial, trivial, trivial, trivial, trivial, a7027, trivial⟩

theorem a7031 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 62 Block0175.g7031 ⟨a7030, a7026, trivial, trivial, trivial, trivial, trivial, a7015, trivial⟩

theorem a7032 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0175.g7032 ⟨a7031, a7005, a6953, trivial, trivial, trivial, a6951, trivial⟩

theorem a7033 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 6 Block0175.g7033 ⟨a7032, a6896, trivial, trivial, a6709, trivial⟩

theorem a7034 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0175.g7034 ⟨a7033, a6379, trivial⟩

theorem a7035 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0175.g7035 ⟨a7034, trivial⟩

theorem a7036 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0175.g7036 ⟨trivial, trivial, trivial, trivial⟩

theorem a7037 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7037 ⟨trivial, a7036, trivial⟩

theorem a7038 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7038 ⟨trivial, a7037, trivial⟩

theorem a7039 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0175.g7039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
