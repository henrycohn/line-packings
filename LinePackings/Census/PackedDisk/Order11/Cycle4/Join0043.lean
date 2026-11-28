module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0172
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0173
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0174
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0175
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0042

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a6880 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0172.g6880 ⟨a6879, a6871, a6870, trivial⟩

theorem a6881 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6881 ⟨trivial, a6880, trivial⟩

theorem a6882 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0172.g6882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6883 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0172.g6883 ⟨trivial, trivial, a6882, trivial⟩

theorem a6884 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0172.g6884 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6885 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0172.g6885 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6886 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0172.g6886 ⟨trivial, trivial, a6885, trivial⟩

theorem a6887 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0172.g6887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6888 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6888 ⟨trivial, a6887, trivial⟩

theorem a6889 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0172.g6889 ⟨trivial, a6888, trivial, trivial, trivial, trivial, a6886, trivial⟩

theorem a6890 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0172.g6890 ⟨a6889, a6884, a6883, trivial⟩

theorem a6891 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6891 ⟨trivial, trivial, trivial, trivial⟩

theorem a6892 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6892 ⟨trivial, trivial, trivial, trivial⟩

theorem a6893 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6893 ⟨trivial, trivial, trivial, trivial⟩

theorem a6894 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6894 ⟨trivial, a6893, trivial⟩

theorem a6895 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0172.g6895 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6896 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0172.g6896 ⟨a6895, a6894, trivial, a6892, trivial⟩

theorem a6897 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6897 ⟨trivial, a6896, trivial⟩

theorem a6898 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0172.g6898 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6899 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0172.g6899 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6900 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6900 ⟨trivial, a6899, trivial⟩

theorem a6901 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0172.g6901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6902 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0172.g6902 ⟨a6901, a6900, trivial, trivial, trivial, trivial, a6898, trivial⟩

theorem a6903 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 10 Block0172.g6903 ⟨a6902, a6897, trivial, a6891, trivial, a6890, trivial⟩

theorem a6904 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0172.g6904 ⟨a6903, a6881, a6868, trivial⟩

theorem a6905 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0172.g6905 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6906 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0172.g6906 ⟨a6905, trivial, trivial, trivial⟩

theorem a6907 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6907 ⟨trivial, a6906, trivial⟩

theorem a6908 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0172.g6908 ⟨a6907, a6904, trivial⟩

theorem a6909 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6909 ⟨trivial, trivial, trivial, trivial⟩

theorem a6910 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0172.g6910 ⟨trivial, trivial, trivial, trivial⟩

theorem a6911 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6911 ⟨trivial, a6910, trivial⟩

theorem a6912 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0172.g6912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6913 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0172.g6913 ⟨a6912, a6911, trivial, trivial⟩

theorem a6914 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0172.g6914 ⟨trivial, a6913, trivial⟩

theorem a6915 : GoodAt (mkPar 11 4) tab11 [2, 2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0172.g6915 ⟨trivial, a6914, a6909, trivial⟩

theorem a6916 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0172.g6916 ⟨a6915, a6908, a6856, trivial⟩

theorem a6917 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0172.g6917 ⟨trivial, trivial, trivial⟩

theorem a6918 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0172.g6918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6919 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0172.g6919 ⟨trivial, trivial, trivial, trivial, a6918, trivial⟩

theorem a6920 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0173.g6920 ⟨a6919, a6917, trivial, trivial, trivial⟩

theorem a6921 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6921 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6922 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6922 ⟨trivial, a6921, trivial⟩

theorem a6923 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0173.g6923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6924 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0173.g6924 ⟨a6923, a6922, trivial, trivial, trivial, trivial⟩

theorem a6925 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0173.g6925 ⟨a6924, trivial, a6920, trivial⟩

theorem a6926 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0173.g6926 ⟨trivial, trivial, trivial, trivial⟩

theorem a6927 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6927 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6928 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6928 ⟨trivial, a6927, trivial⟩

theorem a6929 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6929 ⟨trivial, a6928, trivial⟩

theorem a6930 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0173.g6930 ⟨trivial, trivial, trivial, a6929, trivial⟩

theorem a6931 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0173.g6931 ⟨a6930, a6926, trivial⟩

theorem a6932 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0173.g6932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6933 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0173.g6933 ⟨trivial, trivial, trivial, a6932, trivial⟩

theorem a6934 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6934 ⟨trivial, a6933, trivial⟩

theorem a6935 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0173.g6935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6936 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0173.g6936 ⟨trivial, trivial, trivial, a6935, trivial⟩

theorem a6937 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0173.g6937 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6938 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6938 ⟨trivial, a6937, trivial⟩

theorem a6939 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0173.g6939 ⟨trivial, a6938, trivial, trivial, trivial, trivial, a6936, trivial⟩

theorem a6940 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0173.g6940 ⟨a6939, a6934, trivial, trivial, trivial, trivial⟩

theorem a6941 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0173.g6941 ⟨a6940, a6931, a6925, trivial⟩

theorem a6942 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0173.g6942 ⟨trivial, trivial, trivial⟩

theorem a6943 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0173.g6943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6944 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0173.g6944 ⟨a6943, a6942, trivial, trivial, trivial, trivial⟩

theorem a6945 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0173.g6945 ⟨trivial, trivial, a6944, trivial⟩

theorem a6946 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0173.g6946 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6947 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0173.g6947 ⟨a6946, trivial, trivial, trivial⟩

theorem a6948 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0173.g6948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6949 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0173.g6949 ⟨trivial, trivial, a6948, trivial⟩

theorem a6950 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6950 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6951 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6951 ⟨trivial, a6950, trivial⟩

theorem a6952 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0173.g6952 ⟨trivial, a6951, trivial, trivial, trivial, trivial, a6949, trivial⟩

theorem a6953 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0173.g6953 ⟨a6952, a6947, a6945, trivial⟩

theorem a6954 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6955 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0173.g6955 ⟨trivial, trivial, trivial, trivial⟩

theorem a6956 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0173.g6956 ⟨trivial, a6955, trivial⟩

theorem a6957 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0173.g6957 ⟨trivial, a6956, trivial, trivial⟩

theorem a6958 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0173.g6958 ⟨trivial, trivial, trivial, trivial⟩

theorem a6959 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0173.g6959 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6960 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0174.g6960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6961 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0174.g6961 ⟨trivial, trivial, a6960, trivial⟩

theorem a6962 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6962 ⟨trivial, a6961, trivial⟩

theorem a6963 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0174.g6963 ⟨trivial, a6962, a6959, a6958, trivial⟩

theorem a6964 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0174.g6964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6965 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6965 ⟨trivial, a6964, trivial⟩

theorem a6966 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0174.g6966 ⟨trivial, a6965, trivial, trivial, trivial, trivial⟩

theorem a6967 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6967 ⟨trivial, a6966, trivial⟩

theorem a6968 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0174.g6968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6969 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0174.g6969 ⟨a6968, a6967, trivial, trivial, trivial, trivial, trivial, a6963, trivial⟩

theorem a6970 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0174.g6970 ⟨a6969, a6957, a6954, trivial, a6953, trivial⟩

theorem a6971 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0174.g6971 ⟨a6970, a6941, trivial⟩

theorem a6972 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0174.g6972 ⟨trivial, trivial, trivial, trivial⟩

theorem a6973 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6973 ⟨trivial, a6972, trivial⟩

theorem a6974 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6974 ⟨trivial, a6973, trivial⟩

theorem a6975 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0174.g6975 ⟨a6974, a6971, trivial⟩

theorem a6976 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0174.g6976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6977 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0174.g6977 ⟨a6976, trivial, trivial, trivial, trivial, trivial⟩

theorem a6978 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6978 ⟨trivial, a6977, trivial⟩

theorem a6979 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0174.g6979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6980 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0174.g6980 ⟨trivial, trivial, trivial, trivial, trivial, a6979, trivial⟩

theorem a6981 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0174.g6981 ⟨a6980, a6978, trivial, trivial, trivial, trivial⟩

theorem a6982 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0174.g6982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6983 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0174.g6983 ⟨a6982, trivial, a6981, trivial⟩

theorem a6984 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0174.g6984 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6985 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0174.g6985 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6986 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0174.g6986 ⟨a6985, trivial, a6984, trivial⟩

theorem a6987 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0174.g6987 ⟨trivial, trivial, trivial⟩

theorem a6988 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0174.g6988 ⟨trivial, a6987, trivial, trivial, trivial, trivial⟩

theorem a6989 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0174.g6989 ⟨a6988, a6986, a6983, trivial⟩

theorem a6990 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0174.g6990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6991 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6991 ⟨trivial, a6990, trivial⟩

theorem a6992 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0174.g6992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6993 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0174.g6993 ⟨a6992, a6991, trivial, trivial, trivial, trivial⟩

theorem a6994 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0174.g6994 ⟨trivial, trivial, a6993, trivial⟩

theorem a6995 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0174.g6995 ⟨trivial, trivial, a6994, trivial⟩

theorem a6996 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6996 ⟨trivial, a6995, trivial⟩

theorem a6997 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0174.g6997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6998 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0174.g6998 ⟨trivial, a6997, trivial⟩

theorem a6999 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0174.g6999 ⟨trivial, a6998, trivial, trivial, trivial, trivial, trivial⟩

theorem a7000 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0175.g7000 ⟨trivial, trivial, a6999, trivial⟩

theorem a7001 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7001 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7002 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0175.g7002 ⟨trivial, a7001, a7000, trivial⟩

theorem a7003 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0175.g7003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7004 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0175.g7004 ⟨trivial, trivial, a7003, trivial⟩

theorem a7005 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0175.g7005 ⟨trivial, trivial, trivial, a7004, trivial⟩

theorem a7006 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7006 ⟨trivial, a7005, trivial⟩

theorem a7007 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0175.g7007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7008 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0175.g7008 ⟨a7007, a7006, trivial, trivial, trivial, trivial, a7002, trivial⟩

theorem a7009 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0175.g7009 ⟨a7008, a6996, a6989, trivial⟩

theorem a7010 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7011 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0175.g7011 ⟨trivial, trivial, a7010, trivial⟩

theorem a7012 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7013 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7013 ⟨trivial, a7012, trivial⟩

theorem a7014 : GoodAt (mkPar 11 4) tab11 [2, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0175.g7014 ⟨trivial, a7013, a7011, trivial⟩

theorem a7015 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0175.g7015 ⟨trivial, trivial, trivial⟩

theorem a7016 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0175.g7016 ⟨trivial, trivial, trivial⟩

theorem a7017 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7017 ⟨trivial, a7016, trivial⟩

theorem a7018 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0175.g7018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7019 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0175.g7019 ⟨a7018, a7017, a7015, trivial⟩

theorem a7020 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7021 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0175.g7021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7022 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0175.g7022 ⟨a7021, trivial, trivial, a7020, trivial⟩

theorem a7023 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0175.g7023 ⟨trivial, trivial, trivial, trivial⟩

theorem a7024 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7025 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0175.g7025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7026 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0175.g7026 ⟨a7025, trivial, trivial, a7024, trivial⟩

theorem a7027 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7027 ⟨trivial, a7026, trivial⟩

theorem a7028 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7029 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0175.g7029 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7030 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0175.g7030 ⟨trivial, a7029, trivial⟩

theorem a7031 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0175.g7031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7032 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0175.g7032 ⟨a7031, a7030, trivial, trivial, trivial, trivial, a7028, trivial⟩

theorem a7033 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0175.g7033 ⟨a7032, a7027, a7023, a7022, trivial⟩

theorem a7034 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7035 : GoodAt (mkPar 11 4) tab11 [1, 1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0175.g7035 ⟨a7034, trivial⟩

theorem a7036 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0175.g7036 ⟨a7035, a7033, trivial⟩

theorem a7037 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0175.g7037 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7038 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0175.g7038 ⟨a7037, trivial⟩

theorem a7039 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 2, 0, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0175.g7039 ⟨trivial, a7038, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
