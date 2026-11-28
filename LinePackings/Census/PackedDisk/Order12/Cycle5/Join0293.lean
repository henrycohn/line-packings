module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1172
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1173
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1174
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1175
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0292

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a46880 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1172.g46880 ⟨trivial, a46879, trivial⟩

theorem a46881 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1172.g46881 ⟨trivial, a46880, trivial⟩

theorem a46882 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1172.g46882 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46883 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1172.g46883 ⟨trivial, a46882, trivial⟩

theorem a46884 : GoodAt (mkPar 12 5) tab12 [8, 6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1172.g46884 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46885 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 47 Block1172.g46885 ⟨a46884, a46883, a46881, trivial, a46877, trivial, trivial, trivial, trivial, trivial⟩

theorem a46886 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1172.g46886 ⟨a46885, a46871, a46864, trivial, trivial, trivial, a46861, trivial⟩

theorem a46887 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1172.g46887 ⟨a46886, a46855, trivial, trivial, a46841, trivial⟩

theorem a46888 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1172.g46888 ⟨a46887, a46824, trivial⟩

theorem a46889 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1172.g46889 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46890 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1172.g46890 ⟨a46889, trivial, trivial⟩

theorem a46891 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1172.g46891 ⟨trivial, a46890, trivial⟩

theorem a46892 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1172.g46892 ⟨a46891, a46888, trivial⟩

theorem a46893 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1172.g46893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46894 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 55 Block1172.g46894 ⟨trivial, trivial, a46893, trivial, trivial, trivial, trivial⟩

theorem a46895 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1172.g46895 ⟨a46894, trivial, trivial⟩

theorem a46896 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1172.g46896 ⟨a46895, trivial, trivial⟩

theorem a46897 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1172.g46897 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46898 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1172.g46898 ⟨a46897, trivial, trivial, trivial, trivial, trivial⟩

theorem a46899 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1172.g46899 ⟨a46898, a46896, trivial⟩

theorem a46900 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1172.g46900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46901 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1172.g46901 ⟨a46900, trivial, trivial, trivial, trivial⟩

theorem a46902 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1172.g46902 ⟨a46901, trivial, trivial⟩

theorem a46903 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1172.g46903 ⟨trivial, trivial, trivial, trivial⟩

theorem a46904 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1172.g46904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46905 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1172.g46905 ⟨a46904, trivial, trivial, trivial, a46903, trivial⟩

theorem a46906 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1172.g46906 ⟨a46905, a46902, trivial⟩

theorem a46907 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1172.g46907 ⟨trivial, a46906, trivial⟩

theorem a46908 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1172.g46908 ⟨trivial, trivial, trivial, trivial⟩

theorem a46909 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1172.g46909 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46910 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1172.g46910 ⟨trivial, trivial, trivial⟩

theorem a46911 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1172.g46911 ⟨trivial, trivial, a46910, trivial⟩

theorem a46912 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1172.g46912 ⟨trivial, a46911, trivial⟩

theorem a46913 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1172.g46913 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46914 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1172.g46914 ⟨trivial, a46913, trivial⟩

theorem a46915 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 383 Block1172.g46915 ⟨trivial, a46914, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46916 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1172.g46916 ⟨a46915, a46912, trivial, a46909, trivial, trivial, a46908, trivial⟩

theorem a46917 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1172.g46917 ⟨a46916, a46907, a46899, trivial⟩

theorem a46918 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1172.g46918 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46919 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1172.g46919 ⟨a46918, trivial, trivial⟩

theorem a46920 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1173.g46920 ⟨trivial, trivial, a46919, trivial⟩

theorem a46921 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1173.g46921 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46922 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1173.g46922 ⟨trivial, trivial, a46921, trivial⟩

theorem a46923 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1173.g46923 ⟨a46922, trivial⟩

theorem a46924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1173.g46924 ⟨trivial, a46923, trivial, trivial, trivial⟩

theorem a46925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1173.g46925 ⟨a46924, trivial, trivial⟩

theorem a46926 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1173.g46926 ⟨a46925, trivial⟩

theorem a46927 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1173.g46927 ⟨trivial, trivial, trivial, trivial⟩

theorem a46928 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1173.g46928 ⟨trivial, trivial, a46927, trivial⟩

theorem a46929 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1173.g46929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46930 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1173.g46930 ⟨a46929, a46928, trivial⟩

theorem a46931 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1173.g46931 ⟨trivial, a46930, trivial⟩

theorem a46932 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1173.g46932 ⟨trivial, trivial, trivial, trivial⟩

theorem a46933 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1173.g46933 ⟨trivial, a46932, trivial⟩

theorem a46934 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1173.g46934 ⟨trivial, a46933, trivial, trivial, trivial, trivial, trivial⟩

theorem a46935 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1173.g46935 ⟨a46934, a46931, trivial, trivial⟩

theorem a46936 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1173.g46936 ⟨a46935, a46926, trivial⟩

theorem a46937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1173.g46937 ⟨trivial, trivial, trivial⟩

theorem a46938 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1173.g46938 ⟨trivial, a46937, trivial⟩

theorem a46939 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1173.g46939 ⟨trivial, a46938, trivial, trivial⟩

theorem a46940 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1173.g46940 ⟨trivial, a46939, trivial⟩

theorem a46941 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1173.g46941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46942 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1173.g46942 ⟨a46941, a46940, trivial, trivial, trivial, trivial⟩

theorem a46943 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1173.g46943 ⟨a46942, a46936, trivial⟩

theorem a46944 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1173.g46944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46945 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1173.g46945 ⟨a46944, trivial, trivial, trivial⟩

theorem a46946 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1173.g46946 ⟨a46945, trivial, trivial⟩

theorem a46947 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1173.g46947 ⟨trivial, trivial, trivial⟩

theorem a46948 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1173.g46948 ⟨trivial, trivial, trivial⟩

theorem a46949 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1173.g46949 ⟨trivial, a46948, trivial⟩

theorem a46950 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1173.g46950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46951 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1173.g46951 ⟨a46950, a46949, trivial, trivial, a46947, trivial⟩

theorem a46952 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1173.g46952 ⟨a46951, a46946, trivial⟩

theorem a46953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1173.g46953 ⟨trivial, trivial, trivial, trivial⟩

theorem a46954 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1173.g46954 ⟨trivial, trivial, trivial, trivial⟩

theorem a46955 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1173.g46955 ⟨trivial, a46954, trivial⟩

theorem a46956 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1173.g46956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46957 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1173.g46957 ⟨a46956, a46955, trivial, trivial, a46953, trivial⟩

theorem a46958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1173.g46958 ⟨a46957, a46952, trivial⟩

theorem a46959 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1173.g46959 ⟨trivial, a46958, trivial⟩

theorem a46960 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1174.g46960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46961 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1174.g46961 ⟨a46960, trivial, trivial⟩

theorem a46962 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1174.g46962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1174.g46963 ⟨a46962, trivial, a46961, trivial⟩

theorem a46964 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1174.g46964 ⟨trivial, trivial, trivial, trivial⟩

theorem a46965 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1174.g46965 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46966 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1174.g46966 ⟨a46965, a46964, trivial⟩

theorem a46967 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1174.g46967 ⟨trivial, a46966, trivial⟩

theorem a46968 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1174.g46968 ⟨trivial, trivial, trivial⟩

theorem a46969 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1174.g46969 ⟨trivial, a46968, trivial, trivial, trivial, trivial, trivial⟩

theorem a46970 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1174.g46970 ⟨a46969, a46967, trivial, trivial⟩

theorem a46971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1174.g46971 ⟨trivial, trivial, trivial⟩

theorem a46972 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1174.g46972 ⟨trivial, a46971, trivial⟩

theorem a46973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1174.g46973 ⟨trivial, a46972, trivial, trivial⟩

theorem a46974 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1174.g46974 ⟨trivial, a46973, trivial⟩

theorem a46975 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1174.g46975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46976 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1174.g46976 ⟨a46975, a46974, a46970, trivial⟩

theorem a46977 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1174.g46977 ⟨trivial, a46976, trivial⟩

theorem a46978 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1174.g46978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46979 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1174.g46979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46980 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1174.g46980 ⟨trivial, a46979, trivial⟩

theorem a46981 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block1174.g46981 ⟨trivial, a46980, trivial, trivial, trivial, trivial, trivial, a46978, trivial⟩

theorem a46982 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1174.g46982 ⟨a46981, a46977, trivial, trivial, trivial, a46963, trivial⟩

theorem a46983 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1174.g46983 ⟨a46982, a46959, a46943, trivial⟩

theorem a46984 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1174.g46984 ⟨trivial, trivial, trivial, trivial⟩

theorem a46985 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1174.g46985 ⟨trivial, a46984, trivial⟩

theorem a46986 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1174.g46986 ⟨a46985, a46983, trivial⟩

theorem a46987 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1174.g46987 ⟨trivial, trivial, trivial⟩

theorem a46988 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1174.g46988 ⟨trivial, a46987, trivial, trivial⟩

theorem a46989 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1174.g46989 ⟨trivial, trivial, trivial⟩

theorem a46990 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1174.g46990 ⟨trivial, trivial, a46989, trivial⟩

theorem a46991 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1174.g46991 ⟨trivial, a46990, trivial⟩

theorem a46992 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1174.g46992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46993 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1174.g46993 ⟨trivial, a46992, trivial⟩

theorem a46994 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1174.g46994 ⟨trivial, a46993, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a46995 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1174.g46995 ⟨a46994, a46991, trivial, a46988, trivial⟩

theorem a46996 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1174.g46996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a46997 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1174.g46997 ⟨trivial, trivial, trivial, trivial⟩

theorem a46998 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1174.g46998 ⟨trivial, trivial, a46997, trivial⟩

theorem a46999 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1174.g46999 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47000 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1175.g47000 ⟨a46999, trivial, trivial⟩

theorem a47001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1175.g47001 ⟨trivial, trivial, trivial⟩

theorem a47002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1175.g47002 ⟨trivial, a47001, trivial⟩

theorem a47003 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1175.g47003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47004 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1175.g47004 ⟨a47003, a47002, a47000, trivial⟩

theorem a47005 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1175.g47005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47006 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1175.g47006 ⟨a47005, trivial, trivial⟩

theorem a47007 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1175.g47007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47008 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1175.g47008 ⟨a47007, trivial, a47006, trivial⟩

theorem a47009 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1175.g47009 ⟨trivial, a47008, trivial⟩

theorem a47010 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1175.g47010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47011 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1175.g47011 ⟨trivial, a47010, trivial⟩

theorem a47012 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1175.g47012 ⟨trivial, a47011, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47013 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1175.g47013 ⟨a47012, a47009, trivial, a47004, trivial⟩

theorem a47014 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1175.g47014 ⟨trivial, a47013, trivial⟩

theorem a47015 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1175.g47015 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47016 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1175.g47016 ⟨trivial, trivial, trivial, trivial⟩

theorem a47017 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1175.g47017 ⟨a47016, trivial⟩

theorem a47018 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1175.g47018 ⟨trivial, trivial, a47017, trivial⟩

theorem a47019 : GoodAt (mkPar 12 5) tab12 [5, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1175.g47019 ⟨trivial, trivial, trivial, a47018, trivial⟩

theorem a47020 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1175.g47020 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47021 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 8, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1175.g47021 ⟨trivial, trivial, trivial, trivial⟩

theorem a47022 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block1175.g47022 ⟨trivial, trivial, trivial, a47021, trivial⟩

theorem a47023 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1175.g47023 ⟨trivial, a47022, trivial⟩

theorem a47024 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1175.g47024 ⟨trivial, a47023, trivial, trivial, a47020, trivial⟩

theorem a47025 : GoodAt (mkPar 12 5) tab12 [8, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1175.g47025 ⟨trivial, a47024, trivial⟩

theorem a47026 : GoodAt (mkPar 12 5) tab12 [9, 8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1175.g47026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47027 : GoodAt (mkPar 12 5) tab12 [8, 5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 222 Block1175.g47027 ⟨a47026, a47025, trivial, trivial, a47019, trivial, trivial, trivial, trivial, a47015, trivial⟩

theorem a47028 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 46 Block1175.g47028 ⟨a47027, a47014, a46998, trivial, a46996, trivial, trivial, trivial, a46995, trivial⟩

theorem a47029 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1175.g47029 ⟨a47028, a46986, a46920, trivial, trivial, a46917, trivial⟩

theorem a47030 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1175.g47030 ⟨a47029, a46892, a46774, trivial⟩

theorem a47031 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1175.g47031 ⟨trivial, trivial, trivial⟩

theorem a47032 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1175.g47032 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47033 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1175.g47033 ⟨a47032, a47031, trivial⟩

theorem a47034 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1175.g47034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47035 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1175.g47035 ⟨a47034, trivial, trivial⟩

theorem a47036 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1175.g47036 ⟨trivial, a47035, trivial⟩

theorem a47037 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1175.g47037 ⟨trivial, trivial, trivial, trivial⟩

theorem a47038 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1175.g47038 ⟨trivial, a47037, trivial⟩

theorem a47039 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 5, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1175.g47039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
