module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1972
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1973
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1974
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1975
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0492

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a78880 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block1972.g78880 ⟨a78879, trivial, trivial, trivial, trivial, a78878, trivial⟩

theorem a78881 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1972.g78881 ⟨a78880, a78876, trivial⟩

theorem a78882 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78882 ⟨trivial, a78881, trivial⟩

theorem a78883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1972.g78883 ⟨trivial, trivial, trivial⟩

theorem a78884 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78884 ⟨trivial, a78883, trivial⟩

theorem a78885 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78885 ⟨trivial, a78884, trivial⟩

theorem a78886 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78886 ⟨trivial, a78885, trivial⟩

theorem a78887 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1972.g78887 ⟨trivial, trivial, trivial⟩

theorem a78888 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78888 ⟨trivial, a78887, trivial⟩

theorem a78889 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78889 ⟨trivial, a78888, trivial⟩

theorem a78890 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1972.g78890 ⟨trivial, trivial, trivial, trivial⟩

theorem a78891 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78891 ⟨trivial, a78890, trivial⟩

theorem a78892 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78892 ⟨trivial, a78891, trivial⟩

theorem a78893 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78893 ⟨trivial, a78892, trivial⟩

theorem a78894 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1972.g78894 ⟨trivial, a78893, a78889, trivial⟩

theorem a78895 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78895 ⟨trivial, a78894, trivial⟩

theorem a78896 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1972.g78896 ⟨trivial, a78895, trivial, trivial, trivial, trivial, trivial, a78886, trivial⟩

theorem a78897 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1972.g78897 ⟨a78896, a78882, a78863, a78857, trivial⟩

theorem a78898 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1972.g78898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78899 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1972.g78899 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78900 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1972.g78900 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78901 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1972.g78901 ⟨a78900, trivial, trivial, trivial⟩

theorem a78902 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1972.g78902 ⟨trivial, trivial, a78901, trivial⟩

theorem a78903 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1972.g78903 ⟨trivial, trivial, trivial⟩

theorem a78904 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1972.g78904 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78905 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1972.g78905 ⟨a78904, a78903, trivial⟩

theorem a78906 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1972.g78906 ⟨trivial, trivial, trivial⟩

theorem a78907 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78907 ⟨trivial, a78906, trivial⟩

theorem a78908 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1972.g78908 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78909 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1972.g78909 ⟨a78908, trivial, trivial⟩

theorem a78910 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78910 ⟨trivial, a78909, trivial⟩

theorem a78911 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78911 ⟨trivial, a78910, trivial⟩

theorem a78912 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1972.g78912 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78913 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1972.g78913 ⟨a78912, a78911, trivial⟩

theorem a78914 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1972.g78914 ⟨trivial, a78913, trivial⟩

theorem a78915 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1972.g78915 ⟨trivial, a78914, a78907, trivial⟩

theorem a78916 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1972.g78916 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78917 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1972.g78917 ⟨a78916, trivial, trivial⟩

theorem a78918 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1972.g78918 ⟨trivial, trivial, trivial, trivial⟩

theorem a78919 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1972.g78919 ⟨a78918, a78917, trivial⟩

theorem a78920 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78920 ⟨trivial, a78919, trivial⟩

theorem a78921 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1973.g78921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78922 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1973.g78922 ⟨a78921, a78920, trivial⟩

theorem a78923 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78923 ⟨trivial, a78922, trivial⟩

theorem a78924 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1973.g78924 ⟨trivial, trivial, trivial, trivial⟩

theorem a78925 : GoodAt (mkPar 12 5) tab12 [1, 5, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78925 ⟨trivial, a78924, trivial⟩

theorem a78926 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1973.g78926 ⟨trivial, a78925, trivial, trivial⟩

theorem a78927 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1973.g78927 ⟨trivial, trivial, trivial, trivial⟩

theorem a78928 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78928 ⟨trivial, a78927, trivial⟩

theorem a78929 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 159 Block1973.g78929 ⟨trivial, a78928, a78926, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78930 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1973.g78930 ⟨a78929, a78923, a78915, a78905, trivial⟩

theorem a78931 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78931 ⟨trivial, a78930, trivial⟩

theorem a78932 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1973.g78932 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78933 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1973.g78933 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78934 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1973.g78934 ⟨trivial, trivial, a78933, trivial⟩

theorem a78935 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1973.g78935 ⟨trivial, trivial, trivial, trivial⟩

theorem a78936 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78936 ⟨trivial, a78935, trivial⟩

theorem a78937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78937 ⟨trivial, a78936, trivial⟩

theorem a78938 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78938 ⟨trivial, a78937, trivial⟩

theorem a78939 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1973.g78939 ⟨trivial, a78938, trivial, trivial⟩

theorem a78940 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1973.g78940 ⟨trivial, trivial, trivial, trivial⟩

theorem a78941 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78941 ⟨trivial, a78940, trivial⟩

theorem a78942 : GoodAt (mkPar 12 5) tab12 [0, 8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1973.g78942 ⟨trivial, a78941, trivial, trivial, a78939, trivial⟩

theorem a78943 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78943 ⟨trivial, a78942, trivial⟩

theorem a78944 : GoodAt (mkPar 12 5) tab12 [9, 5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 11 2047 Block1973.g78944 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78945 : GoodAt (mkPar 12 5) tab12 [5, 0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 10 126 Block1973.g78945 ⟨a78944, a78943, a78934, trivial, trivial, trivial, trivial, trivial, trivial, a78932, trivial⟩

theorem a78946 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 0 Block1973.g78946 ⟨a78945, a78931, a78902, a78899, a78898, a78897, trivial⟩

theorem a78947 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1973.g78947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78948 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1973.g78948 ⟨a78947, trivial, trivial, trivial⟩

theorem a78949 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78949 ⟨trivial, a78948, trivial⟩

theorem a78950 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1973.g78950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78951 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1973.g78951 ⟨a78950, a78949, trivial, trivial⟩

theorem a78952 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1973.g78952 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78953 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1973.g78953 ⟨a78952, a78951, trivial⟩

theorem a78954 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1973.g78954 ⟨a78953, trivial⟩

theorem a78955 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1973.g78955 ⟨trivial, trivial, trivial⟩

theorem a78956 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78956 ⟨trivial, a78955, trivial⟩

theorem a78957 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1973.g78957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1973.g78958 ⟨a78957, a78956, trivial, trivial⟩

theorem a78959 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1973.g78959 ⟨trivial, a78958, trivial⟩

theorem a78960 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1974.g78960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78961 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1974.g78961 ⟨a78960, a78959, trivial, trivial⟩

theorem a78962 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1974.g78962 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1974.g78963 ⟨a78962, a78961, trivial⟩

theorem a78964 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1974.g78964 ⟨a78963, trivial⟩

theorem a78965 : GoodAt (mkPar 12 5) tab12 [0, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1974.g78965 ⟨trivial, a78964, a78954, trivial, trivial⟩

theorem a78966 : GoodAt (mkPar 12 5) tab12 [2, 4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1974.g78966 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78967 : GoodAt (mkPar 12 5) tab12 [4, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1974.g78967 ⟨a78966, trivial, a78965, trivial⟩

theorem a78968 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1974.g78968 ⟨trivial, trivial, trivial, trivial⟩

theorem a78969 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1974.g78969 ⟨a78968, trivial⟩

theorem a78970 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1974.g78970 ⟨trivial, trivial, trivial, trivial⟩

theorem a78971 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1974.g78971 ⟨a78970, trivial⟩

theorem a78972 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1974.g78972 ⟨trivial, a78971, a78969, trivial⟩

theorem a78973 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1974.g78973 ⟨trivial, trivial, trivial, trivial⟩

theorem a78974 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1974.g78974 ⟨trivial, trivial, a78973, trivial⟩

theorem a78975 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1974.g78975 ⟨trivial, trivial, trivial, trivial⟩

theorem a78976 : GoodAt (mkPar 12 5) tab12 [2, 5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1974.g78976 ⟨trivial, a78975, trivial⟩

theorem a78977 : GoodAt (mkPar 12 5) tab12 [5, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block1974.g78977 ⟨trivial, a78976, a78974, a78972, trivial⟩

theorem a78978 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1974.g78978 ⟨trivial, trivial, trivial, trivial⟩

theorem a78979 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1974.g78979 ⟨trivial, trivial, trivial, a78978, trivial⟩

theorem a78980 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1974.g78980 ⟨trivial, trivial, a78979, trivial⟩

theorem a78981 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1974.g78981 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a78982 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1974.g78982 ⟨trivial, a78981, trivial⟩

theorem a78983 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1974.g78983 ⟨trivial, a78982, a78980, trivial⟩

theorem a78984 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1974.g78984 ⟨trivial, trivial, trivial⟩

theorem a78985 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1974.g78985 ⟨trivial, a78984, trivial⟩

theorem a78986 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1974.g78986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1974.g78987 ⟨a78986, a78985, trivial⟩

theorem a78988 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1974.g78988 ⟨trivial, a78987, trivial⟩

theorem a78989 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1974.g78989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78990 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1974.g78990 ⟨a78989, a78988, trivial, trivial, trivial⟩

theorem a78991 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1974.g78991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78992 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1974.g78992 ⟨a78991, trivial, trivial⟩

theorem a78993 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1974.g78993 ⟨trivial, trivial, trivial⟩

theorem a78994 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1974.g78994 ⟨trivial, a78993, trivial⟩

theorem a78995 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1974.g78995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78996 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1974.g78996 ⟨a78995, a78994, trivial, a78992, trivial⟩

theorem a78997 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1974.g78997 ⟨trivial, a78996, trivial⟩

theorem a78998 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1974.g78998 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a78999 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1974.g78999 ⟨trivial, a78998, trivial⟩

theorem a79000 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1975.g79000 ⟨trivial, a78999, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79001 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1975.g79001 ⟨a79000, a78997, trivial, trivial, a78990, trivial⟩

theorem a79002 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1975.g79002 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79003 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1975.g79003 ⟨a79002, trivial⟩

theorem a79004 : GoodAt (mkPar 12 5) tab12 [1, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1975.g79004 ⟨a79003, trivial⟩

theorem a79005 : GoodAt (mkPar 12 5) tab12 [0, 2, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1975.g79005 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79006 : GoodAt (mkPar 12 5) tab12 [2, 7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1975.g79006 ⟨trivial, trivial, a79005, trivial⟩

theorem a79007 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1975.g79007 ⟨a79006, a79004, a79001, trivial⟩

theorem a79008 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1975.g79008 ⟨trivial, trivial, trivial⟩

theorem a79009 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1975.g79009 ⟨trivial, a79008, trivial⟩

theorem a79010 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1975.g79010 ⟨trivial, a79009, trivial⟩

theorem a79011 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1975.g79011 ⟨trivial, a79010, trivial, trivial, trivial, trivial⟩

theorem a79012 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1975.g79012 ⟨a79011, trivial, trivial, trivial⟩

theorem a79013 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1975.g79013 ⟨trivial, trivial, trivial, trivial⟩

theorem a79014 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1975.g79014 ⟨trivial, trivial, trivial⟩

theorem a79015 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block1975.g79015 ⟨trivial, a79014, a79013, trivial, trivial⟩

theorem a79016 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1975.g79016 ⟨trivial, trivial, trivial⟩

theorem a79017 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1975.g79017 ⟨trivial, a79016, trivial⟩

theorem a79018 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1975.g79018 ⟨trivial, a79017, trivial⟩

theorem a79019 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1975.g79019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79020 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1975.g79020 ⟨a79019, a79018, trivial⟩

theorem a79021 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1975.g79021 ⟨trivial, trivial, a79020, trivial⟩

theorem a79022 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1975.g79022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79023 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1975.g79023 ⟨trivial, trivial, trivial, trivial⟩

theorem a79024 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1975.g79024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a79025 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1975.g79025 ⟨a79024, trivial⟩

theorem a79026 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1975.g79026 ⟨trivial, a79025, trivial⟩

theorem a79027 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block1975.g79027 ⟨trivial, a79026, a79023, trivial, trivial, trivial⟩

theorem a79028 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1975.g79028 ⟨a79027, trivial, a79022, trivial⟩

theorem a79029 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1975.g79029 ⟨trivial, trivial, trivial, trivial⟩

theorem a79030 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1975.g79030 ⟨trivial, a79029, trivial, trivial, trivial⟩

theorem a79031 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1975.g79031 ⟨a79030, a79028, trivial⟩

theorem a79032 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1975.g79032 ⟨trivial, trivial, trivial⟩

theorem a79033 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1975.g79033 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79034 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1975.g79034 ⟨trivial, a79033, trivial⟩

theorem a79035 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1975.g79035 ⟨trivial, a79034, trivial⟩

theorem a79036 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1975.g79036 ⟨trivial, a79035, trivial, trivial⟩

theorem a79037 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1975.g79037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a79038 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1975.g79038 ⟨a79037, a79036, trivial, trivial, a79032, trivial⟩

theorem a79039 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 8, 8, 6, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1975.g79039 ⟨a79038, a79031, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
