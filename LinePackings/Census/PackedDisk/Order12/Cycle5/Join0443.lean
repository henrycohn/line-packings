module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1772
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1773
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1774
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1775
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0442

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a70880 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1772.g70880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70881 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1772.g70881 ⟨a70880, trivial, trivial⟩

theorem a70882 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1772.g70882 ⟨trivial, trivial, a70881, trivial⟩

theorem a70883 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1772.g70883 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70884 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1772.g70884 ⟨a70883, trivial, trivial, trivial⟩

theorem a70885 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1772.g70885 ⟨trivial, a70884, trivial⟩

theorem a70886 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1772.g70886 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70887 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1772.g70887 ⟨trivial, a70886, trivial⟩

theorem a70888 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1772.g70888 ⟨trivial, a70887, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70889 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1772.g70889 ⟨a70888, a70885, trivial, trivial⟩

theorem a70890 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1772.g70890 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70891 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1772.g70891 ⟨a70890, a70889, trivial⟩

theorem a70892 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1772.g70892 ⟨trivial, a70891, trivial⟩

theorem a70893 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1772.g70893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70894 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1772.g70894 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70895 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1772.g70895 ⟨trivial, trivial, a70894, trivial⟩

theorem a70896 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1772.g70896 ⟨trivial, a70895, trivial⟩

theorem a70897 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1772.g70897 ⟨trivial, a70896, trivial, trivial, trivial, trivial, trivial, a70893, trivial⟩

theorem a70898 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1772.g70898 ⟨a70897, a70892, trivial, trivial, a70882, trivial⟩

theorem a70899 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1772.g70899 ⟨a70898, a70879, trivial⟩

theorem a70900 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1772.g70900 ⟨trivial, trivial, trivial, trivial⟩

theorem a70901 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block1772.g70901 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a70900, trivial⟩

theorem a70902 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1772.g70902 ⟨a70901, trivial, trivial, trivial⟩

theorem a70903 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1772.g70903 ⟨trivial, a70902, trivial⟩

theorem a70904 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1772.g70904 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70905 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1772.g70905 ⟨trivial, a70904, trivial⟩

theorem a70906 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1772.g70906 ⟨trivial, a70905, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70907 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1772.g70907 ⟨a70906, a70903, trivial, trivial, trivial, trivial⟩

theorem a70908 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1772.g70908 ⟨a70907, trivial, trivial⟩

theorem a70909 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1772.g70909 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70910 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1772.g70910 ⟨a70909, trivial, trivial, trivial⟩

theorem a70911 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1772.g70911 ⟨trivial, a70910, trivial⟩

theorem a70912 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1772.g70912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70913 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1772.g70913 ⟨a70912, a70911, trivial, trivial⟩

theorem a70914 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1772.g70914 ⟨trivial, a70913, trivial⟩

theorem a70915 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1772.g70915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70916 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1772.g70916 ⟨a70915, a70914, trivial, trivial, trivial⟩

theorem a70917 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1772.g70917 ⟨a70916, a70908, trivial⟩

theorem a70918 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1772.g70918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70919 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1772.g70919 ⟨a70918, trivial, trivial⟩

theorem a70920 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1773.g70920 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70921 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1773.g70921 ⟨a70920, trivial, a70919, trivial⟩

theorem a70922 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1773.g70922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70923 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1773.g70923 ⟨a70922, trivial, trivial, trivial⟩

theorem a70924 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70924 ⟨trivial, a70923, trivial⟩

theorem a70925 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1773.g70925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70926 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1773.g70926 ⟨a70925, a70924, trivial, trivial⟩

theorem a70927 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1773.g70927 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70928 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1773.g70928 ⟨a70927, trivial, trivial, trivial⟩

theorem a70929 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70929 ⟨trivial, a70928, trivial⟩

theorem a70930 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1773.g70930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1773.g70931 ⟨a70930, a70929, trivial, trivial⟩

theorem a70932 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70932 ⟨trivial, a70931, trivial⟩

theorem a70933 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1773.g70933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70934 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1773.g70934 ⟨a70933, a70932, a70926, trivial⟩

theorem a70935 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70935 ⟨trivial, a70934, trivial⟩

theorem a70936 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1773.g70936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70937 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1773.g70937 ⟨trivial, trivial, trivial⟩

theorem a70938 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1773.g70938 ⟨trivial, a70937, trivial, trivial, trivial⟩

theorem a70939 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70939 ⟨trivial, a70938, trivial⟩

theorem a70940 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1773.g70940 ⟨trivial, a70939, trivial, trivial, trivial, trivial, trivial, a70936, trivial⟩

theorem a70941 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1773.g70941 ⟨a70940, a70935, trivial, trivial, a70921, trivial⟩

theorem a70942 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1773.g70942 ⟨a70941, a70917, trivial⟩

theorem a70943 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70943 ⟨trivial, a70942, trivial⟩

theorem a70944 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1773.g70944 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70945 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1773.g70945 ⟨a70944, trivial, trivial⟩

theorem a70946 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70946 ⟨trivial, a70945, trivial⟩

theorem a70947 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1773.g70947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70948 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1773.g70948 ⟨a70947, trivial, trivial⟩

theorem a70949 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70949 ⟨trivial, a70948, trivial⟩

theorem a70950 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70950 ⟨trivial, a70949, trivial⟩

theorem a70951 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1773.g70951 ⟨trivial, trivial, trivial, trivial⟩

theorem a70952 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1773.g70952 ⟨trivial, trivial, a70951, trivial⟩

theorem a70953 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1773.g70953 ⟨trivial, a70952, trivial⟩

theorem a70954 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1773.g70954 ⟨trivial, a70953, trivial, trivial, trivial, trivial, trivial⟩

theorem a70955 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1773.g70955 ⟨a70954, a70950, a70946, trivial⟩

theorem a70956 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1773.g70956 ⟨trivial, trivial, trivial, trivial⟩

theorem a70957 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1773.g70957 ⟨trivial, trivial, trivial, trivial⟩

theorem a70958 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1773.g70958 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70959 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1773.g70959 ⟨a70958, a70957, trivial, trivial⟩

theorem a70960 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1774.g70960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70961 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1774.g70961 ⟨a70960, trivial, a70959, trivial⟩

theorem a70962 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70962 ⟨trivial, a70961, trivial⟩

theorem a70963 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1774.g70963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70964 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70964 ⟨trivial, a70963, trivial⟩

theorem a70965 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1774.g70965 ⟨trivial, a70964, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70966 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1774.g70966 ⟨a70965, a70962, trivial, a70956, trivial⟩

theorem a70967 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1774.g70967 ⟨a70966, trivial⟩

theorem a70968 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1774.g70968 ⟨trivial, trivial, trivial⟩

theorem a70969 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1774.g70969 ⟨trivial, a70968, trivial, trivial, trivial, trivial, trivial⟩

theorem a70970 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1774.g70970 ⟨a70969, trivial, trivial, trivial⟩

theorem a70971 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1774.g70971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70972 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70972 ⟨trivial, a70971, trivial⟩

theorem a70973 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1774.g70973 ⟨trivial, a70972, trivial, trivial, trivial, trivial⟩

theorem a70974 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1774.g70974 ⟨a70973, trivial, a70970, trivial⟩

theorem a70975 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1774.g70975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70976 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1774.g70976 ⟨a70975, trivial, trivial, trivial, trivial⟩

theorem a70977 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70977 ⟨trivial, a70976, trivial⟩

theorem a70978 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70978 ⟨trivial, a70977, trivial⟩

theorem a70979 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1774.g70979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70980 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1774.g70980 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a70981 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70981 ⟨trivial, a70980, trivial⟩

theorem a70982 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70982 ⟨trivial, a70981, trivial⟩

theorem a70983 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 222 Block1774.g70983 ⟨trivial, trivial, a70982, trivial, trivial, trivial, trivial, a70979, trivial⟩

theorem a70984 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1774.g70984 ⟨a70983, a70978, trivial, trivial⟩

theorem a70985 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1774.g70985 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70986 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70986 ⟨trivial, a70985, trivial⟩

theorem a70987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1774.g70987 ⟨trivial, a70986, trivial, trivial, trivial⟩

theorem a70988 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1774.g70988 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70989 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70989 ⟨trivial, a70988, trivial⟩

theorem a70990 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1774.g70990 ⟨trivial, a70989, trivial, trivial, trivial, a70987, trivial⟩

theorem a70991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1774.g70991 ⟨a70990, trivial, a70984, trivial⟩

theorem a70992 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70992 ⟨trivial, a70991, trivial⟩

theorem a70993 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1774.g70993 ⟨trivial, trivial, trivial, trivial⟩

theorem a70994 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1774.g70994 ⟨trivial, trivial, trivial, a70993, trivial⟩

theorem a70995 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1774.g70995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70996 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1774.g70996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a70997 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70997 ⟨trivial, a70996, trivial⟩

theorem a70998 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1774.g70998 ⟨trivial, a70997, trivial, a70995, trivial⟩

theorem a70999 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1774.g70999 ⟨trivial, a70998, trivial⟩

theorem a71000 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1775.g71000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71001 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1775.g71001 ⟨a71000, a70999, trivial, trivial, trivial, a70994, trivial⟩

theorem a71002 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1775.g71002 ⟨a71001, a70992, a70974, trivial⟩

theorem a71003 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1775.g71003 ⟨a71002, trivial⟩

theorem a71004 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1775.g71004 ⟨trivial, trivial, trivial⟩

theorem a71005 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1775.g71005 ⟨trivial, a71004, trivial, trivial⟩

theorem a71006 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1775.g71006 ⟨trivial, a71005, trivial, trivial⟩

theorem a71007 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1775.g71007 ⟨trivial, trivial, a71006, trivial⟩

theorem a71008 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1775.g71008 ⟨trivial, a71007, trivial⟩

theorem a71009 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1775.g71009 ⟨trivial, a71008, trivial, trivial, trivial⟩

theorem a71010 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1775.g71010 ⟨a71009, trivial⟩

theorem a71011 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block1775.g71011 ⟨a71010, a71003, a70967, trivial, a70955, trivial⟩

theorem a71012 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1775.g71012 ⟨a71011, a70943, trivial, a70899, trivial⟩

theorem a71013 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1775.g71013 ⟨a71012, trivial, trivial⟩

theorem a71014 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1775.g71014 ⟨a71013, a70867, trivial⟩

theorem a71015 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1775.g71015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71016 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1775.g71016 ⟨trivial, a71015, trivial⟩

theorem a71017 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1775.g71017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1775.g71018 ⟨a71017, a71016, trivial, trivial, trivial, trivial⟩

theorem a71019 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1775.g71019 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a71020 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1775.g71020 ⟨trivial, a71019, trivial⟩

theorem a71021 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1775.g71021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71022 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block1775.g71022 ⟨a71021, a71020, trivial, trivial, trivial, trivial⟩

theorem a71023 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1775.g71023 ⟨trivial, a71022, trivial⟩

theorem a71024 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1775.g71024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71025 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1775.g71025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71026 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1775.g71026 ⟨trivial, a71025, trivial⟩

theorem a71027 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1775.g71027 ⟨trivial, a71026, trivial, trivial, trivial, trivial, a71024, trivial⟩

theorem a71028 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1775.g71028 ⟨a71027, a71023, trivial, a71018, trivial⟩

theorem a71029 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1775.g71029 ⟨trivial, trivial, trivial, trivial⟩

theorem a71030 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1775.g71030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71031 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1775.g71031 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71032 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1775.g71032 ⟨trivial, a71031, trivial⟩

theorem a71033 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1775.g71033 ⟨trivial, a71032, trivial, trivial, a71030, trivial⟩

theorem a71034 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1775.g71034 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71035 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1775.g71035 ⟨trivial, a71034, trivial⟩

theorem a71036 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1775.g71036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a71037 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1775.g71037 ⟨a71036, a71035, trivial, trivial, trivial, a71033, trivial⟩

theorem a71038 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1775.g71038 ⟨a71037, a71029, a71028, trivial⟩

theorem a71039 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1775.g71039 ⟨a71038, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
