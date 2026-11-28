module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0472
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0473
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0474
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0475
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0117

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a18880 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0472.g18880 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18881 : GoodAt (mkPar 10 4) tab10 [3, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0472.g18881 ⟨trivial, trivial, trivial, a18880, trivial⟩

theorem a18882 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0472.g18882 ⟨trivial, trivial, trivial, trivial⟩

theorem a18883 : GoodAt (mkPar 10 4) tab10 [2, 4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0472.g18883 ⟨trivial, a18882, trivial⟩

theorem a18884 : GoodAt (mkPar 10 4) tab10 [4, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0472.g18884 ⟨trivial, a18883, trivial, trivial, trivial⟩

theorem a18885 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 6, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0472.g18885 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18886 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 6, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0472.g18886 ⟨trivial, a18885, trivial⟩

theorem a18887 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 6, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0472.g18887 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18888 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0472.g18888 ⟨a18887, a18886, trivial, trivial, trivial⟩

theorem a18889 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0472.g18889 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18890 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0472.g18890 ⟨trivial, a18889, trivial⟩

theorem a18891 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0472.g18891 ⟨trivial, a18890, a18888, trivial⟩

theorem a18892 : GoodAt (mkPar 10 4) tab10 [6, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0472.g18892 ⟨trivial, a18891, trivial⟩

theorem a18893 : GoodAt (mkPar 10 4) tab10 [0, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0472.g18893 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18894 : GoodAt (mkPar 10 4) tab10 [0, 6, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0472.g18894 ⟨trivial, trivial, trivial, trivial⟩

theorem a18895 : GoodAt (mkPar 10 4) tab10 [6, 7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0472.g18895 ⟨a18894, trivial⟩

theorem a18896 : GoodAt (mkPar 10 4) tab10 [7, 5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block0472.g18896 ⟨a18895, trivial, trivial, trivial, trivial, trivial, a18893, trivial⟩

theorem a18897 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block0472.g18897 ⟨a18896, a18892, trivial, a18884, a18881, trivial, trivial, a18879, trivial⟩

theorem a18898 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0472.g18898 ⟨a18897, a18870, a18862, trivial, trivial, a18854, trivial⟩

theorem a18899 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0472.g18899 ⟨a18898, a18835, trivial⟩

theorem a18900 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0472.g18900 ⟨trivial, trivial, trivial⟩

theorem a18901 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0472.g18901 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18902 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0472.g18902 ⟨a18901, a18900, trivial⟩

theorem a18903 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0472.g18903 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18904 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0472.g18904 ⟨a18903, a18902, trivial⟩

theorem a18905 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0472.g18905 ⟨trivial, a18904, trivial⟩

theorem a18906 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0472.g18906 ⟨a18905, a18899, trivial⟩

theorem a18907 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0472.g18907 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18908 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0472.g18908 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18909 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0472.g18909 ⟨a18908, a18907, trivial⟩

theorem a18910 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0472.g18910 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18911 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0472.g18911 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18912 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0472.g18912 ⟨a18911, trivial, a18910, trivial⟩

theorem a18913 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0472.g18913 ⟨a18912, a18909, trivial⟩

theorem a18914 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0472.g18914 ⟨trivial, trivial, trivial, trivial⟩

theorem a18915 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0472.g18915 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18916 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0472.g18916 ⟨trivial, trivial, trivial, trivial⟩

theorem a18917 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0472.g18917 ⟨trivial, a18916, trivial⟩

theorem a18918 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0472.g18918 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18919 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0472.g18919 ⟨a18918, a18917, a18915, trivial, a18914, trivial⟩

theorem a18920 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0473.g18920 ⟨a18919, a18913, trivial⟩

theorem a18921 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0473.g18921 ⟨trivial, trivial, trivial, trivial⟩

theorem a18922 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0473.g18922 ⟨trivial, trivial, a18921, trivial⟩

theorem a18923 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0473.g18923 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18924 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0473.g18924 ⟨a18923, trivial, a18922, trivial⟩

theorem a18925 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0473.g18925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18926 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0473.g18926 ⟨a18925, a18924, trivial⟩

theorem a18927 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0473.g18927 ⟨trivial, a18926, trivial⟩

theorem a18928 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0473.g18928 ⟨trivial, trivial, trivial⟩

theorem a18929 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0473.g18929 ⟨trivial, a18928, trivial, trivial⟩

theorem a18930 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0473.g18930 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18931 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0473.g18931 ⟨a18930, trivial, a18929, trivial⟩

theorem a18932 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0473.g18932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18933 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0473.g18933 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18934 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0473.g18934 ⟨trivial, trivial, trivial, trivial⟩

theorem a18935 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0473.g18935 ⟨trivial, trivial, a18934, trivial⟩

theorem a18936 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0473.g18936 ⟨trivial, a18935, trivial⟩

theorem a18937 : GoodAt (mkPar 10 4) tab10 [0, 7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0473.g18937 ⟨trivial, trivial, trivial, trivial⟩

theorem a18938 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block0473.g18938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a18937, trivial⟩

theorem a18939 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 38 Block0473.g18939 ⟨a18938, a18936, trivial, a18933, a18932, trivial, trivial, a18931, trivial⟩

theorem a18940 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0473.g18940 ⟨a18939, a18927, a18920, trivial⟩

theorem a18941 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0473.g18941 ⟨trivial, trivial, trivial⟩

theorem a18942 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0473.g18942 ⟨trivial, trivial, trivial⟩

theorem a18943 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0473.g18943 ⟨trivial, trivial, trivial, trivial⟩

theorem a18944 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0473.g18944 ⟨trivial, a18943, trivial⟩

theorem a18945 : GoodAt (mkPar 10 4) tab10 [2, 1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0473.g18945 ⟨trivial, a18944, trivial⟩

theorem a18946 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0473.g18946 ⟨trivial, a18945, trivial, a18942, trivial⟩

theorem a18947 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0473.g18947 ⟨trivial, trivial, trivial⟩

theorem a18948 : GoodAt (mkPar 10 4) tab10 [3, 3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0473.g18948 ⟨trivial, a18947, trivial⟩

theorem a18949 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 20 Block0473.g18949 ⟨trivial, a18948, trivial, a18946, a18941, trivial⟩

theorem a18950 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0473.g18950 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18951 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0473.g18951 ⟨a18950, trivial, trivial⟩

theorem a18952 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0473.g18952 ⟨trivial, trivial, trivial⟩

theorem a18953 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0473.g18953 ⟨trivial, a18952, trivial⟩

theorem a18954 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0473.g18954 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18955 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0473.g18955 ⟨a18954, a18953, a18951, trivial⟩

theorem a18956 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0473.g18956 ⟨trivial, trivial, trivial⟩

theorem a18957 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0473.g18957 ⟨trivial, trivial, trivial⟩

theorem a18958 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0473.g18958 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18959 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0473.g18959 ⟨a18958, a18957, trivial⟩

theorem a18960 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0474.g18960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18961 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0474.g18961 ⟨a18960, trivial, trivial, trivial⟩

theorem a18962 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0474.g18962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18963 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0474.g18963 ⟨a18962, a18961, trivial⟩

theorem a18964 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0474.g18964 ⟨trivial, a18963, trivial⟩

theorem a18965 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0474.g18965 ⟨trivial, trivial, trivial, trivial⟩

theorem a18966 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0474.g18966 ⟨trivial, trivial, trivial, trivial⟩

theorem a18967 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0474.g18967 ⟨trivial, a18966, trivial⟩

theorem a18968 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0474.g18968 ⟨trivial, a18967, trivial, trivial, trivial, a18965, trivial⟩

theorem a18969 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0474.g18969 ⟨a18968, a18964, a18959, trivial⟩

theorem a18970 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0474.g18970 ⟨trivial, a18969, trivial⟩

theorem a18971 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0474.g18971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18972 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0474.g18972 ⟨a18971, a18970, a18956, a18955, trivial⟩

theorem a18973 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0474.g18973 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18974 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0474.g18974 ⟨trivial, trivial, a18973, trivial⟩

theorem a18975 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0474.g18975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18976 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0474.g18976 ⟨trivial, trivial, trivial, a18975, trivial⟩

theorem a18977 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0474.g18977 ⟨trivial, a18976, trivial⟩

theorem a18978 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0474.g18978 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18979 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0474.g18979 ⟨a18978, a18977, trivial, trivial, trivial⟩

theorem a18980 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0474.g18980 ⟨a18979, a18974, trivial⟩

theorem a18981 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0474.g18981 ⟨trivial, trivial, trivial, trivial⟩

theorem a18982 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0474.g18982 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18983 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0474.g18983 ⟨trivial, a18982, trivial⟩

theorem a18984 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0474.g18984 ⟨trivial, a18983, trivial, trivial, trivial⟩

theorem a18985 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0474.g18985 ⟨trivial, a18984, trivial⟩

theorem a18986 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0474.g18986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18987 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0474.g18987 ⟨a18986, a18985, trivial, trivial, a18981, trivial⟩

theorem a18988 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0474.g18988 ⟨a18987, a18980, trivial⟩

theorem a18989 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0474.g18989 ⟨trivial, trivial, trivial, trivial⟩

theorem a18990 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0474.g18990 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18991 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0474.g18991 ⟨a18990, trivial, a18989, trivial⟩

theorem a18992 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0474.g18992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18993 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0474.g18993 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18994 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0474.g18994 ⟨trivial, a18993, trivial⟩

theorem a18995 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0474.g18995 ⟨trivial, a18994, trivial, trivial, trivial, a18992, trivial⟩

theorem a18996 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0474.g18996 ⟨a18995, a18991, trivial⟩

theorem a18997 : GoodAt (mkPar 10 4) tab10 [1, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0474.g18997 ⟨trivial, a18996, trivial⟩

theorem a18998 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0474.g18998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18999 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block0474.g18999 ⟨a18998, trivial, trivial, trivial⟩

theorem a19000 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0475.g19000 ⟨trivial, trivial, a18999, trivial⟩

theorem a19001 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0475.g19001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19002 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0475.g19002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19003 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19003 ⟨trivial, a19002, trivial⟩

theorem a19004 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0475.g19004 ⟨trivial, a19003, trivial, trivial, trivial⟩

theorem a19005 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0475.g19005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19006 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19006 ⟨trivial, a19005, trivial⟩

theorem a19007 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0475.g19007 ⟨trivial, a19006, a19004, trivial⟩

theorem a19008 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19008 ⟨trivial, a19007, trivial⟩

theorem a19009 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19009 ⟨trivial, trivial, trivial, trivial⟩

theorem a19010 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19010 ⟨trivial, trivial, trivial, trivial⟩

theorem a19011 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0475.g19011 ⟨a19010, trivial⟩

theorem a19012 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block0475.g19012 ⟨a19011, trivial, trivial, trivial, trivial, trivial, trivial, a19009, trivial⟩

theorem a19013 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block0475.g19013 ⟨a19012, a19008, trivial, a19001, trivial, trivial, a19000, trivial⟩

theorem a19014 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0475.g19014 ⟨a19013, a18997, a18988, trivial⟩

theorem a19015 : GoodAt (mkPar 10 4) tab10 [0, 1, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19015 ⟨trivial, trivial, trivial, trivial⟩

theorem a19016 : GoodAt (mkPar 10 4) tab10 [1, 6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19016 ⟨trivial, a19015, trivial⟩

theorem a19017 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0475.g19017 ⟨a19016, a19014, trivial⟩

theorem a19018 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19018 ⟨trivial, trivial, trivial, trivial⟩

theorem a19019 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19019 ⟨trivial, a19018, trivial⟩

theorem a19020 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19020 ⟨trivial, trivial, trivial, trivial⟩

theorem a19021 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19021 ⟨trivial, a19020, trivial⟩

theorem a19022 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0475.g19022 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19023 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0475.g19023 ⟨a19022, a19021, a19019, trivial⟩

theorem a19024 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19024 ⟨trivial, trivial, trivial, trivial⟩

theorem a19025 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0475.g19025 ⟨trivial, trivial, a19024, trivial⟩

theorem a19026 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0475.g19026 ⟨trivial, trivial, a19025, trivial⟩

theorem a19027 : GoodAt (mkPar 10 4) tab10 [2, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19027 ⟨trivial, a19026, trivial⟩

theorem a19028 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0475.g19028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19029 : GoodAt (mkPar 10 4) tab10 [0, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0475.g19029 ⟨a19028, a19027, trivial, a19023, trivial⟩

theorem a19030 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 4, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19030 ⟨trivial, trivial, trivial, trivial⟩

theorem a19031 : GoodAt (mkPar 10 4) tab10 [2, 1, 4, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19031 ⟨trivial, a19030, trivial⟩

theorem a19032 : GoodAt (mkPar 10 4) tab10 [1, 4, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block0475.g19032 ⟨trivial, a19031, trivial, trivial, trivial⟩

theorem a19033 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19033 ⟨trivial, trivial, trivial, trivial⟩

theorem a19034 : GoodAt (mkPar 10 4) tab10 [3, 4, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19034 ⟨trivial, a19033, trivial⟩

theorem a19035 : GoodAt (mkPar 10 4) tab10 [4, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block0475.g19035 ⟨trivial, a19034, trivial, a19032, trivial, trivial⟩

theorem a19036 : GoodAt (mkPar 10 4) tab10 [0, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0475.g19036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a19037 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19037 ⟨trivial, trivial, trivial, trivial⟩

theorem a19038 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0475.g19038 ⟨trivial, trivial, trivial, trivial⟩

theorem a19039 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 5, 7, 3, 0, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0475.g19039 ⟨trivial, a19038, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
