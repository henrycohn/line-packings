module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0472
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0473
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0474
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0475
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0117

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a18880 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0472.g18880 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18881 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0472.g18881 ⟨a18880, trivial, trivial, trivial, trivial⟩

theorem a18882 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0472.g18882 ⟨a18881, a18879, trivial⟩

theorem a18883 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0472.g18883 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18884 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0472.g18884 ⟨a18883, trivial, trivial⟩

theorem a18885 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18885 ⟨trivial, a18884, trivial⟩

theorem a18886 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18886 ⟨trivial, a18885, trivial⟩

theorem a18887 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0472.g18887 ⟨trivial, trivial, a18886, trivial⟩

theorem a18888 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0472.g18888 ⟨trivial, trivial, trivial⟩

theorem a18889 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18889 ⟨trivial, a18888, trivial⟩

theorem a18890 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18890 ⟨trivial, a18889, trivial⟩

theorem a18891 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0472.g18891 ⟨trivial, trivial, trivial, trivial⟩

theorem a18892 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18892 ⟨trivial, a18891, trivial⟩

theorem a18893 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0472.g18893 ⟨trivial, a18892, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18894 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0472.g18894 ⟨a18893, a18890, trivial, trivial, a18887, trivial⟩

theorem a18895 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0472.g18895 ⟨a18894, a18882, trivial⟩

theorem a18896 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18896 ⟨trivial, a18895, trivial⟩

theorem a18897 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0472.g18897 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18898 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0472.g18898 ⟨a18897, trivial⟩

theorem a18899 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0472.g18899 ⟨trivial, a18898, trivial, trivial, trivial, trivial⟩

theorem a18900 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0472.g18900 ⟨a18899, trivial, trivial⟩

theorem a18901 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18901 ⟨trivial, a18900, trivial⟩

theorem a18902 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18902 ⟨trivial, a18901, trivial⟩

theorem a18903 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18903 ⟨trivial, a18902, trivial⟩

theorem a18904 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0472.g18904 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18905 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0472.g18905 ⟨a18904, trivial, trivial⟩

theorem a18906 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18906 ⟨trivial, a18905, trivial⟩

theorem a18907 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18907 ⟨trivial, a18906, trivial⟩

theorem a18908 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18908 ⟨trivial, a18907, trivial⟩

theorem a18909 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18909 ⟨trivial, a18908, trivial⟩

theorem a18910 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0472.g18910 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18911 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0472.g18911 ⟨a18910, a18909, a18903, trivial⟩

theorem a18912 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0472.g18912 ⟨trivial, trivial, trivial, trivial⟩

theorem a18913 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0472.g18913 ⟨trivial, trivial, trivial, trivial⟩

theorem a18914 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18914 ⟨trivial, a18913, trivial⟩

theorem a18915 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0472.g18915 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18916 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0472.g18916 ⟨a18915, a18914, a18912, trivial⟩

theorem a18917 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0472.g18917 ⟨a18916, trivial⟩

theorem a18918 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0472.g18918 ⟨trivial, a18917, trivial, trivial⟩

theorem a18919 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0472.g18919 ⟨trivial, a18918, trivial⟩

theorem a18920 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0473.g18920 ⟨trivial, trivial, trivial⟩

theorem a18921 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18921 ⟨trivial, a18920, trivial⟩

theorem a18922 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0473.g18922 ⟨trivial, a18921, trivial, trivial⟩

theorem a18923 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0473.g18923 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18924 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0473.g18924 ⟨a18923, trivial, trivial, trivial⟩

theorem a18925 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18925 ⟨trivial, a18924, trivial⟩

theorem a18926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0473.g18926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18927 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0473.g18927 ⟨a18926, a18925, trivial⟩

theorem a18928 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0473.g18928 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18929 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0473.g18929 ⟨a18928, a18927, trivial⟩

theorem a18930 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0473.g18930 ⟨trivial, trivial, trivial, trivial⟩

theorem a18931 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18931 ⟨trivial, a18930, trivial⟩

theorem a18932 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18932 ⟨trivial, a18931, trivial⟩

theorem a18933 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0473.g18933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0473.g18934 ⟨a18933, a18932, trivial⟩

theorem a18935 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18935 ⟨trivial, a18934, trivial⟩

theorem a18936 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0473.g18936 ⟨trivial, trivial, trivial, trivial⟩

theorem a18937 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0473.g18937 ⟨trivial, trivial, trivial, trivial⟩

theorem a18938 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18938 ⟨trivial, a18937, trivial⟩

theorem a18939 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0473.g18939 ⟨trivial, a18938, trivial, trivial, trivial, a18936, trivial⟩

theorem a18940 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0473.g18940 ⟨a18939, a18935, a18929, trivial⟩

theorem a18941 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18941 ⟨trivial, a18940, trivial⟩

theorem a18942 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0473.g18942 ⟨trivial, trivial, trivial, trivial⟩

theorem a18943 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18943 ⟨trivial, a18942, trivial⟩

theorem a18944 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0473.g18944 ⟨trivial, a18943, trivial, trivial, trivial⟩

theorem a18945 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0473.g18945 ⟨trivial, trivial, trivial, trivial⟩

theorem a18946 : GoodAt (mkPar 12 5) tab12 [1, 4, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0473.g18946 ⟨a18945, trivial⟩

theorem a18947 : GoodAt (mkPar 12 5) tab12 [4, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0473.g18947 ⟨trivial, a18946, trivial, trivial⟩

theorem a18948 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0473.g18948 ⟨trivial, trivial, trivial, trivial⟩

theorem a18949 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0473.g18949 ⟨trivial, trivial, trivial, trivial⟩

theorem a18950 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18950 ⟨trivial, a18949, trivial⟩

theorem a18951 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0473.g18951 ⟨trivial, a18950, trivial, a18948, trivial⟩

theorem a18952 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0473.g18952 ⟨trivial, a18951, trivial⟩

theorem a18953 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0473.g18953 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18954 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0473.g18954 ⟨a18953, a18952, trivial, a18947, trivial, trivial, trivial, a18944, trivial⟩

theorem a18955 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0473.g18955 ⟨a18954, a18941, trivial, a18922, a18919, trivial, trivial, a18911, trivial⟩

theorem a18956 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0473.g18956 ⟨a18955, a18896, trivial, trivial, a18862, trivial⟩

theorem a18957 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0473.g18957 ⟨a18956, trivial, trivial⟩

theorem a18958 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0473.g18958 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18959 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0473.g18959 ⟨a18958, trivial, trivial, trivial⟩

theorem a18960 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0474.g18960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18961 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0474.g18961 ⟨a18960, trivial, trivial, trivial⟩

theorem a18962 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0474.g18962 ⟨a18961, trivial, trivial⟩

theorem a18963 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18963 ⟨trivial, a18962, trivial⟩

theorem a18964 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0474.g18964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18965 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0474.g18965 ⟨a18964, trivial, trivial, trivial, trivial, trivial⟩

theorem a18966 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0474.g18966 ⟨a18965, a18963, trivial⟩

theorem a18967 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18967 ⟨trivial, a18966, trivial⟩

theorem a18968 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0474.g18968 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18969 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0474.g18969 ⟨trivial, trivial, trivial, trivial⟩

theorem a18970 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18970 ⟨trivial, a18969, trivial⟩

theorem a18971 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0474.g18971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18972 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0474.g18972 ⟨a18971, a18970, trivial, trivial, trivial, trivial, trivial, trivial, a18968, trivial⟩

theorem a18973 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0474.g18973 ⟨a18972, a18967, trivial, trivial, a18959, trivial⟩

theorem a18974 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0474.g18974 ⟨a18973, trivial, trivial⟩

theorem a18975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0474.g18975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18976 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0474.g18976 ⟨a18975, trivial, trivial⟩

theorem a18977 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18977 ⟨trivial, a18976, trivial⟩

theorem a18978 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0474.g18978 ⟨a18977, a18974, trivial⟩

theorem a18979 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0474.g18979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18980 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0474.g18980 ⟨a18979, trivial⟩

theorem a18981 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0474.g18981 ⟨a18980, trivial, trivial, trivial⟩

theorem a18982 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0474.g18982 ⟨a18981, trivial, trivial⟩

theorem a18983 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18983 ⟨trivial, a18982, trivial⟩

theorem a18984 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18984 ⟨trivial, a18983, trivial⟩

theorem a18985 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18985 ⟨trivial, a18984, trivial⟩

theorem a18986 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0474.g18986 ⟨trivial, trivial, trivial⟩

theorem a18987 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18987 ⟨trivial, a18986, trivial⟩

theorem a18988 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0474.g18988 ⟨trivial, trivial, a18987, trivial⟩

theorem a18989 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0474.g18989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18990 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0474.g18990 ⟨a18989, trivial, trivial, trivial, a18988, trivial⟩

theorem a18991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0474.g18991 ⟨a18990, a18985, trivial⟩

theorem a18992 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18992 ⟨trivial, a18991, trivial⟩

theorem a18993 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0474.g18993 ⟨trivial, trivial, trivial, trivial⟩

theorem a18994 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0474.g18994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0474.g18995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0474.g18996 ⟨a18995, trivial, trivial⟩

theorem a18997 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18997 ⟨trivial, a18996, trivial⟩

theorem a18998 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18998 ⟨trivial, a18997, trivial⟩

theorem a18999 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0474.g18999 ⟨trivial, a18998, trivial⟩

theorem a19000 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0475.g19000 ⟨trivial, trivial, a18999, trivial⟩

theorem a19001 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19001 ⟨trivial, a19000, trivial⟩

theorem a19002 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 11 2047 Block0475.g19002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19003 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0475.g19003 ⟨a19002, a19001, trivial, a18994, trivial, trivial, a18993, trivial⟩

theorem a19004 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0475.g19004 ⟨a19003, a18992, trivial, trivial⟩

theorem a19005 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0475.g19005 ⟨trivial, trivial, trivial⟩

theorem a19006 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19006 ⟨trivial, a19005, trivial⟩

theorem a19007 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19007 ⟨trivial, a19006, trivial⟩

theorem a19008 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0475.g19008 ⟨trivial, trivial, trivial⟩

theorem a19009 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0475.g19009 ⟨trivial, trivial, a19008, trivial⟩

theorem a19010 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0475.g19010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19011 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0475.g19011 ⟨a19010, trivial, trivial, trivial, a19009, trivial⟩

theorem a19012 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0475.g19012 ⟨a19011, a19007, trivial⟩

theorem a19013 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19013 ⟨trivial, a19012, trivial⟩

theorem a19014 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0475.g19014 ⟨trivial, trivial, trivial⟩

theorem a19015 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19015 ⟨trivial, a19014, trivial⟩

theorem a19016 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0475.g19016 ⟨trivial, trivial, a19015, trivial⟩

theorem a19017 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19017 ⟨trivial, a19016, trivial⟩

theorem a19018 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0475.g19018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19019 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0475.g19019 ⟨a19018, a19017, trivial, trivial, trivial, trivial, trivial⟩

theorem a19020 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0475.g19020 ⟨a19019, a19013, trivial, trivial⟩

theorem a19021 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19021 ⟨trivial, a19020, trivial⟩

theorem a19022 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0475.g19022 ⟨trivial, trivial, trivial, trivial⟩

theorem a19023 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19023 ⟨trivial, a19022, trivial⟩

theorem a19024 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0475.g19024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19025 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0475.g19025 ⟨a19024, a19023, trivial, trivial, trivial⟩

theorem a19026 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0475.g19026 ⟨trivial, trivial, trivial, trivial⟩

theorem a19027 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19027 ⟨trivial, a19026, trivial⟩

theorem a19028 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0475.g19028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19029 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0475.g19029 ⟨a19028, a19027, trivial, trivial, trivial⟩

theorem a19030 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19030 ⟨trivial, a19029, trivial⟩

theorem a19031 : GoodAt (mkPar 12 5) tab12 [4, 7, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0475.g19031 ⟨trivial, trivial, trivial⟩

theorem a19032 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0475.g19032 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a19033 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0475.g19033 ⟨trivial, a19032, trivial⟩

theorem a19034 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 367 Block0475.g19034 ⟨trivial, a19033, trivial, trivial, a19031, trivial, trivial, trivial, trivial, trivial⟩

theorem a19035 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0475.g19035 ⟨a19034, a19030, trivial, trivial, trivial, trivial, trivial, a19025, trivial⟩

theorem a19036 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0475.g19036 ⟨a19035, a19021, trivial, trivial, trivial, a19004, trivial⟩

theorem a19037 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0475.g19037 ⟨a19036, a18978, a18957, trivial⟩

theorem a19038 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0475.g19038 ⟨trivial, trivial, trivial, trivial⟩

theorem a19039 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0475.g19039 ⟨a19038, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
