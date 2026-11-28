module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2472
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2473
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2474
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2475
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0617

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a98880 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2472.g98880 ⟨a98879, trivial⟩

theorem a98881 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98881 ⟨trivial, a98880, trivial⟩

theorem a98882 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2472.g98882 ⟨trivial, a98881, trivial, trivial⟩

theorem a98883 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2472.g98883 ⟨a98882, trivial, trivial⟩

theorem a98884 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98884 ⟨trivial, a98883, trivial⟩

theorem a98885 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2472.g98885 ⟨trivial, trivial, trivial, trivial⟩

theorem a98886 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98886 ⟨trivial, a98885, trivial⟩

theorem a98887 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2472.g98887 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98888 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98888 ⟨trivial, a98887, trivial⟩

theorem a98889 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98889 ⟨trivial, a98888, trivial⟩

theorem a98890 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98890 ⟨trivial, a98889, trivial⟩

theorem a98891 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2472.g98891 ⟨trivial, trivial, trivial, trivial⟩

theorem a98892 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98892 ⟨trivial, a98891, trivial⟩

theorem a98893 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98893 ⟨trivial, a98892, trivial⟩

theorem a98894 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 111 Block2472.g98894 ⟨trivial, trivial, a98893, trivial, trivial, trivial, trivial, trivial⟩

theorem a98895 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2472.g98895 ⟨a98894, a98890, trivial, trivial, a98886, trivial⟩

theorem a98896 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2472.g98896 ⟨a98895, a98884, trivial⟩

theorem a98897 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2472.g98897 ⟨trivial, trivial, trivial, trivial⟩

theorem a98898 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2472.g98898 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98899 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2472.g98899 ⟨a98898, trivial, trivial, trivial, a98897, trivial⟩

theorem a98900 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2472.g98900 ⟨a98899, a98896, trivial⟩

theorem a98901 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2472.g98901 ⟨trivial, trivial, trivial⟩

theorem a98902 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2472.g98902 ⟨a98901, trivial⟩

theorem a98903 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98903 ⟨trivial, a98902, trivial⟩

theorem a98904 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2472.g98904 ⟨trivial, a98903, trivial, trivial⟩

theorem a98905 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2472.g98905 ⟨a98904, trivial, trivial⟩

theorem a98906 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2472.g98906 ⟨trivial, trivial, trivial⟩

theorem a98907 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98907 ⟨trivial, a98906, trivial⟩

theorem a98908 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2472.g98908 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98909 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2472.g98909 ⟨a98908, a98907, trivial, trivial, trivial⟩

theorem a98910 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98910 ⟨trivial, a98909, trivial⟩

theorem a98911 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2472.g98911 ⟨trivial, a98910, trivial⟩

theorem a98912 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2472.g98912 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98913 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2472.g98913 ⟨a98912, a98911, trivial, trivial, trivial⟩

theorem a98914 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2472.g98914 ⟨a98913, a98905, trivial⟩

theorem a98915 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2472.g98915 ⟨trivial, trivial, trivial, trivial⟩

theorem a98916 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2472.g98916 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98917 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2472.g98917 ⟨a98916, a98915, trivial⟩

theorem a98918 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2472.g98918 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98919 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2472.g98919 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2473.g98920 ⟨a98919, trivial, trivial, trivial, trivial⟩

theorem a98921 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98921 ⟨trivial, a98920, trivial⟩

theorem a98922 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2473.g98922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98923 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2473.g98923 ⟨a98922, a98921, a98918, trivial⟩

theorem a98924 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98924 ⟨trivial, a98923, trivial⟩

theorem a98925 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98925 ⟨trivial, a98924, trivial⟩

theorem a98926 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2473.g98926 ⟨trivial, trivial, trivial, trivial⟩

theorem a98927 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2473.g98927 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98928 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98928 ⟨trivial, a98927, trivial⟩

theorem a98929 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98929 ⟨trivial, a98928, trivial⟩

theorem a98930 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2473.g98930 ⟨trivial, trivial, trivial, trivial⟩

theorem a98931 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98931 ⟨trivial, a98930, trivial⟩

theorem a98932 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2473.g98932 ⟨trivial, a98931, a98929, trivial, trivial, trivial, a98926, trivial⟩

theorem a98933 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2473.g98933 ⟨a98932, a98925, trivial, trivial, a98917, trivial⟩

theorem a98934 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2473.g98934 ⟨a98933, a98914, trivial⟩

theorem a98935 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2473.g98935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98936 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2473.g98936 ⟨a98935, trivial, trivial⟩

theorem a98937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2473.g98937 ⟨trivial, trivial, trivial⟩

theorem a98938 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98938 ⟨trivial, a98937, trivial⟩

theorem a98939 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2473.g98939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2473.g98940 ⟨a98939, a98938, a98936, trivial⟩

theorem a98941 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2473.g98941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98942 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2473.g98942 ⟨a98941, trivial, trivial⟩

theorem a98943 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98943 ⟨trivial, a98942, trivial⟩

theorem a98944 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2473.g98944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98945 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2473.g98945 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98946 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98946 ⟨trivial, a98945, trivial⟩

theorem a98947 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98947 ⟨trivial, a98946, trivial⟩

theorem a98948 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2473.g98948 ⟨trivial, trivial, trivial, trivial⟩

theorem a98949 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98949 ⟨trivial, a98948, trivial⟩

theorem a98950 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 78 Block2473.g98950 ⟨trivial, a98949, a98947, trivial, trivial, trivial, a98944, trivial⟩

theorem a98951 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2473.g98951 ⟨a98950, a98943, trivial, trivial, a98940, trivial⟩

theorem a98952 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2473.g98952 ⟨a98951, a98934, trivial⟩

theorem a98953 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2473.g98953 ⟨trivial, trivial, trivial⟩

theorem a98954 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98954 ⟨trivial, a98953, trivial⟩

theorem a98955 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98955 ⟨trivial, a98954, trivial⟩

theorem a98956 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2473.g98956 ⟨a98955, a98952, trivial⟩

theorem a98957 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2473.g98957 ⟨trivial, trivial, trivial⟩

theorem a98958 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2473.g98958 ⟨trivial, a98957, trivial⟩

theorem a98959 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2473.g98959 ⟨trivial, trivial, trivial⟩

theorem a98960 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98960 ⟨trivial, a98959, trivial⟩

theorem a98961 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98961 ⟨trivial, a98960, trivial⟩

theorem a98962 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2474.g98962 ⟨trivial, a98961, a98958, trivial⟩

theorem a98963 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2474.g98963 ⟨a98962, a98956, a98900, trivial⟩

theorem a98964 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2474.g98964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98965 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2474.g98965 ⟨trivial, trivial, a98964, trivial⟩

theorem a98966 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2474.g98966 ⟨trivial, trivial, trivial, trivial⟩

theorem a98967 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2474.g98967 ⟨a98966, trivial⟩

theorem a98968 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2474.g98968 ⟨trivial, a98967, trivial, trivial⟩

theorem a98969 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98969 ⟨trivial, a98968, trivial⟩

theorem a98970 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2474.g98970 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98971 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2474.g98971 ⟨a98970, a98969, a98965, trivial⟩

theorem a98972 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2474.g98972 ⟨trivial, trivial, trivial⟩

theorem a98973 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2474.g98973 ⟨trivial, a98972, trivial, trivial, trivial⟩

theorem a98974 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2474.g98974 ⟨a98973, a98971, trivial⟩

theorem a98975 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2474.g98975 ⟨trivial, trivial, trivial⟩

theorem a98976 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 1, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2474.g98976 ⟨trivial, trivial, trivial, trivial⟩

theorem a98977 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 1, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98977 ⟨trivial, a98976, trivial⟩

theorem a98978 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2474.g98978 ⟨trivial, a98977, trivial, trivial, trivial, trivial⟩

theorem a98979 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2474.g98979 ⟨trivial, trivial, a98978, trivial⟩

theorem a98980 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2474.g98980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98981 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2474.g98981 ⟨a98980, a98979, trivial, trivial, a98975, trivial⟩

theorem a98982 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2474.g98982 ⟨a98981, a98974, trivial⟩

theorem a98983 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2474.g98983 ⟨trivial, trivial, trivial⟩

theorem a98984 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2474.g98984 ⟨trivial, a98983, trivial, trivial, trivial⟩

theorem a98985 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98985 ⟨trivial, a98984, trivial⟩

theorem a98986 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2474.g98986 ⟨trivial, trivial, a98985, trivial⟩

theorem a98987 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2474.g98987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98988 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98988 ⟨trivial, a98987, trivial⟩

theorem a98989 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98989 ⟨trivial, a98988, trivial⟩

theorem a98990 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98990 ⟨trivial, a98989, trivial⟩

theorem a98991 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2474.g98991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98992 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2474.g98992 ⟨a98991, a98990, trivial, trivial, trivial, a98986, trivial⟩

theorem a98993 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2474.g98993 ⟨a98992, a98982, trivial⟩

theorem a98994 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2474.g98994 ⟨trivial, trivial, trivial⟩

theorem a98995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2474.g98995 ⟨trivial, a98994, trivial⟩

theorem a98996 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2474.g98996 ⟨trivial, a98995, trivial, trivial⟩

theorem a98997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2474.g98997 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98998 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2474.g98998 ⟨a98997, a98996, trivial⟩

theorem a98999 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2474.g98999 ⟨trivial, trivial, a98998, trivial⟩

theorem a99000 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2475.g99000 ⟨trivial, trivial, trivial⟩

theorem a99001 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99001 ⟨trivial, a99000, trivial⟩

theorem a99002 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2475.g99002 ⟨trivial, a99001, a98999, trivial, trivial⟩

theorem a99003 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2475.g99003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99004 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2475.g99004 ⟨a99003, trivial, trivial⟩

theorem a99005 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2475.g99005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99006 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2475.g99006 ⟨a99005, trivial, trivial⟩

theorem a99007 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99007 ⟨trivial, a99006, trivial⟩

theorem a99008 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2475.g99008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99009 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2475.g99009 ⟨a99008, a99007, a99004, trivial⟩

theorem a99010 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2475.g99010 ⟨trivial, trivial, trivial, trivial⟩

theorem a99011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2475.g99011 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99012 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2475.g99012 ⟨a99011, a99010, trivial⟩

theorem a99013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2475.g99013 ⟨trivial, trivial, trivial⟩

theorem a99014 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2475.g99014 ⟨trivial, trivial, trivial, trivial⟩

theorem a99015 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99015 ⟨trivial, a99014, trivial⟩

theorem a99016 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2475.g99016 ⟨trivial, a99015, trivial, trivial, trivial, a99013, trivial⟩

theorem a99017 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2475.g99017 ⟨a99016, a99012, trivial⟩

theorem a99018 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2475.g99018 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99019 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2475.g99019 ⟨a99018, trivial, trivial, trivial, trivial⟩

theorem a99020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2475.g99020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99021 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2475.g99021 ⟨a99020, a99019, trivial⟩

theorem a99022 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2475.g99022 ⟨trivial, trivial, trivial, trivial⟩

theorem a99023 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2475.g99023 ⟨trivial, trivial, trivial⟩

theorem a99024 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99024 ⟨trivial, a99023, trivial⟩

theorem a99025 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2475.g99025 ⟨trivial, trivial, trivial, trivial⟩

theorem a99026 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99026 ⟨trivial, a99025, trivial⟩

theorem a99027 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2475.g99027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a99028 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2475.g99028 ⟨a99027, a99026, a99024, trivial, trivial, a99022, trivial⟩

theorem a99029 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2475.g99029 ⟨a99028, a99021, trivial⟩

theorem a99030 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99030 ⟨trivial, a99029, trivial⟩

theorem a99031 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2475.g99031 ⟨trivial, trivial, trivial, trivial⟩

theorem a99032 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2475.g99032 ⟨trivial, trivial, trivial, trivial⟩

theorem a99033 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2475.g99033 ⟨trivial, trivial, trivial, trivial⟩

theorem a99034 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99034 ⟨trivial, a99033, trivial⟩

theorem a99035 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2475.g99035 ⟨trivial, a99034, a99032, trivial⟩

theorem a99036 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99036 ⟨trivial, a99035, trivial⟩

theorem a99037 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2475.g99037 ⟨trivial, a99036, trivial, trivial, trivial, a99031, trivial⟩

theorem a99038 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2475.g99038 ⟨a99037, a99030, a99017, trivial⟩

theorem a99039 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 4, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2475.g99039 ⟨trivial, a99038, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
