module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2448
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2449
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2450
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2451
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0611

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a97920 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2448.g97920 ⟨trivial, trivial, trivial⟩

theorem a97921 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2448.g97921 ⟨trivial, trivial, a97920, trivial⟩

theorem a97922 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2448.g97922 ⟨trivial, trivial, trivial⟩

theorem a97923 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2448.g97923 ⟨trivial, trivial, trivial, trivial⟩

theorem a97924 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97924 ⟨trivial, a97923, trivial⟩

theorem a97925 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97925 ⟨trivial, a97924, trivial⟩

theorem a97926 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2448.g97926 ⟨trivial, a97925, a97922, trivial⟩

theorem a97927 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2448.g97927 ⟨trivial, trivial, trivial, trivial⟩

theorem a97928 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97928 ⟨trivial, a97927, trivial⟩

theorem a97929 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2448.g97929 ⟨trivial, trivial, trivial, trivial⟩

theorem a97930 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2448.g97930 ⟨trivial, trivial, a97929, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97931 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2448.g97931 ⟨a97930, a97928, a97926, trivial, trivial, a97921, trivial⟩

theorem a97932 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2448.g97932 ⟨a97931, a97919, a97915, trivial⟩

theorem a97933 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97933 ⟨trivial, a97932, trivial⟩

theorem a97934 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2448.g97934 ⟨trivial, trivial, trivial⟩

theorem a97935 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2448.g97935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97936 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2448.g97936 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97937 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2448.g97937 ⟨a97936, trivial, trivial⟩

theorem a97938 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97938 ⟨trivial, a97937, trivial⟩

theorem a97939 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97939 ⟨trivial, a97938, trivial⟩

theorem a97940 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2448.g97940 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97941 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2448.g97941 ⟨a97940, a97939, a97935, a97934, trivial⟩

theorem a97942 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2448.g97942 ⟨trivial, trivial, trivial, trivial⟩

theorem a97943 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2448.g97943 ⟨trivial, trivial, trivial⟩

theorem a97944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2448.g97944 ⟨trivial, trivial, trivial⟩

theorem a97945 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97945 ⟨trivial, a97944, trivial⟩

theorem a97946 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2448.g97946 ⟨trivial, a97945, a97943, trivial⟩

theorem a97947 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2448.g97947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97948 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2448.g97948 ⟨a97947, trivial, trivial⟩

theorem a97949 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2448.g97949 ⟨trivial, trivial, a97948, trivial⟩

theorem a97950 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97950 ⟨trivial, a97949, trivial⟩

theorem a97951 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2448.g97951 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97952 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97952 ⟨trivial, a97951, trivial⟩

theorem a97953 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2448.g97953 ⟨trivial, a97952, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97954 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2448.g97954 ⟨a97953, a97950, trivial, a97946, trivial⟩

theorem a97955 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97955 ⟨trivial, a97954, trivial⟩

theorem a97956 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2448.g97956 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97957 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2448.g97957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97958 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2448.g97958 ⟨trivial, a97957, trivial⟩

theorem a97959 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2448.g97959 ⟨trivial, a97958, trivial, trivial, trivial, trivial, trivial, trivial, a97956, trivial⟩

theorem a97960 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2449.g97960 ⟨a97959, a97955, a97942, trivial, trivial, trivial, a97941, trivial⟩

theorem a97961 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2449.g97961 ⟨a97960, a97933, a97900, a97898, trivial⟩

theorem a97962 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2449.g97962 ⟨trivial, trivial, trivial, trivial⟩

theorem a97963 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2449.g97963 ⟨trivial, trivial, trivial, trivial⟩

theorem a97964 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97964 ⟨trivial, a97963, trivial⟩

theorem a97965 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2449.g97965 ⟨trivial, a97964, trivial, a97962, trivial⟩

theorem a97966 : GoodAt (mkPar 12 5) tab12 [1, 1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2449.g97966 ⟨a97965, trivial⟩

theorem a97967 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2449.g97967 ⟨a97966, a97961, trivial⟩

theorem a97968 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2449.g97968 ⟨a97967, a97848, trivial⟩

theorem a97969 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2449.g97969 ⟨trivial, trivial, trivial, trivial⟩

theorem a97970 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97970 ⟨trivial, a97969, trivial⟩

theorem a97971 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2449.g97971 ⟨a97970, trivial⟩

theorem a97972 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2449.g97972 ⟨trivial, trivial, trivial⟩

theorem a97973 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97973 ⟨trivial, a97972, trivial⟩

theorem a97974 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2449.g97974 ⟨trivial, a97973, trivial, trivial, trivial, trivial, trivial⟩

theorem a97975 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97975 ⟨trivial, a97974, trivial⟩

theorem a97976 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2449.g97976 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97977 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2449.g97977 ⟨a97976, a97975, trivial, trivial, trivial⟩

theorem a97978 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97978 ⟨trivial, a97977, trivial⟩

theorem a97979 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2449.g97979 ⟨a97978, trivial⟩

theorem a97980 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2449.g97980 ⟨trivial, a97979, a97971, trivial, trivial⟩

theorem a97981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2449.g97981 ⟨a97980, trivial, trivial⟩

theorem a97982 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2449.g97982 ⟨a97981, trivial⟩

theorem a97983 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2449.g97983 ⟨trivial, trivial, trivial, trivial⟩

theorem a97984 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97984 ⟨trivial, a97983, trivial⟩

theorem a97985 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97985 ⟨trivial, a97984, trivial⟩

theorem a97986 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97986 ⟨trivial, a97985, trivial⟩

theorem a97987 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2449.g97987 ⟨a97986, trivial⟩

theorem a97988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2449.g97988 ⟨trivial, trivial, trivial⟩

theorem a97989 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2449.g97989 ⟨trivial, a97988, trivial, trivial⟩

theorem a97990 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97990 ⟨trivial, a97989, trivial⟩

theorem a97991 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97991 ⟨trivial, a97990, trivial⟩

theorem a97992 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2449.g97992 ⟨trivial, trivial, trivial, trivial⟩

theorem a97993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97993 ⟨trivial, a97992, trivial⟩

theorem a97994 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97994 ⟨trivial, a97993, trivial⟩

theorem a97995 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2449.g97995 ⟨trivial, a97994, trivial⟩

theorem a97996 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2449.g97996 ⟨trivial, a97995, a97991, trivial⟩

theorem a97997 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2449.g97997 ⟨a97996, a97987, trivial⟩

theorem a97998 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2449.g97998 ⟨trivial, trivial, trivial⟩

theorem a97999 : GoodAt (mkPar 12 5) tab12 [1, 1, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2449.g97999 ⟨trivial, trivial, a97998, trivial⟩

theorem a98000 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2450.g98000 ⟨trivial, trivial, trivial⟩

theorem a98001 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2450.g98001 ⟨trivial, a98000, trivial⟩

theorem a98002 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2450.g98002 ⟨trivial, a98001, a97999, trivial, trivial⟩

theorem a98003 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2450.g98003 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98004 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2450.g98004 ⟨a98003, trivial, trivial⟩

theorem a98005 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2450.g98005 ⟨trivial, a98004, trivial⟩

theorem a98006 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2450.g98006 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98007 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2450.g98007 ⟨a98006, a98005, trivial⟩

theorem a98008 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2450.g98008 ⟨trivial, trivial, trivial, trivial⟩

theorem a98009 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2450.g98009 ⟨a98008, trivial⟩

theorem a98010 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2450.g98010 ⟨a98009, trivial⟩

theorem a98011 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2450.g98011 ⟨trivial, trivial, trivial, trivial⟩

theorem a98012 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2450.g98012 ⟨trivial, trivial, trivial, trivial⟩

theorem a98013 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2450.g98013 ⟨a98012, trivial⟩

theorem a98014 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2450.g98014 ⟨trivial, a98013, a98011, trivial⟩

theorem a98015 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2450.g98015 ⟨a98014, a98010, a98007, trivial⟩

theorem a98016 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2450.g98016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98017 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2450.g98017 ⟨a98016, trivial, trivial, trivial, trivial⟩

theorem a98018 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2450.g98018 ⟨trivial, a98017, trivial⟩

theorem a98019 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2450.g98019 ⟨trivial, a98018, trivial, trivial, trivial⟩

theorem a98020 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2450.g98020 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2450.g98021 ⟨a98020, trivial, a98019, trivial⟩

theorem a98022 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2450.g98022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98023 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2450.g98023 ⟨trivial, trivial, trivial, a98022, trivial⟩

theorem a98024 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2450.g98024 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98025 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2450.g98025 ⟨trivial, a98024, trivial⟩

theorem a98026 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2450.g98026 ⟨trivial, a98025, trivial, trivial, trivial⟩

theorem a98027 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2450.g98027 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98028 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2450.g98028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98029 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 11 Block2450.g98029 ⟨a98028, trivial, a98027, trivial, trivial, trivial⟩

theorem a98030 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2450.g98030 ⟨trivial, a98029, trivial⟩

theorem a98031 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2450.g98031 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98032 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2450.g98032 ⟨a98031, trivial⟩

theorem a98033 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 63 Block2450.g98033 ⟨a98032, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98034 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 3 Block2450.g98034 ⟨a98033, a98030, a98026, a98023, trivial, trivial, trivial⟩

theorem a98035 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2450.g98035 ⟨a98034, a98021, trivial, trivial⟩

theorem a98036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2450.g98036 ⟨trivial, trivial, trivial, trivial⟩

theorem a98037 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2450.g98037 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98038 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2450.g98038 ⟨trivial, trivial, a98037, trivial⟩

theorem a98039 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2450.g98039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98040 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2451.g98040 ⟨a98039, a98038, trivial, trivial, a98036, trivial⟩

theorem a98041 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2451.g98041 ⟨a98040, a98035, trivial⟩

theorem a98042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2451.g98042 ⟨trivial, trivial, trivial, trivial⟩

theorem a98043 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2451.g98043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98044 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2451.g98044 ⟨a98043, a98042, trivial, trivial⟩

theorem a98045 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2451.g98045 ⟨trivial, trivial, a98044, trivial⟩

theorem a98046 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2451.g98046 ⟨trivial, trivial, trivial⟩

theorem a98047 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2451.g98047 ⟨trivial, a98046, trivial⟩

theorem a98048 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2451.g98048 ⟨trivial, a98047, trivial, trivial, trivial⟩

theorem a98049 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2451.g98049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98050 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 0, 0, 4, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2451.g98050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98051 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 11 Block2451.g98051 ⟨a98050, trivial, a98049, trivial, trivial, trivial⟩

theorem a98052 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2451.g98052 ⟨trivial, a98051, trivial⟩

theorem a98053 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2451.g98053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98054 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2451.g98054 ⟨a98053, a98052, trivial, trivial, trivial⟩

theorem a98055 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2451.g98055 ⟨trivial, a98054, trivial⟩

theorem a98056 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2451.g98056 ⟨trivial, a98055, trivial⟩

theorem a98057 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2451.g98057 ⟨trivial, trivial, trivial, trivial⟩

theorem a98058 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2451.g98058 ⟨trivial, trivial, trivial⟩

theorem a98059 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2451.g98059 ⟨a98058, trivial⟩

theorem a98060 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 126 Block2451.g98060 ⟨a98059, trivial, trivial, trivial, trivial, trivial, trivial, a98057, trivial⟩

theorem a98061 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2451.g98061 ⟨a98060, a98056, a98048, trivial, trivial, a98045, trivial⟩

theorem a98062 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2451.g98062 ⟨a98061, a98041, trivial⟩

theorem a98063 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2451.g98063 ⟨trivial, trivial, trivial⟩

theorem a98064 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2451.g98064 ⟨trivial, a98063, trivial⟩

theorem a98065 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2451.g98065 ⟨a98064, a98062, trivial⟩

theorem a98066 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2451.g98066 ⟨trivial, trivial, trivial, trivial⟩

theorem a98067 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2451.g98067 ⟨trivial, a98066, trivial, trivial⟩

theorem a98068 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2451.g98068 ⟨trivial, a98067, trivial⟩

theorem a98069 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2451.g98069 ⟨trivial, a98068, trivial⟩

theorem a98070 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2451.g98070 ⟨trivial, trivial, trivial, trivial⟩

theorem a98071 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2451.g98071 ⟨trivial, a98070, trivial⟩

theorem a98072 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2451.g98072 ⟨trivial, a98071, trivial, trivial⟩

theorem a98073 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2451.g98073 ⟨a98072, trivial⟩

theorem a98074 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2451.g98074 ⟨trivial, trivial, trivial⟩

theorem a98075 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2451.g98075 ⟨trivial, a98074, trivial, trivial⟩

theorem a98076 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2451.g98076 ⟨a98075, trivial⟩

theorem a98077 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2451.g98077 ⟨trivial, a98076, a98073, trivial, trivial⟩

theorem a98078 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2451.g98078 ⟨trivial, trivial, trivial, trivial⟩

theorem a98079 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 2, 0, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2451.g98079 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
