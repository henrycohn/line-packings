module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2548
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2549
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2550
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2551
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0635
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0636

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a101920 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2548.g101920 ⟨trivial, trivial, trivial⟩

theorem a101921 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101921 ⟨trivial, a101920, trivial⟩

theorem a101922 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2548.g101922 ⟨trivial, a101921, trivial, trivial⟩

theorem a101923 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101923 ⟨trivial, a101922, trivial⟩

theorem a101924 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2548.g101924 ⟨trivial, trivial, a101923, trivial⟩

theorem a101925 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2548.g101925 ⟨trivial, trivial, trivial⟩

theorem a101926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101926 ⟨trivial, a101925, trivial⟩

theorem a101927 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2548.g101927 ⟨trivial, a101926, trivial, trivial⟩

theorem a101928 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101928 ⟨trivial, a101927, trivial⟩

theorem a101929 : GoodAt (mkPar 12 5) tab12 [2, 3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101929 ⟨trivial, a101928, trivial⟩

theorem a101930 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2548.g101930 ⟨trivial, a101929, a101924, trivial, trivial⟩

theorem a101931 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2548.g101931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101932 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2548.g101932 ⟨a101931, trivial, trivial⟩

theorem a101933 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2548.g101933 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2548.g101934 ⟨a101933, trivial, trivial⟩

theorem a101935 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101935 ⟨trivial, a101934, trivial⟩

theorem a101936 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2548.g101936 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101937 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2548.g101937 ⟨a101936, a101935, a101932, trivial⟩

theorem a101938 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2548.g101938 ⟨trivial, trivial, trivial, trivial⟩

theorem a101939 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101939 ⟨trivial, a101938, trivial⟩

theorem a101940 : GoodAt (mkPar 12 5) tab12 [1, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2548.g101940 ⟨a101939, trivial⟩

theorem a101941 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2548.g101941 ⟨trivial, trivial, trivial, trivial⟩

theorem a101942 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2548.g101942 ⟨trivial, trivial, trivial, trivial⟩

theorem a101943 : GoodAt (mkPar 12 5) tab12 [1, 2, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101943 ⟨trivial, a101942, trivial⟩

theorem a101944 : GoodAt (mkPar 12 5) tab12 [2, 4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2548.g101944 ⟨trivial, a101943, a101941, trivial⟩

theorem a101945 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2548.g101945 ⟨a101944, a101940, a101937, trivial⟩

theorem a101946 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2548.g101946 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101947 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101947 ⟨trivial, a101946, trivial⟩

theorem a101948 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2548.g101948 ⟨trivial, trivial, trivial, trivial⟩

theorem a101949 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101949 ⟨trivial, a101948, trivial⟩

theorem a101950 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2548.g101950 ⟨trivial, a101949, trivial, trivial, trivial⟩

theorem a101951 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2548.g101951 ⟨trivial, trivial, trivial, a101950, trivial⟩

theorem a101952 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2548.g101952 ⟨trivial, trivial, trivial⟩

theorem a101953 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2548.g101953 ⟨trivial, trivial, a101952, trivial⟩

theorem a101954 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2548.g101954 ⟨trivial, trivial, trivial⟩

theorem a101955 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2548.g101955 ⟨trivial, a101954, trivial⟩

theorem a101956 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2548.g101956 ⟨trivial, a101955, a101953, trivial, trivial⟩

theorem a101957 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2548.g101957 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101958 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2548.g101958 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101959 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2548.g101959 ⟨a101958, a101957, trivial⟩

theorem a101960 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101960 ⟨trivial, a101959, trivial⟩

theorem a101961 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2549.g101961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101962 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2549.g101962 ⟨a101961, a101960, a101956, a101951, trivial, trivial, a101947, trivial⟩

theorem a101963 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2549.g101963 ⟨a101962, trivial, trivial⟩

theorem a101964 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2549.g101964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2549.g101965 ⟨trivial, trivial, a101964, trivial⟩

theorem a101966 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2549.g101966 ⟨trivial, trivial, trivial, trivial⟩

theorem a101967 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101967 ⟨trivial, a101966, trivial⟩

theorem a101968 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2549.g101968 ⟨trivial, a101967, trivial, trivial⟩

theorem a101969 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2549.g101969 ⟨trivial, trivial, a101968, trivial⟩

theorem a101970 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2549.g101970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101971 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101971 ⟨trivial, a101970, trivial⟩

theorem a101972 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101972 ⟨trivial, a101971, trivial⟩

theorem a101973 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101973 ⟨trivial, a101972, trivial⟩

theorem a101974 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2549.g101974 ⟨trivial, trivial, trivial⟩

theorem a101975 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101975 ⟨trivial, a101974, trivial⟩

theorem a101976 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2549.g101976 ⟨trivial, a101975, a101973, trivial⟩

theorem a101977 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2549.g101977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101978 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2549.g101978 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101979 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2549.g101979 ⟨a101978, a101977, trivial⟩

theorem a101980 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101980 ⟨trivial, a101979, trivial⟩

theorem a101981 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2549.g101981 ⟨trivial, trivial, trivial, trivial⟩

theorem a101982 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 510 Block2549.g101982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a101981, trivial⟩

theorem a101983 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2549.g101983 ⟨a101982, a101980, a101976, a101969, trivial, trivial, a101965, trivial⟩

theorem a101984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2549.g101984 ⟨a101983, trivial, trivial⟩

theorem a101985 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101985 ⟨trivial, a101984, trivial⟩

theorem a101986 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2549.g101986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101987 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101987 ⟨trivial, a101986, trivial⟩

theorem a101988 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101988 ⟨trivial, a101987, trivial⟩

theorem a101989 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2549.g101989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101990 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2549.g101990 ⟨a101989, a101988, trivial, trivial⟩

theorem a101991 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2549.g101991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101992 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2549.g101992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a101993 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101993 ⟨trivial, a101992, trivial⟩

theorem a101994 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101994 ⟨trivial, a101993, trivial⟩

theorem a101995 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2549.g101995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101996 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2549.g101996 ⟨a101995, a101994, trivial, trivial⟩

theorem a101997 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2549.g101997 ⟨trivial, a101996, trivial⟩

theorem a101998 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2549.g101998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a101999 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2549.g101999 ⟨a101998, a101997, trivial, a101991, trivial, trivial, a101990, trivial⟩

theorem a102000 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2550.g102000 ⟨a101999, a101985, a101963, trivial⟩

theorem a102001 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102001 ⟨trivial, a102000, trivial⟩

theorem a102002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2550.g102002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102003 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2550.g102003 ⟨a102002, trivial, trivial⟩

theorem a102004 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2550.g102004 ⟨trivial, trivial, a102003, trivial⟩

theorem a102005 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2550.g102005 ⟨trivial, trivial, trivial, trivial⟩

theorem a102006 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2550.g102006 ⟨trivial, trivial, a102005, trivial⟩

theorem a102007 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2550.g102007 ⟨trivial, trivial, trivial, trivial⟩

theorem a102008 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102008 ⟨trivial, a102007, trivial⟩

theorem a102009 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2550.g102009 ⟨trivial, a102008, a102006, trivial, trivial⟩

theorem a102010 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2550.g102010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102011 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2550.g102011 ⟨trivial, trivial, a102010, trivial⟩

theorem a102012 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2550.g102012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102013 ⟨trivial, a102012, trivial⟩

theorem a102014 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102014 ⟨trivial, a102013, trivial⟩

theorem a102015 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2550.g102015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102016 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2550.g102016 ⟨a102015, a102014, trivial, trivial⟩

theorem a102017 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2550.g102017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a102018 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102018 ⟨trivial, a102017, trivial⟩

theorem a102019 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102019 ⟨trivial, a102018, trivial⟩

theorem a102020 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2550.g102020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102021 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2550.g102021 ⟨a102020, a102019, trivial, trivial⟩

theorem a102022 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102022 ⟨trivial, a102021, trivial⟩

theorem a102023 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2550.g102023 ⟨trivial, a102022, trivial, a102016, trivial⟩

theorem a102024 : GoodAt (mkPar 12 5) tab12 [6, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102024 ⟨trivial, a102023, trivial⟩

theorem a102025 : GoodAt (mkPar 12 5) tab12 [7, 6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2550.g102025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102026 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2550.g102026 ⟨a102025, a102024, a102011, a102009, trivial, trivial, trivial, a102004, trivial⟩

theorem a102027 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2550.g102027 ⟨a102026, a102001, a101945, a101930, trivial, trivial, a101919, trivial⟩

theorem a102028 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2550.g102028 ⟨a102027, a101890, a101642, a101616, trivial⟩

theorem a102029 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2550.g102029 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102030 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2550.g102030 ⟨a102029, trivial, trivial⟩

theorem a102031 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2550.g102031 ⟨trivial, trivial, trivial⟩

theorem a102032 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2550.g102032 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102033 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2550.g102033 ⟨a102032, a102031, trivial⟩

theorem a102034 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2550.g102034 ⟨trivial, trivial, a102033, trivial⟩

theorem a102035 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2550.g102035 ⟨trivial, trivial, trivial⟩

theorem a102036 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2550.g102036 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102037 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2550.g102037 ⟨a102036, a102035, trivial⟩

theorem a102038 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2550.g102038 ⟨trivial, a102037, trivial⟩

theorem a102039 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 8 Block2550.g102039 ⟨trivial, a102038, a102034, a102030, trivial⟩

theorem a102040 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2551.g102040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102041 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2551.g102041 ⟨a102040, trivial, trivial⟩

theorem a102042 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2551.g102042 ⟨trivial, a102041, trivial⟩

theorem a102043 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2551.g102043 ⟨trivial, a102042, trivial, trivial⟩

theorem a102044 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2551.g102044 ⟨trivial, trivial, trivial, trivial⟩

theorem a102045 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2551.g102045 ⟨a102044, trivial⟩

theorem a102046 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2551.g102046 ⟨trivial, a102045, trivial, trivial⟩

theorem a102047 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2551.g102047 ⟨trivial, trivial, a102046, trivial, trivial, trivial, trivial⟩

theorem a102048 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2551.g102048 ⟨a102047, a102043, trivial, trivial⟩

theorem a102049 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2551.g102049 ⟨a102048, trivial, trivial⟩

theorem a102050 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2551.g102050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102051 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2551.g102051 ⟨a102050, trivial, trivial, trivial, trivial, trivial⟩

theorem a102052 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2551.g102052 ⟨a102051, a102049, trivial⟩

theorem a102053 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2551.g102053 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102054 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2551.g102054 ⟨a102053, trivial, trivial⟩

theorem a102055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2551.g102055 ⟨trivial, a102054, trivial⟩

theorem a102056 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2551.g102056 ⟨a102055, trivial⟩

theorem a102057 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2551.g102057 ⟨trivial, trivial, trivial, trivial⟩

theorem a102058 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2551.g102058 ⟨trivial, trivial, trivial, trivial⟩

theorem a102059 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2551.g102059 ⟨trivial, a102058, trivial⟩

theorem a102060 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2551.g102060 ⟨trivial, a102059, trivial⟩

theorem a102061 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2551.g102061 ⟨trivial, a102060, trivial, trivial⟩

theorem a102062 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2551.g102062 ⟨trivial, trivial, trivial, trivial⟩

theorem a102063 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2551.g102063 ⟨a102062, trivial⟩

theorem a102064 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2551.g102064 ⟨trivial, trivial, trivial, trivial⟩

theorem a102065 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2551.g102065 ⟨trivial, trivial, a102064, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102066 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2551.g102066 ⟨a102065, a102063, a102061, trivial, trivial, a102057, trivial⟩

theorem a102067 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2551.g102067 ⟨a102066, a102056, a102052, trivial⟩

theorem a102068 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2551.g102068 ⟨trivial, trivial, trivial, trivial⟩

theorem a102069 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2551.g102069 ⟨trivial, a102068, trivial⟩

theorem a102070 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2551.g102070 ⟨a102069, trivial⟩

theorem a102071 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2551.g102071 ⟨trivial, trivial, trivial, trivial⟩

theorem a102072 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2551.g102072 ⟨trivial, trivial, trivial, trivial⟩

theorem a102073 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2551.g102073 ⟨trivial, a102072, trivial⟩

theorem a102074 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2551.g102074 ⟨trivial, a102073, a102071, trivial⟩

theorem a102075 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2551.g102075 ⟨a102074, a102070, a102067, trivial⟩

theorem a102076 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2551.g102076 ⟨trivial, trivial, trivial⟩

theorem a102077 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2551.g102077 ⟨trivial, a102076, trivial⟩

theorem a102078 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2551.g102078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a102079 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 0, 6, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2551.g102079 ⟨a102078, a102077, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
