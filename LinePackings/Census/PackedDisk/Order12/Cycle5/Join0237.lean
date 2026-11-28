module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0948
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0949
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0950
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0951
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0236

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a37920 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37920 ⟨trivial, a37919, trivial⟩

theorem a37921 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0948.g37921 ⟨trivial, trivial, trivial, trivial⟩

theorem a37922 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37922 ⟨trivial, a37921, trivial⟩

theorem a37923 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0948.g37923 ⟨trivial, trivial, trivial, trivial⟩

theorem a37924 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37924 ⟨trivial, a37923, trivial⟩

theorem a37925 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 367 Block0948.g37925 ⟨trivial, a37924, trivial, trivial, a37922, trivial, trivial, trivial, trivial, trivial⟩

theorem a37926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0948.g37926 ⟨a37925, a37920, trivial, trivial, a37915, trivial⟩

theorem a37927 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0948.g37927 ⟨a37926, trivial, trivial⟩

theorem a37928 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0948.g37928 ⟨trivial, trivial, trivial⟩

theorem a37929 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37929 ⟨trivial, a37928, trivial⟩

theorem a37930 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0948.g37930 ⟨trivial, a37929, trivial, trivial, trivial⟩

theorem a37931 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0948.g37931 ⟨a37930, trivial, trivial⟩

theorem a37932 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37932 ⟨trivial, a37931, trivial⟩

theorem a37933 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0948.g37933 ⟨trivial, trivial, trivial, trivial⟩

theorem a37934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0948.g37934 ⟨trivial, trivial, trivial⟩

theorem a37935 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37935 ⟨trivial, a37934, trivial⟩

theorem a37936 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0948.g37936 ⟨trivial, a37935, trivial, trivial⟩

theorem a37937 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37937 ⟨trivial, a37936, trivial⟩

theorem a37938 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0948.g37938 ⟨trivial, a37937, trivial, trivial, trivial, a37933, trivial⟩

theorem a37939 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0948.g37939 ⟨a37938, a37932, a37927, trivial⟩

theorem a37940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0948.g37940 ⟨trivial, trivial, trivial⟩

theorem a37941 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0948.g37941 ⟨trivial, trivial, trivial, trivial⟩

theorem a37942 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0948.g37942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37943 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0948.g37943 ⟨a37942, a37941, trivial⟩

theorem a37944 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37944 ⟨trivial, a37943, trivial⟩

theorem a37945 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0948.g37945 ⟨trivial, trivial, trivial, trivial⟩

theorem a37946 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37946 ⟨trivial, a37945, trivial⟩

theorem a37947 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0948.g37947 ⟨trivial, a37946, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37948 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0948.g37948 ⟨a37947, a37944, trivial, trivial, a37940, trivial⟩

theorem a37949 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0948.g37949 ⟨a37948, trivial, trivial⟩

theorem a37950 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0948.g37950 ⟨trivial, trivial, trivial, trivial⟩

theorem a37951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0948.g37951 ⟨trivial, trivial, trivial⟩

theorem a37952 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37952 ⟨trivial, a37951, trivial⟩

theorem a37953 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0948.g37953 ⟨trivial, a37952, trivial, trivial⟩

theorem a37954 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37954 ⟨trivial, a37953, trivial⟩

theorem a37955 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0948.g37955 ⟨trivial, a37954, trivial, trivial, a37950, trivial⟩

theorem a37956 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0948.g37956 ⟨a37955, a37949, trivial⟩

theorem a37957 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0948.g37957 ⟨trivial, a37956, trivial⟩

theorem a37958 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0948.g37958 ⟨trivial, trivial, trivial⟩

theorem a37959 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0948.g37959 ⟨trivial, trivial, a37958, trivial⟩

theorem a37960 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0949.g37960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37961 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0949.g37961 ⟨a37960, a37959, trivial⟩

theorem a37962 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37962 ⟨trivial, a37961, trivial⟩

theorem a37963 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0949.g37963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37964 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0949.g37964 ⟨a37963, a37962, trivial, trivial⟩

theorem a37965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0949.g37965 ⟨trivial, trivial, trivial⟩

theorem a37966 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37966 ⟨trivial, a37965, trivial⟩

theorem a37967 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0949.g37967 ⟨trivial, a37966, trivial, trivial⟩

theorem a37968 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37968 ⟨trivial, a37967, trivial⟩

theorem a37969 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0949.g37969 ⟨trivial, a37968, trivial, a37964, trivial⟩

theorem a37970 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0949.g37970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37971 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0949.g37971 ⟨a37970, trivial, trivial⟩

theorem a37972 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37972 ⟨trivial, a37971, trivial⟩

theorem a37973 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0949.g37973 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37974 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0949.g37974 ⟨a37973, a37972, trivial, trivial⟩

theorem a37975 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37975 ⟨trivial, a37974, trivial⟩

theorem a37976 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37976 ⟨trivial, a37975, trivial⟩

theorem a37977 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37977 ⟨trivial, a37976, trivial⟩

theorem a37978 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0949.g37978 ⟨trivial, trivial, trivial, trivial⟩

theorem a37979 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0949.g37979 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37980 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0949.g37980 ⟨a37979, a37978, trivial⟩

theorem a37981 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37981 ⟨trivial, a37980, trivial⟩

theorem a37982 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0949.g37982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37983 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0949.g37983 ⟨a37982, a37981, trivial, trivial⟩

theorem a37984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0949.g37984 ⟨trivial, trivial, trivial⟩

theorem a37985 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37985 ⟨trivial, a37984, trivial⟩

theorem a37986 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0949.g37986 ⟨trivial, a37985, trivial, trivial⟩

theorem a37987 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37987 ⟨trivial, a37986, trivial⟩

theorem a37988 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0949.g37988 ⟨trivial, a37987, a37983, trivial⟩

theorem a37989 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37989 ⟨trivial, a37988, trivial⟩

theorem a37990 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0949.g37990 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a37991 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0949.g37991 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a37992 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37992 ⟨trivial, a37991, trivial⟩

theorem a37993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0949.g37993 ⟨trivial, a37992, trivial, trivial⟩

theorem a37994 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0949.g37994 ⟨a37993, trivial⟩

theorem a37995 : GoodAt (mkPar 12 5) tab12 [1, 4, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37995 ⟨trivial, a37994, trivial⟩

theorem a37996 : GoodAt (mkPar 12 5) tab12 [4, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0949.g37996 ⟨trivial, a37995, trivial, trivial⟩

theorem a37997 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0949.g37997 ⟨trivial, trivial, trivial, trivial⟩

theorem a37998 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0949.g37998 ⟨trivial, a37997, trivial⟩

theorem a37999 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0949.g37999 ⟨trivial, a37998, trivial, trivial, trivial⟩

theorem a38000 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0950.g38000 ⟨trivial, trivial, trivial, trivial⟩

theorem a38001 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38001 ⟨trivial, a38000, trivial⟩

theorem a38002 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0950.g38002 ⟨trivial, a38001, trivial, trivial, trivial⟩

theorem a38003 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38003 ⟨trivial, a38002, trivial⟩

theorem a38004 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0950.g38004 ⟨trivial, a38003, a37999, trivial⟩

theorem a38005 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38005 ⟨trivial, a38004, trivial⟩

theorem a38006 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38006 ⟨trivial, a38005, trivial⟩

theorem a38007 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0950.g38007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38008 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0950.g38008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38009 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38009 ⟨trivial, a38008, trivial⟩

theorem a38010 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0950.g38010 ⟨trivial, a38009, trivial, a38007, trivial⟩

theorem a38011 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38011 ⟨trivial, a38010, trivial⟩

theorem a38012 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 8, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0950.g38012 ⟨trivial, trivial, trivial, trivial⟩

theorem a38013 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0950.g38013 ⟨a38012, trivial⟩

theorem a38014 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0950.g38014 ⟨a38013, trivial⟩

theorem a38015 : GoodAt (mkPar 12 5) tab12 [8, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0950.g38015 ⟨trivial, a38014, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38016 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 46 Block0950.g38016 ⟨a38015, a38011, a38006, trivial, a37996, trivial, trivial, trivial, a37990, trivial⟩

theorem a38017 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0950.g38017 ⟨a38016, a37989, a37977, trivial, trivial, trivial, a37969, trivial⟩

theorem a38018 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0950.g38018 ⟨a38017, a37957, trivial, trivial, a37939, trivial⟩

theorem a38019 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0950.g38019 ⟨a38018, a37914, trivial⟩

theorem a38020 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0950.g38020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0950.g38021 ⟨a38020, trivial, trivial⟩

theorem a38022 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0950.g38022 ⟨a38021, trivial, trivial⟩

theorem a38023 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38023 ⟨trivial, a38022, trivial⟩

theorem a38024 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0950.g38024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38025 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0950.g38025 ⟨a38024, trivial, trivial, trivial, trivial, trivial⟩

theorem a38026 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0950.g38026 ⟨a38025, a38023, trivial⟩

theorem a38027 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38027 ⟨trivial, a38026, trivial⟩

theorem a38028 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0950.g38028 ⟨a38027, a38019, trivial⟩

theorem a38029 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0950.g38029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38030 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0950.g38030 ⟨trivial, trivial, trivial⟩

theorem a38031 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0950.g38031 ⟨a38030, trivial⟩

theorem a38032 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0950.g38032 ⟨trivial, a38031, trivial, trivial, trivial⟩

theorem a38033 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0950.g38033 ⟨trivial, trivial, trivial⟩

theorem a38034 : GoodAt (mkPar 12 5) tab12 [5, 1, 1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0950.g38034 ⟨trivial, a38033, trivial⟩

theorem a38035 : GoodAt (mkPar 12 5) tab12 [6, 1, 1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0950.g38035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38036 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 7 Block0950.g38036 ⟨a38035, a38034, a38032, a38029, trivial, trivial, trivial, trivial⟩

theorem a38037 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0950.g38037 ⟨a38036, trivial, trivial⟩

theorem a38038 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0950.g38038 ⟨a38037, trivial, trivial⟩

theorem a38039 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0950.g38039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38040 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0951.g38040 ⟨a38039, trivial, trivial, trivial, trivial, trivial⟩

theorem a38041 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0951.g38041 ⟨a38040, a38038, trivial⟩

theorem a38042 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0951.g38042 ⟨trivial, trivial, trivial⟩

theorem a38043 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0951.g38043 ⟨trivial, trivial, trivial, trivial⟩

theorem a38044 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0951.g38044 ⟨a38043, trivial⟩

theorem a38045 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0951.g38045 ⟨trivial, a38044, trivial, trivial⟩

theorem a38046 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0951.g38046 ⟨trivial, trivial, a38045, trivial⟩

theorem a38047 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0951.g38047 ⟨trivial, trivial, trivial, trivial⟩

theorem a38048 : GoodAt (mkPar 12 5) tab12 [7, 3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0951.g38048 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38049 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 79 Block0951.g38049 ⟨a38048, trivial, a38047, a38046, trivial, trivial, trivial, trivial, trivial⟩

theorem a38050 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0951.g38050 ⟨a38049, trivial, trivial, a38042, trivial⟩

theorem a38051 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0951.g38051 ⟨a38050, trivial, trivial⟩

theorem a38052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0951.g38052 ⟨trivial, trivial, trivial, trivial⟩

theorem a38053 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0951.g38053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38054 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0951.g38054 ⟨a38053, trivial, trivial, trivial, a38052, trivial⟩

theorem a38055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0951.g38055 ⟨a38054, a38051, trivial⟩

theorem a38056 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0951.g38056 ⟨trivial, a38055, trivial⟩

theorem a38057 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0951.g38057 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38058 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0951.g38058 ⟨a38057, trivial, trivial⟩

theorem a38059 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0951.g38059 ⟨trivial, trivial, a38058, trivial⟩

theorem a38060 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0951.g38060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38061 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0951.g38061 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38062 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0951.g38062 ⟨a38061, trivial, trivial⟩

theorem a38063 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0951.g38063 ⟨trivial, trivial, a38062, trivial⟩

theorem a38064 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0951.g38064 ⟨trivial, a38063, trivial⟩

theorem a38065 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0951.g38065 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38066 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0951.g38066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38067 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0951.g38067 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a38068 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0951.g38068 ⟨trivial, a38067, trivial⟩

theorem a38069 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block0951.g38069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a38070 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block0951.g38070 ⟨a38069, a38068, trivial, a38066, trivial, trivial, trivial, trivial, a38065, trivial⟩

theorem a38071 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0951.g38071 ⟨a38070, a38064, trivial, a38060, trivial, trivial, a38059, trivial⟩

theorem a38072 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0951.g38072 ⟨a38071, a38056, a38041, trivial⟩

theorem a38073 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0951.g38073 ⟨trivial, trivial, trivial⟩

theorem a38074 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0951.g38074 ⟨trivial, a38073, trivial⟩

theorem a38075 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0951.g38075 ⟨trivial, a38074, trivial, trivial⟩

theorem a38076 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0951.g38076 ⟨a38075, trivial, trivial⟩

theorem a38077 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0951.g38077 ⟨trivial, a38076, trivial⟩

theorem a38078 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0951.g38078 ⟨trivial, trivial, trivial, trivial⟩

theorem a38079 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 4, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0951.g38079 ⟨trivial, a38078, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
