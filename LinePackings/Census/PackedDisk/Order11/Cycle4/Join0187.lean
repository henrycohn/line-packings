module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0748
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0749
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0750
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0751
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0186

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a29920 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0748.g29920 ⟨a29919, a29917, trivial⟩

theorem a29921 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0748.g29921 ⟨trivial, trivial, trivial⟩

theorem a29922 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0748.g29922 ⟨trivial, trivial, a29921, trivial⟩

theorem a29923 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0748.g29923 ⟨trivial, trivial, trivial, trivial⟩

theorem a29924 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29924 ⟨trivial, a29923, trivial⟩

theorem a29925 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0748.g29925 ⟨trivial, a29924, a29922, trivial⟩

theorem a29926 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0748.g29926 ⟨a29925, a29920, a29858, trivial⟩

theorem a29927 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0748.g29927 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29928 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29928 ⟨trivial, a29927, trivial⟩

theorem a29929 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0748.g29929 ⟨trivial, a29928, trivial, trivial⟩

theorem a29930 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0748.g29930 ⟨trivial, trivial, trivial, trivial⟩

theorem a29931 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0748.g29931 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29932 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29932 ⟨trivial, a29931, trivial⟩

theorem a29933 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0748.g29933 ⟨trivial, a29932, trivial, trivial, trivial, a29930, trivial⟩

theorem a29934 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0748.g29934 ⟨a29933, a29929, trivial, trivial⟩

theorem a29935 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0748.g29935 ⟨a29934, trivial⟩

theorem a29936 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0748.g29936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29937 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0748.g29937 ⟨trivial, trivial, a29936, trivial⟩

theorem a29938 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 2, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0748.g29938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29939 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0748.g29939 ⟨a29938, trivial, trivial⟩

theorem a29940 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29940 ⟨trivial, a29939, trivial⟩

theorem a29941 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0748.g29941 ⟨trivial, a29940, trivial, trivial, trivial⟩

theorem a29942 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0748.g29942 ⟨trivial, trivial, trivial, trivial⟩

theorem a29943 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0748.g29943 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29944 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0748.g29944 ⟨a29943, trivial, a29942, trivial⟩

theorem a29945 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0748.g29945 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29946 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29946 ⟨trivial, a29945, trivial⟩

theorem a29947 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0748.g29947 ⟨trivial, a29946, trivial, trivial, trivial, trivial, trivial⟩

theorem a29948 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0748.g29948 ⟨a29947, a29944, trivial⟩

theorem a29949 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29949 ⟨trivial, a29948, trivial⟩

theorem a29950 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0748.g29950 ⟨trivial, trivial, trivial, trivial⟩

theorem a29951 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0748.g29951 ⟨trivial, trivial, trivial, trivial⟩

theorem a29952 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29952 ⟨trivial, a29951, trivial⟩

theorem a29953 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0748.g29953 ⟨trivial, a29952, a29950, trivial⟩

theorem a29954 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0748.g29954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29955 : GoodAt (mkPar 11 4) tab11 [2, 3, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29955 ⟨trivial, a29954, trivial⟩

theorem a29956 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0748.g29956 ⟨trivial, a29955, trivial, trivial, trivial⟩

theorem a29957 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0748.g29957 ⟨trivial, trivial, trivial, trivial⟩

theorem a29958 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0748.g29958 ⟨trivial, trivial, trivial, trivial⟩

theorem a29959 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0748.g29959 ⟨trivial, a29958, trivial⟩

theorem a29960 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0749.g29960 ⟨trivial, a29959, a29957, trivial⟩

theorem a29961 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29961 ⟨trivial, a29960, trivial⟩

theorem a29962 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0749.g29962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29963 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 22 Block0749.g29963 ⟨a29962, a29961, trivial, a29956, trivial, trivial, a29953, trivial⟩

theorem a29964 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0749.g29964 ⟨a29963, a29949, a29941, a29937, trivial, trivial⟩

theorem a29965 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0749.g29965 ⟨a29964, a29935, trivial⟩

theorem a29966 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0749.g29966 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29967 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0749.g29967 ⟨a29966, trivial, trivial, trivial⟩

theorem a29968 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0749.g29968 ⟨a29967, trivial, trivial⟩

theorem a29969 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0749.g29969 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29970 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29970 ⟨trivial, a29969, trivial⟩

theorem a29971 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29971 ⟨trivial, a29970, trivial⟩

theorem a29972 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0749.g29972 ⟨trivial, trivial, trivial⟩

theorem a29973 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0749.g29973 ⟨trivial, a29972, a29971, trivial⟩

theorem a29974 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0749.g29974 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29975 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0749.g29975 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29976 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29976 ⟨trivial, a29975, trivial⟩

theorem a29977 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0749.g29977 ⟨trivial, a29976, trivial, trivial, trivial, trivial, a29974, trivial⟩

theorem a29978 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0749.g29978 ⟨a29977, a29973, trivial, trivial, trivial⟩

theorem a29979 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0749.g29979 ⟨a29978, a29968, trivial⟩

theorem a29980 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0749.g29980 ⟨trivial, trivial, trivial, trivial⟩

theorem a29981 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0749.g29981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29982 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0749.g29982 ⟨a29981, a29980, trivial⟩

theorem a29983 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0749.g29983 ⟨trivial, trivial, trivial⟩

theorem a29984 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0749.g29984 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29985 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0749.g29985 ⟨a29984, trivial, trivial⟩

theorem a29986 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29986 ⟨trivial, a29985, trivial⟩

theorem a29987 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29987 ⟨trivial, a29986, trivial⟩

theorem a29988 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0749.g29988 ⟨trivial, trivial, trivial⟩

theorem a29989 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29989 ⟨trivial, a29988, trivial⟩

theorem a29990 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0749.g29990 ⟨trivial, a29989, a29987, trivial⟩

theorem a29991 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0749.g29991 ⟨trivial, trivial, trivial, trivial⟩

theorem a29992 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0749.g29992 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a29993 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29993 ⟨trivial, a29992, trivial⟩

theorem a29994 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29994 ⟨trivial, a29993, trivial⟩

theorem a29995 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0749.g29995 ⟨trivial, trivial, a29994, trivial⟩

theorem a29996 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0749.g29996 ⟨trivial, trivial, trivial, trivial⟩

theorem a29997 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0749.g29997 ⟨trivial, a29996, trivial⟩

theorem a29998 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0749.g29998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a29999 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0749.g29999 ⟨a29998, a29997, trivial, a29995, trivial, trivial, trivial, a29991, trivial⟩

theorem a30000 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0750.g30000 ⟨a29999, a29990, a29983, trivial, a29982, trivial⟩

theorem a30001 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0750.g30001 ⟨a30000, a29979, trivial⟩

theorem a30002 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0750.g30002 ⟨trivial, trivial, trivial⟩

theorem a30003 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30003 ⟨trivial, a30002, trivial⟩

theorem a30004 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0750.g30004 ⟨a30003, a30001, trivial⟩

theorem a30005 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0750.g30005 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30006 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0750.g30006 ⟨a30005, trivial, trivial⟩

theorem a30007 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0750.g30007 ⟨trivial, trivial, trivial⟩

theorem a30008 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0750.g30008 ⟨trivial, trivial, trivial, trivial⟩

theorem a30009 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30009 ⟨trivial, a30008, trivial⟩

theorem a30010 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0750.g30010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30011 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0750.g30011 ⟨a30010, a30009, trivial, trivial, trivial, trivial, a30007, trivial⟩

theorem a30012 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0750.g30012 ⟨a30011, a30006, trivial⟩

theorem a30013 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0750.g30013 ⟨trivial, trivial, trivial⟩

theorem a30014 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0750.g30014 ⟨trivial, a30013, trivial, trivial⟩

theorem a30015 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30015 ⟨trivial, a30014, trivial⟩

theorem a30016 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0750.g30016 ⟨trivial, a30015, trivial, trivial⟩

theorem a30017 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0750.g30017 ⟨trivial, trivial, trivial⟩

theorem a30018 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0750.g30018 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30019 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0750.g30019 ⟨a30018, a30017, trivial⟩

theorem a30020 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0750.g30020 ⟨trivial, trivial, trivial, trivial⟩

theorem a30021 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0750.g30021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30022 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0750.g30022 ⟨a30021, a30020, trivial⟩

theorem a30023 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30023 ⟨trivial, a30022, trivial⟩

theorem a30024 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0750.g30024 ⟨trivial, trivial, trivial⟩

theorem a30025 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0750.g30025 ⟨trivial, trivial, trivial, trivial⟩

theorem a30026 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30026 ⟨trivial, a30025, trivial⟩

theorem a30027 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0750.g30027 ⟨trivial, a30026, trivial, trivial, trivial, trivial, a30024, trivial⟩

theorem a30028 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0750.g30028 ⟨a30027, a30023, a30019, trivial⟩

theorem a30029 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30029 ⟨trivial, a30028, trivial⟩

theorem a30030 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0750.g30030 ⟨trivial, trivial, trivial⟩

theorem a30031 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30031 ⟨trivial, a30030, trivial⟩

theorem a30032 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0750.g30032 ⟨trivial, a30031, trivial, trivial⟩

theorem a30033 : GoodAt (mkPar 11 4) tab11 [2, 4, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0750.g30033 ⟨trivial, trivial, trivial⟩

theorem a30034 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0750.g30034 ⟨trivial, a30033, trivial, trivial, trivial⟩

theorem a30035 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0750.g30035 ⟨trivial, trivial, trivial⟩

theorem a30036 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30036 ⟨trivial, a30035, trivial⟩

theorem a30037 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0750.g30037 ⟨trivial, a30036, trivial, trivial, trivial⟩

theorem a30038 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0750.g30038 ⟨trivial, a30037, trivial⟩

theorem a30039 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0750.g30039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30040 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 46 Block0751.g30040 ⟨a30039, a30038, trivial, a30034, trivial, trivial, trivial, a30032, trivial⟩

theorem a30041 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 10 Block0751.g30041 ⟨a30040, a30029, trivial, a30016, trivial, a30012, trivial⟩

theorem a30042 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0751.g30042 ⟨a30041, a30004, a29965, trivial⟩

theorem a30043 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0751.g30043 ⟨trivial, trivial, trivial⟩

theorem a30044 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0751.g30044 ⟨trivial, trivial, trivial⟩

theorem a30045 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30045 ⟨trivial, a30044, trivial⟩

theorem a30046 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0751.g30046 ⟨trivial, a30045, a30043, trivial⟩

theorem a30047 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30047 ⟨trivial, a30046, trivial⟩

theorem a30048 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0751.g30048 ⟨a30047, a30042, trivial⟩

theorem a30049 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0751.g30049 ⟨trivial, trivial, trivial, trivial⟩

theorem a30050 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0751.g30050 ⟨a30049, trivial⟩

theorem a30051 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0751.g30051 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30052 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0751.g30052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30053 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0751.g30053 ⟨trivial, trivial, a30052, trivial⟩

theorem a30054 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0751.g30054 ⟨trivial, trivial, trivial, a30053, trivial⟩

theorem a30055 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30055 ⟨trivial, a30054, trivial⟩

theorem a30056 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30056 ⟨trivial, a30055, trivial⟩

theorem a30057 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0751.g30057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30058 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 6 11 Block0751.g30058 ⟨a30057, a30056, trivial, a30051, trivial, trivial, trivial⟩

theorem a30059 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0751.g30059 ⟨a30058, a30050, trivial⟩

theorem a30060 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0751.g30060 ⟨trivial, trivial, trivial, trivial⟩

theorem a30061 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0751.g30061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30062 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0751.g30062 ⟨a30061, trivial, a30060, trivial⟩

theorem a30063 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0751.g30063 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30064 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0751.g30064 ⟨a30063, a30062, trivial⟩

theorem a30065 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0751.g30065 ⟨trivial, trivial, trivial⟩

theorem a30066 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0751.g30066 ⟨trivial, trivial, trivial⟩

theorem a30067 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30067 ⟨trivial, a30066, trivial⟩

theorem a30068 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0751.g30068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a30069 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0751.g30069 ⟨a30068, a30067, trivial, trivial, trivial, trivial, a30065, trivial⟩

theorem a30070 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0751.g30070 ⟨a30069, a30064, trivial⟩

theorem a30071 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30071 ⟨trivial, a30070, trivial⟩

theorem a30072 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0751.g30072 ⟨trivial, trivial, trivial⟩

theorem a30073 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0751.g30073 ⟨trivial, trivial, trivial⟩

theorem a30074 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0751.g30074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a30075 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30075 ⟨trivial, a30074, trivial⟩

theorem a30076 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30076 ⟨trivial, a30075, trivial⟩

theorem a30077 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0751.g30077 ⟨trivial, a30076, a30073, trivial⟩

theorem a30078 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0751.g30078 ⟨trivial, a30077, trivial⟩

theorem a30079 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 2, 0, 2, 0, 5, 2, 1] :=
  good_split _ _ 300 _ 9 511 Block0751.g30079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
