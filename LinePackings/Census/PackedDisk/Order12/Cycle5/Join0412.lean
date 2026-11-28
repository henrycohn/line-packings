module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1648
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1649
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1650
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1651
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0410
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0411

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a65920 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1648.g65920 ⟨a65919, a65899, trivial, trivial, trivial, trivial, a65869, trivial⟩

theorem a65921 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1648.g65921 ⟨a65920, a65847, trivial, trivial, a65768, trivial⟩

theorem a65922 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1648.g65922 ⟨a65921, a65691, trivial⟩

theorem a65923 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1648.g65923 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65924 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1648.g65924 ⟨a65923, trivial, trivial, trivial⟩

theorem a65925 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1648.g65925 ⟨trivial, a65924, trivial⟩

theorem a65926 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1648.g65926 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65927 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1648.g65927 ⟨trivial, a65926, trivial⟩

theorem a65928 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1648.g65928 ⟨trivial, a65927, trivial, trivial, trivial, trivial, trivial⟩

theorem a65929 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1648.g65929 ⟨a65928, a65925, trivial, trivial, trivial⟩

theorem a65930 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1648.g65930 ⟨a65929, trivial, trivial⟩

theorem a65931 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1648.g65931 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65932 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1648.g65932 ⟨a65931, a65930, trivial⟩

theorem a65933 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1648.g65933 ⟨trivial, trivial, trivial, trivial⟩

theorem a65934 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1648.g65934 ⟨trivial, trivial, trivial, trivial⟩

theorem a65935 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1648.g65935 ⟨trivial, a65934, trivial⟩

theorem a65936 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1648.g65936 ⟨trivial, a65935, trivial, trivial⟩

theorem a65937 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1648.g65937 ⟨trivial, a65936, trivial⟩

theorem a65938 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1648.g65938 ⟨trivial, a65937, trivial⟩

theorem a65939 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1648.g65939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65940 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1648.g65940 ⟨a65939, a65938, trivial, trivial, a65933, trivial⟩

theorem a65941 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1648.g65941 ⟨a65940, a65932, trivial⟩

theorem a65942 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1648.g65942 ⟨trivial, a65941, trivial⟩

theorem a65943 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1648.g65943 ⟨a65942, a65922, trivial⟩

theorem a65944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1648.g65944 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65945 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1648.g65945 ⟨a65944, trivial⟩

theorem a65946 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1648.g65946 ⟨trivial, a65945, trivial, trivial⟩

theorem a65947 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1648.g65947 ⟨trivial, trivial, a65946, trivial⟩

theorem a65948 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1648.g65948 ⟨trivial, trivial, trivial⟩

theorem a65949 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1648.g65949 ⟨trivial, a65948, trivial⟩

theorem a65950 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1648.g65950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65951 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1648.g65951 ⟨a65950, a65949, trivial, trivial, trivial⟩

theorem a65952 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1648.g65952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65953 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1648.g65953 ⟨trivial, trivial, a65952, trivial⟩

theorem a65954 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1648.g65954 ⟨trivial, trivial, trivial, trivial, a65953, trivial⟩

theorem a65955 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1648.g65955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65956 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1648.g65956 ⟨trivial, trivial, trivial, a65955, trivial⟩

theorem a65957 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1648.g65957 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65958 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block1648.g65958 ⟨trivial, trivial, a65957, a65956, trivial⟩

theorem a65959 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1648.g65959 ⟨trivial, a65958, trivial⟩

theorem a65960 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1649.g65960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65961 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1649.g65961 ⟨a65960, a65959, trivial, trivial, trivial, trivial, trivial, a65954, trivial⟩

theorem a65962 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1649.g65962 ⟨a65961, a65951, trivial, trivial⟩

theorem a65963 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1649.g65963 ⟨trivial, a65962, trivial⟩

theorem a65964 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1649.g65964 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65965 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1649.g65965 ⟨trivial, a65964, trivial, trivial⟩

theorem a65966 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1649.g65966 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65967 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1649.g65967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65968 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1649.g65968 ⟨trivial, trivial, a65967, trivial⟩

theorem a65969 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1649.g65969 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65970 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block1649.g65970 ⟨trivial, trivial, a65969, a65968, trivial⟩

theorem a65971 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1649.g65971 ⟨trivial, a65970, trivial⟩

theorem a65972 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1649.g65972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65973 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1649.g65973 ⟨a65972, a65971, a65966, trivial, trivial⟩

theorem a65974 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1649.g65974 ⟨trivial, a65973, trivial⟩

theorem a65975 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1649.g65975 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65976 : GoodAt (mkPar 12 5) tab12 [5, 6, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1649.g65976 ⟨a65975, trivial⟩

theorem a65977 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 31 Block1649.g65977 ⟨a65976, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65978 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1649.g65978 ⟨a65977, a65974, trivial, trivial, trivial, trivial, a65965, trivial⟩

theorem a65979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1649.g65979 ⟨a65978, a65963, a65947, trivial, trivial⟩

theorem a65980 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1649.g65980 ⟨a65979, trivial, trivial⟩

theorem a65981 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1649.g65981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65982 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1649.g65982 ⟨a65981, trivial, trivial⟩

theorem a65983 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1649.g65983 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65984 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1649.g65984 ⟨trivial, a65983, trivial⟩

theorem a65985 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1649.g65985 ⟨trivial, a65984, trivial, trivial, trivial⟩

theorem a65986 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1649.g65986 ⟨trivial, a65985, trivial⟩

theorem a65987 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1649.g65987 ⟨trivial, a65986, trivial, trivial, trivial, trivial, trivial⟩

theorem a65988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block1649.g65988 ⟨a65987, trivial, trivial, a65982, trivial⟩

theorem a65989 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1649.g65989 ⟨a65988, a65980, trivial⟩

theorem a65990 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1649.g65990 ⟨trivial, trivial, trivial, trivial⟩

theorem a65991 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1649.g65991 ⟨trivial, trivial, trivial, trivial⟩

theorem a65992 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1649.g65992 ⟨trivial, a65991, trivial⟩

theorem a65993 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1649.g65993 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65994 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block1649.g65994 ⟨a65993, a65992, trivial, trivial, trivial, trivial, a65990, trivial⟩

theorem a65995 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1649.g65995 ⟨a65994, trivial, trivial⟩

theorem a65996 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1649.g65996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a65997 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1649.g65997 ⟨a65996, trivial, a65995, trivial⟩

theorem a65998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1649.g65998 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a65999 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1649.g65999 ⟨trivial, trivial, a65998, trivial⟩

theorem a66000 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1650.g66000 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66001 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1650.g66001 ⟨trivial, trivial, trivial⟩

theorem a66002 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1650.g66002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66003 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66003 ⟨trivial, a66002, trivial⟩

theorem a66004 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1650.g66004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66005 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1650.g66005 ⟨a66004, a66003, a66001, trivial, trivial, trivial, trivial, a66000, trivial⟩

theorem a66006 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1650.g66006 ⟨a66005, a65999, trivial, trivial⟩

theorem a66007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66007 ⟨trivial, a66006, trivial⟩

theorem a66008 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1650.g66008 ⟨trivial, trivial, trivial, trivial⟩

theorem a66009 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1650.g66009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66010 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66010 ⟨trivial, a66009, trivial⟩

theorem a66011 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block1650.g66011 ⟨trivial, a66010, trivial, trivial, trivial, trivial, a66008, trivial⟩

theorem a66012 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1650.g66012 ⟨a66011, a66007, trivial, trivial⟩

theorem a66013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1650.g66013 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66014 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1650.g66014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66015 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66015 ⟨trivial, a66014, trivial⟩

theorem a66016 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1650.g66016 ⟨trivial, a66015, trivial, trivial, a66013, trivial⟩

theorem a66017 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1650.g66017 ⟨a66016, a66012, trivial⟩

theorem a66018 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66018 ⟨trivial, a66017, trivial⟩

theorem a66019 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1650.g66019 ⟨trivial, trivial, trivial, trivial⟩

theorem a66020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66020 ⟨trivial, a66019, trivial⟩

theorem a66021 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1650.g66021 ⟨trivial, a66020, trivial, trivial⟩

theorem a66022 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1650.g66022 ⟨trivial, trivial, trivial, a66021, trivial⟩

theorem a66023 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1650.g66023 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66024 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1650.g66024 ⟨a66023, trivial, trivial, trivial⟩

theorem a66025 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66025 ⟨trivial, a66024, trivial⟩

theorem a66026 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1650.g66026 ⟨trivial, a66025, trivial, trivial, trivial⟩

theorem a66027 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1650.g66027 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66028 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66028 ⟨trivial, a66027, trivial⟩

theorem a66029 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1650.g66029 ⟨trivial, a66028, a66026, trivial⟩

theorem a66030 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66030 ⟨trivial, a66029, trivial⟩

theorem a66031 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1650.g66031 ⟨trivial, trivial, trivial, trivial⟩

theorem a66032 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1650.g66032 ⟨a66031, trivial⟩

theorem a66033 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 255 Block1650.g66033 ⟨a66032, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66034 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1650.g66034 ⟨a66033, a66030, trivial, trivial, trivial, trivial, trivial, a66022, trivial⟩

theorem a66035 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1650.g66035 ⟨a66034, a66018, trivial, trivial, a65997, trivial⟩

theorem a66036 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1650.g66036 ⟨a66035, a65989, trivial⟩

theorem a66037 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1650.g66037 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66038 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1650.g66038 ⟨a66037, trivial, trivial⟩

theorem a66039 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1650.g66039 ⟨trivial, a66038, trivial⟩

theorem a66040 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1651.g66040 ⟨trivial, a66039, trivial, trivial, trivial⟩

theorem a66041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1651.g66041 ⟨a66040, trivial, trivial⟩

theorem a66042 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1651.g66042 ⟨trivial, trivial, trivial, trivial⟩

theorem a66043 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1651.g66043 ⟨trivial, a66042, trivial⟩

theorem a66044 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block1651.g66044 ⟨trivial, a66043, trivial, trivial, trivial, trivial⟩

theorem a66045 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1651.g66045 ⟨a66044, a66041, trivial⟩

theorem a66046 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1651.g66046 ⟨trivial, trivial, trivial, trivial⟩

theorem a66047 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1651.g66047 ⟨trivial, trivial, trivial, trivial⟩

theorem a66048 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1651.g66048 ⟨trivial, trivial, trivial, trivial⟩

theorem a66049 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1651.g66049 ⟨trivial, a66048, trivial⟩

theorem a66050 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1651.g66050 ⟨trivial, a66049, a66047, trivial⟩

theorem a66051 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1651.g66051 ⟨trivial, a66050, trivial⟩

theorem a66052 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1651.g66052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66053 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1651.g66053 ⟨a66052, a66051, trivial, trivial, a66046, trivial⟩

theorem a66054 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1651.g66054 ⟨a66053, a66045, trivial⟩

theorem a66055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1651.g66055 ⟨trivial, trivial, trivial, trivial⟩

theorem a66056 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1651.g66056 ⟨trivial, a66055, trivial⟩

theorem a66057 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1651.g66057 ⟨trivial, a66056, trivial, trivial⟩

theorem a66058 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1651.g66058 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66059 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1651.g66059 ⟨a66058, a66057, trivial⟩

theorem a66060 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1651.g66060 ⟨a66059, trivial⟩

theorem a66061 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1651.g66061 ⟨a66060, trivial, a66054, trivial⟩

theorem a66062 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1651.g66062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66063 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1651.g66063 ⟨a66062, trivial⟩

theorem a66064 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1651.g66064 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66065 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1651.g66065 ⟨a66064, trivial⟩

theorem a66066 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1651.g66066 ⟨trivial, a66065, a66063, trivial⟩

theorem a66067 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1651.g66067 ⟨trivial, trivial, a66066, trivial⟩

theorem a66068 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1651.g66068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66069 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block1651.g66069 ⟨a66068, trivial, trivial, trivial⟩

theorem a66070 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1651.g66070 ⟨trivial, trivial, trivial, trivial⟩

theorem a66071 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1651.g66071 ⟨a66070, trivial, a66069, trivial⟩

theorem a66072 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1651.g66072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66073 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1651.g66073 ⟨a66072, trivial, trivial, trivial, trivial⟩

theorem a66074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1651.g66074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66075 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1651.g66075 ⟨trivial, trivial, a66074, trivial⟩

theorem a66076 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1651.g66076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a66077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 12 Block1651.g66077 ⟨trivial, trivial, a66076, a66075, trivial⟩

theorem a66078 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1651.g66078 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a66079 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 1, 0, 0, 0, 3, 2, 1, 0, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block1651.g66079 ⟨trivial, trivial, trivial, a66078, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
