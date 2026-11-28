module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0448
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0449
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0450
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0451
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0111

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a17920 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17920 ⟨trivial, a17919, trivial⟩

theorem a17921 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0448.g17921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17922 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0448.g17922 ⟨a17921, a17920, trivial, trivial, trivial, trivial, a17916, trivial⟩

theorem a17923 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0448.g17923 ⟨a17922, a17915, trivial, trivial⟩

theorem a17924 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0448.g17924 ⟨trivial, trivial, trivial⟩

theorem a17925 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17925 ⟨trivial, a17924, trivial⟩

theorem a17926 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0448.g17926 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17927 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 30 Block0448.g17927 ⟨a17926, trivial, trivial, trivial, trivial, a17925, trivial⟩

theorem a17928 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0448.g17928 ⟨a17927, trivial, trivial⟩

theorem a17929 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0448.g17929 ⟨trivial, trivial, trivial⟩

theorem a17930 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17930 ⟨trivial, a17929, trivial⟩

theorem a17931 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0448.g17931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17932 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0448.g17932 ⟨a17931, a17930, trivial, trivial⟩

theorem a17933 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0448.g17933 ⟨trivial, trivial, trivial, trivial⟩

theorem a17934 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17934 ⟨trivial, a17933, trivial⟩

theorem a17935 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0448.g17935 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17936 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0448.g17936 ⟨a17935, a17934, trivial, trivial, a17932, trivial⟩

theorem a17937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0448.g17937 ⟨a17936, a17928, trivial⟩

theorem a17938 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17938 ⟨trivial, a17937, trivial⟩

theorem a17939 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0448.g17939 ⟨trivial, trivial, trivial, trivial⟩

theorem a17940 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0448.g17940 ⟨trivial, trivial, trivial⟩

theorem a17941 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17941 ⟨trivial, a17940, trivial⟩

theorem a17942 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0448.g17942 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17943 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0448.g17943 ⟨a17942, a17941, trivial, trivial⟩

theorem a17944 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0448.g17944 ⟨trivial, trivial, trivial, trivial⟩

theorem a17945 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17945 ⟨trivial, a17944, trivial⟩

theorem a17946 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0448.g17946 ⟨trivial, a17945, a17943, trivial⟩

theorem a17947 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17947 ⟨trivial, a17946, trivial⟩

theorem a17948 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0448.g17948 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17949 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0448.g17949 ⟨a17948, a17947, trivial, trivial, trivial, a17939, trivial⟩

theorem a17950 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0448.g17950 ⟨a17949, a17938, trivial, trivial⟩

theorem a17951 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17951 ⟨trivial, a17950, trivial⟩

theorem a17952 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0448.g17952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17953 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0448.g17953 ⟨a17952, trivial, trivial⟩

theorem a17954 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0448.g17954 ⟨trivial, trivial, a17953, trivial⟩

theorem a17955 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0448.g17955 ⟨trivial, a17954, trivial⟩

theorem a17956 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0448.g17956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17957 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0448.g17957 ⟨a17956, a17955, trivial, trivial, trivial⟩

theorem a17958 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0448.g17958 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17959 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0448.g17959 ⟨a17958, trivial, trivial⟩

theorem a17960 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0449.g17960 ⟨trivial, trivial, a17959, trivial⟩

theorem a17961 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17961 ⟨trivial, a17960, trivial⟩

theorem a17962 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0449.g17962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17963 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0449.g17963 ⟨a17962, a17961, trivial, trivial, trivial⟩

theorem a17964 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17964 ⟨trivial, a17963, trivial⟩

theorem a17965 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0449.g17965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17966 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17966 ⟨trivial, a17965, trivial⟩

theorem a17967 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0449.g17967 ⟨trivial, a17966, trivial, trivial, trivial, trivial⟩

theorem a17968 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17968 ⟨trivial, a17967, trivial⟩

theorem a17969 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 191 Block0449.g17969 ⟨trivial, a17968, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17970 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0449.g17970 ⟨a17969, a17964, trivial, trivial, trivial, trivial, a17957, trivial⟩

theorem a17971 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0449.g17971 ⟨a17970, a17951, trivial, trivial, a17923, trivial⟩

theorem a17972 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0449.g17972 ⟨a17971, a17903, trivial⟩

theorem a17973 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0449.g17973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17974 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0449.g17974 ⟨a17973, trivial, trivial⟩

theorem a17975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0449.g17975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17976 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0449.g17976 ⟨a17975, a17974, trivial⟩

theorem a17977 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17977 ⟨trivial, a17976, trivial⟩

theorem a17978 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0449.g17978 ⟨a17977, a17972, trivial⟩

theorem a17979 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0449.g17979 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17980 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0449.g17980 ⟨a17979, trivial, trivial⟩

theorem a17981 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17981 ⟨trivial, a17980, trivial⟩

theorem a17982 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0449.g17982 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17983 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0449.g17983 ⟨a17982, trivial, trivial⟩

theorem a17984 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0449.g17984 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17985 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0449.g17985 ⟨a17984, a17983, trivial⟩

theorem a17986 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17986 ⟨trivial, a17985, trivial⟩

theorem a17987 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0449.g17987 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17988 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0449.g17988 ⟨trivial, trivial, trivial, a17987, trivial⟩

theorem a17989 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0449.g17989 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a17990 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0449.g17990 ⟨trivial, trivial, trivial, trivial⟩

theorem a17991 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17991 ⟨trivial, a17990, trivial⟩

theorem a17992 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0449.g17992 ⟨trivial, a17991, trivial, trivial⟩

theorem a17993 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0449.g17993 ⟨trivial, trivial, a17992, trivial⟩

theorem a17994 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0449.g17994 ⟨trivial, a17993, trivial⟩

theorem a17995 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0449.g17995 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a17996 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 39 Block0449.g17996 ⟨a17995, a17994, trivial, a17989, a17988, trivial, trivial, trivial, trivial⟩

theorem a17997 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0449.g17997 ⟨a17996, a17986, trivial, trivial, a17981, trivial⟩

theorem a17998 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0449.g17998 ⟨a17997, trivial, trivial⟩

theorem a17999 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0449.g17999 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18000 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0450.g18000 ⟨a17999, trivial, trivial⟩

theorem a18001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0450.g18001 ⟨trivial, trivial, a18000, trivial⟩

theorem a18002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0450.g18002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18003 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0450.g18003 ⟨a18002, trivial, trivial⟩

theorem a18004 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18004 ⟨trivial, a18003, trivial⟩

theorem a18005 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18005 ⟨trivial, a18004, trivial⟩

theorem a18006 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0450.g18006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18007 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0450.g18007 ⟨trivial, trivial, trivial, trivial⟩

theorem a18008 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0450.g18008 ⟨trivial, trivial, trivial, trivial⟩

theorem a18009 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18009 ⟨trivial, a18008, trivial⟩

theorem a18010 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18010 ⟨trivial, a18009, trivial⟩

theorem a18011 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18011 ⟨trivial, a18010, trivial⟩

theorem a18012 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0450.g18012 ⟨trivial, trivial, trivial, trivial⟩

theorem a18013 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0450.g18013 ⟨trivial, trivial, a18012, trivial⟩

theorem a18014 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18014 ⟨trivial, a18013, trivial⟩

theorem a18015 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0450.g18015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18016 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0450.g18016 ⟨a18015, a18014, a18011, trivial, a18007, trivial, trivial, trivial, a18006, trivial⟩

theorem a18017 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0450.g18017 ⟨a18016, a18005, trivial, trivial, a18001, trivial⟩

theorem a18018 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0450.g18018 ⟨a18017, trivial, trivial⟩

theorem a18019 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18019 ⟨trivial, a18018, trivial⟩

theorem a18020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0450.g18020 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18021 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0450.g18021 ⟨a18020, trivial, trivial⟩

theorem a18022 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18022 ⟨trivial, a18021, trivial⟩

theorem a18023 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18023 ⟨trivial, a18022, trivial⟩

theorem a18024 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0450.g18024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18025 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0450.g18025 ⟨a18024, a18023, trivial, trivial⟩

theorem a18026 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0450.g18026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18027 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0450.g18027 ⟨a18026, trivial, trivial⟩

theorem a18028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18028 ⟨trivial, a18027, trivial⟩

theorem a18029 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18029 ⟨trivial, a18028, trivial⟩

theorem a18030 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0450.g18030 ⟨trivial, trivial, trivial, trivial⟩

theorem a18031 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18031 ⟨trivial, a18030, trivial⟩

theorem a18032 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0450.g18032 ⟨trivial, a18031, trivial, trivial, trivial, trivial, trivial⟩

theorem a18033 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0450.g18033 ⟨a18032, a18029, trivial, trivial⟩

theorem a18034 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0450.g18034 ⟨trivial, a18033, trivial⟩

theorem a18035 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0450.g18035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18036 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0450.g18036 ⟨a18035, a18034, trivial, trivial, trivial, a18025, trivial⟩

theorem a18037 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0450.g18037 ⟨a18036, a18019, a17998, trivial⟩

theorem a18038 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0450.g18038 ⟨trivial, trivial, trivial⟩

theorem a18039 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0450.g18039 ⟨trivial, trivial, trivial⟩

theorem a18040 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0451.g18040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0451.g18041 ⟨a18040, a18039, trivial, trivial, a18038, trivial⟩

theorem a18042 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0451.g18042 ⟨a18041, trivial, trivial⟩

theorem a18043 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0451.g18043 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18044 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0451.g18044 ⟨a18043, a18042, trivial⟩

theorem a18045 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0451.g18045 ⟨trivial, a18044, trivial⟩

theorem a18046 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0451.g18046 ⟨trivial, trivial, trivial⟩

theorem a18047 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0451.g18047 ⟨trivial, trivial, trivial, trivial⟩

theorem a18048 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0451.g18048 ⟨trivial, a18047, trivial⟩

theorem a18049 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0451.g18049 ⟨trivial, a18048, trivial, trivial, trivial, a18046, trivial⟩

theorem a18050 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0451.g18050 ⟨a18049, a18045, trivial, trivial⟩

theorem a18051 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0451.g18051 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18052 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0451.g18052 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18053 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0451.g18053 ⟨trivial, a18052, trivial⟩

theorem a18054 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0451.g18054 ⟨trivial, a18053, trivial, trivial, a18051, trivial⟩

theorem a18055 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0451.g18055 ⟨a18054, a18050, trivial⟩

theorem a18056 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0451.g18056 ⟨trivial, trivial, trivial, trivial⟩

theorem a18057 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0451.g18057 ⟨trivial, a18056, trivial⟩

theorem a18058 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0451.g18058 ⟨a18057, trivial⟩

theorem a18059 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0451.g18059 ⟨a18058, trivial⟩

theorem a18060 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0451.g18060 ⟨trivial, trivial, trivial, trivial⟩

theorem a18061 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0451.g18061 ⟨trivial, a18060, trivial⟩

theorem a18062 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0451.g18062 ⟨trivial, trivial, trivial, trivial⟩

theorem a18063 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0451.g18063 ⟨trivial, a18062, trivial⟩

theorem a18064 : GoodAt (mkPar 12 5) tab12 [1, 2, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0451.g18064 ⟨a18063, trivial⟩

theorem a18065 : GoodAt (mkPar 12 5) tab12 [2, 3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0451.g18065 ⟨trivial, a18064, a18061, trivial⟩

theorem a18066 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0451.g18066 ⟨a18065, a18059, a18055, trivial⟩

theorem a18067 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0451.g18067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18068 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0451.g18068 ⟨a18067, trivial, trivial, trivial⟩

theorem a18069 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0451.g18069 ⟨trivial, trivial, a18068, trivial⟩

theorem a18070 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0451.g18070 ⟨trivial, trivial, trivial⟩

theorem a18071 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0451.g18071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18072 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0451.g18072 ⟨trivial, trivial, trivial, trivial, trivial, a18071, trivial⟩

theorem a18073 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0451.g18073 ⟨a18072, a18070, a18069, trivial⟩

theorem a18074 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0451.g18074 ⟨trivial, trivial, trivial⟩

theorem a18075 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0451.g18075 ⟨trivial, a18074, trivial, trivial⟩

theorem a18076 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0451.g18076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a18077 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0451.g18077 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a18078 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0451.g18078 ⟨trivial, trivial, trivial, trivial, trivial, a18077, trivial⟩

theorem a18079 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 1, 0, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0451.g18079 ⟨a18078, trivial, a18076, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
