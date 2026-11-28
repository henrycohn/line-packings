module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0148
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0149
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0150
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0151
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0036

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a5920 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0148.g5920 ⟨a5919, a5917, a5914, trivial⟩

theorem a5921 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5921 ⟨trivial, a5920, trivial⟩

theorem a5922 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0148.g5922 ⟨a5921, a5909, trivial⟩

theorem a5923 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5923 ⟨trivial, trivial, trivial, trivial⟩

theorem a5924 : GoodAt (mkPar 10 4) tab10 [2, 1, 1, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5924 ⟨trivial, a5923, trivial⟩

theorem a5925 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0148.g5925 ⟨trivial, a5924, trivial, trivial, trivial⟩

theorem a5926 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5926 ⟨trivial, trivial, trivial, trivial⟩

theorem a5927 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5927 ⟨trivial, a5926, trivial⟩

theorem a5928 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0148.g5928 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5929 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0148.g5929 ⟨a5928, a5927, a5925, trivial, trivial⟩

theorem a5930 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5930 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5931 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5931 ⟨trivial, trivial, trivial, trivial⟩

theorem a5932 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0148.g5932 ⟨trivial, a5931, a5930, trivial⟩

theorem a5933 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0148.g5933 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5934 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5934 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5935 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0148.g5935 ⟨trivial, trivial, trivial, a5934, trivial, trivial⟩

theorem a5936 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5937 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5937 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5938 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0148.g5938 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5939 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0148.g5939 ⟨a5938, trivial, a5937, trivial⟩

theorem a5940 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5940 ⟨trivial, a5939, trivial⟩

theorem a5941 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5941 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5942 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0148.g5942 ⟨a5941, a5940, a5936, a5935, a5933, trivial, a5932, trivial⟩

theorem a5943 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5943 ⟨a5942, a5929, trivial, trivial⟩

theorem a5944 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0148.g5944 ⟨trivial, trivial, trivial⟩

theorem a5945 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5945 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5946 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5946 ⟨a5945, a5944, trivial, trivial⟩

theorem a5947 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5947 ⟨trivial, trivial, trivial, trivial⟩

theorem a5948 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5948 ⟨trivial, a5947, trivial⟩

theorem a5949 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5949 ⟨trivial, a5948, trivial⟩

theorem a5950 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5950 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5951 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5951 ⟨a5950, a5949, trivial, trivial⟩

theorem a5952 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5952 ⟨trivial, a5951, trivial⟩

theorem a5953 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0148.g5953 ⟨trivial, a5952, trivial, a5946, trivial⟩

theorem a5954 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5955 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0148.g5955 ⟨trivial, trivial, a5954, trivial⟩

theorem a5956 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5956 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5957 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5957 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5958 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5958 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5959 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5959 ⟨trivial, trivial, trivial, trivial⟩

theorem a5960 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5960 ⟨trivial, a5959, trivial⟩

theorem a5961 : GoodAt (mkPar 10 4) tab10 [7, 2, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0149.g5961 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5962 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0149.g5962 ⟨a5961, a5960, a5958, a5957, trivial, trivial, trivial, a5956, trivial⟩

theorem a5963 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0149.g5963 ⟨a5962, a5955, trivial, trivial⟩

theorem a5964 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5964 ⟨trivial, a5963, trivial⟩

theorem a5965 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0149.g5965 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5966 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0149.g5966 ⟨trivial, trivial, trivial, trivial⟩

theorem a5967 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5967 ⟨trivial, a5966, trivial⟩

theorem a5968 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0149.g5968 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5969 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0149.g5969 ⟨a5968, a5967, a5965, trivial, trivial⟩

theorem a5970 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0149.g5970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5971 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0149.g5971 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5972 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0149.g5972 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5973 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5973 ⟨trivial, a5972, trivial⟩

theorem a5974 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0149.g5974 ⟨trivial, a5973, trivial, a5971, trivial⟩

theorem a5975 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0149.g5975 ⟨trivial, trivial, trivial, trivial⟩

theorem a5976 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5976 ⟨trivial, a5975, trivial⟩

theorem a5977 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0149.g5977 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5978 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0149.g5978 ⟨a5977, a5976, trivial, trivial, trivial⟩

theorem a5979 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5979 ⟨trivial, a5978, trivial⟩

theorem a5980 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0149.g5980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5981 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0149.g5981 ⟨a5980, a5979, trivial, a5974, a5970, trivial, trivial, a5969, trivial⟩

theorem a5982 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0149.g5982 ⟨a5981, a5964, a5953, a5943, trivial⟩

theorem a5983 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0149.g5983 ⟨trivial, trivial, trivial⟩

theorem a5984 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0149.g5984 ⟨trivial, trivial, trivial, trivial⟩

theorem a5985 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5985 ⟨trivial, a5984, trivial⟩

theorem a5986 : GoodAt (mkPar 10 4) tab10 [1, 3, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5986 ⟨trivial, trivial, a5985, trivial⟩

theorem a5987 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 3, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0149.g5987 ⟨trivial, trivial, trivial, trivial⟩

theorem a5988 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5988 ⟨trivial, a5987, trivial⟩

theorem a5989 : GoodAt (mkPar 10 4) tab10 [2, 3, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5989 ⟨trivial, a5988, trivial⟩

theorem a5990 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0149.g5990 ⟨trivial, a5989, a5986, a5983, trivial⟩

theorem a5991 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0149.g5991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5992 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0149.g5992 ⟨a5991, trivial, trivial⟩

theorem a5993 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5993 ⟨trivial, a5992, trivial⟩

theorem a5994 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0149.g5994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5995 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0149.g5995 ⟨a5994, a5993, trivial, trivial⟩

theorem a5996 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0149.g5996 ⟨trivial, trivial, trivial⟩

theorem a5997 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5997 ⟨trivial, a5996, trivial⟩

theorem a5998 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0149.g5998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5999 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0149.g5999 ⟨a5998, a5997, trivial, trivial⟩

theorem a6000 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6000 ⟨trivial, a5999, trivial⟩

theorem a6001 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0150.g6001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6002 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0150.g6002 ⟨a6001, a6000, a5995, trivial⟩

theorem a6003 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6003 ⟨trivial, trivial, trivial, trivial⟩

theorem a6004 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6004 ⟨trivial, a6003, trivial⟩

theorem a6005 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0150.g6005 ⟨a6004, trivial⟩

theorem a6006 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6006 ⟨trivial, trivial, trivial, trivial⟩

theorem a6007 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6007 ⟨trivial, trivial, trivial, trivial⟩

theorem a6008 : GoodAt (mkPar 10 4) tab10 [1, 2, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6008 ⟨trivial, a6007, trivial⟩

theorem a6009 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0150.g6009 ⟨trivial, a6008, a6006, trivial⟩

theorem a6010 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0150.g6010 ⟨a6009, a6005, a6002, trivial⟩

theorem a6011 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6011 ⟨trivial, trivial, trivial, trivial⟩

theorem a6012 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0150.g6012 ⟨trivial, trivial, a6011, trivial⟩

theorem a6013 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6013 ⟨trivial, trivial, trivial, trivial⟩

theorem a6014 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6014 ⟨trivial, a6013, trivial⟩

theorem a6015 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0150.g6015 ⟨trivial, a6014, a6012, trivial, trivial⟩

theorem a6016 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0150.g6016 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6017 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0150.g6017 ⟨a6016, trivial, trivial, trivial, trivial⟩

theorem a6018 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6018 ⟨trivial, trivial, trivial, trivial⟩

theorem a6019 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0150.g6019 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6020 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6021 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 62 Block0150.g6021 ⟨a6020, trivial, trivial, trivial, trivial, trivial, a6019, trivial⟩

theorem a6022 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0150.g6022 ⟨a6021, a6018, a6017, trivial⟩

theorem a6023 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6023 ⟨trivial, a6022, trivial⟩

theorem a6024 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0150.g6024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6025 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0150.g6025 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6026 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6027 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0150.g6027 ⟨a6026, a6025, a6024, trivial⟩

theorem a6028 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0150.g6028 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6029 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0150.g6029 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6030 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0150.g6030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6031 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6031 ⟨trivial, a6030, trivial⟩

theorem a6032 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6033 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0150.g6033 ⟨a6032, a6031, trivial, a6029, trivial⟩

theorem a6034 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6034 ⟨trivial, a6033, trivial⟩

theorem a6035 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0150.g6035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6036 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0150.g6036 ⟨a6035, a6034, trivial, a6028, trivial, trivial, a6027, trivial⟩

theorem a6037 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0150.g6037 ⟨a6036, a6023, a6015, trivial, trivial⟩

theorem a6038 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6038 ⟨trivial, trivial, trivial, trivial⟩

theorem a6039 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0150.g6039 ⟨a6038, trivial⟩

theorem a6040 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6040 ⟨trivial, a6039, trivial⟩

theorem a6041 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0151.g6041 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6042 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0151.g6042 ⟨a6041, a6040, trivial, trivial⟩

theorem a6043 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0151.g6043 ⟨trivial, trivial, a6042, trivial⟩

theorem a6044 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6044 ⟨trivial, trivial, trivial, trivial⟩

theorem a6045 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6045 ⟨trivial, a6044, trivial⟩

theorem a6046 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0151.g6046 ⟨trivial, a6045, trivial, trivial⟩

theorem a6047 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6047 ⟨trivial, trivial, trivial, trivial⟩

theorem a6048 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6048 ⟨trivial, a6047, trivial⟩

theorem a6049 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0151.g6049 ⟨trivial, a6048, a6046, trivial⟩

theorem a6050 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0151.g6050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6051 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0151.g6051 ⟨a6050, trivial, trivial, trivial, trivial⟩

theorem a6052 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0151.g6052 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6053 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0151.g6053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6052, trivial⟩

theorem a6054 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0151.g6054 ⟨a6053, trivial, a6051, trivial⟩

theorem a6055 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6055 ⟨trivial, a6054, trivial⟩

theorem a6056 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6056 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6057 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6057 ⟨trivial, trivial, trivial, trivial⟩

theorem a6058 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0151.g6058 ⟨trivial, trivial, a6057, trivial⟩

theorem a6059 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6059 ⟨trivial, trivial, trivial, trivial⟩

theorem a6060 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6061 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6061 ⟨trivial, a6060, trivial⟩

theorem a6062 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0151.g6062 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6063 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0151.g6063 ⟨a6062, a6061, a6059, a6058, trivial, trivial, trivial, a6056, trivial⟩

theorem a6064 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0151.g6064 ⟨a6063, a6055, a6049, trivial, trivial⟩

theorem a6065 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6065 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6066 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6066 ⟨trivial, a6065, trivial⟩

theorem a6067 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0151.g6067 ⟨a6066, a6064, trivial⟩

theorem a6068 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0151.g6068 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6069 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6069 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6070 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0151.g6070 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6071 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0151.g6071 ⟨a6070, trivial, trivial, trivial⟩

theorem a6072 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6072 ⟨trivial, a6071, trivial⟩

theorem a6073 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0151.g6073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6074 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0151.g6074 ⟨a6073, a6072, a6069, a6068, trivial, trivial⟩

theorem a6075 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6076 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0151.g6076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6077 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0151.g6077 ⟨a6076, trivial, trivial, trivial, trivial⟩

theorem a6078 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6078 ⟨trivial, a6077, trivial⟩

theorem a6079 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 3, 0, 5, 3, 0, 3, 2, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0151.g6079 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
