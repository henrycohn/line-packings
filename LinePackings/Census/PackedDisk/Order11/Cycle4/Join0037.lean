module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0148
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0149
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0150
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0151
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0036

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a5920 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5920 ⟨trivial, a5919, trivial⟩

theorem a5921 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5921 ⟨trivial, a5920, trivial⟩

theorem a5922 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5922 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5923 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0148.g5923 ⟨a5922, trivial, trivial, trivial, trivial⟩

theorem a5924 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5924 ⟨trivial, a5923, trivial⟩

theorem a5925 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5926 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5926 ⟨a5925, a5924, trivial, trivial⟩

theorem a5927 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5927 ⟨trivial, a5926, trivial⟩

theorem a5928 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5928 ⟨trivial, a5927, trivial⟩

theorem a5929 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5929 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5930 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5930 ⟨trivial, a5929, trivial⟩

theorem a5931 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0148.g5931 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5932 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5932 ⟨a5931, a5930, trivial, trivial⟩

theorem a5933 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5933 ⟨trivial, a5932, trivial⟩

theorem a5934 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0148.g5934 ⟨trivial, trivial, a5933, trivial⟩

theorem a5935 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5935 ⟨trivial, a5934, trivial⟩

theorem a5936 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5936 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5937 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5937 ⟨trivial, a5936, trivial⟩

theorem a5938 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0148.g5938 ⟨trivial, trivial, a5937, trivial⟩

theorem a5939 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5939 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5940 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5940 ⟨trivial, a5939, trivial⟩

theorem a5941 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0148.g5941 ⟨trivial, a5940, trivial, trivial, trivial, trivial, trivial, trivial, a5938, trivial⟩

theorem a5942 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0148.g5942 ⟨a5941, a5935, trivial, trivial, trivial, trivial, a5928, trivial⟩

theorem a5943 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5943 ⟨a5942, a5921, trivial, trivial⟩

theorem a5944 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5944 ⟨trivial, trivial, trivial, trivial⟩

theorem a5945 : GoodAt (mkPar 11 4) tab11 [1, 4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5945 ⟨trivial, a5944, trivial⟩

theorem a5946 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0148.g5946 ⟨a5945, a5943, trivial⟩

theorem a5947 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0148.g5947 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5948 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0148.g5948 ⟨a5947, trivial, trivial⟩

theorem a5949 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0148.g5949 ⟨a5948, trivial⟩

theorem a5950 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5950 ⟨trivial, a5949, trivial⟩

theorem a5951 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5951 ⟨trivial, a5950, trivial⟩

theorem a5952 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0148.g5952 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5953 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5953 ⟨a5952, a5951, trivial, trivial⟩

theorem a5954 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5954 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5955 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5955 ⟨trivial, a5954, trivial⟩

theorem a5956 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0148.g5956 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5957 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0148.g5957 ⟨a5956, a5955, trivial, trivial, trivial⟩

theorem a5958 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5958 ⟨trivial, a5957, trivial⟩

theorem a5959 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5959 ⟨trivial, a5958, trivial⟩

theorem a5960 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5960 ⟨trivial, a5959, trivial⟩

theorem a5961 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0149.g5961 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5962 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5962 ⟨trivial, a5961, trivial⟩

theorem a5963 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5963 ⟨trivial, a5962, trivial⟩

theorem a5964 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0149.g5964 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5965 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5965 ⟨trivial, a5964, trivial⟩

theorem a5966 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5966 ⟨trivial, trivial, a5965, trivial⟩

theorem a5967 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5967 ⟨trivial, a5966, trivial⟩

theorem a5968 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0149.g5968 ⟨trivial, a5967, trivial, trivial, trivial, trivial, trivial, a5963, trivial⟩

theorem a5969 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0149.g5969 ⟨a5968, a5960, trivial, trivial, trivial⟩

theorem a5970 : GoodAt (mkPar 11 4) tab11 [6, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5970 ⟨trivial, a5969, trivial⟩

theorem a5971 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0149.g5971 ⟨trivial, trivial, trivial⟩

theorem a5972 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0149.g5972 ⟨trivial, a5971, trivial, trivial, trivial⟩

theorem a5973 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0149.g5973 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5974 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5974 ⟨trivial, trivial, a5973, trivial⟩

theorem a5975 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5975 ⟨trivial, trivial, a5974, trivial⟩

theorem a5976 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5976 ⟨trivial, a5975, trivial⟩

theorem a5977 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0149.g5977 ⟨trivial, a5976, trivial, trivial, trivial, trivial⟩

theorem a5978 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5978 ⟨trivial, a5977, trivial⟩

theorem a5979 : GoodAt (mkPar 11 4) tab11 [7, 5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0149.g5979 ⟨trivial, a5978, trivial, trivial, trivial, trivial, trivial, a5972, trivial⟩

theorem a5980 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0149.g5980 ⟨a5979, a5970, trivial, trivial, trivial, trivial, trivial, a5953, trivial⟩

theorem a5981 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0149.g5981 ⟨a5980, a5946, a5912, a5907, trivial, a5905, trivial⟩

theorem a5982 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0149.g5982 ⟨a5981, trivial, trivial⟩

theorem a5983 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0149.g5983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5984 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0149.g5984 ⟨a5983, trivial, trivial, trivial, trivial⟩

theorem a5985 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5985 ⟨trivial, a5984, trivial⟩

theorem a5986 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0149.g5986 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5987 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0149.g5987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5986, trivial⟩

theorem a5988 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0149.g5988 ⟨a5987, a5985, trivial, trivial⟩

theorem a5989 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5989 ⟨trivial, a5988, trivial⟩

theorem a5990 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5990 ⟨trivial, a5989, trivial⟩

theorem a5991 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0149.g5991 ⟨trivial, trivial, trivial⟩

theorem a5992 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5992 ⟨trivial, a5991, trivial⟩

theorem a5993 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5993 ⟨trivial, a5992, trivial⟩

theorem a5994 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5994 ⟨trivial, a5993, trivial⟩

theorem a5995 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0149.g5995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5996 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5996 ⟨trivial, a5995, trivial⟩

theorem a5997 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0149.g5997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5998 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0149.g5998 ⟨a5997, a5996, trivial, trivial⟩

theorem a5999 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5999 ⟨trivial, a5998, trivial⟩

theorem a6000 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6000 ⟨trivial, a5999, trivial⟩

theorem a6001 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6001 ⟨trivial, a6000, trivial⟩

theorem a6002 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0150.g6002 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6003 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6003 ⟨trivial, a6002, trivial⟩

theorem a6004 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0150.g6004 ⟨trivial, trivial, a6003, trivial⟩

theorem a6005 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0150.g6005 ⟨trivial, trivial, trivial⟩

theorem a6006 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0150.g6006 ⟨trivial, trivial, a6005, trivial⟩

theorem a6007 : GoodAt (mkPar 11 4) tab11 [7, 6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6007 ⟨trivial, a6006, trivial⟩

theorem a6008 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0150.g6008 ⟨trivial, a6007, trivial, trivial, trivial, trivial, trivial, trivial, a6004, trivial⟩

theorem a6009 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0150.g6009 ⟨a6008, a6001, a5994, trivial, trivial, trivial, a5990, trivial⟩

theorem a6010 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0150.g6010 ⟨a6009, trivial, trivial⟩

theorem a6011 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6011 ⟨trivial, a6010, trivial⟩

theorem a6012 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6012 ⟨trivial, trivial, trivial, trivial⟩

theorem a6013 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0150.g6013 ⟨a6012, trivial⟩

theorem a6014 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6014 ⟨trivial, a6013, trivial⟩

theorem a6015 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0150.g6015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6014, trivial⟩

theorem a6016 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0150.g6016 ⟨a6015, trivial, trivial⟩

theorem a6017 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6017 ⟨trivial, trivial, trivial, trivial⟩

theorem a6018 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0150.g6018 ⟨trivial, trivial, a6017, trivial⟩

theorem a6019 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6019 ⟨trivial, trivial, trivial, trivial⟩

theorem a6020 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0150.g6020 ⟨trivial, trivial, a6019, trivial⟩

theorem a6021 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0150.g6021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6022 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0150.g6022 ⟨a6021, trivial, trivial⟩

theorem a6023 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6023 ⟨trivial, a6022, trivial⟩

theorem a6024 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6024 ⟨trivial, a6023, trivial⟩

theorem a6025 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6025 ⟨trivial, a6024, trivial⟩

theorem a6026 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0150.g6026 ⟨trivial, trivial, trivial, trivial⟩

theorem a6027 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6027 ⟨trivial, a6026, trivial⟩

theorem a6028 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6028 ⟨trivial, a6027, trivial⟩

theorem a6029 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0150.g6029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6028, trivial⟩

theorem a6030 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0150.g6030 ⟨a6029, a6025, trivial, trivial⟩

theorem a6031 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6031 ⟨trivial, a6030, trivial⟩

theorem a6032 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0150.g6032 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6033 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6033 ⟨trivial, a6032, trivial⟩

theorem a6034 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 7, 6, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6034 ⟨trivial, a6033, trivial⟩

theorem a6035 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6035 ⟨trivial, a6034, trivial⟩

theorem a6036 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0150.g6036 ⟨trivial, a6035, trivial, trivial, trivial⟩

theorem a6037 : GoodAt (mkPar 11 4) tab11 [7, 6, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6037 ⟨trivial, a6036, trivial⟩

theorem a6038 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0150.g6038 ⟨trivial, a6037, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6039 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0150.g6039 ⟨a6038, a6031, a6020, a6018, trivial, trivial, a6016, trivial⟩

theorem a6040 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0151.g6040 ⟨a6039, a6011, trivial, trivial⟩

theorem a6041 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6041 ⟨trivial, trivial, trivial, trivial⟩

theorem a6042 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6042 ⟨trivial, a6041, trivial⟩

theorem a6043 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0151.g6043 ⟨a6042, trivial⟩

theorem a6044 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6044 ⟨trivial, trivial, trivial, trivial⟩

theorem a6045 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6045 ⟨trivial, a6044, trivial⟩

theorem a6046 : GoodAt (mkPar 11 4) tab11 [1, 3, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6046 ⟨trivial, a6045, trivial⟩

theorem a6047 : GoodAt (mkPar 11 4) tab11 [3, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0151.g6047 ⟨a6046, a6043, trivial⟩

theorem a6048 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6048 ⟨trivial, trivial, trivial⟩

theorem a6049 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6049 ⟨trivial, trivial, trivial⟩

theorem a6050 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6050 ⟨trivial, trivial, trivial, trivial⟩

theorem a6051 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6051 ⟨trivial, a6050, trivial⟩

theorem a6052 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6052 ⟨trivial, trivial, trivial, trivial⟩

theorem a6053 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0151.g6053 ⟨a6052, a6051, trivial⟩

theorem a6054 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6054 ⟨trivial, a6053, trivial⟩

theorem a6055 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0151.g6055 ⟨trivial, a6054, a6049, trivial⟩

theorem a6056 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6056 ⟨trivial, trivial, trivial, trivial⟩

theorem a6057 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6057 ⟨trivial, a6056, trivial⟩

theorem a6058 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6058 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6059 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0151.g6059 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a6058, trivial⟩

theorem a6060 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0151.g6060 ⟨a6059, a6057, trivial, trivial, trivial⟩

theorem a6061 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6062 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0151.g6062 ⟨a6061, a6060, trivial⟩

theorem a6063 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6063 ⟨trivial, trivial, trivial⟩

theorem a6064 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0151.g6064 ⟨trivial, trivial, trivial, trivial, trivial, a6063, trivial⟩

theorem a6065 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0151.g6065 ⟨a6064, a6062, trivial⟩

theorem a6066 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6066 ⟨trivial, trivial, trivial, trivial⟩

theorem a6067 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6067 ⟨trivial, trivial, trivial⟩

theorem a6068 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0151.g6068 ⟨trivial, trivial, a6067, trivial⟩

theorem a6069 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6069 ⟨trivial, a6068, trivial⟩

theorem a6070 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0151.g6070 ⟨trivial, a6069, a6066, trivial⟩

theorem a6071 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0151.g6071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6072 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0151.g6072 ⟨a6071, trivial, trivial, trivial, trivial⟩

theorem a6073 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6073 ⟨trivial, a6072, trivial⟩

theorem a6074 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0151.g6074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6075 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0151.g6075 ⟨a6074, trivial, a6073, trivial⟩

theorem a6076 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6076 ⟨trivial, a6075, trivial⟩

theorem a6077 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0151.g6077 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6078 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6078 ⟨trivial, a6077, trivial⟩

theorem a6079 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 2, 1, 0, 2, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0151.g6079 ⟨trivial, trivial, a6078, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
