module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0148
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0149
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0150
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0151
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0036

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a5920 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5920 ⟨trivial, a5919, trivial⟩

theorem a5921 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5921 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5922 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0148.g5922 ⟨a5921, a5920, trivial, trivial, trivial⟩

theorem a5923 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0148.g5923 ⟨trivial, trivial, trivial⟩

theorem a5924 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5924 ⟨trivial, a5923, trivial⟩

theorem a5925 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5925 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5926 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0148.g5926 ⟨a5925, a5924, trivial, trivial, trivial⟩

theorem a5927 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5927 ⟨trivial, a5926, trivial⟩

theorem a5928 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5928 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5929 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0148.g5929 ⟨a5928, a5927, trivial, a5922, trivial⟩

theorem a5930 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0148.g5930 ⟨trivial, trivial, trivial⟩

theorem a5931 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5931 ⟨trivial, a5930, trivial⟩

theorem a5932 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5933 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0148.g5933 ⟨a5932, a5931, trivial, trivial, trivial⟩

theorem a5934 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5934 ⟨trivial, a5933, trivial⟩

theorem a5935 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5935 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5936 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0148.g5936 ⟨trivial, trivial, trivial, trivial, a5935, trivial⟩

theorem a5937 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0148.g5937 ⟨a5936, a5934, a5929, trivial⟩

theorem a5938 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5938 ⟨trivial, trivial, trivial, trivial⟩

theorem a5939 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0148.g5939 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5940 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5940 ⟨a5939, a5938, trivial, trivial⟩

theorem a5941 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5941 ⟨trivial, trivial, trivial, trivial⟩

theorem a5942 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0148.g5942 ⟨trivial, trivial, trivial, trivial⟩

theorem a5943 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0148.g5943 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a5942, trivial⟩

theorem a5944 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0148.g5944 ⟨a5943, a5941, trivial, trivial⟩

theorem a5945 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5945 ⟨trivial, a5944, trivial⟩

theorem a5946 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0148.g5946 ⟨trivial, a5945, trivial, a5940, trivial⟩

theorem a5947 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5947 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5948 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5948 ⟨trivial, a5947, trivial⟩

theorem a5949 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5949 ⟨trivial, a5948, trivial⟩

theorem a5950 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5950 ⟨trivial, a5949, trivial⟩

theorem a5951 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0148.g5951 ⟨trivial, trivial, trivial, trivial, a5950, trivial⟩

theorem a5952 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0148.g5952 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5953 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5953 ⟨trivial, a5952, trivial⟩

theorem a5954 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5954 ⟨trivial, a5953, trivial⟩

theorem a5955 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5955 ⟨trivial, a5954, trivial⟩

theorem a5956 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0148.g5956 ⟨trivial, a5955, trivial⟩

theorem a5957 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0148.g5957 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5958 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0148.g5958 ⟨a5957, a5956, a5951, trivial⟩

theorem a5959 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0148.g5959 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5960 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0149.g5960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5961 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5961 ⟨trivial, a5960, trivial⟩

theorem a5962 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 22 Block0149.g5962 ⟨trivial, a5961, trivial, trivial, a5959, trivial⟩

theorem a5963 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5963 ⟨trivial, a5962, trivial⟩

theorem a5964 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5964 ⟨trivial, trivial, a5963, trivial⟩

theorem a5965 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0149.g5965 ⟨trivial, trivial, trivial, trivial⟩

theorem a5966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0149.g5966 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5967 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5967 ⟨trivial, trivial, a5966, trivial⟩

theorem a5968 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5968 ⟨trivial, a5967, trivial⟩

theorem a5969 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5969 ⟨trivial, a5968, trivial⟩

theorem a5970 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0149.g5970 ⟨trivial, trivial, trivial, trivial⟩

theorem a5971 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0149.g5971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a5970, trivial⟩

theorem a5972 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 22 Block0149.g5972 ⟨a5971, a5969, trivial, a5965, trivial, trivial, a5964, trivial⟩

theorem a5973 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0149.g5973 ⟨a5972, a5958, trivial, trivial⟩

theorem a5974 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5974 ⟨trivial, a5973, trivial⟩

theorem a5975 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0149.g5975 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5976 ⟨trivial, a5975, trivial⟩

theorem a5977 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5977 ⟨trivial, a5976, trivial⟩

theorem a5978 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5978 ⟨trivial, a5977, trivial⟩

theorem a5979 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0149.g5979 ⟨trivial, trivial, trivial, trivial, trivial, a5978, trivial⟩

theorem a5980 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5980 ⟨trivial, trivial, a5979, trivial⟩

theorem a5981 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0149.g5981 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5982 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0149.g5982 ⟨trivial, trivial, trivial, a5981, trivial⟩

theorem a5983 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5983 ⟨trivial, a5982, trivial⟩

theorem a5984 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5984 ⟨trivial, trivial, a5983, trivial⟩

theorem a5985 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5985 ⟨trivial, a5984, trivial⟩

theorem a5986 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0149.g5986 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5987 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0149.g5987 ⟨a5986, trivial⟩

theorem a5988 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5988 ⟨trivial, trivial, a5987, trivial⟩

theorem a5989 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0149.g5989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a5988, trivial⟩

theorem a5990 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0149.g5990 ⟨a5989, a5985, trivial, a5980, trivial, trivial⟩

theorem a5991 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0149.g5991 ⟨trivial, trivial, trivial⟩

theorem a5992 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0149.g5992 ⟨trivial, a5991, trivial, trivial, trivial⟩

theorem a5993 : GoodAt (mkPar 12 5) tab12 [5, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0149.g5993 ⟨trivial, trivial, a5992, trivial⟩

theorem a5994 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0149.g5994 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5995 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0149.g5995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a5996 : GoodAt (mkPar 12 5) tab12 [2, 6, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0149.g5996 ⟨trivial, a5995, trivial⟩

theorem a5997 : GoodAt (mkPar 12 5) tab12 [6, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0149.g5997 ⟨trivial, a5996, trivial, a5994, trivial⟩

theorem a5998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0149.g5998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a5999 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0149.g5999 ⟨trivial, trivial, trivial, a5998, trivial⟩

theorem a6000 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0150.g6000 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6001 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6001 ⟨trivial, a6000, trivial⟩

theorem a6002 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6002 ⟨trivial, a6001, trivial⟩

theorem a6003 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6003 ⟨trivial, a6002, trivial⟩

theorem a6004 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6005 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0150.g6005 ⟨a6004, a6003, a5999, trivial, trivial⟩

theorem a6006 : GoodAt (mkPar 12 5) tab12 [8, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6006 ⟨trivial, a6005, trivial⟩

theorem a6007 : GoodAt (mkPar 12 5) tab12 [0, 9, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0150.g6007 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6008 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0150.g6008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6009 : GoodAt (mkPar 12 5) tab12 [8, 9, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0150.g6009 ⟨a6008, trivial⟩

theorem a6010 : GoodAt (mkPar 12 5) tab12 [9, 7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 254 Block0150.g6010 ⟨a6009, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a6007, trivial⟩

theorem a6011 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 158 Block0150.g6011 ⟨a6010, a6006, trivial, a5997, a5993, trivial, trivial, trivial, trivial, a5990, trivial⟩

theorem a6012 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0150.g6012 ⟨a6011, a5974, a5946, a5937, a5918, trivial, trivial, a5914, trivial⟩

theorem a6013 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0150.g6013 ⟨a6012, a5868, trivial, trivial⟩

theorem a6014 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 0, 0, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6014 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6015 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0150.g6015 ⟨a6014, trivial, trivial, trivial, trivial⟩

theorem a6016 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6016 ⟨trivial, a6015, trivial⟩

theorem a6017 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6017 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0150.g6018 ⟨a6017, a6016, trivial, trivial, trivial⟩

theorem a6019 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6019 ⟨trivial, a6018, trivial⟩

theorem a6020 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0150.g6020 ⟨a6019, trivial⟩

theorem a6021 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6022 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0150.g6022 ⟨a6021, trivial, trivial, trivial, trivial⟩

theorem a6023 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6023 ⟨trivial, a6022, trivial⟩

theorem a6024 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6025 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0150.g6025 ⟨a6024, a6023, trivial, trivial, trivial⟩

theorem a6026 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6026 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6027 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0150.g6027 ⟨a6026, trivial, trivial, trivial, trivial⟩

theorem a6028 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6028 ⟨trivial, a6027, trivial⟩

theorem a6029 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0150.g6029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6030 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0150.g6030 ⟨a6029, a6028, trivial, trivial, trivial⟩

theorem a6031 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6031 ⟨trivial, a6030, trivial⟩

theorem a6032 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0150.g6032 ⟨trivial, a6031, a6025, trivial⟩

theorem a6033 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0150.g6033 ⟨a6032, a6020, trivial⟩

theorem a6034 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0150.g6034 ⟨trivial, trivial, trivial⟩

theorem a6035 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6035 ⟨trivial, a6034, trivial⟩

theorem a6036 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0150.g6036 ⟨trivial, a6035, trivial⟩

theorem a6037 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0150.g6037 ⟨trivial, trivial, trivial⟩

theorem a6038 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0150.g6038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6039 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0150.g6039 ⟨a6038, trivial, a6037, trivial⟩

theorem a6040 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6040 ⟨trivial, trivial, trivial⟩

theorem a6041 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6041 ⟨trivial, trivial, trivial⟩

theorem a6042 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6042 ⟨trivial, a6041, trivial⟩

theorem a6043 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6044 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0151.g6044 ⟨trivial, trivial, trivial, trivial, trivial, a6043, trivial⟩

theorem a6045 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0151.g6045 ⟨a6044, a6042, a6040, trivial, trivial, a6039, trivial⟩

theorem a6046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0151.g6046 ⟨a6045, a6036, trivial, trivial⟩

theorem a6047 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6047 ⟨trivial, trivial, trivial, trivial⟩

theorem a6048 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0151.g6048 ⟨a6047, trivial, a6046, trivial⟩

theorem a6049 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6049 ⟨trivial, trivial, trivial⟩

theorem a6050 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6050 ⟨trivial, a6049, trivial⟩

theorem a6051 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6051 ⟨trivial, a6050, trivial⟩

theorem a6052 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6052 ⟨trivial, trivial, trivial⟩

theorem a6053 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0151.g6053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6054 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0151.g6054 ⟨a6053, trivial, a6052, trivial⟩

theorem a6055 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6055 ⟨trivial, trivial, trivial⟩

theorem a6056 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6056 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6057 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0151.g6057 ⟨trivial, trivial, trivial, trivial, trivial, a6056, trivial⟩

theorem a6058 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 22 Block0151.g6058 ⟨a6057, trivial, a6055, trivial, trivial, a6054, trivial⟩

theorem a6059 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0151.g6059 ⟨a6058, a6051, trivial, trivial⟩

theorem a6060 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6060 ⟨trivial, a6059, trivial⟩

theorem a6061 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0151.g6061 ⟨trivial, trivial, trivial, trivial⟩

theorem a6062 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6062 ⟨trivial, trivial, trivial⟩

theorem a6063 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0151.g6063 ⟨trivial, a6062, trivial, a6061, trivial⟩

theorem a6064 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0151.g6064 ⟨a6063, a6060, a6048, trivial⟩

theorem a6065 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6065 ⟨trivial, trivial, trivial⟩

theorem a6066 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6066 ⟨trivial, a6065, trivial⟩

theorem a6067 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6067 ⟨trivial, a6066, trivial⟩

theorem a6068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0151.g6068 ⟨trivial, trivial, trivial⟩

theorem a6069 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6069 ⟨trivial, a6068, trivial⟩

theorem a6070 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0151.g6070 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a6071 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0151.g6071 ⟨a6070, a6069, trivial, a6067, trivial⟩

theorem a6072 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0151.g6072 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6073 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0151.g6073 ⟨a6072, trivial, trivial, trivial, trivial, trivial⟩

theorem a6074 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6074 ⟨trivial, a6073, trivial⟩

theorem a6075 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6075 ⟨trivial, a6074, trivial⟩

theorem a6076 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0151.g6076 ⟨trivial, a6075, trivial⟩

theorem a6077 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0151.g6077 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a6078 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 14 Block0151.g6078 ⟨a6077, trivial, trivial, trivial, a6076, trivial⟩

theorem a6079 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 2, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0151.g6079 ⟨a6078, a6071, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
