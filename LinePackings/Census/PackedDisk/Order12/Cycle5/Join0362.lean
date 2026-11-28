module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1448
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1449
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1450
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1451
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0361

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a57920 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1448.g57920 ⟨a57919, trivial, trivial, trivial, trivial, trivial⟩

theorem a57921 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1448.g57921 ⟨a57920, trivial, trivial⟩

theorem a57922 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1448.g57922 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57923 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1448.g57923 ⟨a57922, a57921, trivial⟩

theorem a57924 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57924 ⟨trivial, a57923, trivial⟩

theorem a57925 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1448.g57925 ⟨trivial, trivial, trivial⟩

theorem a57926 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57926 ⟨trivial, a57925, trivial⟩

theorem a57927 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1448.g57927 ⟨trivial, a57926, trivial, trivial⟩

theorem a57928 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1448.g57928 ⟨trivial, trivial, trivial, a57927, trivial⟩

theorem a57929 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1448.g57929 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57930 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1448.g57930 ⟨a57929, trivial, trivial⟩

theorem a57931 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57931 ⟨trivial, a57930, trivial⟩

theorem a57932 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1448.g57932 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57933 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1448.g57933 ⟨a57932, a57931, trivial, trivial⟩

theorem a57934 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57934 ⟨trivial, a57933, trivial⟩

theorem a57935 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57935 ⟨trivial, a57934, trivial⟩

theorem a57936 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57936 ⟨trivial, a57935, trivial⟩

theorem a57937 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1448.g57937 ⟨trivial, trivial, trivial⟩

theorem a57938 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57938 ⟨trivial, a57937, trivial⟩

theorem a57939 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1448.g57939 ⟨trivial, a57938, trivial, trivial⟩

theorem a57940 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1448.g57940 ⟨trivial, trivial, a57939, trivial⟩

theorem a57941 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57941 ⟨trivial, a57940, trivial⟩

theorem a57942 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1448.g57942 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57943 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1448.g57943 ⟨trivial, trivial, a57942, trivial⟩

theorem a57944 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57944 ⟨trivial, a57943, trivial⟩

theorem a57945 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57945 ⟨trivial, a57944, trivial⟩

theorem a57946 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 447 Block1448.g57946 ⟨trivial, trivial, a57945, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57947 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 30 Block1448.g57947 ⟨a57946, a57941, a57936, trivial, trivial, trivial, trivial, a57928, trivial⟩

theorem a57948 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1448.g57948 ⟨a57947, a57924, trivial, trivial, a57918, trivial⟩

theorem a57949 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1448.g57949 ⟨a57948, trivial, trivial⟩

theorem a57950 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57950 ⟨trivial, a57949, trivial⟩

theorem a57951 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1448.g57951 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57952 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1448.g57952 ⟨a57951, trivial, trivial, trivial⟩

theorem a57953 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57953 ⟨trivial, a57952, trivial⟩

theorem a57954 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1448.g57954 ⟨trivial, a57953, trivial⟩

theorem a57955 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1448.g57955 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57956 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1448.g57956 ⟨a57955, trivial, trivial, a57954, trivial⟩

theorem a57957 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1448.g57957 ⟨a57956, trivial, trivial⟩

theorem a57958 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1448.g57958 ⟨trivial, trivial, trivial, trivial⟩

theorem a57959 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1448.g57959 ⟨trivial, trivial, trivial, trivial, a57958, trivial⟩

theorem a57960 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1449.g57960 ⟨a57959, a57957, trivial⟩

theorem a57961 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57961 ⟨trivial, a57960, trivial⟩

theorem a57962 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1449.g57962 ⟨trivial, trivial, trivial, trivial⟩

theorem a57963 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1449.g57963 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57964 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1449.g57964 ⟨a57963, trivial, trivial⟩

theorem a57965 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1449.g57965 ⟨trivial, trivial, a57964, trivial⟩

theorem a57966 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57966 ⟨trivial, a57965, trivial⟩

theorem a57967 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1449.g57967 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57968 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57968 ⟨trivial, a57967, trivial⟩

theorem a57969 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 10 767 Block1449.g57969 ⟨trivial, a57968, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57970 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1449.g57970 ⟨a57969, a57966, trivial, trivial, trivial, trivial, a57962, trivial⟩

theorem a57971 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1449.g57971 ⟨a57970, a57961, trivial, trivial⟩

theorem a57972 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1449.g57972 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57973 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1449.g57973 ⟨a57972, trivial, trivial⟩

theorem a57974 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1449.g57974 ⟨trivial, trivial, a57973, trivial⟩

theorem a57975 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1449.g57975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1449.g57976 ⟨a57975, trivial, trivial, trivial⟩

theorem a57977 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57977 ⟨trivial, a57976, trivial⟩

theorem a57978 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57978 ⟨trivial, a57977, trivial⟩

theorem a57979 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1449.g57979 ⟨trivial, trivial, trivial⟩

theorem a57980 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57980 ⟨trivial, a57979, trivial⟩

theorem a57981 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1449.g57981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57982 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1449.g57982 ⟨a57981, a57980, trivial, trivial, a57978, trivial⟩

theorem a57983 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1449.g57983 ⟨a57982, trivial, trivial⟩

theorem a57984 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1449.g57984 ⟨trivial, trivial, trivial, trivial⟩

theorem a57985 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1449.g57985 ⟨trivial, trivial, trivial, trivial, a57984, trivial⟩

theorem a57986 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1449.g57986 ⟨a57985, a57983, trivial⟩

theorem a57987 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57987 ⟨trivial, a57986, trivial⟩

theorem a57988 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1449.g57988 ⟨trivial, trivial, trivial, trivial⟩

theorem a57989 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1449.g57989 ⟨trivial, trivial, trivial⟩

theorem a57990 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57990 ⟨trivial, a57989, trivial⟩

theorem a57991 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57991 ⟨trivial, a57990, trivial⟩

theorem a57992 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1449.g57992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57993 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1449.g57993 ⟨a57992, a57991, trivial, trivial⟩

theorem a57994 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1449.g57994 ⟨trivial, trivial, a57993, trivial⟩

theorem a57995 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57995 ⟨trivial, a57994, trivial⟩

theorem a57996 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1449.g57996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a57997 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1449.g57997 ⟨trivial, a57996, trivial⟩

theorem a57998 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1449.g57998 ⟨trivial, a57997, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a57999 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1449.g57999 ⟨a57998, a57995, trivial, trivial, trivial, a57988, trivial⟩

theorem a58000 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1450.g58000 ⟨a57999, a57987, trivial, trivial⟩

theorem a58001 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58001 ⟨trivial, a58000, trivial⟩

theorem a58002 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1450.g58002 ⟨trivial, trivial, trivial⟩

theorem a58003 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1450.g58003 ⟨trivial, trivial, a58002, trivial⟩

theorem a58004 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58004 ⟨trivial, a58003, trivial⟩

theorem a58005 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1450.g58005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58006 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1450.g58006 ⟨a58005, a58004, trivial, trivial, trivial⟩

theorem a58007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1450.g58007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58008 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1450.g58008 ⟨a58007, trivial, trivial⟩

theorem a58009 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1450.g58009 ⟨trivial, trivial, a58008, trivial⟩

theorem a58010 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58010 ⟨trivial, a58009, trivial⟩

theorem a58011 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1450.g58011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58012 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1450.g58012 ⟨a58011, a58010, trivial, trivial, trivial⟩

theorem a58013 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58013 ⟨trivial, a58012, trivial⟩

theorem a58014 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1450.g58014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58015 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58015 ⟨trivial, a58014, trivial⟩

theorem a58016 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1450.g58016 ⟨trivial, a58015, trivial, trivial, trivial, trivial⟩

theorem a58017 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58017 ⟨trivial, a58016, trivial⟩

theorem a58018 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1450.g58018 ⟨trivial, a58017, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58019 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1450.g58019 ⟨a58018, a58013, trivial, trivial, trivial, trivial, trivial, a58006, trivial⟩

theorem a58020 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 6 Block1450.g58020 ⟨a58019, a58001, a57974, trivial, trivial, a57971, trivial⟩

theorem a58021 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1450.g58021 ⟨a58020, a57950, a57915, trivial⟩

theorem a58022 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1450.g58022 ⟨trivial, trivial, trivial⟩

theorem a58023 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1450.g58023 ⟨trivial, trivial, trivial, trivial, a58022, trivial⟩

theorem a58024 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1450.g58024 ⟨a58023, trivial, trivial, trivial⟩

theorem a58025 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1450.g58025 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58026 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58026 ⟨trivial, a58025, trivial⟩

theorem a58027 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1450.g58027 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58028 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1450.g58028 ⟨a58027, a58026, trivial, trivial, trivial⟩

theorem a58029 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1450.g58029 ⟨a58028, a58024, trivial⟩

theorem a58030 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1450.g58030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58031 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58031 ⟨trivial, a58030, trivial⟩

theorem a58032 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1450.g58032 ⟨trivial, trivial, trivial, trivial⟩

theorem a58033 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1450.g58033 ⟨trivial, trivial, trivial, trivial, trivial, a58032, trivial⟩

theorem a58034 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1450.g58034 ⟨a58033, trivial, trivial, a58031, trivial⟩

theorem a58035 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1450.g58035 ⟨a58034, a58029, trivial⟩

theorem a58036 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1450.g58036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58037 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1450.g58037 ⟨a58036, trivial, trivial⟩

theorem a58038 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1450.g58038 ⟨trivial, trivial, trivial⟩

theorem a58039 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1450.g58039 ⟨trivial, a58038, trivial⟩

theorem a58040 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1451.g58040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58041 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1451.g58041 ⟨a58040, a58039, a58037, trivial⟩

theorem a58042 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1451.g58042 ⟨trivial, trivial, trivial, trivial⟩

theorem a58043 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58043 ⟨trivial, a58042, trivial⟩

theorem a58044 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58044 ⟨trivial, a58043, trivial⟩

theorem a58045 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1451.g58045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58046 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1451.g58046 ⟨trivial, trivial, trivial, trivial⟩

theorem a58047 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58047 ⟨trivial, a58046, trivial⟩

theorem a58048 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1451.g58048 ⟨trivial, a58047, trivial, trivial, trivial, trivial, a58045, trivial⟩

theorem a58049 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1451.g58049 ⟨a58048, a58044, trivial, trivial, a58041, trivial⟩

theorem a58050 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1451.g58050 ⟨a58049, a58035, trivial⟩

theorem a58051 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1451.g58051 ⟨trivial, trivial, trivial⟩

theorem a58052 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1451.g58052 ⟨trivial, trivial, trivial, trivial, a58051, trivial⟩

theorem a58053 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1451.g58053 ⟨a58052, trivial, trivial, trivial⟩

theorem a58054 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1451.g58054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1451.g58055 ⟨a58054, trivial, trivial, trivial, trivial⟩

theorem a58056 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1451.g58056 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58057 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58057 ⟨trivial, a58056, trivial⟩

theorem a58058 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1451.g58058 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a58059 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1451.g58059 ⟨trivial, trivial, trivial, trivial, trivial, a58058, trivial⟩

theorem a58060 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1451.g58060 ⟨a58059, a58057, trivial, trivial, a58055, trivial⟩

theorem a58061 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1451.g58061 ⟨a58060, a58053, trivial⟩

theorem a58062 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58062 ⟨trivial, a58061, trivial⟩

theorem a58063 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1451.g58063 ⟨trivial, trivial, trivial⟩

theorem a58064 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1451.g58064 ⟨trivial, trivial, a58063, trivial⟩

theorem a58065 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1451.g58065 ⟨a58064, a58062, trivial⟩

theorem a58066 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1451.g58066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a58067 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58067 ⟨trivial, a58066, trivial⟩

theorem a58068 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1451.g58068 ⟨trivial, trivial, trivial⟩

theorem a58069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 5 30 Block1451.g58069 ⟨trivial, trivial, trivial, trivial, a58068, trivial⟩

theorem a58070 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1451.g58070 ⟨a58069, a58067, trivial⟩

theorem a58071 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1451.g58071 ⟨trivial, trivial, trivial⟩

theorem a58072 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58072 ⟨trivial, a58071, trivial⟩

theorem a58073 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58073 ⟨trivial, a58072, trivial⟩

theorem a58074 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1451.g58074 ⟨trivial, trivial, trivial, trivial⟩

theorem a58075 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1451.g58075 ⟨trivial, trivial, trivial, trivial⟩

theorem a58076 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1451.g58076 ⟨trivial, a58075, trivial⟩

theorem a58077 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1451.g58077 ⟨trivial, a58076, trivial, trivial, trivial, a58074, trivial⟩

theorem a58078 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1451.g58078 ⟨a58077, a58073, a58070, trivial⟩

theorem a58079 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 3, 3, 1, 0, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1451.g58079 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
