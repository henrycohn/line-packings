module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0824
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0825
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0826
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0827
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0204
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0205

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a32960 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0824.g32960 ⟨trivial, a32959, trivial, trivial, trivial, trivial, trivial⟩

theorem a32961 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0824.g32961 ⟨a32960, a32958, a32953, a32946, trivial, trivial, a32945, trivial⟩

theorem a32962 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0824.g32962 ⟨a32961, a32939, a32915, a32893, trivial, trivial, a32888, trivial⟩

theorem a32963 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0824.g32963 ⟨a32962, a32862, a32764, trivial, a32717, trivial⟩

theorem a32964 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0824.g32964 ⟨a32963, a32640, trivial⟩

theorem a32965 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0824.g32965 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32966 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0824.g32966 ⟨a32965, trivial, trivial, trivial⟩

theorem a32967 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0824.g32967 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32968 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0824.g32968 ⟨a32967, a32966, trivial⟩

theorem a32969 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0824.g32969 ⟨trivial, a32968, trivial⟩

theorem a32970 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0824.g32970 ⟨trivial, a32969, trivial⟩

theorem a32971 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0824.g32971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32972 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0824.g32972 ⟨a32971, trivial, trivial, trivial⟩

theorem a32973 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0824.g32973 ⟨trivial, a32972, trivial⟩

theorem a32974 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0824.g32974 ⟨trivial, a32973, trivial, trivial⟩

theorem a32975 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0824.g32975 ⟨trivial, trivial, trivial, trivial⟩

theorem a32976 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0824.g32976 ⟨trivial, a32975, trivial⟩

theorem a32977 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0824.g32977 ⟨a32976, trivial⟩

theorem a32978 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0824.g32978 ⟨trivial, trivial, trivial, trivial⟩

theorem a32979 : GoodAt (mkPar 11 4) tab11 [3, 4, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0824.g32979 ⟨trivial, trivial, trivial, trivial⟩

theorem a32980 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 54 Block0824.g32980 ⟨trivial, trivial, a32979, trivial, trivial, a32978, trivial⟩

theorem a32981 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 3 Block0824.g32981 ⟨a32980, a32977, a32974, trivial, trivial, trivial⟩

theorem a32982 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0824.g32982 ⟨a32981, a32970, trivial, trivial⟩

theorem a32983 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0824.g32983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32984 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0824.g32984 ⟨a32983, trivial, trivial, trivial⟩

theorem a32985 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0824.g32985 ⟨trivial, trivial, trivial⟩

theorem a32986 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0824.g32986 ⟨trivial, a32985, trivial, trivial⟩

theorem a32987 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0824.g32987 ⟨trivial, a32986, trivial⟩

theorem a32988 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0824.g32988 ⟨trivial, a32987, trivial⟩

theorem a32989 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0824.g32989 ⟨trivial, trivial, trivial⟩

theorem a32990 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0824.g32990 ⟨trivial, a32989, trivial⟩

theorem a32991 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0824.g32991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32992 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0824.g32992 ⟨a32991, a32990, trivial, trivial, trivial⟩

theorem a32993 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0824.g32993 ⟨a32992, trivial⟩

theorem a32994 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0824.g32994 ⟨trivial, trivial, trivial, trivial⟩

theorem a32995 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 111 Block0824.g32995 ⟨trivial, trivial, a32994, trivial, trivial, trivial, trivial, trivial⟩

theorem a32996 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0824.g32996 ⟨a32995, a32993, a32988, trivial, a32984, trivial⟩

theorem a32997 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0824.g32997 ⟨a32996, a32982, trivial⟩

theorem a32998 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0824.g32998 ⟨trivial, trivial, trivial, trivial⟩

theorem a32999 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0824.g32999 ⟨trivial, a32998, trivial⟩

theorem a33000 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0825.g33000 ⟨trivial, a32999, trivial⟩

theorem a33001 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0825.g33001 ⟨a33000, a32997, trivial⟩

theorem a33002 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0825.g33002 ⟨a33001, a32964, trivial⟩

theorem a33003 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0825.g33003 ⟨trivial, trivial, trivial, trivial⟩

theorem a33004 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0825.g33004 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33005 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0825.g33005 ⟨a33004, a33003, trivial⟩

theorem a33006 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0825.g33006 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33007 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0825.g33007 ⟨a33006, trivial, trivial, trivial⟩

theorem a33008 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0825.g33008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33009 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0825.g33009 ⟨a33008, a33007, trivial⟩

theorem a33010 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0825.g33010 ⟨trivial, a33009, trivial⟩

theorem a33011 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0825.g33011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33012 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0825.g33012 ⟨a33011, a33010, trivial, a33005, trivial⟩

theorem a33013 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0825.g33013 ⟨trivial, trivial, trivial⟩

theorem a33014 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0825.g33014 ⟨trivial, trivial, trivial, a33013, trivial⟩

theorem a33015 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0825.g33015 ⟨a33014, a33012, trivial⟩

theorem a33016 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0825.g33016 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33017 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0825.g33017 ⟨trivial, trivial, trivial, a33016, trivial⟩

theorem a33018 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0825.g33018 ⟨trivial, trivial, trivial⟩

theorem a33019 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0825.g33019 ⟨trivial, trivial, trivial, trivial⟩

theorem a33020 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0825.g33020 ⟨trivial, trivial, trivial, trivial⟩

theorem a33021 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0825.g33021 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33022 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0825.g33022 ⟨a33021, trivial, a33020, trivial⟩

theorem a33023 : GoodAt (mkPar 11 4) tab11 [2, 1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0825.g33023 ⟨trivial, a33022, trivial⟩

theorem a33024 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0825.g33024 ⟨trivial, a33023, trivial, a33019, trivial⟩

theorem a33025 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0825.g33025 ⟨trivial, trivial, trivial, trivial⟩

theorem a33026 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0825.g33026 ⟨trivial, a33025, trivial⟩

theorem a33027 : GoodAt (mkPar 11 4) tab11 [3, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0825.g33027 ⟨trivial, a33026, trivial⟩

theorem a33028 : GoodAt (mkPar 11 4) tab11 [4, 2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0825.g33028 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33029 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 4 Block0825.g33029 ⟨a33028, a33027, trivial, a33024, a33018, trivial⟩

theorem a33030 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0825.g33030 ⟨trivial, trivial, trivial, trivial⟩

theorem a33031 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0825.g33031 ⟨trivial, a33030, trivial⟩

theorem a33032 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0825.g33032 ⟨trivial, trivial, trivial, trivial⟩

theorem a33033 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0825.g33033 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33034 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0825.g33034 ⟨a33033, a33032, trivial⟩

theorem a33035 : GoodAt (mkPar 11 4) tab11 [2, 3, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0825.g33035 ⟨trivial, a33034, trivial⟩

theorem a33036 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0825.g33036 ⟨trivial, a33035, trivial, a33031, trivial⟩

theorem a33037 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0825.g33037 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33038 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0825.g33038 ⟨trivial, a33037, trivial⟩

theorem a33039 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0825.g33039 ⟨trivial, a33038, trivial, trivial, trivial, trivial⟩

theorem a33040 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0826.g33040 ⟨trivial, trivial, a33039, trivial⟩

theorem a33041 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0826.g33041 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33042 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0826.g33042 ⟨trivial, trivial, trivial, a33041, trivial⟩

theorem a33043 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0826.g33043 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33044 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0826.g33044 ⟨trivial, a33043, trivial⟩

theorem a33045 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0826.g33045 ⟨trivial, a33044, trivial, trivial, trivial, trivial, trivial⟩

theorem a33046 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 4 Block0826.g33046 ⟨a33045, trivial, a33042, a33040, trivial⟩

theorem a33047 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0826.g33047 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33048 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0826.g33048 ⟨trivial, trivial, trivial, trivial, a33047, trivial⟩

theorem a33049 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0826.g33049 ⟨a33048, a33046, trivial⟩

theorem a33050 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0826.g33050 ⟨trivial, a33049, trivial⟩

theorem a33051 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0826.g33051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33052 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0826.g33052 ⟨trivial, a33051, trivial⟩

theorem a33053 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0826.g33053 ⟨trivial, a33052, trivial, trivial, trivial, trivial, trivial⟩

theorem a33054 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0826.g33054 ⟨trivial, trivial, a33053, trivial⟩

theorem a33055 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0826.g33055 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33056 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 12 Block0826.g33056 ⟨trivial, trivial, a33055, a33054, trivial⟩

theorem a33057 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0826.g33057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33058 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0826.g33058 ⟨a33057, trivial, a33056, trivial⟩

theorem a33059 : GoodAt (mkPar 11 4) tab11 [2, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0826.g33059 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33060 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 3, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0826.g33060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33061 : GoodAt (mkPar 11 4) tab11 [2, 1, 3, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0826.g33061 ⟨a33060, trivial⟩

theorem a33062 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0826.g33062 ⟨trivial, a33061, trivial, trivial, trivial⟩

theorem a33063 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 29 Block0826.g33063 ⟨trivial, trivial, trivial, a33062, trivial, trivial⟩

theorem a33064 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0826.g33064 ⟨trivial, trivial, trivial, trivial⟩

theorem a33065 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0826.g33065 ⟨trivial, trivial, trivial, trivial⟩

theorem a33066 : GoodAt (mkPar 11 4) tab11 [2, 4, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0826.g33066 ⟨trivial, a33065, trivial⟩

theorem a33067 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0826.g33067 ⟨trivial, a33066, trivial, a33064, trivial⟩

theorem a33068 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0826.g33068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33069 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0826.g33069 ⟨trivial, trivial, trivial, a33068, trivial⟩

theorem a33070 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0826.g33070 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33071 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 12 Block0826.g33071 ⟨trivial, trivial, a33070, a33069, trivial⟩

theorem a33072 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0826.g33072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33073 : GoodAt (mkPar 11 4) tab11 [1, 0, 6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0826.g33073 ⟨trivial, a33072, trivial⟩

theorem a33074 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0826.g33074 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33075 : GoodAt (mkPar 11 4) tab11 [0, 6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0826.g33075 ⟨a33074, a33073, a33071, trivial⟩

theorem a33076 : GoodAt (mkPar 11 4) tab11 [6, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0826.g33076 ⟨trivial, a33075, trivial⟩

theorem a33077 : GoodAt (mkPar 11 4) tab11 [0, 7, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0826.g33077 ⟨trivial, trivial, trivial, trivial⟩

theorem a33078 : GoodAt (mkPar 11 4) tab11 [0, 6, 7, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0826.g33078 ⟨trivial, trivial, trivial, trivial⟩

theorem a33079 : GoodAt (mkPar 11 4) tab11 [6, 7, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0826.g33079 ⟨a33078, trivial⟩

theorem a33080 : GoodAt (mkPar 11 4) tab11 [7, 5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 62 Block0827.g33080 ⟨a33079, trivial, trivial, trivial, trivial, trivial, a33077, trivial⟩

theorem a33081 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 34 Block0827.g33081 ⟨a33080, a33076, trivial, a33067, a33063, a33059, trivial, a33058, trivial⟩

theorem a33082 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 1 Block0827.g33082 ⟨a33081, a33050, a33036, a33029, a33017, trivial, trivial⟩

theorem a33083 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0827.g33083 ⟨a33082, a33015, trivial, trivial⟩

theorem a33084 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0827.g33084 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33085 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33085 ⟨trivial, a33084, trivial⟩

theorem a33086 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0827.g33086 ⟨trivial, trivial, trivial, trivial⟩

theorem a33087 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 13 Block0827.g33087 ⟨trivial, trivial, a33086, trivial, trivial⟩

theorem a33088 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33088 ⟨trivial, a33087, trivial⟩

theorem a33089 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0827.g33089 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33090 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0827.g33090 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33091 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0827.g33091 ⟨trivial, trivial, a33090, trivial⟩

theorem a33092 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33092 ⟨trivial, a33091, trivial⟩

theorem a33093 : GoodAt (mkPar 11 4) tab11 [7, 2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 10 1023 Block0827.g33093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33094 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 8 54 Block0827.g33094 ⟨a33093, a33092, trivial, trivial, a33089, trivial, trivial, a33088, trivial⟩

theorem a33095 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0827.g33095 ⟨a33094, a33085, trivial, trivial⟩

theorem a33096 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0827.g33096 ⟨trivial, trivial, trivial, trivial⟩

theorem a33097 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0827.g33097 ⟨trivial, trivial, trivial⟩

theorem a33098 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33098 ⟨trivial, a33097, trivial⟩

theorem a33099 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0827.g33099 ⟨trivial, a33098, trivial, trivial⟩

theorem a33100 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33100 ⟨trivial, a33099, trivial⟩

theorem a33101 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0827.g33101 ⟨trivial, a33100, trivial, a33096, trivial⟩

theorem a33102 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0827.g33102 ⟨trivial, trivial, trivial, trivial⟩

theorem a33103 : GoodAt (mkPar 11 4) tab11 [2, 2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33103 ⟨trivial, a33102, trivial⟩

theorem a33104 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0827.g33104 ⟨trivial, a33103, trivial, a33101, trivial⟩

theorem a33105 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0827.g33105 ⟨trivial, trivial, trivial⟩

theorem a33106 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33106 ⟨trivial, a33105, trivial⟩

theorem a33107 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0827.g33107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33108 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0827.g33108 ⟨a33107, a33106, trivial, trivial, trivial⟩

theorem a33109 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0827.g33109 ⟨trivial, trivial, trivial, trivial⟩

theorem a33110 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0827.g33110 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33111 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0827.g33111 ⟨a33110, a33109, trivial⟩

theorem a33112 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33112 ⟨trivial, a33111, trivial⟩

theorem a33113 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0827.g33113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33114 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0827.g33114 ⟨a33113, a33112, trivial, trivial, trivial⟩

theorem a33115 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0827.g33115 ⟨trivial, a33114, trivial⟩

theorem a33116 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0827.g33116 ⟨trivial, a33115, trivial, a33108, trivial⟩

theorem a33117 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0827.g33117 ⟨trivial, trivial, trivial⟩

theorem a33118 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0827.g33118 ⟨trivial, trivial, trivial, trivial⟩

theorem a33119 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 4, 1, 0, 3, 0, 4, 5, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0827.g33119 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
