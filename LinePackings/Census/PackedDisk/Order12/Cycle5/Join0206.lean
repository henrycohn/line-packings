module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0824
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0825
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0826
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0827
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0204
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0205

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a32960 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0824.g32960 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32961 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0824.g32961 ⟨trivial, trivial, a32960, trivial⟩

theorem a32962 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0824.g32962 ⟨trivial, a32961, trivial, trivial⟩

theorem a32963 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0824.g32963 ⟨trivial, a32962, trivial⟩

theorem a32964 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0824.g32964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32965 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0824.g32965 ⟨a32964, a32963, a32959, a32957, trivial⟩

theorem a32966 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0824.g32966 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0824.g32967 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32968 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0824.g32968 ⟨trivial, a32967, trivial⟩

theorem a32969 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0824.g32969 ⟨trivial, a32968, a32966, trivial⟩

theorem a32970 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0824.g32970 ⟨trivial, trivial, a32969, trivial⟩

theorem a32971 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0824.g32971 ⟨trivial, trivial, a32970, trivial, trivial⟩

theorem a32972 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0824.g32972 ⟨trivial, trivial, trivial, trivial⟩

theorem a32973 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0824.g32973 ⟨trivial, a32972, trivial⟩

theorem a32974 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0824.g32974 ⟨trivial, a32973, trivial, trivial, trivial⟩

theorem a32975 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0824.g32975 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32976 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0824.g32976 ⟨trivial, a32975, trivial⟩

theorem a32977 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0824.g32977 ⟨trivial, a32976, trivial, a32974, trivial⟩

theorem a32978 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0824.g32978 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32979 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0824.g32979 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32980 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0824.g32980 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32981 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0824.g32981 ⟨a32980, trivial, a32979, trivial⟩

theorem a32982 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0824.g32982 ⟨trivial, a32981, trivial⟩

theorem a32983 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0824.g32983 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32984 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0824.g32984 ⟨a32983, a32982, a32978, trivial, trivial⟩

theorem a32985 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0824.g32985 ⟨trivial, trivial, trivial, trivial⟩

theorem a32986 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0824.g32986 ⟨trivial, trivial, a32985, trivial⟩

theorem a32987 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0824.g32987 ⟨trivial, trivial, trivial, trivial⟩

theorem a32988 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0824.g32988 ⟨trivial, a32987, trivial⟩

theorem a32989 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0824.g32989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32990 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0824.g32990 ⟨a32989, a32988, a32986, trivial, trivial⟩

theorem a32991 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0824.g32991 ⟨trivial, a32990, trivial⟩

theorem a32992 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0824.g32992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32993 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0824.g32993 ⟨a32992, a32991, trivial, a32984, trivial⟩

theorem a32994 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0824.g32994 ⟨trivial, a32993, trivial⟩

theorem a32995 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0824.g32995 ⟨trivial, a32994, a32977, trivial⟩

theorem a32996 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0824.g32996 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a32997 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0824.g32997 ⟨trivial, trivial, a32996, trivial, trivial⟩

theorem a32998 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0824.g32998 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a32999 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0824.g32999 ⟨a32998, a32997, trivial, trivial⟩

theorem a33000 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0825.g33000 ⟨trivial, trivial, trivial, trivial⟩

theorem a33001 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0825.g33001 ⟨trivial, trivial, trivial, trivial⟩

theorem a33002 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0825.g33002 ⟨trivial, trivial, trivial, trivial⟩

theorem a33003 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0825.g33003 ⟨trivial, a33002, trivial⟩

theorem a33004 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0825.g33004 ⟨trivial, a33003, a33001, a33000, trivial⟩

theorem a33005 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0825.g33005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33006 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0825.g33006 ⟨trivial, trivial, a33005, trivial⟩

theorem a33007 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0825.g33007 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33008 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0825.g33008 ⟨a33007, a33006, trivial, trivial⟩

theorem a33009 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0825.g33009 ⟨trivial, a33008, trivial⟩

theorem a33010 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0825.g33010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33011 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0825.g33011 ⟨a33010, a33009, a33004, a32999, trivial⟩

theorem a33012 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0825.g33012 ⟨trivial, a33011, trivial⟩

theorem a33013 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0825.g33013 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33014 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0825.g33014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33015 : GoodAt (mkPar 12 5) tab12 [1, 7, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0825.g33015 ⟨a33014, trivial⟩

theorem a33016 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0825.g33016 ⟨a33015, trivial, trivial⟩

theorem a33017 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0825.g33017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33018 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0825.g33018 ⟨a33017, trivial⟩

theorem a33019 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0825.g33019 ⟨a33018, a33016, trivial, trivial, trivial, trivial, trivial, trivial, a33013, trivial⟩

theorem a33020 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0825.g33020 ⟨a33019, a33012, a32995, a32971, trivial, trivial, trivial, a32965, trivial⟩

theorem a33021 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0825.g33021 ⟨a33020, a32953, a32852, a32742, a32732, trivial⟩

theorem a33022 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0825.g33022 ⟨trivial, trivial, trivial, trivial⟩

theorem a33023 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0825.g33023 ⟨trivial, a33022, trivial, trivial⟩

theorem a33024 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0825.g33024 ⟨trivial, trivial, trivial, trivial⟩

theorem a33025 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0825.g33025 ⟨trivial, trivial, a33024, trivial⟩

theorem a33026 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0825.g33026 ⟨trivial, a33025, trivial⟩

theorem a33027 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0825.g33027 ⟨trivial, a33026, trivial, trivial⟩

theorem a33028 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0825.g33028 ⟨trivial, trivial, trivial, trivial⟩

theorem a33029 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0825.g33029 ⟨trivial, trivial, trivial, trivial⟩

theorem a33030 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0825.g33030 ⟨trivial, a33029, a33028, trivial⟩

theorem a33031 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0825.g33031 ⟨a33030, trivial⟩

theorem a33032 : GoodAt (mkPar 12 5) tab12 [4, 0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0825.g33032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33033 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0825.g33033 ⟨a33032, a33031, a33027, trivial, a33023, trivial⟩

theorem a33034 : GoodAt (mkPar 12 5) tab12 [1, 4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0825.g33034 ⟨trivial, a33033, trivial⟩

theorem a33035 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0825.g33035 ⟨a33034, a33021, trivial⟩

theorem a33036 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0825.g33036 ⟨trivial, trivial, trivial⟩

theorem a33037 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0825.g33037 ⟨trivial, a33036, trivial, trivial⟩

theorem a33038 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0825.g33038 ⟨trivial, trivial, trivial, trivial⟩

theorem a33039 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0825.g33039 ⟨trivial, a33038, trivial⟩

theorem a33040 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0826.g33040 ⟨trivial, a33039, trivial, trivial, trivial⟩

theorem a33041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0826.g33041 ⟨trivial, trivial, a33040, trivial, trivial⟩

theorem a33042 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0826.g33042 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33043 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0826.g33043 ⟨a33042, a33041, a33037, trivial⟩

theorem a33044 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33044 ⟨trivial, trivial, trivial, trivial⟩

theorem a33045 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33045 ⟨trivial, trivial, trivial, trivial⟩

theorem a33046 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33046 ⟨trivial, trivial, trivial, trivial⟩

theorem a33047 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0826.g33047 ⟨trivial, trivial, a33046, trivial⟩

theorem a33048 : GoodAt (mkPar 12 5) tab12 [2, 1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0826.g33048 ⟨trivial, a33047, trivial⟩

theorem a33049 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0826.g33049 ⟨trivial, a33048, trivial, a33045, trivial⟩

theorem a33050 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33050 ⟨trivial, trivial, trivial, trivial⟩

theorem a33051 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0826.g33051 ⟨trivial, trivial, a33050, trivial⟩

theorem a33052 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0826.g33052 ⟨trivial, a33051, trivial⟩

theorem a33053 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 20 Block0826.g33053 ⟨trivial, a33052, trivial, a33049, a33044, trivial⟩

theorem a33054 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33054 ⟨trivial, trivial, trivial, trivial⟩

theorem a33055 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33055 ⟨trivial, trivial, trivial, trivial⟩

theorem a33056 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0826.g33056 ⟨trivial, a33055, a33054, trivial⟩

theorem a33057 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33057 ⟨trivial, trivial, trivial, trivial⟩

theorem a33058 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33058 ⟨trivial, trivial, trivial, trivial⟩

theorem a33059 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0826.g33059 ⟨trivial, a33058, trivial⟩

theorem a33060 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0826.g33060 ⟨trivial, a33059, trivial, trivial⟩

theorem a33061 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0826.g33061 ⟨trivial, a33060, a33057, trivial⟩

theorem a33062 : GoodAt (mkPar 12 5) tab12 [2, 3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0826.g33062 ⟨trivial, a33061, trivial⟩

theorem a33063 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0826.g33063 ⟨trivial, a33062, trivial, a33056, trivial⟩

theorem a33064 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0826.g33064 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33065 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0826.g33065 ⟨trivial, a33064, trivial, trivial⟩

theorem a33066 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0826.g33066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33067 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0826.g33067 ⟨a33066, a33065, trivial, trivial⟩

theorem a33068 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33068 ⟨trivial, trivial, trivial, trivial⟩

theorem a33069 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0826.g33069 ⟨trivial, trivial, trivial, trivial⟩

theorem a33070 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0826.g33070 ⟨trivial, a33069, trivial⟩

theorem a33071 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0826.g33071 ⟨trivial, a33070, trivial, a33068, trivial⟩

theorem a33072 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0826.g33072 ⟨trivial, trivial, a33071, trivial, trivial⟩

theorem a33073 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0826.g33073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33074 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0826.g33074 ⟨a33073, a33072, a33067, trivial⟩

theorem a33075 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0826.g33075 ⟨trivial, a33074, trivial⟩

theorem a33076 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0826.g33076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33077 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 479 Block0826.g33077 ⟨trivial, trivial, trivial, a33076, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33078 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 2 Block0826.g33078 ⟨a33077, a33075, a33063, a33053, trivial, a33043, trivial⟩

theorem a33079 : GoodAt (mkPar 12 5) tab12 [5, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0826.g33079 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33080 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0827.g33080 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33081 : GoodAt (mkPar 12 5) tab12 [6, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0827.g33081 ⟨trivial, trivial, a33080, trivial⟩

theorem a33082 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0827.g33082 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33083 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0827.g33083 ⟨trivial, trivial, a33082, trivial⟩

theorem a33084 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0827.g33084 ⟨trivial, a33083, trivial, trivial⟩

theorem a33085 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0827.g33085 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33086 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0827.g33086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33087 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0827.g33087 ⟨trivial, trivial, a33086, trivial⟩

theorem a33088 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0827.g33088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33089 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0827.g33089 ⟨a33088, a33087, trivial, trivial⟩

theorem a33090 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0827.g33090 ⟨trivial, a33089, trivial⟩

theorem a33091 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0827.g33091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33092 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0827.g33092 ⟨a33091, a33090, a33085, a33084, trivial⟩

theorem a33093 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33093 ⟨trivial, trivial, trivial, trivial⟩

theorem a33094 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33094 ⟨trivial, trivial, trivial, trivial⟩

theorem a33095 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0827.g33095 ⟨trivial, trivial, a33094, trivial⟩

theorem a33096 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33096 ⟨trivial, trivial, trivial, trivial⟩

theorem a33097 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0827.g33097 ⟨trivial, trivial, a33096, trivial⟩

theorem a33098 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0827.g33098 ⟨trivial, a33097, trivial⟩

theorem a33099 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 8 Block0827.g33099 ⟨trivial, a33098, a33095, a33093, trivial⟩

theorem a33100 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33100 ⟨trivial, trivial, trivial, trivial⟩

theorem a33101 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33101 ⟨trivial, trivial, trivial, trivial⟩

theorem a33102 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0827.g33102 ⟨trivial, a33101, a33100, trivial⟩

theorem a33103 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0827.g33103 ⟨trivial, trivial, a33102, trivial⟩

theorem a33104 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0827.g33104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a33105 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0827.g33105 ⟨trivial, trivial, a33104, trivial, trivial⟩

theorem a33106 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0827.g33106 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33107 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0827.g33107 ⟨a33106, a33105, trivial, trivial⟩

theorem a33108 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33108 ⟨trivial, trivial, trivial, trivial⟩

theorem a33109 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33109 ⟨trivial, trivial, trivial, trivial⟩

theorem a33110 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33110 ⟨trivial, trivial, trivial, trivial⟩

theorem a33111 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0827.g33111 ⟨trivial, a33110, trivial⟩

theorem a33112 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0827.g33112 ⟨trivial, a33111, a33109, trivial⟩

theorem a33113 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0827.g33113 ⟨trivial, trivial, a33112, a33108, trivial⟩

theorem a33114 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0827.g33114 ⟨trivial, trivial, trivial, trivial⟩

theorem a33115 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0827.g33115 ⟨trivial, a33114, trivial, trivial⟩

theorem a33116 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0827.g33116 ⟨trivial, a33115, trivial⟩

theorem a33117 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0827.g33117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a33118 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0827.g33118 ⟨a33117, a33116, a33113, a33107, trivial⟩

theorem a33119 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 5, 5, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0827.g33119 ⟨trivial, a33118, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
