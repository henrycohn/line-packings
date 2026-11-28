module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1224
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1225
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1226
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1227
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0305

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a48960 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1224.g48960 ⟨a48959, trivial, trivial⟩

theorem a48961 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1224.g48961 ⟨trivial, trivial, trivial, trivial⟩

theorem a48962 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1224.g48962 ⟨a48961, trivial⟩

theorem a48963 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1224.g48963 ⟨trivial, a48962, trivial, trivial, trivial, trivial⟩

theorem a48964 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1224.g48964 ⟨a48963, trivial, trivial, trivial⟩

theorem a48965 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1224.g48965 ⟨a48964, trivial, trivial⟩

theorem a48966 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48966 ⟨trivial, a48965, trivial⟩

theorem a48967 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48967 ⟨trivial, a48966, trivial⟩

theorem a48968 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1224.g48968 ⟨trivial, trivial, trivial⟩

theorem a48969 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48969 ⟨trivial, a48968, trivial⟩

theorem a48970 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48970 ⟨trivial, a48969, trivial⟩

theorem a48971 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1224.g48971 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48972 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1224.g48972 ⟨a48971, a48970, trivial, trivial, trivial, trivial⟩

theorem a48973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1224.g48973 ⟨a48972, a48967, trivial⟩

theorem a48974 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1224.g48974 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48975 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1224.g48975 ⟨a48974, trivial, trivial, trivial⟩

theorem a48976 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1224.g48976 ⟨a48975, trivial, trivial⟩

theorem a48977 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48977 ⟨trivial, a48976, trivial⟩

theorem a48978 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1224.g48978 ⟨trivial, trivial, trivial⟩

theorem a48979 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48979 ⟨trivial, a48978, trivial⟩

theorem a48980 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48980 ⟨trivial, a48979, trivial⟩

theorem a48981 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1224.g48981 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48982 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1224.g48982 ⟨a48981, a48980, trivial, trivial, trivial, trivial⟩

theorem a48983 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1224.g48983 ⟨a48982, a48977, trivial⟩

theorem a48984 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48984 ⟨trivial, a48983, trivial⟩

theorem a48985 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1224.g48985 ⟨trivial, trivial, trivial⟩

theorem a48986 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1224.g48986 ⟨trivial, a48985, trivial, trivial⟩

theorem a48987 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1224.g48987 ⟨trivial, trivial, trivial⟩

theorem a48988 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48988 ⟨trivial, a48987, trivial⟩

theorem a48989 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1224.g48989 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48990 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1224.g48990 ⟨a48989, a48988, trivial, trivial⟩

theorem a48991 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1224.g48991 ⟨trivial, a48990, trivial⟩

theorem a48992 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1224.g48992 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48993 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1224.g48993 ⟨a48992, a48991, trivial, trivial, trivial, trivial, a48986, trivial⟩

theorem a48994 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1224.g48994 ⟨a48993, a48984, trivial, trivial, a48973, trivial⟩

theorem a48995 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1224.g48995 ⟨a48994, a48960, trivial⟩

theorem a48996 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1224.g48996 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48997 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 31 Block1224.g48997 ⟨a48996, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a48998 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1224.g48998 ⟨a48997, trivial, trivial, trivial⟩

theorem a48999 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1224.g48999 ⟨a48998, trivial, trivial⟩

theorem a49000 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1225.g49000 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1225.g49001 ⟨a49000, trivial, trivial, trivial⟩

theorem a49002 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1225.g49002 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49003 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1225.g49003 ⟨a49002, trivial, trivial⟩

theorem a49004 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49004 ⟨trivial, a49003, trivial⟩

theorem a49005 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1225.g49005 ⟨trivial, trivial, trivial, trivial⟩

theorem a49006 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49006 ⟨trivial, a49005, trivial⟩

theorem a49007 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1225.g49007 ⟨trivial, a49006, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49008 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1225.g49008 ⟨a49007, a49004, trivial, trivial, a49001, trivial⟩

theorem a49009 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1225.g49009 ⟨a49008, a48999, trivial⟩

theorem a49010 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49010 ⟨trivial, a49009, trivial⟩

theorem a49011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1225.g49011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49012 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1225.g49012 ⟨a49011, trivial, trivial⟩

theorem a49013 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1225.g49013 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49014 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1225.g49014 ⟨a49013, trivial, trivial, trivial, trivial, trivial⟩

theorem a49015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1225.g49015 ⟨a49014, trivial, trivial⟩

theorem a49016 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49016 ⟨trivial, a49015, trivial⟩

theorem a49017 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1225.g49017 ⟨trivial, trivial, trivial, trivial⟩

theorem a49018 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49018 ⟨trivial, a49017, trivial⟩

theorem a49019 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1225.g49019 ⟨trivial, a49018, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49020 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1225.g49020 ⟨a49019, a49016, a49012, trivial⟩

theorem a49021 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1225.g49021 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49022 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1225.g49022 ⟨a49021, trivial, trivial⟩

theorem a49023 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1225.g49023 ⟨trivial, trivial, trivial⟩

theorem a49024 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1225.g49024 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49025 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1225.g49025 ⟨a49024, trivial, trivial, trivial, trivial, trivial⟩

theorem a49026 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1225.g49026 ⟨a49025, a49023, trivial⟩

theorem a49027 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49027 ⟨trivial, a49026, trivial⟩

theorem a49028 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1225.g49028 ⟨trivial, trivial, trivial, trivial⟩

theorem a49029 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49029 ⟨trivial, a49028, trivial⟩

theorem a49030 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1225.g49030 ⟨trivial, a49029, trivial, trivial, trivial, trivial, trivial⟩

theorem a49031 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1225.g49031 ⟨a49030, a49027, a49022, trivial⟩

theorem a49032 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49032 ⟨trivial, a49031, trivial⟩

theorem a49033 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1225.g49033 ⟨trivial, trivial, trivial⟩

theorem a49034 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1225.g49034 ⟨trivial, a49033, trivial, trivial, trivial⟩

theorem a49035 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1225.g49035 ⟨trivial, trivial, trivial, trivial⟩

theorem a49036 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49036 ⟨trivial, a49035, trivial⟩

theorem a49037 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1225.g49037 ⟨trivial, a49036, trivial, trivial, trivial⟩

theorem a49038 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1225.g49038 ⟨trivial, a49037, trivial⟩

theorem a49039 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1225.g49039 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49040 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1226.g49040 ⟨a49039, a49038, trivial, trivial, trivial, trivial, trivial, a49034, trivial⟩

theorem a49041 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1226.g49041 ⟨a49040, a49032, trivial, trivial, trivial, a49020, trivial⟩

theorem a49042 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1226.g49042 ⟨a49041, a49010, a48995, trivial⟩

theorem a49043 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1226.g49043 ⟨trivial, trivial, trivial, trivial⟩

theorem a49044 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1226.g49044 ⟨trivial, a49043, trivial⟩

theorem a49045 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1226.g49045 ⟨a49044, trivial⟩

theorem a49046 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1226.g49046 ⟨trivial, a49045, trivial, trivial⟩

theorem a49047 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1226.g49047 ⟨a49046, trivial⟩

theorem a49048 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1226.g49048 ⟨a49047, trivial⟩

theorem a49049 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1226.g49049 ⟨trivial, trivial, trivial⟩

theorem a49050 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1226.g49050 ⟨trivial, trivial, trivial⟩

theorem a49051 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1226.g49051 ⟨trivial, trivial, trivial⟩

theorem a49052 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1226.g49052 ⟨trivial, a49051, trivial⟩

theorem a49053 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1226.g49053 ⟨trivial, a49052, trivial⟩

theorem a49054 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1226.g49054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49055 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1226.g49055 ⟨a49054, a49053, a49050, trivial⟩

theorem a49056 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1226.g49056 ⟨trivial, a49055, trivial⟩

theorem a49057 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1226.g49057 ⟨trivial, trivial, trivial, trivial⟩

theorem a49058 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1226.g49058 ⟨trivial, a49057, trivial⟩

theorem a49059 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1226.g49059 ⟨trivial, a49058, trivial, trivial, trivial⟩

theorem a49060 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1226.g49060 ⟨a49059, trivial⟩

theorem a49061 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1226.g49061 ⟨trivial, a49060, trivial, trivial, trivial, trivial, trivial⟩

theorem a49062 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1226.g49062 ⟨a49061, a49056, trivial, trivial, a49049, trivial⟩

theorem a49063 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1226.g49063 ⟨a49062, trivial, trivial⟩

theorem a49064 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1226.g49064 ⟨a49063, a49048, trivial⟩

theorem a49065 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1226.g49065 ⟨trivial, trivial, trivial⟩

theorem a49066 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1226.g49066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49067 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1226.g49067 ⟨a49066, trivial, trivial, trivial, trivial, trivial⟩

theorem a49068 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1226.g49068 ⟨a49067, a49065, trivial⟩

theorem a49069 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1226.g49069 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49070 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1226.g49070 ⟨a49069, trivial, trivial⟩

theorem a49071 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1226.g49071 ⟨trivial, trivial, trivial, trivial⟩

theorem a49072 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1226.g49072 ⟨trivial, a49071, trivial⟩

theorem a49073 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1226.g49073 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49074 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1226.g49074 ⟨a49073, a49072, trivial, trivial, trivial, trivial⟩

theorem a49075 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1226.g49075 ⟨a49074, a49070, trivial⟩

theorem a49076 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1226.g49076 ⟨trivial, a49075, trivial⟩

theorem a49077 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1226.g49077 ⟨trivial, trivial, trivial, trivial⟩

theorem a49078 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1226.g49078 ⟨trivial, trivial, trivial, trivial⟩

theorem a49079 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1226.g49079 ⟨trivial, a49078, trivial⟩

theorem a49080 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1227.g49080 ⟨trivial, a49079, trivial, trivial⟩

theorem a49081 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49081 ⟨trivial, a49080, trivial⟩

theorem a49082 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1227.g49082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49083 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1227.g49083 ⟨a49082, a49081, trivial, trivial, trivial, a49077, trivial⟩

theorem a49084 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1227.g49084 ⟨a49083, a49076, trivial, trivial, a49068, trivial⟩

theorem a49085 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1227.g49085 ⟨a49084, a49064, trivial⟩

theorem a49086 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1227.g49086 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49087 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1227.g49087 ⟨a49086, trivial, trivial⟩

theorem a49088 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1227.g49088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49089 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1227.g49089 ⟨a49088, trivial, trivial, trivial, trivial, trivial⟩

theorem a49090 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1227.g49090 ⟨a49089, trivial, trivial⟩

theorem a49091 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49091 ⟨trivial, a49090, trivial⟩

theorem a49092 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1227.g49092 ⟨trivial, trivial, trivial, trivial⟩

theorem a49093 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49093 ⟨trivial, a49092, trivial⟩

theorem a49094 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1227.g49094 ⟨trivial, a49093, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1227.g49095 ⟨a49094, a49091, a49087, trivial⟩

theorem a49096 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1227.g49096 ⟨trivial, trivial, trivial, trivial⟩

theorem a49097 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49097 ⟨trivial, a49096, trivial⟩

theorem a49098 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1227.g49098 ⟨trivial, a49097, trivial, trivial, trivial⟩

theorem a49099 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1227.g49099 ⟨a49098, trivial, trivial⟩

theorem a49100 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1227.g49100 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49101 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1227.g49101 ⟨a49100, trivial, trivial⟩

theorem a49102 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1227.g49102 ⟨trivial, trivial, trivial, trivial⟩

theorem a49103 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49103 ⟨trivial, a49102, trivial⟩

theorem a49104 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1227.g49104 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49105 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block1227.g49105 ⟨a49104, a49103, trivial, trivial, trivial, trivial⟩

theorem a49106 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1227.g49106 ⟨a49105, a49101, trivial⟩

theorem a49107 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49107 ⟨trivial, a49106, trivial⟩

theorem a49108 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1227.g49108 ⟨trivial, trivial, trivial, trivial⟩

theorem a49109 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49109 ⟨trivial, a49108, trivial⟩

theorem a49110 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1227.g49110 ⟨trivial, a49109, trivial, trivial, trivial, trivial, trivial⟩

theorem a49111 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1227.g49111 ⟨a49110, a49107, a49099, trivial⟩

theorem a49112 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49112 ⟨trivial, a49111, trivial⟩

theorem a49113 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1227.g49113 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a49114 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1227.g49114 ⟨trivial, trivial, trivial, trivial⟩

theorem a49115 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49115 ⟨trivial, a49114, trivial⟩

theorem a49116 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1227.g49116 ⟨trivial, a49115, trivial, trivial, trivial⟩

theorem a49117 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49117 ⟨trivial, a49116, trivial⟩

theorem a49118 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1227.g49118 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a49119 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1227.g49119 ⟨trivial, a49118, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
