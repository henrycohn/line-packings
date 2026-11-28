module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1924
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1925
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1926
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1927
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0479
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0480

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a76960 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1924.g76960 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76961 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1924.g76961 ⟨a76960, a76959, a76957, trivial⟩

theorem a76962 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76962 ⟨trivial, a76961, trivial⟩

theorem a76963 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1924.g76963 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76964 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76964 ⟨trivial, a76963, trivial⟩

theorem a76965 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1924.g76965 ⟨trivial, a76964, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76966 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1924.g76966 ⟨a76965, a76962, trivial, a76955, trivial⟩

theorem a76967 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1924.g76967 ⟨trivial, trivial, trivial, trivial⟩

theorem a76968 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76968 ⟨trivial, a76967, trivial⟩

theorem a76969 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1924.g76969 ⟨trivial, a76968, trivial, trivial⟩

theorem a76970 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1924.g76970 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76971 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1924.g76971 ⟨a76970, a76969, trivial⟩

theorem a76972 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1924.g76972 ⟨trivial, trivial, trivial, trivial⟩

theorem a76973 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76973 ⟨trivial, a76972, trivial⟩

theorem a76974 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1924.g76974 ⟨trivial, a76973, trivial, trivial⟩

theorem a76975 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1924.g76975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76976 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1924.g76976 ⟨a76975, a76974, trivial⟩

theorem a76977 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76977 ⟨trivial, a76976, trivial⟩

theorem a76978 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1924.g76978 ⟨trivial, a76977, a76971, trivial⟩

theorem a76979 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1924.g76979 ⟨trivial, trivial, trivial, trivial⟩

theorem a76980 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76980 ⟨trivial, a76979, trivial⟩

theorem a76981 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76981 ⟨trivial, a76980, trivial⟩

theorem a76982 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1924.g76982 ⟨trivial, a76981, a76978, trivial⟩

theorem a76983 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1924.g76983 ⟨trivial, trivial, trivial, trivial⟩

theorem a76984 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1924.g76984 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76985 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1924.g76985 ⟨a76984, trivial, trivial⟩

theorem a76986 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76986 ⟨trivial, a76985, trivial⟩

theorem a76987 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1924.g76987 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76988 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1924.g76988 ⟨a76987, trivial, trivial⟩

theorem a76989 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76989 ⟨trivial, a76988, trivial⟩

theorem a76990 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76990 ⟨trivial, a76989, trivial⟩

theorem a76991 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1924.g76991 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76992 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1924.g76992 ⟨a76991, a76990, a76986, trivial⟩

theorem a76993 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76993 ⟨trivial, a76992, trivial⟩

theorem a76994 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1924.g76994 ⟨trivial, a76993, a76983, trivial⟩

theorem a76995 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1924.g76995 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a76996 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1924.g76996 ⟨a76995, trivial, trivial⟩

theorem a76997 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1924.g76997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a76998 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1924.g76998 ⟨a76997, trivial, trivial⟩

theorem a76999 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1924.g76999 ⟨trivial, a76998, trivial⟩

theorem a77000 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1925.g77000 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77001 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1925.g77001 ⟨a77000, a76999, a76996, trivial⟩

theorem a77002 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1925.g77002 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77003 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1925.g77003 ⟨a77002, trivial, trivial⟩

theorem a77004 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1925.g77004 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77005 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block1925.g77005 ⟨a77004, trivial, a77003, trivial⟩

theorem a77006 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77006 ⟨trivial, a77005, trivial⟩

theorem a77007 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1925.g77007 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77008 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77008 ⟨trivial, a77007, trivial⟩

theorem a77009 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1925.g77009 ⟨trivial, a77008, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77010 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1925.g77010 ⟨a77009, a77006, trivial, a77001, trivial⟩

theorem a77011 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77011 ⟨trivial, a77010, trivial⟩

theorem a77012 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1925.g77012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77013 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1925.g77013 ⟨trivial, trivial, trivial, trivial, a77012, trivial⟩

theorem a77014 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1925.g77014 ⟨trivial, trivial, trivial, trivial⟩

theorem a77015 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1925.g77015 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77016 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77016 ⟨trivial, a77015, trivial⟩

theorem a77017 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1925.g77017 ⟨trivial, a77016, trivial, trivial, trivial⟩

theorem a77018 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1925.g77018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77019 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77019 ⟨trivial, a77018, trivial⟩

theorem a77020 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1925.g77020 ⟨trivial, a77019, a77017, trivial⟩

theorem a77021 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1925.g77021 ⟨a77020, trivial⟩

theorem a77022 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1925.g77022 ⟨trivial, a77021, a77014, trivial⟩

theorem a77023 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1925.g77023 ⟨trivial, trivial, a77022, trivial⟩

theorem a77024 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1925.g77024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77025 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1925.g77025 ⟨trivial, trivial, trivial, trivial⟩

theorem a77026 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77026 ⟨trivial, a77025, trivial⟩

theorem a77027 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1925.g77027 ⟨trivial, a77026, trivial, trivial, trivial⟩

theorem a77028 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77028 ⟨trivial, a77027, trivial⟩

theorem a77029 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1925.g77029 ⟨trivial, a77028, a77024, trivial⟩

theorem a77030 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1925.g77030 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77031 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1925.g77031 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77032 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77032 ⟨trivial, a77031, trivial⟩

theorem a77033 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1925.g77033 ⟨trivial, a77032, trivial, trivial, a77030, trivial⟩

theorem a77034 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1925.g77034 ⟨trivial, a77033, trivial⟩

theorem a77035 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1925.g77035 ⟨trivial, trivial, trivial⟩

theorem a77036 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1925.g77036 ⟨trivial, a77035, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77037 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block1925.g77037 ⟨a77036, a77034, a77029, a77023, trivial, trivial, trivial, trivial, a77013, trivial⟩

theorem a77038 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block1925.g77038 ⟨a77037, a77011, a76994, a76982, trivial, trivial, trivial, a76966, trivial⟩

theorem a77039 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1925.g77039 ⟨a77038, a76943, a76892, trivial, trivial, a76871, trivial⟩

theorem a77040 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1926.g77040 ⟨a77039, a76812, a76698, trivial⟩

theorem a77041 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1926.g77041 ⟨trivial, trivial, trivial⟩

theorem a77042 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1926.g77042 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77043 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1926.g77043 ⟨a77042, a77041, trivial⟩

theorem a77044 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1926.g77044 ⟨trivial, trivial, trivial, trivial⟩

theorem a77045 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1926.g77045 ⟨a77044, trivial, trivial⟩

theorem a77046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1926.g77046 ⟨trivial, a77045, trivial⟩

theorem a77047 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1926.g77047 ⟨trivial, a77046, trivial⟩

theorem a77048 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1926.g77048 ⟨a77047, trivial⟩

theorem a77049 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1926.g77049 ⟨trivial, trivial, trivial, trivial⟩

theorem a77050 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1926.g77050 ⟨trivial, trivial, trivial, trivial⟩

theorem a77051 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1926.g77051 ⟨a77050, trivial⟩

theorem a77052 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1926.g77052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77053 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1926.g77053 ⟨a77052, a77051, trivial, trivial, trivial, a77049, trivial⟩

theorem a77054 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1926.g77054 ⟨a77053, a77048, a77043, trivial⟩

theorem a77055 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1926.g77055 ⟨trivial, a77054, trivial⟩

theorem a77056 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1926.g77056 ⟨a77055, a77040, trivial⟩

theorem a77057 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1926.g77057 ⟨trivial, trivial, trivial⟩

theorem a77058 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1926.g77058 ⟨a77057, trivial⟩

theorem a77059 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1926.g77059 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77060 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1926.g77060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77061 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 51 Block1926.g77061 ⟨trivial, trivial, a77060, a77059, trivial, trivial, trivial⟩

theorem a77062 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1926.g77062 ⟨a77061, trivial, trivial⟩

theorem a77063 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1926.g77063 ⟨a77062, a77058, trivial⟩

theorem a77064 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1926.g77064 ⟨trivial, trivial, trivial⟩

theorem a77065 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1926.g77065 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77066 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1926.g77066 ⟨a77065, a77064, trivial⟩

theorem a77067 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1926.g77067 ⟨trivial, trivial, trivial⟩

theorem a77068 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1926.g77068 ⟨trivial, a77067, trivial⟩

theorem a77069 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1926.g77069 ⟨trivial, a77068, trivial, trivial, trivial⟩

theorem a77070 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1926.g77070 ⟨trivial, trivial, trivial, trivial⟩

theorem a77071 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1926.g77071 ⟨trivial, a77070, trivial⟩

theorem a77072 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1926.g77072 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77073 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1926.g77073 ⟨a77072, a77071, trivial⟩

theorem a77074 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1926.g77074 ⟨trivial, a77073, trivial⟩

theorem a77075 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1926.g77075 ⟨trivial, trivial, trivial, trivial⟩

theorem a77076 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1926.g77076 ⟨trivial, a77075, trivial⟩

theorem a77077 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1926.g77077 ⟨trivial, a77076, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77078 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1926.g77078 ⟨a77077, a77074, a77069, trivial, trivial, a77066, trivial⟩

theorem a77079 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1926.g77079 ⟨a77078, a77063, trivial⟩

theorem a77080 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1927.g77080 ⟨trivial, trivial, trivial, trivial⟩

theorem a77081 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1927.g77081 ⟨a77080, trivial, trivial⟩

theorem a77082 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1927.g77082 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77083 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1927.g77083 ⟨a77082, a77081, trivial⟩

theorem a77084 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1927.g77084 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1927.g77085 ⟨a77084, a77083, trivial⟩

theorem a77086 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1927.g77086 ⟨trivial, trivial, trivial, trivial⟩

theorem a77087 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1927.g77087 ⟨a77086, trivial, trivial⟩

theorem a77088 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1927.g77088 ⟨trivial, trivial, trivial⟩

theorem a77089 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1927.g77089 ⟨trivial, trivial, trivial⟩

theorem a77090 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1927.g77090 ⟨a77089, trivial⟩

theorem a77091 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1927.g77091 ⟨trivial, a77090, trivial⟩

theorem a77092 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1927.g77092 ⟨trivial, a77091, trivial, trivial⟩

theorem a77093 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1927.g77093 ⟨a77092, a77088, trivial⟩

theorem a77094 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1927.g77094 ⟨trivial, trivial, trivial⟩

theorem a77095 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1927.g77095 ⟨trivial, a77094, trivial, trivial⟩

theorem a77096 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1927.g77096 ⟨a77095, a77093, trivial⟩

theorem a77097 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1927.g77097 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77098 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block1927.g77098 ⟨a77097, trivial, trivial, trivial, trivial⟩

theorem a77099 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1927.g77099 ⟨a77098, a77096, trivial⟩

theorem a77100 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1927.g77100 ⟨trivial, trivial, trivial, trivial⟩

theorem a77101 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1927.g77101 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a77102 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1927.g77102 ⟨a77101, trivial, trivial, trivial, a77100, trivial⟩

theorem a77103 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1927.g77103 ⟨a77102, a77099, trivial⟩

theorem a77104 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1927.g77104 ⟨trivial, a77103, trivial⟩

theorem a77105 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1927.g77105 ⟨trivial, trivial, trivial⟩

theorem a77106 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1927.g77106 ⟨trivial, a77105, trivial, trivial, trivial⟩

theorem a77107 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1927.g77107 ⟨a77106, a77104, a77087, a77085, trivial⟩

theorem a77108 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1927.g77108 ⟨trivial, trivial, trivial⟩

theorem a77109 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1927.g77109 ⟨a77108, trivial⟩

theorem a77110 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1927.g77110 ⟨a77109, trivial, trivial⟩

theorem a77111 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1927.g77111 ⟨trivial, trivial, trivial, trivial⟩

theorem a77112 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1927.g77112 ⟨a77111, a77110, trivial⟩

theorem a77113 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1927.g77113 ⟨trivial, trivial, trivial⟩

theorem a77114 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1927.g77114 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a77115 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1927.g77115 ⟨a77114, a77113, trivial, trivial⟩

theorem a77116 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1927.g77116 ⟨a77115, a77112, trivial⟩

theorem a77117 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1927.g77117 ⟨trivial, trivial, trivial, trivial⟩

theorem a77118 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1927.g77118 ⟨trivial, a77117, trivial⟩

theorem a77119 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 3, 0, 5, 3, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1927.g77119 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
