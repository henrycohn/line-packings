module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2224
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2225
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2226
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2227
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0555

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a88960 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2224.g88960 ⟨a88959, trivial, trivial⟩

theorem a88961 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2224.g88961 ⟨trivial, a88960, trivial⟩

theorem a88962 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2224.g88962 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88963 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2224.g88963 ⟨a88962, a88961, trivial, trivial⟩

theorem a88964 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2224.g88964 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2224.g88965 ⟨a88964, trivial, trivial⟩

theorem a88966 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2224.g88966 ⟨trivial, a88965, trivial⟩

theorem a88967 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2224.g88967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88968 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2224.g88968 ⟨a88967, a88966, trivial, trivial⟩

theorem a88969 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2224.g88969 ⟨trivial, a88968, trivial⟩

theorem a88970 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2224.g88970 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a88971 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2224.g88971 ⟨a88970, a88969, a88963, trivial⟩

theorem a88972 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2224.g88972 ⟨trivial, a88971, trivial⟩

theorem a88973 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2224.g88973 ⟨trivial, a88972, a88958, trivial⟩

theorem a88974 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2224.g88974 ⟨trivial, trivial, trivial⟩

theorem a88975 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2224.g88975 ⟨a88974, trivial⟩

theorem a88976 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2224.g88976 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88977 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2224.g88977 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a88978 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2224.g88978 ⟨a88977, trivial⟩

theorem a88979 : GoodAt (mkPar 12 5) tab12 [3, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2224.g88979 ⟨trivial, trivial, a88978, trivial⟩

theorem a88980 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2224.g88980 ⟨trivial, trivial, trivial, trivial⟩

theorem a88981 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2224.g88981 ⟨trivial, a88980, trivial⟩

theorem a88982 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2224.g88982 ⟨trivial, a88981, trivial, trivial, trivial⟩

theorem a88983 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2224.g88983 ⟨trivial, trivial, trivial, trivial⟩

theorem a88984 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2224.g88984 ⟨trivial, a88983, trivial⟩

theorem a88985 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2224.g88985 ⟨trivial, a88984, trivial, trivial, trivial⟩

theorem a88986 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2224.g88986 ⟨trivial, a88985, trivial⟩

theorem a88987 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2224.g88987 ⟨trivial, a88986, trivial, a88982, trivial⟩

theorem a88988 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2224.g88988 ⟨a88987, trivial⟩

theorem a88989 : GoodAt (mkPar 12 5) tab12 [4, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2224.g88989 ⟨trivial, a88988, trivial, trivial⟩

theorem a88990 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2224.g88990 ⟨trivial, trivial, trivial, trivial⟩

theorem a88991 : GoodAt (mkPar 12 5) tab12 [5, 5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2224.g88991 ⟨a88990, trivial⟩

theorem a88992 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 70 Block2224.g88992 ⟨trivial, a88991, a88989, a88979, trivial, trivial, a88976, trivial⟩

theorem a88993 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2224.g88993 ⟨a88992, a88975, a88973, trivial, trivial, a88957, trivial⟩

theorem a88994 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2224.g88994 ⟨a88993, trivial, trivial, a88950, trivial⟩

theorem a88995 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2224.g88995 ⟨a88994, a88940, trivial⟩

theorem a88996 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2224.g88996 ⟨trivial, trivial, trivial, trivial⟩

theorem a88997 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2224.g88997 ⟨a88996, trivial⟩

theorem a88998 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2224.g88998 ⟨trivial, a88997, trivial, trivial, trivial⟩

theorem a88999 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2224.g88999 ⟨trivial, a88998, trivial⟩

theorem a89000 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2225.g89000 ⟨trivial, trivial, trivial, trivial⟩

theorem a89001 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89001 ⟨trivial, a89000, trivial⟩

theorem a89002 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2225.g89002 ⟨trivial, trivial, trivial, trivial⟩

theorem a89003 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89003 ⟨trivial, a89002, trivial⟩

theorem a89004 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89004 ⟨trivial, a89003, trivial⟩

theorem a89005 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2225.g89005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89006 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2225.g89006 ⟨a89005, a89004, trivial, trivial, trivial, a89001, trivial⟩

theorem a89007 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2225.g89007 ⟨a89006, a88999, trivial, trivial⟩

theorem a89008 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2225.g89008 ⟨a89007, trivial, trivial⟩

theorem a89009 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2225.g89009 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89010 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2225.g89010 ⟨a89009, trivial, trivial⟩

theorem a89011 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2225.g89011 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89012 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2225.g89012 ⟨a89011, trivial, trivial⟩

theorem a89013 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89013 ⟨trivial, a89012, trivial⟩

theorem a89014 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2225.g89014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89015 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2225.g89015 ⟨trivial, trivial, trivial⟩

theorem a89016 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89016 ⟨trivial, a89015, trivial⟩

theorem a89017 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2225.g89017 ⟨trivial, a89016, trivial, trivial⟩

theorem a89018 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89018 ⟨trivial, a89017, trivial⟩

theorem a89019 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 8 175 Block2225.g89019 ⟨trivial, a89018, trivial, a89014, trivial, trivial, trivial, trivial, trivial⟩

theorem a89020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2225.g89020 ⟨a89019, a89013, trivial, trivial, a89010, trivial⟩

theorem a89021 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2225.g89021 ⟨a89020, a89008, trivial⟩

theorem a89022 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2225.g89022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89023 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2225.g89023 ⟨a89022, trivial, trivial, trivial, trivial, trivial⟩

theorem a89024 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2225.g89024 ⟨a89023, trivial, trivial⟩

theorem a89025 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2225.g89025 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89026 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2225.g89026 ⟨a89025, a89024, trivial⟩

theorem a89027 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89027 ⟨trivial, a89026, trivial⟩

theorem a89028 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2225.g89028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89029 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2225.g89029 ⟨a89028, trivial, trivial⟩

theorem a89030 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2225.g89030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89031 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2225.g89031 ⟨a89030, trivial, trivial⟩

theorem a89032 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89032 ⟨trivial, a89031, trivial⟩

theorem a89033 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2225.g89033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89034 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2225.g89034 ⟨a89033, a89032, a89029, trivial⟩

theorem a89035 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2225.g89035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89036 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2225.g89036 ⟨a89035, trivial, trivial⟩

theorem a89037 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89037 ⟨trivial, a89036, trivial⟩

theorem a89038 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2225.g89038 ⟨trivial, a89037, trivial, trivial⟩

theorem a89039 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2225.g89039 ⟨trivial, a89038, trivial⟩

theorem a89040 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2226.g89040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89041 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2226.g89041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a89042 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2226.g89042 ⟨trivial, a89041, trivial⟩

theorem a89043 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 9 382 Block2226.g89043 ⟨trivial, a89042, trivial, trivial, trivial, trivial, trivial, trivial, a89040, trivial⟩

theorem a89044 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2226.g89044 ⟨a89043, a89039, trivial, trivial, trivial, a89034, trivial⟩

theorem a89045 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2226.g89045 ⟨a89044, a89027, a89021, trivial⟩

theorem a89046 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2226.g89046 ⟨trivial, trivial, trivial⟩

theorem a89047 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2226.g89047 ⟨trivial, a89046, trivial⟩

theorem a89048 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2226.g89048 ⟨trivial, a89047, trivial, trivial, trivial⟩

theorem a89049 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2226.g89049 ⟨a89048, trivial, trivial⟩

theorem a89050 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2226.g89050 ⟨trivial, trivial, trivial, trivial⟩

theorem a89051 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2226.g89051 ⟨trivial, a89050, trivial⟩

theorem a89052 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2226.g89052 ⟨trivial, a89051, trivial, trivial, trivial, trivial⟩

theorem a89053 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2226.g89053 ⟨a89052, a89049, trivial⟩

theorem a89054 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2226.g89054 ⟨trivial, trivial, trivial, trivial⟩

theorem a89055 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2226.g89055 ⟨trivial, trivial, trivial, trivial⟩

theorem a89056 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2226.g89056 ⟨trivial, a89055, trivial⟩

theorem a89057 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2226.g89057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89058 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2226.g89058 ⟨a89057, a89056, trivial, trivial, a89054, trivial⟩

theorem a89059 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2226.g89059 ⟨a89058, a89053, trivial⟩

theorem a89060 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2226.g89060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89061 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2226.g89061 ⟨a89060, trivial, trivial⟩

theorem a89062 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2226.g89062 ⟨trivial, a89061, trivial⟩

theorem a89063 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2226.g89063 ⟨trivial, trivial, trivial⟩

theorem a89064 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2226.g89064 ⟨trivial, a89063, trivial, trivial, trivial, trivial, trivial⟩

theorem a89065 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2226.g89065 ⟨a89064, a89062, trivial, trivial, trivial⟩

theorem a89066 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2226.g89066 ⟨a89065, trivial, trivial⟩

theorem a89067 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2226.g89067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89068 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2226.g89068 ⟨a89067, trivial, trivial⟩

theorem a89069 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2226.g89069 ⟨trivial, trivial, trivial⟩

theorem a89070 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2226.g89070 ⟨trivial, a89069, trivial⟩

theorem a89071 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2226.g89071 ⟨trivial, a89070, trivial, trivial⟩

theorem a89072 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2226.g89072 ⟨trivial, a89071, trivial⟩

theorem a89073 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2226.g89073 ⟨trivial, a89072, trivial, trivial, a89068, trivial⟩

theorem a89074 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2226.g89074 ⟨a89073, a89066, trivial⟩

theorem a89075 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2226.g89075 ⟨trivial, trivial, trivial, trivial⟩

theorem a89076 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2226.g89076 ⟨trivial, trivial, trivial, trivial⟩

theorem a89077 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2226.g89077 ⟨trivial, trivial, trivial, trivial⟩

theorem a89078 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2226.g89078 ⟨trivial, a89077, trivial⟩

theorem a89079 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2226.g89079 ⟨trivial, a89078, a89076, trivial⟩

theorem a89080 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2227.g89080 ⟨trivial, a89079, trivial⟩

theorem a89081 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2227.g89081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89082 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2227.g89082 ⟨a89081, a89080, trivial, trivial, a89075, trivial⟩

theorem a89083 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2227.g89083 ⟨a89082, a89074, trivial⟩

theorem a89084 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2227.g89084 ⟨trivial, a89083, trivial⟩

theorem a89085 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2227.g89085 ⟨trivial, trivial, trivial, trivial⟩

theorem a89086 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2227.g89086 ⟨a89085, a89084, a89059, trivial⟩

theorem a89087 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2227.g89087 ⟨trivial, trivial, trivial, trivial⟩

theorem a89088 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2227.g89088 ⟨a89087, trivial⟩

theorem a89089 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2227.g89089 ⟨trivial, a89088, trivial, trivial⟩

theorem a89090 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2227.g89090 ⟨trivial, a89089, trivial⟩

theorem a89091 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2227.g89091 ⟨trivial, trivial, trivial, trivial⟩

theorem a89092 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2227.g89092 ⟨trivial, a89091, trivial⟩

theorem a89093 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2227.g89093 ⟨trivial, a89092, trivial, trivial, trivial, trivial, trivial⟩

theorem a89094 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2227.g89094 ⟨a89093, a89090, trivial, trivial⟩

theorem a89095 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2227.g89095 ⟨a89094, trivial, trivial⟩

theorem a89096 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2227.g89096 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89097 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2227.g89097 ⟨a89096, trivial, trivial, trivial, trivial⟩

theorem a89098 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2227.g89098 ⟨a89097, a89095, trivial⟩

theorem a89099 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2227.g89099 ⟨trivial, trivial, trivial, trivial⟩

theorem a89100 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2227.g89100 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89101 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2227.g89101 ⟨a89100, trivial, trivial, trivial, a89099, trivial⟩

theorem a89102 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2227.g89102 ⟨a89101, a89098, trivial⟩

theorem a89103 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2227.g89103 ⟨a89102, trivial⟩

theorem a89104 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2227.g89104 ⟨trivial, trivial, trivial⟩

theorem a89105 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2227.g89105 ⟨trivial, a89104, trivial⟩

theorem a89106 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2227.g89106 ⟨trivial, a89105, trivial, trivial, trivial⟩

theorem a89107 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2227.g89107 ⟨a89106, trivial, trivial⟩

theorem a89108 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2227.g89108 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89109 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2227.g89109 ⟨a89108, trivial, trivial⟩

theorem a89110 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2227.g89110 ⟨trivial, a89109, trivial⟩

theorem a89111 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2227.g89111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89112 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2227.g89112 ⟨a89111, a89110, a89107, trivial⟩

theorem a89113 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2227.g89113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89114 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2227.g89114 ⟨a89113, trivial, trivial⟩

theorem a89115 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2227.g89115 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89116 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2227.g89116 ⟨a89115, trivial, trivial⟩

theorem a89117 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2227.g89117 ⟨trivial, a89116, trivial⟩

theorem a89118 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2227.g89118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a89119 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 1, 0, 2, 0, 3, 0, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2227.g89119 ⟨a89118, a89117, a89114, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
