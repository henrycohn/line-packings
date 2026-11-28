module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2424
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2425
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2426
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2427
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0603
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0604
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0605

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a96960 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96960 ⟨trivial, a96959, trivial⟩

theorem a96961 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2424.g96961 ⟨trivial, a96960, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96962 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2424.g96962 ⟨a96961, a96958, a96950, trivial, trivial⟩

theorem a96963 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2424.g96963 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96964 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2424.g96964 ⟨a96963, trivial, trivial⟩

theorem a96965 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96965 ⟨trivial, a96964, trivial⟩

theorem a96966 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96966 ⟨trivial, a96965, trivial⟩

theorem a96967 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2424.g96967 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96968 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2424.g96968 ⟨a96967, trivial, trivial⟩

theorem a96969 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2424.g96969 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96970 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2424.g96970 ⟨a96969, a96968, trivial⟩

theorem a96971 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96971 ⟨trivial, a96970, trivial⟩

theorem a96972 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2424.g96972 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96973 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2424.g96973 ⟨a96972, a96971, a96966, trivial, trivial⟩

theorem a96974 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96974 ⟨trivial, a96973, trivial⟩

theorem a96975 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2424.g96975 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96976 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2424.g96976 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96977 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96977 ⟨trivial, a96976, trivial⟩

theorem a96978 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2424.g96978 ⟨trivial, a96977, trivial, trivial, trivial, a96975, trivial⟩

theorem a96979 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2424.g96979 ⟨a96978, a96974, a96962, trivial⟩

theorem a96980 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96980 ⟨trivial, a96979, trivial⟩

theorem a96981 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2424.g96981 ⟨trivial, trivial, trivial, trivial⟩

theorem a96982 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2424.g96982 ⟨a96981, a96980, a96949, trivial⟩

theorem a96983 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2424.g96983 ⟨trivial, trivial, trivial, trivial⟩

theorem a96984 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2424.g96984 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96985 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2424.g96985 ⟨a96984, a96983, trivial⟩

theorem a96986 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2424.g96986 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96987 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2424.g96987 ⟨a96986, a96985, trivial⟩

theorem a96988 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96988 ⟨trivial, a96987, trivial⟩

theorem a96989 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2424.g96989 ⟨trivial, trivial, trivial, trivial⟩

theorem a96990 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96990 ⟨trivial, a96989, trivial⟩

theorem a96991 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2424.g96991 ⟨trivial, a96990, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96992 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2424.g96992 ⟨a96991, a96988, trivial, trivial⟩

theorem a96993 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2424.g96993 ⟨trivial, trivial, trivial⟩

theorem a96994 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2424.g96994 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96995 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2424.g96995 ⟨a96994, a96993, trivial⟩

theorem a96996 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96996 ⟨trivial, a96995, trivial⟩

theorem a96997 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2424.g96997 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a96998 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2424.g96998 ⟨a96997, a96996, trivial, trivial⟩

theorem a96999 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2424.g96999 ⟨trivial, a96998, trivial⟩

theorem a97000 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2425.g97000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97001 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2425.g97001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a97000, trivial⟩

theorem a97002 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2425.g97002 ⟨a97001, a96999, trivial, a96992, trivial⟩

theorem a97003 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97003 ⟨trivial, a97002, trivial⟩

theorem a97004 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2425.g97004 ⟨trivial, trivial, trivial, trivial⟩

theorem a97005 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97005 ⟨trivial, a97004, trivial⟩

theorem a97006 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97006 ⟨trivial, a97005, trivial⟩

theorem a97007 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97007 ⟨trivial, a97006, trivial⟩

theorem a97008 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2425.g97008 ⟨trivial, a97007, trivial, trivial, trivial⟩

theorem a97009 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2425.g97009 ⟨trivial, trivial, trivial⟩

theorem a97010 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97010 ⟨trivial, a97009, trivial⟩

theorem a97011 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2425.g97011 ⟨trivial, a97010, trivial, trivial, trivial⟩

theorem a97012 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97012 ⟨trivial, a97011, trivial⟩

theorem a97013 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2425.g97013 ⟨trivial, a97012, trivial, trivial, a97008, trivial⟩

theorem a97014 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2425.g97014 ⟨trivial, trivial, trivial, trivial⟩

theorem a97015 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2425.g97015 ⟨trivial, trivial, a97014, trivial⟩

theorem a97016 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2425.g97016 ⟨trivial, trivial, a97015, trivial⟩

theorem a97017 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2425.g97017 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97018 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2425.g97018 ⟨trivial, trivial, trivial, a97017, trivial⟩

theorem a97019 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2425.g97019 ⟨trivial, trivial, trivial, trivial⟩

theorem a97020 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97020 ⟨trivial, a97019, trivial⟩

theorem a97021 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2425.g97021 ⟨trivial, a97020, trivial, trivial, trivial, trivial⟩

theorem a97022 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2425.g97022 ⟨trivial, trivial, trivial, trivial⟩

theorem a97023 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2425.g97023 ⟨trivial, trivial, trivial, trivial⟩

theorem a97024 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97024 ⟨trivial, a97023, trivial⟩

theorem a97025 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 19 Block2425.g97025 ⟨trivial, a97024, a97022, trivial, trivial, trivial⟩

theorem a97026 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97026 ⟨trivial, a97025, trivial⟩

theorem a97027 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2425.g97027 ⟨trivial, a97026, trivial, a97021, trivial⟩

theorem a97028 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97028 ⟨trivial, a97027, trivial⟩

theorem a97029 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2425.g97029 ⟨trivial, a97028, a97018, trivial⟩

theorem a97030 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2425.g97030 ⟨trivial, trivial, trivial⟩

theorem a97031 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97031 ⟨trivial, a97030, trivial⟩

theorem a97032 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2425.g97032 ⟨trivial, a97031, trivial, trivial, trivial⟩

theorem a97033 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2425.g97033 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97034 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97034 ⟨trivial, a97033, trivial⟩

theorem a97035 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2425.g97035 ⟨trivial, a97034, trivial, trivial, a97032, trivial⟩

theorem a97036 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2425.g97036 ⟨trivial, a97035, trivial⟩

theorem a97037 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2425.g97037 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97038 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2425.g97038 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97039 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2425.g97039 ⟨a97038, trivial⟩

theorem a97040 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2426.g97040 ⟨a97039, trivial, trivial⟩

theorem a97041 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2426.g97041 ⟨trivial, a97040, trivial, trivial, trivial, trivial, trivial, a97037, trivial⟩

theorem a97042 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2426.g97042 ⟨a97041, a97036, a97029, a97016, trivial, trivial, trivial, trivial, a97013, trivial⟩

theorem a97043 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block2426.g97043 ⟨a97042, a97003, a96982, a96940, trivial, trivial, trivial, a96931, trivial⟩

theorem a97044 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2426.g97044 ⟨a97043, a96897, a96829, trivial, trivial, a96751, trivial⟩

theorem a97045 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2426.g97045 ⟨a97044, a96653, a96515, trivial⟩

theorem a97046 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2426.g97046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97047 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2426.g97047 ⟨a97046, trivial, trivial⟩

theorem a97048 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2426.g97048 ⟨trivial, a97047, trivial⟩

theorem a97049 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2426.g97049 ⟨trivial, a97048, trivial, trivial⟩

theorem a97050 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2426.g97050 ⟨trivial, trivial, trivial, trivial⟩

theorem a97051 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2426.g97051 ⟨a97050, trivial⟩

theorem a97052 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2426.g97052 ⟨trivial, a97051, trivial, trivial⟩

theorem a97053 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 55 Block2426.g97053 ⟨trivial, trivial, a97052, trivial, trivial, trivial, trivial⟩

theorem a97054 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2426.g97054 ⟨a97053, a97049, trivial, trivial⟩

theorem a97055 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2426.g97055 ⟨a97054, trivial, trivial⟩

theorem a97056 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2426.g97056 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97057 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block2426.g97057 ⟨a97056, trivial, trivial, trivial, trivial, trivial⟩

theorem a97058 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2426.g97058 ⟨a97057, a97055, trivial⟩

theorem a97059 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2426.g97059 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97060 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2426.g97060 ⟨a97059, trivial, trivial⟩

theorem a97061 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2426.g97061 ⟨trivial, a97060, trivial⟩

theorem a97062 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2426.g97062 ⟨a97061, trivial⟩

theorem a97063 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2426.g97063 ⟨trivial, trivial, trivial, trivial⟩

theorem a97064 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2426.g97064 ⟨trivial, trivial, trivial, trivial⟩

theorem a97065 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2426.g97065 ⟨trivial, a97064, trivial⟩

theorem a97066 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2426.g97066 ⟨trivial, a97065, trivial⟩

theorem a97067 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2426.g97067 ⟨trivial, a97066, trivial, trivial⟩

theorem a97068 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2426.g97068 ⟨trivial, trivial, trivial, trivial⟩

theorem a97069 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2426.g97069 ⟨a97068, trivial⟩

theorem a97070 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2426.g97070 ⟨trivial, trivial, trivial, trivial⟩

theorem a97071 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 8 223 Block2426.g97071 ⟨trivial, trivial, a97070, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97072 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2426.g97072 ⟨a97071, a97069, a97067, trivial, trivial, a97063, trivial⟩

theorem a97073 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2426.g97073 ⟨a97072, a97062, a97058, trivial⟩

theorem a97074 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2426.g97074 ⟨trivial, a97073, trivial⟩

theorem a97075 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2426.g97075 ⟨a97074, a97045, trivial⟩

theorem a97076 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2426.g97076 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97077 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2426.g97077 ⟨a97076, trivial, trivial⟩

theorem a97078 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2426.g97078 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97079 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2426.g97079 ⟨trivial, a97078, trivial⟩

theorem a97080 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2427.g97080 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97081 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2427.g97081 ⟨a97080, a97079, trivial, trivial, trivial⟩

theorem a97082 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2427.g97082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97083 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2427.g97083 ⟨a97082, a97081, trivial⟩

theorem a97084 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2427.g97084 ⟨a97083, trivial⟩

theorem a97085 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2427.g97085 ⟨trivial, a97084, trivial, a97077, trivial⟩

theorem a97086 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2427.g97086 ⟨trivial, trivial, trivial⟩

theorem a97087 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2427.g97087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97088 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2427.g97088 ⟨a97087, a97086, trivial⟩

theorem a97089 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2427.g97089 ⟨trivial, a97088, trivial⟩

theorem a97090 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block2427.g97090 ⟨trivial, a97089, a97085, trivial, trivial⟩

theorem a97091 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2427.g97091 ⟨trivial, trivial, trivial⟩

theorem a97092 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2427.g97092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97093 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2427.g97093 ⟨trivial, trivial, trivial, trivial⟩

theorem a97094 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2427.g97094 ⟨a97093, trivial⟩

theorem a97095 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2427.g97095 ⟨trivial, trivial, trivial, trivial⟩

theorem a97096 : GoodAt (mkPar 12 5) tab12 [3, 3, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2427.g97096 ⟨a97095, trivial⟩

theorem a97097 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 5 21 Block2427.g97097 ⟨trivial, a97096, trivial, a97094, trivial, trivial⟩

theorem a97098 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2427.g97098 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a97099 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2427.g97099 ⟨trivial, a97098, trivial⟩

theorem a97100 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2427.g97100 ⟨a97099, trivial⟩

theorem a97101 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2427.g97101 ⟨trivial, a97100, trivial, trivial, trivial⟩

theorem a97102 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2427.g97102 ⟨trivial, trivial, trivial, trivial⟩

theorem a97103 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2427.g97103 ⟨trivial, a97102, trivial⟩

theorem a97104 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2427.g97104 ⟨trivial, a97103, trivial⟩

theorem a97105 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2427.g97105 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97106 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 7 2 Block2427.g97106 ⟨a97105, a97104, a97101, a97097, a97092, trivial, a97091, trivial⟩

theorem a97107 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2427.g97107 ⟨a97106, a97090, trivial, trivial⟩

theorem a97108 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2427.g97108 ⟨a97107, trivial, trivial⟩

theorem a97109 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2427.g97109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97110 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2427.g97110 ⟨a97109, trivial, trivial⟩

theorem a97111 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2427.g97111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a97112 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2427.g97112 ⟨a97111, trivial, trivial⟩

theorem a97113 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2427.g97113 ⟨trivial, a97112, trivial⟩

theorem a97114 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2427.g97114 ⟨trivial, a97113, trivial, trivial, trivial⟩

theorem a97115 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2427.g97115 ⟨trivial, trivial, trivial⟩

theorem a97116 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2427.g97116 ⟨trivial, a97115, trivial⟩

theorem a97117 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2427.g97117 ⟨trivial, a97116, trivial, trivial, trivial, trivial, trivial⟩

theorem a97118 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2427.g97118 ⟨a97117, trivial, trivial⟩

theorem a97119 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 6, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2427.g97119 ⟨trivial, a97118, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
