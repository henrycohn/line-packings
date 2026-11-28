module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0500
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0501
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0502
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0503
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0123
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0124

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a20000 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0500.g20000 ⟨trivial, trivial, trivial⟩

theorem a20001 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0500.g20001 ⟨trivial, trivial, a20000, trivial⟩

theorem a20002 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0500.g20002 ⟨trivial, trivial, trivial, trivial⟩

theorem a20003 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20003 ⟨trivial, a20002, trivial⟩

theorem a20004 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20004 ⟨trivial, a20003, trivial⟩

theorem a20005 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20005 ⟨trivial, a20004, trivial⟩

theorem a20006 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0500.g20006 ⟨trivial, trivial, trivial, trivial⟩

theorem a20007 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0500.g20007 ⟨trivial, trivial, trivial, trivial⟩

theorem a20008 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0500.g20008 ⟨trivial, trivial, trivial, trivial⟩

theorem a20009 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20009 ⟨trivial, a20008, trivial⟩

theorem a20010 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0500.g20010 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20011 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 79 Block0500.g20011 ⟨a20010, a20009, trivial, a20007, a20006, trivial, trivial, trivial, trivial, trivial⟩

theorem a20012 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0500.g20012 ⟨a20011, a20005, trivial, trivial, a20001, trivial⟩

theorem a20013 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0500.g20013 ⟨a20012, trivial, trivial⟩

theorem a20014 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20014 ⟨trivial, a20013, trivial⟩

theorem a20015 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0500.g20015 ⟨trivial, trivial, trivial⟩

theorem a20016 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20016 ⟨trivial, a20015, trivial⟩

theorem a20017 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20017 ⟨trivial, a20016, trivial⟩

theorem a20018 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0500.g20018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20019 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0500.g20019 ⟨a20018, a20017, trivial, trivial⟩

theorem a20020 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0500.g20020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20021 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0500.g20021 ⟨a20020, trivial, trivial⟩

theorem a20022 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0500.g20022 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20023 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0500.g20023 ⟨a20022, a20021, trivial⟩

theorem a20024 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20024 ⟨trivial, a20023, trivial⟩

theorem a20025 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0500.g20025 ⟨trivial, trivial, trivial, trivial⟩

theorem a20026 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20026 ⟨trivial, a20025, trivial⟩

theorem a20027 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0500.g20027 ⟨trivial, a20026, trivial, trivial, trivial, trivial, trivial⟩

theorem a20028 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0500.g20028 ⟨a20027, a20024, trivial, trivial⟩

theorem a20029 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20029 ⟨trivial, a20028, trivial⟩

theorem a20030 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0500.g20030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20031 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0500.g20031 ⟨a20030, a20029, trivial, trivial, trivial, a20019, trivial⟩

theorem a20032 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0500.g20032 ⟨a20031, a20014, a19999, trivial⟩

theorem a20033 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0500.g20033 ⟨trivial, trivial, trivial, trivial⟩

theorem a20034 : GoodAt (mkPar 12 5) tab12 [1, 5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20034 ⟨trivial, a20033, trivial⟩

theorem a20035 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0500.g20035 ⟨a20034, a20032, trivial⟩

theorem a20036 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0500.g20036 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20037 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0500.g20037 ⟨a20036, trivial⟩

theorem a20038 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0500.g20038 ⟨trivial, a20037, trivial⟩

theorem a20039 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0500.g20039 ⟨trivial, a20038, trivial, trivial, trivial⟩

theorem a20040 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0501.g20040 ⟨trivial, trivial, a20039, trivial⟩

theorem a20041 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0501.g20041 ⟨trivial, trivial, trivial⟩

theorem a20042 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0501.g20042 ⟨trivial, a20041, a20040, trivial⟩

theorem a20043 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20043 ⟨trivial, a20042, trivial⟩

theorem a20044 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0501.g20044 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20045 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0501.g20045 ⟨a20044, a20043, trivial⟩

theorem a20046 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20046 ⟨trivial, a20045, trivial⟩

theorem a20047 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0501.g20047 ⟨trivial, trivial, trivial⟩

theorem a20048 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0501.g20048 ⟨trivial, trivial, trivial, trivial⟩

theorem a20049 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20049 ⟨trivial, a20048, trivial⟩

theorem a20050 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0501.g20050 ⟨trivial, a20049, trivial, trivial, trivial, a20047, trivial⟩

theorem a20051 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0501.g20051 ⟨a20050, a20046, trivial, trivial⟩

theorem a20052 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0501.g20052 ⟨trivial, trivial, trivial⟩

theorem a20053 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0501.g20053 ⟨trivial, a20052, trivial, trivial⟩

theorem a20054 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20054 ⟨trivial, a20053, trivial⟩

theorem a20055 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20055 ⟨trivial, a20054, trivial⟩

theorem a20056 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20056 ⟨trivial, a20055, trivial⟩

theorem a20057 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0501.g20057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20058 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0501.g20058 ⟨a20057, a20056, trivial, trivial⟩

theorem a20059 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20059 ⟨trivial, a20058, trivial⟩

theorem a20060 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0501.g20060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20061 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0501.g20061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20062 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20062 ⟨trivial, a20061, trivial⟩

theorem a20063 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0501.g20063 ⟨trivial, a20062, trivial, trivial, trivial, trivial, trivial, a20060, trivial⟩

theorem a20064 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0501.g20064 ⟨a20063, a20059, trivial, a20051, trivial⟩

theorem a20065 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0501.g20065 ⟨trivial, trivial, trivial, trivial⟩

theorem a20066 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20066 ⟨trivial, a20065, trivial⟩

theorem a20067 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0501.g20067 ⟨trivial, trivial, trivial, trivial⟩

theorem a20068 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20068 ⟨trivial, a20067, trivial⟩

theorem a20069 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20069 ⟨trivial, a20068, trivial⟩

theorem a20070 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0501.g20070 ⟨trivial, a20069, trivial, a20066, trivial⟩

theorem a20071 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0501.g20071 ⟨trivial, trivial, trivial, trivial⟩

theorem a20072 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20072 ⟨trivial, a20071, trivial⟩

theorem a20073 : GoodAt (mkPar 12 5) tab12 [2, 4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20073 ⟨trivial, a20072, trivial⟩

theorem a20074 : GoodAt (mkPar 12 5) tab12 [4, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0501.g20074 ⟨trivial, a20073, trivial, a20070, trivial⟩

theorem a20075 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0501.g20075 ⟨trivial, trivial, trivial, trivial⟩

theorem a20076 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0501.g20076 ⟨trivial, trivial, a20075, trivial⟩

theorem a20077 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0501.g20077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20078 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0501.g20078 ⟨a20077, trivial, trivial⟩

theorem a20079 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0501.g20079 ⟨trivial, a20078, trivial⟩

theorem a20080 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20080 ⟨trivial, a20079, trivial⟩

theorem a20081 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0502.g20081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20082 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0502.g20082 ⟨a20081, a20080, trivial, trivial⟩

theorem a20083 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0502.g20083 ⟨trivial, trivial, trivial, trivial⟩

theorem a20084 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20084 ⟨trivial, a20083, trivial⟩

theorem a20085 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0502.g20085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20086 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0502.g20086 ⟨a20085, a20084, a20082, trivial⟩

theorem a20087 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20087 ⟨trivial, a20086, trivial⟩

theorem a20088 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0502.g20088 ⟨trivial, a20087, trivial, a20076, trivial⟩

theorem a20089 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0502.g20089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20090 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0502.g20090 ⟨trivial, trivial, a20089, trivial⟩

theorem a20091 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0502.g20091 ⟨trivial, trivial, a20090, trivial⟩

theorem a20092 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0502.g20092 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20093 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0502.g20093 ⟨a20092, a20091, trivial⟩

theorem a20094 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0502.g20094 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20095 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0502.g20095 ⟨a20094, a20093, trivial⟩

theorem a20096 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20096 ⟨trivial, a20095, trivial⟩

theorem a20097 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0502.g20097 ⟨trivial, trivial, trivial⟩

theorem a20098 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0502.g20098 ⟨trivial, trivial, trivial, trivial⟩

theorem a20099 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20099 ⟨trivial, a20098, trivial⟩

theorem a20100 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0502.g20100 ⟨trivial, a20099, trivial, trivial, trivial, a20097, trivial⟩

theorem a20101 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0502.g20101 ⟨a20100, a20096, trivial, trivial⟩

theorem a20102 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0502.g20102 ⟨trivial, trivial, trivial, trivial⟩

theorem a20103 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0502.g20103 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20104 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0502.g20104 ⟨a20103, a20102, trivial⟩

theorem a20105 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20105 ⟨trivial, a20104, trivial⟩

theorem a20106 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20106 ⟨trivial, a20105, trivial⟩

theorem a20107 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0502.g20107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20108 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0502.g20108 ⟨a20107, a20106, trivial, trivial⟩

theorem a20109 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20109 ⟨trivial, a20108, trivial⟩

theorem a20110 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0502.g20110 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20111 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0502.g20111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20112 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20112 ⟨trivial, a20111, trivial⟩

theorem a20113 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0502.g20113 ⟨trivial, a20112, trivial, trivial, trivial, trivial, a20110, trivial⟩

theorem a20114 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0502.g20114 ⟨a20113, a20109, trivial, a20101, trivial⟩

theorem a20115 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20115 ⟨trivial, a20114, trivial⟩

theorem a20116 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0502.g20116 ⟨trivial, trivial, trivial, trivial⟩

theorem a20117 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0502.g20117 ⟨trivial, trivial, a20116, trivial⟩

theorem a20118 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20118 ⟨trivial, a20117, trivial⟩

theorem a20119 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0502.g20119 ⟨trivial, a20118, trivial⟩

theorem a20120 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20120 ⟨trivial, a20119, trivial⟩

theorem a20121 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0503.g20121 ⟨trivial, a20120, trivial, trivial, trivial⟩

theorem a20122 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0503.g20122 ⟨trivial, trivial, trivial⟩

theorem a20123 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0503.g20123 ⟨trivial, a20122, trivial, trivial, trivial⟩

theorem a20124 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20124 ⟨trivial, a20123, trivial⟩

theorem a20125 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0503.g20125 ⟨trivial, a20124, trivial, trivial, a20121, trivial⟩

theorem a20126 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0503.g20126 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20127 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0503.g20127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20128 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20128 ⟨trivial, a20127, trivial⟩

theorem a20129 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0503.g20129 ⟨trivial, a20128, a20126, trivial⟩

theorem a20130 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0503.g20130 ⟨a20129, trivial⟩

theorem a20131 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0503.g20131 ⟨trivial, a20130, trivial, trivial, trivial⟩

theorem a20132 : GoodAt (mkPar 12 5) tab12 [5, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0503.g20132 ⟨trivial, trivial, trivial, a20131, trivial⟩

theorem a20133 : GoodAt (mkPar 12 5) tab12 [0, 2, 6, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0503.g20133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20134 : GoodAt (mkPar 12 5) tab12 [2, 6, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20134 ⟨trivial, a20133, trivial⟩

theorem a20135 : GoodAt (mkPar 12 5) tab12 [6, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0503.g20135 ⟨trivial, a20134, trivial, trivial, trivial⟩

theorem a20136 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0503.g20136 ⟨trivial, trivial, trivial, trivial⟩

theorem a20137 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20137 ⟨trivial, a20136, trivial⟩

theorem a20138 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20138 ⟨trivial, a20137, trivial⟩

theorem a20139 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20139 ⟨trivial, a20138, trivial⟩

theorem a20140 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0503.g20140 ⟨trivial, a20139, trivial, trivial, trivial⟩

theorem a20141 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0503.g20141 ⟨trivial, trivial, trivial⟩

theorem a20142 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20142 ⟨trivial, a20141, trivial⟩

theorem a20143 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0503.g20143 ⟨trivial, a20142, trivial, trivial, trivial⟩

theorem a20144 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20144 ⟨trivial, a20143, trivial⟩

theorem a20145 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0503.g20145 ⟨trivial, a20144, trivial, trivial, a20140, trivial⟩

theorem a20146 : GoodAt (mkPar 12 5) tab12 [8, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20146 ⟨trivial, a20145, trivial⟩

theorem a20147 : GoodAt (mkPar 12 5) tab12 [0, 9, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0503.g20147 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20148 : GoodAt (mkPar 12 5) tab12 [0, 8, 9, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0503.g20148 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20149 : GoodAt (mkPar 12 5) tab12 [8, 9, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0503.g20149 ⟨a20148, trivial⟩

theorem a20150 : GoodAt (mkPar 12 5) tab12 [9, 8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 254 Block0503.g20150 ⟨a20149, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a20147, trivial⟩

theorem a20151 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 10 158 Block0503.g20151 ⟨a20150, a20146, trivial, a20135, a20132, trivial, trivial, trivial, trivial, a20125, trivial⟩

theorem a20152 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0503.g20152 ⟨a20151, a20115, trivial, a20088, a20074, trivial, trivial, trivial, a20064, trivial⟩

theorem a20153 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0503.g20153 ⟨a20152, a20035, trivial, a19976, trivial, trivial, a19966, trivial⟩

theorem a20154 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0503.g20154 ⟨a20153, a19914, a19793, trivial⟩

theorem a20155 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0503.g20155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20156 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0503.g20156 ⟨a20155, trivial, trivial⟩

theorem a20157 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0503.g20157 ⟨trivial, a20156, trivial⟩

theorem a20158 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0503.g20158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20159 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 3, 2, 0, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0503.g20159 ⟨a20158, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
