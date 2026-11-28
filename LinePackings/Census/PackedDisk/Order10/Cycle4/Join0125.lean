module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0500
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0501
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0502
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0503
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0124

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a20000 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0500.g20000 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20001 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0500.g20001 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20002 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20002 ⟨trivial, a20001, trivial⟩

theorem a20003 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0500.g20003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20004 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0500.g20004 ⟨a20003, a20002, trivial, a20000, trivial⟩

theorem a20005 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0500.g20005 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20006 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20006 ⟨trivial, a20005, trivial⟩

theorem a20007 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0500.g20007 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20008 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0500.g20008 ⟨trivial, trivial, trivial, trivial, trivial, a20007, trivial⟩

theorem a20009 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0500.g20009 ⟨a20008, a20006, trivial, trivial, a20004, trivial⟩

theorem a20010 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0500.g20010 ⟨a20009, a19999, trivial⟩

theorem a20011 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0500.g20011 ⟨trivial, trivial, trivial⟩

theorem a20012 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20012 ⟨trivial, a20011, trivial⟩

theorem a20013 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0500.g20013 ⟨a20012, a20010, trivial⟩

theorem a20014 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0500.g20014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20015 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0500.g20015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20016 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0500.g20016 ⟨a20015, trivial, trivial, trivial, a20014, trivial⟩

theorem a20017 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0500.g20017 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20018 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20018 ⟨trivial, a20017, trivial⟩

theorem a20019 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0500.g20019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20020 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0500.g20020 ⟨trivial, trivial, trivial, trivial, trivial, a20019, trivial⟩

theorem a20021 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0500.g20021 ⟨a20020, a20018, a20016, trivial⟩

theorem a20022 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0500.g20022 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20023 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0500.g20023 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20024 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20024 ⟨trivial, a20023, trivial⟩

theorem a20025 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0500.g20025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20026 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0500.g20026 ⟨a20025, a20024, a20022, trivial⟩

theorem a20027 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20027 ⟨trivial, a20026, trivial⟩

theorem a20028 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0500.g20028 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20029 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0500.g20029 ⟨trivial, trivial, trivial⟩

theorem a20030 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0500.g20030 ⟨trivial, a20029, trivial, a20028, trivial⟩

theorem a20031 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0500.g20031 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20032 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20032 ⟨trivial, a20031, trivial⟩

theorem a20033 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0500.g20033 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20034 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0500.g20034 ⟨a20033, a20032, trivial, trivial, trivial, trivial, a20030, trivial⟩

theorem a20035 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0500.g20035 ⟨a20034, a20027, trivial, a20021, trivial⟩

theorem a20036 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0500.g20036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20037 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0500.g20037 ⟨a20036, trivial, trivial, trivial, trivial⟩

theorem a20038 : GoodAt (mkPar 10 4) tab10 [0, 3, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20038 ⟨trivial, a20037, trivial⟩

theorem a20039 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0500.g20039 ⟨trivial, a20038, trivial⟩

theorem a20040 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0501.g20040 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20041 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0501.g20041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20042 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0501.g20042 ⟨trivial, a20041, trivial⟩

theorem a20043 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0501.g20043 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20044 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0501.g20044 ⟨trivial, trivial, trivial, trivial, trivial, a20043, trivial⟩

theorem a20045 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0501.g20045 ⟨a20044, a20042, a20040, trivial⟩

theorem a20046 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0501.g20046 ⟨trivial, a20045, trivial⟩

theorem a20047 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0501.g20047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20048 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0501.g20048 ⟨trivial, trivial, trivial, a20047, trivial⟩

theorem a20049 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0501.g20049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20050 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0501.g20050 ⟨trivial, a20049, trivial⟩

theorem a20051 : GoodAt (mkPar 10 4) tab10 [4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0501.g20051 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20052 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0501.g20052 ⟨a20051, a20050, trivial, trivial, a20048, trivial⟩

theorem a20053 : GoodAt (mkPar 10 4) tab10 [3, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0501.g20053 ⟨trivial, trivial, trivial⟩

theorem a20054 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0501.g20054 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20055 : GoodAt (mkPar 10 4) tab10 [4, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0501.g20055 ⟨trivial, a20054, trivial⟩

theorem a20056 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0501.g20056 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20057 : GoodAt (mkPar 10 4) tab10 [5, 5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0501.g20057 ⟨trivial, trivial, trivial, trivial, a20056, trivial⟩

theorem a20058 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0501.g20058 ⟨a20057, a20055, a20053, trivial, trivial, a20052, trivial⟩

theorem a20059 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0501.g20059 ⟨a20058, a20046, a20039, trivial, trivial, a20035, trivial⟩

theorem a20060 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block0501.g20060 ⟨a20059, a20013, a19995, trivial, trivial, a19985, trivial⟩

theorem a20061 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0501.g20061 ⟨a20060, a19938, trivial, trivial⟩

theorem a20062 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0501.g20062 ⟨trivial, trivial, trivial⟩

theorem a20063 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0501.g20063 ⟨trivial, trivial, trivial⟩

theorem a20064 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0501.g20064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20065 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0501.g20065 ⟨a20064, trivial, a20063, trivial⟩

theorem a20066 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0501.g20066 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20067 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0501.g20067 ⟨trivial, trivial, trivial, trivial, trivial, a20066, trivial⟩

theorem a20068 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block0501.g20068 ⟨a20067, trivial, trivial, trivial, trivial, a20065, trivial⟩

theorem a20069 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0501.g20069 ⟨a20068, a20062, trivial, trivial⟩

theorem a20070 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0501.g20070 ⟨trivial, a20069, trivial⟩

theorem a20071 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0501.g20071 ⟨a20070, a20061, trivial⟩

theorem a20072 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0501.g20072 ⟨trivial, trivial, trivial⟩

theorem a20073 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0501.g20073 ⟨trivial, trivial, trivial⟩

theorem a20074 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0501.g20074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20075 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0501.g20075 ⟨a20074, a20073, trivial, a20072, trivial⟩

theorem a20076 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0501.g20076 ⟨trivial, trivial, trivial⟩

theorem a20077 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0501.g20077 ⟨trivial, a20076, trivial⟩

theorem a20078 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0501.g20078 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20079 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0501.g20079 ⟨trivial, a20078, trivial⟩

theorem a20080 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0502.g20080 ⟨trivial, a20079, trivial⟩

theorem a20081 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0502.g20081 ⟨trivial, a20080, trivial⟩

theorem a20082 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0502.g20082 ⟨trivial, trivial, trivial, trivial, a20081, trivial⟩

theorem a20083 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0502.g20083 ⟨a20082, a20077, a20075, trivial⟩

theorem a20084 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0502.g20084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20085 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0502.g20085 ⟨a20084, trivial, trivial, trivial, trivial, trivial⟩

theorem a20086 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0502.g20086 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20087 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0502.g20087 ⟨trivial, a20086, trivial⟩

theorem a20088 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0502.g20088 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20089 : GoodAt (mkPar 10 4) tab10 [4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0502.g20089 ⟨trivial, trivial, trivial, trivial, trivial, a20088, trivial⟩

theorem a20090 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block0502.g20090 ⟨a20089, a20087, trivial, trivial, a20085, trivial⟩

theorem a20091 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0502.g20091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20092 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0502.g20092 ⟨trivial, trivial, trivial, trivial, trivial, a20091, trivial⟩

theorem a20093 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0502.g20093 ⟨a20092, a20090, trivial⟩

theorem a20094 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0502.g20094 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20095 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0502.g20095 ⟨trivial, a20094, trivial⟩

theorem a20096 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0502.g20096 ⟨trivial, a20095, trivial, trivial⟩

theorem a20097 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0502.g20097 ⟨trivial, trivial, trivial, trivial⟩

theorem a20098 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0502.g20098 ⟨trivial, a20097, trivial⟩

theorem a20099 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block0502.g20099 ⟨trivial, a20098, trivial, trivial, trivial, a20096, trivial⟩

theorem a20100 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0502.g20100 ⟨a20099, trivial, a20093, trivial⟩

theorem a20101 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0502.g20101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20102 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0502.g20102 ⟨trivial, trivial, a20101, trivial⟩

theorem a20103 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0502.g20103 ⟨trivial, trivial, trivial⟩

theorem a20104 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0502.g20104 ⟨trivial, trivial, trivial⟩

theorem a20105 : GoodAt (mkPar 10 4) tab10 [2, 4, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0502.g20105 ⟨trivial, a20104, trivial⟩

theorem a20106 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0502.g20106 ⟨trivial, a20105, trivial, a20103, trivial⟩

theorem a20107 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0502.g20107 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20108 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0502.g20108 ⟨trivial, trivial, trivial, trivial, a20107, trivial⟩

theorem a20109 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0502.g20109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20110 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0502.g20110 ⟨trivial, a20109, trivial⟩

theorem a20111 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0502.g20111 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20112 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0502.g20112 ⟨a20111, a20110, a20108, trivial⟩

theorem a20113 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0502.g20113 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20114 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0502.g20114 ⟨trivial, trivial, trivial, trivial, a20113, trivial⟩

theorem a20115 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0502.g20115 ⟨a20114, a20112, trivial⟩

theorem a20116 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0502.g20116 ⟨trivial, a20115, trivial⟩

theorem a20117 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0502.g20117 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20118 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0502.g20118 ⟨trivial, trivial, trivial, trivial, trivial, a20117, trivial⟩

theorem a20119 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0502.g20119 ⟨trivial, trivial, a20118, trivial⟩

theorem a20120 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0503.g20120 ⟨trivial, trivial, trivial, trivial⟩

theorem a20121 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0503.g20121 ⟨trivial, a20120, trivial⟩

theorem a20122 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block0503.g20122 ⟨trivial, a20121, trivial, a20119, trivial⟩

theorem a20123 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0503.g20123 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20124 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0503.g20124 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20125 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0503.g20125 ⟨trivial, trivial, trivial, a20124, trivial⟩

theorem a20126 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0503.g20126 ⟨trivial, trivial, a20125, trivial⟩

theorem a20127 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0503.g20127 ⟨trivial, a20126, trivial⟩

theorem a20128 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0503.g20128 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20129 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0503.g20129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a20128, trivial⟩

theorem a20130 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 8 46 Block0503.g20130 ⟨a20129, a20127, trivial, a20123, trivial, trivial, trivial, a20122, trivial⟩

theorem a20131 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0503.g20131 ⟨a20130, a20116, a20106, a20102, trivial, trivial, a20100, trivial⟩

theorem a20132 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0503.g20132 ⟨a20131, a20083, trivial, trivial⟩

theorem a20133 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0503.g20133 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20134 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0503.g20134 ⟨trivial, a20133, trivial⟩

theorem a20135 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0503.g20135 ⟨a20134, trivial⟩

theorem a20136 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0503.g20136 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20137 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 2, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0503.g20137 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20138 : GoodAt (mkPar 10 4) tab10 [1, 1, 2, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0503.g20138 ⟨trivial, a20137, trivial⟩

theorem a20139 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0503.g20139 ⟨trivial, a20138, a20136, trivial⟩

theorem a20140 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0503.g20140 ⟨a20139, a20135, trivial⟩

theorem a20141 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0503.g20141 ⟨trivial, trivial, trivial⟩

theorem a20142 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0503.g20142 ⟨trivial, trivial, a20141, trivial⟩

theorem a20143 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0503.g20143 ⟨trivial, trivial, trivial⟩

theorem a20144 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0503.g20144 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20145 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0503.g20145 ⟨a20144, a20143, a20142, trivial⟩

theorem a20146 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0503.g20146 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a20147 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0503.g20147 ⟨a20146, trivial, trivial, trivial, trivial⟩

theorem a20148 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0503.g20148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20149 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 15 Block0503.g20149 ⟨a20148, trivial, trivial, trivial, trivial, trivial⟩

theorem a20150 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0503.g20150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20151 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0503.g20151 ⟨a20150, trivial, trivial, trivial, a20149, trivial⟩

theorem a20152 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0503.g20152 ⟨a20151, a20147, trivial⟩

theorem a20153 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0503.g20153 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20154 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0503.g20154 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20155 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0503.g20155 ⟨trivial, a20154, trivial⟩

theorem a20156 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0503.g20156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a20157 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0503.g20157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a20156, trivial⟩

theorem a20158 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0503.g20158 ⟨a20157, a20155, a20153, trivial⟩

theorem a20159 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 2, 0, 3, 2, 0, 0, 0, 3, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0503.g20159 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
