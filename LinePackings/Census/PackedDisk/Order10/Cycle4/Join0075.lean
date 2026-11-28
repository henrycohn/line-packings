module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0300
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0301
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0302
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0303
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0074

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a12000 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0300.g12000 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12001 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0300.g12001 ⟨trivial, trivial, a12000, trivial⟩

theorem a12002 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12002 ⟨trivial, a12001, trivial⟩

theorem a12003 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0300.g12003 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12004 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0300.g12004 ⟨a12003, a12002, trivial, trivial, trivial, trivial, a11999, trivial⟩

theorem a12005 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0300.g12005 ⟨a12004, a11997, a11992, trivial⟩

theorem a12006 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12006 ⟨trivial, a12005, trivial⟩

theorem a12007 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12007 ⟨trivial, trivial, trivial, trivial⟩

theorem a12008 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0300.g12008 ⟨trivial, trivial, a12007, trivial⟩

theorem a12009 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12009 ⟨trivial, a12008, trivial⟩

theorem a12010 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0300.g12010 ⟨trivial, a12009, trivial, trivial, trivial⟩

theorem a12011 : GoodAt (mkPar 10 4) tab10 [3, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0300.g12011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12012 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0300.g12012 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12013 : GoodAt (mkPar 10 4) tab10 [2, 4, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12013 ⟨trivial, a12012, trivial⟩

theorem a12014 : GoodAt (mkPar 10 4) tab10 [4, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0300.g12014 ⟨trivial, a12013, trivial, trivial, trivial⟩

theorem a12015 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12015 ⟨trivial, trivial, trivial, trivial⟩

theorem a12016 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0300.g12016 ⟨trivial, trivial, a12015, trivial⟩

theorem a12017 : GoodAt (mkPar 10 4) tab10 [2, 0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12017 ⟨trivial, a12016, trivial⟩

theorem a12018 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0300.g12018 ⟨trivial, a12017, trivial, trivial, trivial⟩

theorem a12019 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12019 ⟨trivial, a12018, trivial⟩

theorem a12020 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0300.g12020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12021 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 38 Block0300.g12021 ⟨a12020, a12019, trivial, a12014, a12011, trivial, trivial, a12010, trivial⟩

theorem a12022 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0300.g12022 ⟨a12021, a12006, trivial, a11988, trivial, trivial, a11981, trivial⟩

theorem a12023 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0300.g12023 ⟨a12022, a11964, a11929, trivial⟩

theorem a12024 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0300.g12024 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12025 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0300.g12025 ⟨a12024, trivial, trivial⟩

theorem a12026 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12026 ⟨trivial, trivial, trivial, trivial⟩

theorem a12027 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0300.g12027 ⟨trivial, trivial, trivial⟩

theorem a12028 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0300.g12028 ⟨trivial, a12027, trivial, trivial, a12026, trivial⟩

theorem a12029 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0300.g12029 ⟨a12028, a12025, trivial⟩

theorem a12030 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0300.g12030 ⟨trivial, trivial, a12029, trivial⟩

theorem a12031 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0300.g12031 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12032 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0300.g12032 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12033 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0300.g12033 ⟨a12032, trivial, a12031, trivial⟩

theorem a12034 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12034 ⟨trivial, a12033, trivial⟩

theorem a12035 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12035 ⟨trivial, trivial, trivial, trivial⟩

theorem a12036 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0300.g12036 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12037 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12037 ⟨trivial, a12036, trivial⟩

theorem a12038 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block0300.g12038 ⟨trivial, a12037, trivial, trivial, a12035, trivial⟩

theorem a12039 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0300.g12039 ⟨a12038, a12034, trivial, trivial⟩

theorem a12040 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0301.g12040 ⟨a12039, trivial⟩

theorem a12041 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12042 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0301.g12042 ⟨a12041, trivial, trivial, trivial⟩

theorem a12043 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0301.g12043 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12044 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block0301.g12044 ⟨a12043, trivial, trivial, trivial, trivial, trivial⟩

theorem a12045 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0301.g12045 ⟨a12044, trivial, a12042, trivial⟩

theorem a12046 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0301.g12046 ⟨trivial, trivial, trivial, trivial⟩

theorem a12047 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0301.g12047 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12048 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0301.g12048 ⟨a12047, trivial, trivial, a12046, trivial⟩

theorem a12049 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12049 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12050 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0301.g12050 ⟨trivial, trivial, a12049, trivial⟩

theorem a12051 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12051 ⟨trivial, a12050, trivial⟩

theorem a12052 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0301.g12052 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12053 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12053 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12054 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12054 ⟨trivial, a12053, trivial⟩

theorem a12055 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0301.g12055 ⟨trivial, a12054, trivial, trivial, trivial, trivial, a12052, trivial⟩

theorem a12056 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0301.g12056 ⟨a12055, a12051, trivial, trivial, trivial, a12048, trivial⟩

theorem a12057 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0301.g12057 ⟨a12056, a12045, trivial⟩

theorem a12058 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0301.g12058 ⟨trivial, trivial, trivial⟩

theorem a12059 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12059 ⟨trivial, a12058, trivial⟩

theorem a12060 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0301.g12060 ⟨a12059, a12057, trivial⟩

theorem a12061 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0301.g12061 ⟨trivial, trivial, trivial, trivial⟩

theorem a12062 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0301.g12062 ⟨trivial, trivial, a12061, trivial⟩

theorem a12063 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0301.g12063 ⟨trivial, trivial, trivial, trivial⟩

theorem a12064 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12064 ⟨trivial, a12063, trivial⟩

theorem a12065 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0301.g12065 ⟨trivial, a12064, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12066 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0301.g12066 ⟨a12065, a12062, trivial⟩

theorem a12067 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0301.g12067 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12068 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0301.g12068 ⟨a12067, trivial, trivial, trivial⟩

theorem a12069 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0301.g12069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12070 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0301.g12070 ⟨a12069, trivial, trivial, trivial⟩

theorem a12071 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12071 ⟨trivial, a12070, trivial⟩

theorem a12072 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12072 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12073 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12073 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12074 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12074 ⟨trivial, a12073, trivial⟩

theorem a12075 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0301.g12075 ⟨trivial, a12074, trivial, trivial, trivial, trivial, a12072, trivial⟩

theorem a12076 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0301.g12076 ⟨a12075, a12071, a12068, trivial⟩

theorem a12077 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12077 ⟨trivial, a12076, trivial⟩

theorem a12078 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0301.g12078 ⟨trivial, trivial, trivial, trivial⟩

theorem a12079 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12079 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12080 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12080 ⟨trivial, a12079, trivial⟩

theorem a12081 : GoodAt (mkPar 10 4) tab10 [0, 4, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0302.g12081 ⟨trivial, a12080, trivial, trivial, trivial⟩

theorem a12082 : GoodAt (mkPar 10 4) tab10 [4, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12082 ⟨trivial, a12081, trivial⟩

theorem a12083 : GoodAt (mkPar 10 4) tab10 [5, 4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0302.g12083 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12084 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0302.g12084 ⟨a12083, a12082, trivial, trivial, trivial, a12078, trivial⟩

theorem a12085 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0302.g12085 ⟨a12084, a12077, trivial, trivial, a12066, trivial⟩

theorem a12086 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0302.g12086 ⟨a12085, a12060, a12040, trivial⟩

theorem a12087 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0302.g12087 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12088 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0302.g12088 ⟨a12087, trivial, trivial, trivial⟩

theorem a12089 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0302.g12089 ⟨a12088, trivial, trivial⟩

theorem a12090 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0302.g12090 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12091 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0302.g12091 ⟨a12090, trivial, trivial, trivial⟩

theorem a12092 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12092 ⟨trivial, a12091, trivial⟩

theorem a12093 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0302.g12093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12094 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0302.g12094 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12095 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12095 ⟨trivial, a12094, trivial⟩

theorem a12096 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0302.g12096 ⟨trivial, a12095, trivial, trivial, trivial, a12093, trivial⟩

theorem a12097 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0302.g12097 ⟨a12096, a12092, trivial, trivial, trivial⟩

theorem a12098 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0302.g12098 ⟨a12097, a12089, trivial⟩

theorem a12099 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0302.g12099 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12100 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0302.g12100 ⟨a12099, trivial, trivial, trivial⟩

theorem a12101 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0302.g12101 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12102 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0302.g12102 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12103 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 30 Block0302.g12103 ⟨a12102, trivial, trivial, trivial, trivial, a12101, trivial⟩

theorem a12104 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0302.g12104 ⟨a12103, a12100, trivial⟩

theorem a12105 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12105 ⟨trivial, a12104, trivial⟩

theorem a12106 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0302.g12106 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12107 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0302.g12107 ⟨a12106, trivial, trivial, trivial⟩

theorem a12108 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0302.g12108 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12109 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0302.g12109 ⟨trivial, trivial, trivial, trivial, trivial, a12108, trivial⟩

theorem a12110 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0302.g12110 ⟨a12109, trivial, a12107, trivial⟩

theorem a12111 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0302.g12111 ⟨trivial, trivial, trivial⟩

theorem a12112 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12112 ⟨trivial, a12111, trivial⟩

theorem a12113 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12113 ⟨trivial, a12112, trivial⟩

theorem a12114 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0302.g12114 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12115 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0302.g12115 ⟨a12114, trivial, trivial, trivial⟩

theorem a12116 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0302.g12116 ⟨trivial, trivial, trivial, trivial⟩

theorem a12117 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12117 ⟨trivial, a12116, trivial⟩

theorem a12118 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0302.g12118 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12119 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0302.g12119 ⟨a12118, a12117, a12115, trivial⟩

theorem a12120 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12120 ⟨trivial, a12119, trivial⟩

theorem a12121 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0303.g12121 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12122 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0303.g12122 ⟨trivial, trivial, trivial, trivial⟩

theorem a12123 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12123 ⟨trivial, a12122, trivial⟩

theorem a12124 : GoodAt (mkPar 10 4) tab10 [4, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12124 ⟨trivial, a12123, trivial⟩

theorem a12125 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0303.g12125 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12126 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12126 ⟨trivial, a12125, trivial⟩

theorem a12127 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0303.g12127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12128 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0303.g12128 ⟨a12127, a12126, a12124, trivial, trivial, trivial, a12121, trivial⟩

theorem a12129 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0303.g12129 ⟨a12128, a12120, a12113, trivial, trivial, a12110, trivial⟩

theorem a12130 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0303.g12130 ⟨a12129, a12105, a12098, trivial⟩

theorem a12131 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0303.g12131 ⟨trivial, trivial, trivial, trivial⟩

theorem a12132 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12132 ⟨trivial, a12131, trivial⟩

theorem a12133 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0303.g12133 ⟨a12132, a12130, trivial⟩

theorem a12134 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0303.g12134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12135 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0303.g12135 ⟨a12134, trivial, trivial⟩

theorem a12136 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0303.g12136 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12137 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0303.g12137 ⟨trivial, trivial, trivial, trivial⟩

theorem a12138 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0303.g12138 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12139 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0303.g12139 ⟨a12138, a12137, trivial⟩

theorem a12140 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12140 ⟨trivial, a12139, trivial⟩

theorem a12141 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0303.g12141 ⟨trivial, trivial, trivial, trivial⟩

theorem a12142 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0303.g12142 ⟨trivial, trivial, trivial, trivial⟩

theorem a12143 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12143 ⟨trivial, a12142, trivial⟩

theorem a12144 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0303.g12144 ⟨trivial, a12143, trivial, trivial, trivial, trivial, trivial, a12141, trivial⟩

theorem a12145 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0303.g12145 ⟨a12144, a12140, a12136, a12135, trivial⟩

theorem a12146 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0303.g12146 ⟨trivial, trivial, trivial, trivial⟩

theorem a12147 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0303.g12147 ⟨trivial, trivial, a12146, trivial⟩

theorem a12148 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0303.g12148 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12149 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0303.g12149 ⟨a12148, trivial, trivial, trivial⟩

theorem a12150 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0303.g12150 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12151 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0303.g12151 ⟨a12150, trivial, trivial, trivial⟩

theorem a12152 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0303.g12152 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12153 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0303.g12153 ⟨a12152, trivial, a12151, trivial⟩

theorem a12154 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12154 ⟨trivial, a12153, trivial⟩

theorem a12155 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0303.g12155 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12156 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0303.g12156 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12157 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12157 ⟨trivial, a12156, trivial⟩

theorem a12158 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0303.g12158 ⟨trivial, a12157, trivial, trivial, trivial, trivial, a12155, trivial⟩

theorem a12159 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0303.g12159 ⟨a12158, a12154, trivial, a12149, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
