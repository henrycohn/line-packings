module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0300
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0301
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0302
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0303
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0074

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a12000 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0300.g12000 ⟨a11999, a11997, trivial, trivial⟩

theorem a12001 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12001 ⟨trivial, trivial, trivial, trivial⟩

theorem a12002 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12002 ⟨trivial, a12001, trivial⟩

theorem a12003 : GoodAt (mkPar 11 4) tab11 [1, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0300.g12003 ⟨a12002, trivial⟩

theorem a12004 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12004 ⟨trivial, trivial, trivial, trivial⟩

theorem a12005 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12005 ⟨trivial, a12004, trivial⟩

theorem a12006 : GoodAt (mkPar 11 4) tab11 [2, 1, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0300.g12006 ⟨trivial, a12005, trivial, trivial⟩

theorem a12007 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0300.g12007 ⟨a12006, a12003, a12000, trivial⟩

theorem a12008 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0300.g12008 ⟨trivial, trivial, trivial⟩

theorem a12009 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12009 ⟨trivial, trivial, trivial, trivial⟩

theorem a12010 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0300.g12010 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12011 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0300.g12011 ⟨a12010, trivial, a12009, trivial⟩

theorem a12012 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12012 ⟨trivial, trivial, trivial, trivial⟩

theorem a12013 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12013 ⟨trivial, a12012, trivial⟩

theorem a12014 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0300.g12014 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12015 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0300.g12015 ⟨trivial, trivial, trivial, trivial, trivial, a12014, trivial⟩

theorem a12016 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0300.g12016 ⟨a12015, a12013, trivial, trivial, trivial, trivial⟩

theorem a12017 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0300.g12017 ⟨a12016, trivial, a12011, trivial⟩

theorem a12018 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0300.g12018 ⟨trivial, trivial, trivial⟩

theorem a12019 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0300.g12019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12020 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0300.g12020 ⟨a12019, a12018, trivial, trivial, trivial⟩

theorem a12021 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0300.g12021 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12022 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 126 Block0300.g12022 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a12021, trivial⟩

theorem a12023 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0300.g12023 ⟨a12022, trivial, a12020, trivial⟩

theorem a12024 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0300.g12024 ⟨trivial, trivial, trivial, trivial⟩

theorem a12025 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0300.g12025 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12026 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0300.g12026 ⟨trivial, trivial, trivial⟩

theorem a12027 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0300.g12027 ⟨trivial, a12026, trivial, a12025, trivial⟩

theorem a12028 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0300.g12028 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12029 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12029 ⟨trivial, a12028, trivial⟩

theorem a12030 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0300.g12030 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12031 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0300.g12031 ⟨a12030, a12029, trivial, trivial, trivial, trivial, a12027, trivial⟩

theorem a12032 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0300.g12032 ⟨a12031, a12024, trivial, trivial, a12023, trivial⟩

theorem a12033 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0300.g12033 ⟨a12032, a12017, trivial⟩

theorem a12034 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0300.g12034 ⟨trivial, trivial, trivial⟩

theorem a12035 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0300.g12035 ⟨trivial, a12034, trivial⟩

theorem a12036 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0300.g12036 ⟨a12035, a12033, trivial⟩

theorem a12037 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0300.g12037 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12038 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0300.g12038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12039 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0300.g12039 ⟨a12038, trivial, a12037, trivial⟩

theorem a12040 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0301.g12040 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12041 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0301.g12041 ⟨a12040, trivial, a12039, trivial⟩

theorem a12042 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12042 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12043 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0301.g12043 ⟨trivial, trivial, a12042, trivial⟩

theorem a12044 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12044 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12045 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12045 ⟨trivial, a12044, trivial⟩

theorem a12046 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0301.g12046 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12047 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0301.g12047 ⟨a12046, a12045, trivial, trivial, trivial, trivial, a12043, trivial⟩

theorem a12048 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0301.g12048 ⟨a12047, a12041, trivial⟩

theorem a12049 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0301.g12049 ⟨trivial, trivial, trivial, trivial⟩

theorem a12050 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12050 ⟨trivial, a12049, trivial⟩

theorem a12051 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0301.g12051 ⟨trivial, a12050, trivial, trivial⟩

theorem a12052 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0301.g12052 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12053 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0301.g12053 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12054 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0301.g12054 ⟨a12053, trivial, a12052, trivial⟩

theorem a12055 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0301.g12055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12056 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0301.g12056 ⟨a12055, trivial, a12054, trivial⟩

theorem a12057 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0301.g12057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12058 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0301.g12058 ⟨a12057, trivial, trivial, trivial⟩

theorem a12059 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12059 ⟨trivial, a12058, trivial⟩

theorem a12060 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12061 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0301.g12061 ⟨trivial, trivial, a12060, trivial⟩

theorem a12062 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12062 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12063 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12063 ⟨trivial, a12062, trivial⟩

theorem a12064 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0301.g12064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12065 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0301.g12065 ⟨a12064, a12063, trivial, trivial, trivial, trivial, a12061, trivial⟩

theorem a12066 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0301.g12066 ⟨a12065, a12059, a12056, trivial⟩

theorem a12067 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12067 ⟨trivial, a12066, trivial⟩

theorem a12068 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0301.g12068 ⟨trivial, trivial, trivial, trivial⟩

theorem a12069 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0301.g12069 ⟨trivial, trivial, a12068, trivial⟩

theorem a12070 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12070 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12071 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0301.g12071 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12072 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12072 ⟨trivial, a12071, trivial⟩

theorem a12073 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0301.g12073 ⟨trivial, a12072, trivial, a12070, trivial⟩

theorem a12074 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0301.g12074 ⟨trivial, a12073, trivial⟩

theorem a12075 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0301.g12075 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12076 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0301.g12076 ⟨a12075, a12074, trivial, trivial, trivial, trivial, trivial, a12069, trivial⟩

theorem a12077 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0301.g12077 ⟨a12076, a12067, trivial, a12051, trivial, trivial, a12048, trivial⟩

theorem a12078 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0301.g12078 ⟨a12077, a12036, a12008, trivial, trivial⟩

theorem a12079 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0301.g12079 ⟨trivial, trivial, trivial⟩

theorem a12080 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12080 ⟨trivial, a12079, trivial⟩

theorem a12081 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0302.g12081 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12082 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0302.g12082 ⟨a12081, a12080, trivial, trivial, trivial⟩

theorem a12083 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12083 ⟨trivial, a12082, trivial⟩

theorem a12084 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0302.g12084 ⟨a12083, a12078, trivial⟩

theorem a12085 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0302.g12085 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12086 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0302.g12086 ⟨trivial, trivial, trivial, a12085, trivial⟩

theorem a12087 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0302.g12087 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12088 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0302.g12088 ⟨a12087, trivial, a12086, trivial⟩

theorem a12089 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0302.g12089 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12090 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0302.g12090 ⟨a12089, a12088, trivial⟩

theorem a12091 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12091 ⟨trivial, a12090, trivial⟩

theorem a12092 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0302.g12092 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12093 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0302.g12093 ⟨trivial, trivial, a12092, trivial⟩

theorem a12094 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12094 ⟨trivial, a12093, trivial⟩

theorem a12095 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0302.g12095 ⟨trivial, trivial, trivial, trivial⟩

theorem a12096 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0302.g12096 ⟨trivial, trivial, a12095, trivial⟩

theorem a12097 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12097 ⟨trivial, a12096, trivial⟩

theorem a12098 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0302.g12098 ⟨trivial, a12097, trivial, trivial, trivial, trivial, trivial, a12094, trivial⟩

theorem a12099 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0302.g12099 ⟨a12098, a12091, trivial, trivial, trivial⟩

theorem a12100 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0302.g12100 ⟨trivial, trivial, trivial, trivial⟩

theorem a12101 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0302.g12101 ⟨trivial, trivial, trivial⟩

theorem a12102 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12102 ⟨trivial, a12101, trivial⟩

theorem a12103 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0302.g12103 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12104 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0302.g12104 ⟨a12103, a12102, trivial, trivial, trivial⟩

theorem a12105 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0302.g12105 ⟨trivial, trivial, a12104, trivial⟩

theorem a12106 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0302.g12106 ⟨trivial, trivial, trivial⟩

theorem a12107 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0302.g12107 ⟨trivial, trivial, a12106, trivial⟩

theorem a12108 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0302.g12108 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12109 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0302.g12109 ⟨trivial, trivial, trivial, a12108, trivial⟩

theorem a12110 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0302.g12110 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12111 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0302.g12111 ⟨a12110, trivial, trivial, a12109, trivial⟩

theorem a12112 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0302.g12112 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12113 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0302.g12113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12114 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 7 62 Block0302.g12114 ⟨a12113, trivial, trivial, trivial, trivial, trivial, a12112, trivial⟩

theorem a12115 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0302.g12115 ⟨a12114, a12111, trivial⟩

theorem a12116 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12116 ⟨trivial, a12115, trivial⟩

theorem a12117 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0302.g12117 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12118 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0302.g12118 ⟨trivial, a12117, trivial⟩

theorem a12119 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0302.g12119 ⟨trivial, trivial, trivial, trivial⟩

theorem a12120 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12120 ⟨trivial, a12119, trivial⟩

theorem a12121 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0303.g12121 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12122 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block0303.g12122 ⟨a12121, a12120, trivial, trivial, trivial, trivial, trivial, a12118, trivial⟩

theorem a12123 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 3 Block0303.g12123 ⟨a12122, a12116, a12107, trivial, trivial, trivial⟩

theorem a12124 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12124 ⟨trivial, a12123, trivial⟩

theorem a12125 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0303.g12125 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12126 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0303.g12126 ⟨trivial, trivial, trivial, a12125, trivial⟩

theorem a12127 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12127 ⟨trivial, a12126, trivial⟩

theorem a12128 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12128 ⟨trivial, a12127, trivial⟩

theorem a12129 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0303.g12129 ⟨trivial, a12128, trivial, trivial, trivial, trivial⟩

theorem a12130 : GoodAt (mkPar 11 4) tab11 [0, 3, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0303.g12130 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12131 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0303.g12131 ⟨trivial, trivial, a12130, trivial⟩

theorem a12132 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0303.g12132 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12133 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0303.g12133 ⟨trivial, trivial, a12132, trivial⟩

theorem a12134 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12134 ⟨trivial, a12133, trivial⟩

theorem a12135 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0303.g12135 ⟨trivial, a12134, trivial, trivial, trivial, trivial, trivial⟩

theorem a12136 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12136 ⟨trivial, a12135, trivial⟩

theorem a12137 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0303.g12137 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12138 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0303.g12138 ⟨a12137, a12136, a12131, trivial, trivial, a12129, trivial⟩

theorem a12139 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0303.g12139 ⟨a12138, a12124, a12105, a12100, trivial, a12099, trivial⟩

theorem a12140 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0303.g12140 ⟨a12139, a12084, a12007, trivial, trivial⟩

theorem a12141 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0303.g12141 ⟨a12140, a11995, trivial⟩

theorem a12142 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0303.g12142 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12143 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0303.g12143 ⟨a12142, trivial, trivial⟩

theorem a12144 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0303.g12144 ⟨a12143, trivial, trivial⟩

theorem a12145 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0303.g12145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12146 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0303.g12146 ⟨a12145, trivial, trivial⟩

theorem a12147 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0303.g12147 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a12148 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0303.g12148 ⟨a12147, a12146, trivial⟩

theorem a12149 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0303.g12149 ⟨trivial, trivial, trivial, trivial⟩

theorem a12150 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0303.g12150 ⟨trivial, trivial, a12149, trivial⟩

theorem a12151 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0303.g12151 ⟨trivial, trivial, trivial⟩

theorem a12152 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0303.g12152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a12153 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0303.g12153 ⟨a12152, a12151, trivial, trivial, a12150, trivial⟩

theorem a12154 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 4 6 Block0303.g12154 ⟨a12153, trivial, trivial, a12148, trivial⟩

theorem a12155 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0303.g12155 ⟨a12154, a12144, trivial⟩

theorem a12156 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12156 ⟨trivial, a12155, trivial⟩

theorem a12157 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0303.g12157 ⟨trivial, trivial, trivial⟩

theorem a12158 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12158 ⟨trivial, a12157, trivial⟩

theorem a12159 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0303.g12159 ⟨trivial, a12158, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
