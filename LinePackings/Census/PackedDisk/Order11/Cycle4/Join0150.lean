module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0600
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0601
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0602
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0603
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0149

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a24000 : GoodAt (mkPar 11 4) tab11 [4, 5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24000 ⟨trivial, a23999, trivial⟩

theorem a24001 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0600.g24001 ⟨trivial, a24000, trivial, trivial, trivial, a23998, trivial⟩

theorem a24002 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0600.g24002 ⟨a24001, a23995, trivial, trivial, trivial, a23989, trivial⟩

theorem a24003 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0600.g24003 ⟨a24002, trivial, a23982, trivial⟩

theorem a24004 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0600.g24004 ⟨a24003, a23965, trivial⟩

theorem a24005 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0600.g24005 ⟨trivial, trivial, trivial⟩

theorem a24006 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0600.g24006 ⟨trivial, trivial, trivial, trivial⟩

theorem a24007 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0600.g24007 ⟨a24006, a24005, trivial⟩

theorem a24008 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24008 ⟨trivial, a24007, trivial⟩

theorem a24009 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0600.g24009 ⟨a24008, a24004, trivial⟩

theorem a24010 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0600.g24010 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24011 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0600.g24011 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24012 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0600.g24012 ⟨trivial, trivial, trivial, trivial, a24011, trivial⟩

theorem a24013 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0600.g24013 ⟨a24012, trivial, trivial, trivial⟩

theorem a24014 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24014 ⟨trivial, a24013, trivial⟩

theorem a24015 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0600.g24015 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24016 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0600.g24016 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24017 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24017 ⟨trivial, a24016, trivial⟩

theorem a24018 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0600.g24018 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24019 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0600.g24019 ⟨a24018, a24017, trivial, a24015, trivial⟩

theorem a24020 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0600.g24020 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24021 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0600.g24021 ⟨a24020, trivial, trivial, trivial, trivial⟩

theorem a24022 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24022 ⟨trivial, a24021, trivial⟩

theorem a24023 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0600.g24023 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24024 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0600.g24024 ⟨trivial, trivial, trivial, trivial, trivial, a24023, trivial⟩

theorem a24025 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0600.g24025 ⟨a24024, a24022, trivial, trivial, trivial, a24019, trivial⟩

theorem a24026 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0600.g24026 ⟨a24025, a24014, a24010, trivial, trivial⟩

theorem a24027 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0600.g24027 ⟨trivial, trivial, trivial, trivial⟩

theorem a24028 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24028 ⟨trivial, a24027, trivial⟩

theorem a24029 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0600.g24029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24030 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0600.g24030 ⟨a24029, a24028, trivial, trivial, trivial⟩

theorem a24031 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24031 ⟨trivial, a24030, trivial⟩

theorem a24032 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0600.g24032 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24033 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24033 ⟨trivial, a24032, trivial⟩

theorem a24034 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0600.g24034 ⟨trivial, a24033, trivial, trivial, trivial, trivial, trivial⟩

theorem a24035 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0600.g24035 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24036 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0600.g24036 ⟨trivial, a24035, trivial⟩

theorem a24037 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0600.g24037 ⟨trivial, a24036, trivial, trivial, trivial, trivial, a24034, trivial⟩

theorem a24038 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0600.g24038 ⟨a24037, a24031, trivial, trivial, trivial⟩

theorem a24039 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0600.g24039 ⟨a24038, a24026, trivial⟩

theorem a24040 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0601.g24040 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24041 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0601.g24041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24042 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0601.g24042 ⟨trivial, a24041, trivial⟩

theorem a24043 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 95 Block0601.g24043 ⟨trivial, a24042, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24044 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 5 Block0601.g24044 ⟨a24043, trivial, a24040, trivial, trivial⟩

theorem a24045 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0601.g24045 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24046 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0601.g24046 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24047 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0601.g24047 ⟨trivial, a24046, trivial⟩

theorem a24048 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0601.g24048 ⟨trivial, a24047, trivial, trivial, trivial, a24045, trivial⟩

theorem a24049 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0601.g24049 ⟨a24048, a24044, trivial⟩

theorem a24050 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0601.g24050 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24051 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0601.g24051 ⟨a24050, trivial, trivial, trivial, trivial⟩

theorem a24052 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0601.g24052 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24053 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0601.g24053 ⟨a24052, trivial, trivial, trivial⟩

theorem a24054 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0601.g24054 ⟨trivial, a24053, trivial⟩

theorem a24055 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0601.g24055 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24056 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0601.g24056 ⟨a24055, a24054, a24051, trivial⟩

theorem a24057 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0601.g24057 ⟨trivial, a24056, trivial⟩

theorem a24058 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0601.g24058 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24059 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0601.g24059 ⟨trivial, trivial, trivial⟩

theorem a24060 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0601.g24060 ⟨trivial, a24059, a24058, trivial⟩

theorem a24061 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0601.g24061 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24062 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0601.g24062 ⟨trivial, a24061, trivial⟩

theorem a24063 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0601.g24063 ⟨trivial, a24062, trivial, trivial, trivial⟩

theorem a24064 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0601.g24064 ⟨trivial, a24063, trivial⟩

theorem a24065 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0601.g24065 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24066 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0601.g24066 ⟨a24065, a24064, trivial, trivial, trivial, trivial, trivial, a24060, trivial⟩

theorem a24067 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0601.g24067 ⟨a24066, a24057, trivial, trivial, a24049, trivial⟩

theorem a24068 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0601.g24068 ⟨a24067, a24039, trivial⟩

theorem a24069 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0601.g24069 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24070 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0601.g24070 ⟨a24069, trivial, trivial⟩

theorem a24071 : GoodAt (mkPar 11 4) tab11 [1, 2, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0601.g24071 ⟨trivial, a24070, trivial⟩

theorem a24072 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0601.g24072 ⟨trivial, a24071, trivial, trivial⟩

theorem a24073 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0601.g24073 ⟨trivial, trivial, trivial⟩

theorem a24074 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0601.g24074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24075 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0601.g24075 ⟨a24074, trivial, trivial, trivial⟩

theorem a24076 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0601.g24076 ⟨trivial, a24075, trivial⟩

theorem a24077 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0601.g24077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24078 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0601.g24078 ⟨trivial, trivial, trivial⟩

theorem a24079 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0601.g24079 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24080 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0602.g24080 ⟨a24079, a24078, trivial, trivial, a24077, trivial⟩

theorem a24081 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0602.g24081 ⟨a24080, a24076, trivial, trivial, trivial⟩

theorem a24082 : GoodAt (mkPar 11 4) tab11 [4, 0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0602.g24082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24083 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0602.g24083 ⟨a24082, trivial, trivial, trivial, trivial, trivial⟩

theorem a24084 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0602.g24084 ⟨trivial, a24083, trivial⟩

theorem a24085 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0602.g24085 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24086 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0602.g24086 ⟨trivial, trivial, trivial, trivial, trivial, a24085, trivial⟩

theorem a24087 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0602.g24087 ⟨a24086, a24084, trivial, trivial, trivial⟩

theorem a24088 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0602.g24088 ⟨a24087, a24081, trivial⟩

theorem a24089 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0602.g24089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24090 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0602.g24090 ⟨a24089, trivial, trivial, trivial⟩

theorem a24091 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0602.g24091 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24092 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0602.g24092 ⟨a24091, trivial, trivial, trivial⟩

theorem a24093 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0602.g24093 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24094 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0602.g24094 ⟨trivial, a24093, trivial⟩

theorem a24095 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0602.g24095 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24096 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0602.g24096 ⟨a24095, a24094, trivial, trivial, a24092, trivial⟩

theorem a24097 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0602.g24097 ⟨a24096, a24090, trivial⟩

theorem a24098 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0602.g24098 ⟨trivial, a24097, trivial⟩

theorem a24099 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0602.g24099 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24100 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0602.g24100 ⟨a24099, trivial, trivial, trivial, trivial⟩

theorem a24101 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0602.g24101 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24102 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0602.g24102 ⟨trivial, a24101, trivial⟩

theorem a24103 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0602.g24103 ⟨trivial, a24102, trivial, trivial, trivial, trivial, trivial⟩

theorem a24104 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0602.g24104 ⟨a24103, a24100, trivial⟩

theorem a24105 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0602.g24105 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24106 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0602.g24106 ⟨trivial, a24105, trivial⟩

theorem a24107 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0602.g24107 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24108 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0602.g24108 ⟨a24107, a24106, trivial, trivial⟩

theorem a24109 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0602.g24109 ⟨trivial, a24108, trivial⟩

theorem a24110 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0602.g24110 ⟨trivial, trivial, trivial, trivial⟩

theorem a24111 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0602.g24111 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24112 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0602.g24112 ⟨trivial, a24111, trivial⟩

theorem a24113 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0602.g24113 ⟨trivial, a24112, trivial, trivial, trivial, trivial, a24110, trivial⟩

theorem a24114 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 6 Block0602.g24114 ⟨a24113, a24109, trivial, trivial, a24104, trivial⟩

theorem a24115 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0602.g24115 ⟨a24114, a24098, a24088, trivial⟩

theorem a24116 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0602.g24116 ⟨trivial, trivial, trivial⟩

theorem a24117 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0602.g24117 ⟨trivial, trivial, a24116, trivial⟩

theorem a24118 : GoodAt (mkPar 11 4) tab11 [1, 4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0602.g24118 ⟨trivial, a24117, trivial⟩

theorem a24119 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0602.g24119 ⟨a24118, a24115, trivial⟩

theorem a24120 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0603.g24120 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24121 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24121 ⟨trivial, a24120, trivial⟩

theorem a24122 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0603.g24122 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24123 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 7 126 Block0603.g24123 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24122, trivial⟩

theorem a24124 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0603.g24124 ⟨a24123, a24121, trivial, trivial, trivial, trivial⟩

theorem a24125 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0603.g24125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24126 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24126 ⟨trivial, a24125, trivial⟩

theorem a24127 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0603.g24127 ⟨trivial, a24126, trivial, trivial, trivial, trivial⟩

theorem a24128 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0603.g24128 ⟨a24127, a24124, trivial⟩

theorem a24129 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0603.g24129 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24130 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0603.g24130 ⟨a24129, trivial, trivial, trivial, trivial⟩

theorem a24131 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0603.g24131 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24132 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0603.g24132 ⟨a24131, a24130, trivial⟩

theorem a24133 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24133 ⟨trivial, a24132, trivial⟩

theorem a24134 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0603.g24134 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24135 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24135 ⟨trivial, a24134, trivial⟩

theorem a24136 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0603.g24136 ⟨trivial, trivial, trivial, trivial⟩

theorem a24137 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24137 ⟨trivial, a24136, trivial⟩

theorem a24138 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0603.g24138 ⟨trivial, a24137, trivial, trivial, trivial, a24135, trivial⟩

theorem a24139 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0603.g24139 ⟨a24138, a24133, a24128, trivial⟩

theorem a24140 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0603.g24140 ⟨trivial, trivial, trivial, trivial⟩

theorem a24141 : GoodAt (mkPar 11 4) tab11 [1, 3, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24141 ⟨trivial, a24140, trivial⟩

theorem a24142 : GoodAt (mkPar 11 4) tab11 [3, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0603.g24142 ⟨trivial, a24141, trivial, trivial⟩

theorem a24143 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0603.g24143 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24144 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0603.g24144 ⟨a24143, trivial, trivial, trivial, trivial, trivial⟩

theorem a24145 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0603.g24145 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24146 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0603.g24146 ⟨a24145, trivial, a24144, trivial⟩

theorem a24147 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0603.g24147 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24148 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0603.g24148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24149 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0603.g24149 ⟨a24148, trivial, a24147, trivial⟩

theorem a24150 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24150 ⟨trivial, a24149, trivial⟩

theorem a24151 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0603.g24151 ⟨trivial, trivial, trivial, trivial⟩

theorem a24152 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0603.g24152 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24153 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24153 ⟨trivial, a24152, trivial⟩

theorem a24154 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0603.g24154 ⟨trivial, a24153, trivial, trivial, trivial, a24151, trivial⟩

theorem a24155 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0603.g24155 ⟨a24154, a24150, trivial, a24146, trivial⟩

theorem a24156 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0603.g24156 ⟨trivial, a24155, trivial⟩

theorem a24157 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0603.g24157 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24158 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0603.g24158 ⟨trivial, trivial, a24157, trivial⟩

theorem a24159 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 5, 2, 0, 2, 1, 0, 0, 0, 3, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0603.g24159 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
