module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0600
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0601
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0602
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0603
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0149

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a24000 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24000 ⟨trivial, a23999, trivial⟩

theorem a24001 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24001 ⟨trivial, a24000, trivial⟩

theorem a24002 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24002 ⟨trivial, a24001, trivial⟩

theorem a24003 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0600.g24003 ⟨trivial, a24002, trivial, trivial, trivial, trivial, a23998, trivial⟩

theorem a24004 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0600.g24004 ⟨a24003, a23996, trivial, trivial⟩

theorem a24005 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0600.g24005 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24006 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0600.g24006 ⟨a24005, trivial, trivial, trivial⟩

theorem a24007 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24007 ⟨trivial, a24006, trivial⟩

theorem a24008 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0600.g24008 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24009 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0600.g24009 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24010 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24010 ⟨trivial, a24009, trivial⟩

theorem a24011 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0600.g24011 ⟨trivial, a24010, trivial, trivial, trivial, trivial, a24008, trivial⟩

theorem a24012 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0600.g24012 ⟨a24011, a24007, a24004, trivial⟩

theorem a24013 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24013 ⟨trivial, a24012, trivial⟩

theorem a24014 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0600.g24014 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24015 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0600.g24015 ⟨trivial, trivial, trivial, a24014, trivial⟩

theorem a24016 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0600.g24016 ⟨trivial, trivial, trivial, trivial⟩

theorem a24017 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24017 ⟨trivial, a24016, trivial⟩

theorem a24018 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0600.g24018 ⟨trivial, a24017, trivial, trivial⟩

theorem a24019 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24019 ⟨trivial, a24018, trivial⟩

theorem a24020 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0600.g24020 ⟨trivial, trivial, trivial⟩

theorem a24021 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24021 ⟨trivial, a24020, trivial⟩

theorem a24022 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0600.g24022 ⟨trivial, a24021, trivial, trivial, trivial⟩

theorem a24023 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0600.g24023 ⟨trivial, trivial, trivial, a24022, trivial⟩

theorem a24024 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24024 ⟨trivial, a24023, trivial⟩

theorem a24025 : GoodAt (mkPar 12 5) tab12 [9, 6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0600.g24025 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24026 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 222 Block0600.g24026 ⟨a24025, a24024, trivial, trivial, a24019, trivial, trivial, trivial, trivial, a24015, trivial⟩

theorem a24027 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0600.g24027 ⟨a24026, a24013, trivial, a23994, trivial, trivial, a23989, trivial⟩

theorem a24028 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0600.g24028 ⟨a24027, a23982, trivial, trivial⟩

theorem a24029 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0600.g24029 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24030 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0600.g24030 ⟨a24029, trivial, trivial, trivial⟩

theorem a24031 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0600.g24031 ⟨trivial, trivial, a24030, trivial⟩

theorem a24032 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0600.g24032 ⟨trivial, trivial, trivial, trivial⟩

theorem a24033 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24033 ⟨trivial, a24032, trivial⟩

theorem a24034 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24034 ⟨trivial, a24033, trivial⟩

theorem a24035 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0600.g24035 ⟨trivial, a24034, trivial⟩

theorem a24036 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0600.g24036 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24037 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0600.g24037 ⟨a24036, a24035, trivial, trivial, trivial⟩

theorem a24038 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0600.g24038 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24039 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0600.g24039 ⟨a24038, a24037, trivial⟩

theorem a24040 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24040 ⟨trivial, a24039, trivial⟩

theorem a24041 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0601.g24041 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24042 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0601.g24042 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24043 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0601.g24043 ⟨trivial, trivial, a24042, trivial⟩

theorem a24044 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24044 ⟨trivial, a24043, trivial⟩

theorem a24045 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 382 Block0601.g24045 ⟨trivial, a24044, trivial, trivial, trivial, trivial, trivial, trivial, a24041, trivial⟩

theorem a24046 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0601.g24046 ⟨a24045, a24040, trivial, trivial, trivial, a24031, trivial⟩

theorem a24047 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0601.g24047 ⟨a24046, trivial, trivial⟩

theorem a24048 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24048 ⟨trivial, a24047, trivial⟩

theorem a24049 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0601.g24049 ⟨trivial, trivial, trivial, trivial⟩

theorem a24050 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0601.g24050 ⟨trivial, trivial, trivial, trivial⟩

theorem a24051 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24051 ⟨trivial, a24050, trivial⟩

theorem a24052 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0601.g24052 ⟨trivial, trivial, trivial⟩

theorem a24053 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24053 ⟨trivial, a24052, trivial⟩

theorem a24054 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0601.g24054 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24053, trivial⟩

theorem a24055 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0601.g24055 ⟨a24054, a24051, trivial, trivial⟩

theorem a24056 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0601.g24056 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24057 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0601.g24057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24056, trivial⟩

theorem a24058 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0601.g24058 ⟨a24057, trivial, a24055, trivial⟩

theorem a24059 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24059 ⟨trivial, a24058, trivial⟩

theorem a24060 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0601.g24060 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24061 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0601.g24061 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24062 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0601.g24062 ⟨trivial, trivial, trivial, a24061, trivial⟩

theorem a24063 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24063 ⟨trivial, a24062, trivial⟩

theorem a24064 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0601.g24064 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24065 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 62 Block0601.g24065 ⟨a24064, a24063, trivial, trivial, trivial, trivial, trivial, a24060, trivial⟩

theorem a24066 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0601.g24066 ⟨a24065, a24059, a24049, trivial, trivial⟩

theorem a24067 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0601.g24067 ⟨trivial, trivial, trivial, trivial⟩

theorem a24068 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0601.g24068 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24069 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0601.g24069 ⟨a24068, a24067, trivial, trivial, trivial⟩

theorem a24070 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0601.g24070 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24071 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0601.g24071 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a24070, trivial⟩

theorem a24072 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0601.g24072 ⟨a24071, trivial, a24069, trivial⟩

theorem a24073 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24073 ⟨trivial, a24072, trivial⟩

theorem a24074 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0601.g24074 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24075 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0601.g24075 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24076 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24076 ⟨trivial, a24075, trivial⟩

theorem a24077 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0601.g24077 ⟨trivial, a24076, trivial, trivial, trivial, trivial, a24074, trivial⟩

theorem a24078 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0601.g24078 ⟨a24077, a24073, trivial, trivial, trivial⟩

theorem a24079 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0601.g24079 ⟨trivial, a24078, trivial⟩

theorem a24080 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0602.g24080 ⟨trivial, trivial, trivial, trivial⟩

theorem a24081 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0602.g24081 ⟨a24080, a24079, trivial⟩

theorem a24082 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0602.g24082 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24083 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0602.g24083 ⟨a24082, trivial, trivial, trivial⟩

theorem a24084 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0602.g24084 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24085 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0602.g24085 ⟨a24084, a24083, trivial⟩

theorem a24086 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24086 ⟨trivial, a24085, trivial⟩

theorem a24087 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0602.g24087 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24088 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0602.g24088 ⟨trivial, trivial, a24087, trivial⟩

theorem a24089 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24089 ⟨trivial, a24088, trivial⟩

theorem a24090 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 95 Block0602.g24090 ⟨trivial, a24089, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24091 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0602.g24091 ⟨a24090, a24086, trivial, trivial⟩

theorem a24092 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24092 ⟨trivial, a24091, trivial⟩

theorem a24093 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0602.g24093 ⟨trivial, trivial, trivial, trivial⟩

theorem a24094 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0602.g24094 ⟨trivial, trivial, trivial, a24093, trivial⟩

theorem a24095 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24095 ⟨trivial, a24094, trivial⟩

theorem a24096 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0602.g24096 ⟨trivial, a24095, trivial, trivial, trivial, trivial⟩

theorem a24097 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0602.g24097 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24098 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0602.g24098 ⟨trivial, trivial, trivial, trivial⟩

theorem a24099 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 12 Block0602.g24099 ⟨trivial, trivial, a24098, a24097, trivial⟩

theorem a24100 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24100 ⟨trivial, a24099, trivial⟩

theorem a24101 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0602.g24101 ⟨trivial, a24100, trivial, trivial, trivial, trivial⟩

theorem a24102 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24102 ⟨trivial, a24101, trivial⟩

theorem a24103 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24103 ⟨trivial, a24102, trivial⟩

theorem a24104 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0602.g24104 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24105 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0602.g24105 ⟨trivial, trivial, a24104, trivial⟩

theorem a24106 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24106 ⟨trivial, a24105, trivial⟩

theorem a24107 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0602.g24107 ⟨trivial, a24106, trivial, trivial, trivial⟩

theorem a24108 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24108 ⟨trivial, a24107, trivial⟩

theorem a24109 : GoodAt (mkPar 12 5) tab12 [7, 6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0602.g24109 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24110 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 30 Block0602.g24110 ⟨a24109, a24108, a24103, trivial, trivial, trivial, trivial, a24096, trivial⟩

theorem a24111 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 14 Block0602.g24111 ⟨a24110, a24092, a24081, trivial, trivial, trivial, a24066, trivial⟩

theorem a24112 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0602.g24112 ⟨a24111, a24048, trivial, trivial, a24028, trivial⟩

theorem a24113 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0602.g24113 ⟨a24112, a23956, trivial⟩

theorem a24114 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0602.g24114 ⟨trivial, trivial, trivial, trivial⟩

theorem a24115 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24115 ⟨trivial, a24114, trivial⟩

theorem a24116 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0602.g24116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24117 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24117 ⟨trivial, a24116, trivial⟩

theorem a24118 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24118 ⟨trivial, a24117, trivial⟩

theorem a24119 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0602.g24119 ⟨trivial, a24118, trivial⟩

theorem a24120 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0603.g24120 ⟨trivial, trivial, trivial, trivial⟩

theorem a24121 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24121 ⟨trivial, a24120, trivial⟩

theorem a24122 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24122 ⟨trivial, a24121, trivial⟩

theorem a24123 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0603.g24123 ⟨trivial, trivial, a24122, trivial, trivial, trivial, trivial, trivial⟩

theorem a24124 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0603.g24124 ⟨a24123, a24119, trivial, trivial, a24115, trivial⟩

theorem a24125 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0603.g24125 ⟨a24124, trivial, trivial⟩

theorem a24126 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0603.g24126 ⟨trivial, trivial, trivial, trivial⟩

theorem a24127 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0603.g24127 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24128 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0603.g24128 ⟨a24127, trivial, trivial, trivial, a24126, trivial⟩

theorem a24129 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0603.g24129 ⟨a24128, a24125, trivial⟩

theorem a24130 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24130 ⟨trivial, a24129, trivial⟩

theorem a24131 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0603.g24131 ⟨a24130, a24113, trivial⟩

theorem a24132 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0603.g24132 ⟨trivial, trivial, trivial⟩

theorem a24133 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24133 ⟨trivial, a24132, trivial⟩

theorem a24134 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0603.g24134 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24135 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0603.g24135 ⟨a24134, a24133, trivial, trivial, trivial⟩

theorem a24136 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24136 ⟨trivial, a24135, trivial⟩

theorem a24137 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0603.g24137 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24138 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0603.g24138 ⟨a24137, a24136, trivial, trivial⟩

theorem a24139 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0603.g24139 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24140 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0603.g24140 ⟨a24139, a24138, trivial⟩

theorem a24141 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0603.g24141 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a24142 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24142 ⟨trivial, a24141, trivial⟩

theorem a24143 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0603.g24143 ⟨trivial, trivial, trivial, trivial⟩

theorem a24144 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24144 ⟨trivial, a24143, trivial⟩

theorem a24145 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0603.g24145 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24146 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0603.g24146 ⟨a24145, a24144, trivial, trivial, trivial⟩

theorem a24147 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0603.g24147 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24148 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0603.g24148 ⟨a24147, a24146, trivial⟩

theorem a24149 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24149 ⟨trivial, a24148, trivial⟩

theorem a24150 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0603.g24150 ⟨trivial, a24149, trivial, a24142, trivial⟩

theorem a24151 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0603.g24151 ⟨trivial, trivial, trivial⟩

theorem a24152 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0603.g24152 ⟨trivial, a24151, trivial, trivial, trivial⟩

theorem a24153 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24153 ⟨trivial, a24152, trivial⟩

theorem a24154 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24154 ⟨trivial, a24153, trivial⟩

theorem a24155 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0603.g24155 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24156 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0603.g24156 ⟨a24155, a24154, a24150, trivial⟩

theorem a24157 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0603.g24157 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a24158 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0603.g24158 ⟨trivial, a24157, trivial⟩

theorem a24159 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0603.g24159 ⟨trivial, a24158, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
