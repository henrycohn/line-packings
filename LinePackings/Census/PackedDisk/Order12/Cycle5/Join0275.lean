module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1100
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1101
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1102
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1103
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0274

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a44000 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44000 ⟨trivial, a43999, trivial⟩

theorem a44001 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1100.g44001 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44002 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1100.g44002 ⟨trivial, trivial, trivial⟩

theorem a44003 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1100.g44003 ⟨trivial, a44002, trivial, trivial, trivial⟩

theorem a44004 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1100.g44004 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44005 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44005 ⟨trivial, a44004, trivial⟩

theorem a44006 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1100.g44006 ⟨trivial, a44005, trivial, trivial, trivial, a44003, trivial⟩

theorem a44007 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44007 ⟨trivial, a44006, trivial⟩

theorem a44008 : GoodAt (mkPar 12 5) tab12 [8, 5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1100.g44008 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44009 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block1100.g44009 ⟨a44008, a44007, trivial, trivial, trivial, trivial, trivial, trivial, a44001, trivial⟩

theorem a44010 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1100.g44010 ⟨a44009, a44000, a43980, trivial, trivial, a43978, trivial⟩

theorem a44011 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1100.g44011 ⟨trivial, trivial, trivial⟩

theorem a44012 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1100.g44012 ⟨trivial, trivial, trivial⟩

theorem a44013 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44013 ⟨trivial, a44012, trivial⟩

theorem a44014 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44014 ⟨trivial, a44013, trivial⟩

theorem a44015 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1100.g44015 ⟨trivial, a44014, trivial, trivial, trivial, trivial⟩

theorem a44016 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1100.g44016 ⟨a44015, a44011, trivial, trivial⟩

theorem a44017 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1100.g44017 ⟨trivial, trivial, trivial⟩

theorem a44018 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1100.g44018 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44019 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1100.g44019 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44020 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1100.g44020 ⟨a44019, a44018, trivial⟩

theorem a44021 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1100.g44021 ⟨trivial, trivial, trivial, trivial⟩

theorem a44022 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1100.g44022 ⟨trivial, trivial, trivial, trivial, trivial, a44021, trivial⟩

theorem a44023 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1100.g44023 ⟨a44022, a44020, trivial⟩

theorem a44024 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44024 ⟨trivial, a44023, trivial⟩

theorem a44025 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1100.g44025 ⟨trivial, a44024, a44017, trivial⟩

theorem a44026 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1100.g44026 ⟨trivial, trivial, trivial, trivial⟩

theorem a44027 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44027 ⟨trivial, a44026, trivial⟩

theorem a44028 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1100.g44028 ⟨trivial, a44027, trivial, trivial⟩

theorem a44029 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1100.g44029 ⟨trivial, trivial, trivial⟩

theorem a44030 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44030 ⟨trivial, a44029, trivial⟩

theorem a44031 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 79 Block1100.g44031 ⟨trivial, a44030, a44028, trivial, trivial, trivial, trivial, trivial⟩

theorem a44032 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1100.g44032 ⟨a44031, a44025, trivial, trivial⟩

theorem a44033 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44033 ⟨trivial, a44032, trivial⟩

theorem a44034 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1100.g44034 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44035 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1100.g44035 ⟨trivial, a44034, trivial, trivial⟩

theorem a44036 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1100.g44036 ⟨trivial, trivial, trivial⟩

theorem a44037 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44037 ⟨trivial, a44036, trivial⟩

theorem a44038 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1100.g44038 ⟨trivial, a44037, trivial, trivial, trivial⟩

theorem a44039 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1100.g44039 ⟨trivial, a44038, trivial⟩

theorem a44040 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1101.g44040 ⟨trivial, a44039, trivial, trivial, trivial, trivial, a44035, trivial⟩

theorem a44041 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1101.g44041 ⟨a44040, a44033, trivial, a44016, trivial⟩

theorem a44042 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1101.g44042 ⟨trivial, trivial, trivial, trivial⟩

theorem a44043 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1101.g44043 ⟨trivial, trivial, a44042, trivial⟩

theorem a44044 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1101.g44044 ⟨trivial, trivial, trivial⟩

theorem a44045 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1101.g44045 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44046 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1101.g44046 ⟨a44045, trivial, trivial⟩

theorem a44047 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1101.g44047 ⟨trivial, trivial, trivial, trivial⟩

theorem a44048 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block1101.g44048 ⟨trivial, trivial, trivial, trivial, trivial, a44047, trivial⟩

theorem a44049 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1101.g44049 ⟨a44048, a44046, trivial⟩

theorem a44050 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1101.g44050 ⟨trivial, a44049, trivial⟩

theorem a44051 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1101.g44051 ⟨trivial, a44050, a44044, trivial⟩

theorem a44052 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1101.g44052 ⟨trivial, trivial, trivial, trivial⟩

theorem a44053 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1101.g44053 ⟨trivial, a44052, trivial⟩

theorem a44054 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1101.g44054 ⟨trivial, a44053, trivial, trivial⟩

theorem a44055 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1101.g44055 ⟨trivial, trivial, a44054, trivial, trivial, trivial, trivial, trivial⟩

theorem a44056 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1101.g44056 ⟨a44055, a44051, trivial, trivial⟩

theorem a44057 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1101.g44057 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44058 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1101.g44058 ⟨a44057, trivial, trivial⟩

theorem a44059 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1101.g44059 ⟨trivial, a44058, trivial⟩

theorem a44060 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1101.g44060 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44061 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1101.g44061 ⟨a44060, a44059, trivial, trivial⟩

theorem a44062 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1101.g44062 ⟨trivial, a44061, trivial⟩

theorem a44063 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1101.g44063 ⟨trivial, a44062, trivial, trivial⟩

theorem a44064 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1101.g44064 ⟨trivial, trivial, trivial⟩

theorem a44065 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1101.g44065 ⟨trivial, trivial, trivial⟩

theorem a44066 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1101.g44066 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44067 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1101.g44067 ⟨a44066, a44065, trivial⟩

theorem a44068 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1101.g44068 ⟨trivial, a44067, trivial⟩

theorem a44069 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1101.g44069 ⟨trivial, a44068, a44064, trivial⟩

theorem a44070 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1101.g44070 ⟨trivial, trivial, trivial, trivial⟩

theorem a44071 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1101.g44071 ⟨trivial, a44070, trivial⟩

theorem a44072 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1101.g44072 ⟨trivial, a44071, trivial, trivial⟩

theorem a44073 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1101.g44073 ⟨trivial, trivial, a44072, trivial, trivial, trivial, trivial, trivial⟩

theorem a44074 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1101.g44074 ⟨a44073, a44069, trivial, trivial⟩

theorem a44075 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1101.g44075 ⟨trivial, a44074, trivial⟩

theorem a44076 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1101.g44076 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44077 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1101.g44077 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44078 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1101.g44078 ⟨trivial, a44077, trivial⟩

theorem a44079 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1101.g44079 ⟨trivial, a44078, trivial, trivial, trivial, trivial, a44076, trivial⟩

theorem a44080 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1102.g44080 ⟨a44079, a44075, a44063, a44056, trivial⟩

theorem a44081 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44081 ⟨trivial, a44080, trivial⟩

theorem a44082 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1102.g44082 ⟨trivial, trivial, trivial, trivial⟩

theorem a44083 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1102.g44083 ⟨trivial, trivial, trivial, trivial⟩

theorem a44084 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44084 ⟨trivial, a44083, trivial⟩

theorem a44085 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1102.g44085 ⟨trivial, a44084, trivial, trivial, a44082, trivial⟩

theorem a44086 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1102.g44086 ⟨trivial, trivial, trivial⟩

theorem a44087 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44087 ⟨trivial, a44086, trivial⟩

theorem a44088 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1102.g44088 ⟨trivial, a44087, trivial, trivial, trivial⟩

theorem a44089 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1102.g44089 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44090 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44090 ⟨trivial, a44089, trivial⟩

theorem a44091 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 22 Block1102.g44091 ⟨trivial, a44090, trivial, trivial, a44088, trivial⟩

theorem a44092 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44092 ⟨trivial, a44091, trivial⟩

theorem a44093 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1102.g44093 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44094 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 62 Block1102.g44094 ⟨a44093, a44092, trivial, trivial, trivial, trivial, trivial, a44085, trivial⟩

theorem a44095 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1102.g44095 ⟨a44094, a44081, a44043, trivial, a44041, trivial⟩

theorem a44096 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1102.g44096 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44097 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1102.g44097 ⟨a44096, trivial⟩

theorem a44098 : GoodAt (mkPar 12 5) tab12 [6, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1102.g44098 ⟨a44097, a44095, trivial⟩

theorem a44099 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1102.g44099 ⟨trivial, trivial, trivial⟩

theorem a44100 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44100 ⟨trivial, a44099, trivial⟩

theorem a44101 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1102.g44101 ⟨trivial, a44100, trivial, trivial⟩

theorem a44102 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1102.g44102 ⟨trivial, a44101, trivial, trivial, trivial⟩

theorem a44103 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44103 ⟨trivial, a44102, trivial⟩

theorem a44104 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1102.g44104 ⟨trivial, a44103, trivial, trivial, trivial, trivial, trivial⟩

theorem a44105 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1102.g44105 ⟨trivial, trivial, trivial, trivial⟩

theorem a44106 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1102.g44106 ⟨trivial, a44105, trivial, trivial, trivial⟩

theorem a44107 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1102.g44107 ⟨trivial, trivial, trivial⟩

theorem a44108 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1102.g44108 ⟨trivial, a44107, trivial, trivial⟩

theorem a44109 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1102.g44109 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44110 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44110 ⟨trivial, a44109, trivial⟩

theorem a44111 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 38 Block1102.g44111 ⟨trivial, a44110, a44108, trivial, trivial, a44106, trivial⟩

theorem a44112 : GoodAt (mkPar 12 5) tab12 [5, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1102.g44112 ⟨trivial, a44111, trivial⟩

theorem a44113 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1102.g44113 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44114 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1102.g44114 ⟨a44113, a44112, trivial, trivial, trivial, trivial, a44104, trivial⟩

theorem a44115 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1102.g44115 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44116 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1102.g44116 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44117 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1102.g44117 ⟨trivial, trivial, trivial, trivial⟩

theorem a44118 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1102.g44118 ⟨trivial, trivial, trivial, trivial⟩

theorem a44119 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1102.g44119 ⟨trivial, a44118, a44117, trivial⟩

theorem a44120 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1103.g44120 ⟨trivial, a44119, trivial⟩

theorem a44121 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1103.g44121 ⟨trivial, a44120, trivial, trivial⟩

theorem a44122 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1103.g44122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44123 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1103.g44123 ⟨a44122, a44121, a44116, trivial, trivial⟩

theorem a44124 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1103.g44124 ⟨trivial, a44123, trivial⟩

theorem a44125 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1103.g44125 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44126 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1103.g44126 ⟨a44125, a44124, trivial, trivial, a44115, trivial⟩

theorem a44127 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1103.g44127 ⟨trivial, trivial, trivial, trivial⟩

theorem a44128 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1103.g44128 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44129 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1103.g44129 ⟨trivial, trivial, trivial, trivial⟩

theorem a44130 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1103.g44130 ⟨trivial, trivial, trivial, trivial⟩

theorem a44131 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1103.g44131 ⟨trivial, trivial, trivial, trivial⟩

theorem a44132 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1103.g44132 ⟨trivial, a44131, a44130, trivial⟩

theorem a44133 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1103.g44133 ⟨trivial, a44132, trivial⟩

theorem a44134 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1103.g44134 ⟨trivial, a44133, a44129, trivial⟩

theorem a44135 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1103.g44135 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44136 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1103.g44136 ⟨a44135, a44134, a44128, trivial, trivial⟩

theorem a44137 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1103.g44137 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a44138 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1103.g44138 ⟨trivial, trivial, trivial, trivial⟩

theorem a44139 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1103.g44139 ⟨trivial, trivial, trivial, trivial⟩

theorem a44140 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1103.g44140 ⟨trivial, a44139, trivial⟩

theorem a44141 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1103.g44141 ⟨trivial, a44140, a44138, trivial, trivial⟩

theorem a44142 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1103.g44142 ⟨trivial, a44141, trivial⟩

theorem a44143 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1103.g44143 ⟨trivial, a44142, a44137, trivial⟩

theorem a44144 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1103.g44144 ⟨trivial, trivial, trivial, trivial⟩

theorem a44145 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1103.g44145 ⟨trivial, a44144, trivial⟩

theorem a44146 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1103.g44146 ⟨trivial, a44145, trivial, trivial⟩

theorem a44147 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1103.g44147 ⟨trivial, a44146, trivial, trivial, trivial⟩

theorem a44148 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1103.g44148 ⟨trivial, a44147, trivial⟩

theorem a44149 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1103.g44149 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44150 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1103.g44150 ⟨a44149, a44148, a44143, trivial, a44136, trivial⟩

theorem a44151 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1103.g44151 ⟨trivial, a44150, trivial⟩

theorem a44152 : GoodAt (mkPar 12 5) tab12 [0, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1103.g44152 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44153 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1103.g44153 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44154 : GoodAt (mkPar 12 5) tab12 [7, 5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1103.g44154 ⟨a44153, trivial⟩

theorem a44155 : GoodAt (mkPar 12 5) tab12 [5, 0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 126 Block1103.g44155 ⟨a44154, trivial, trivial, trivial, trivial, trivial, trivial, a44152, trivial⟩

theorem a44156 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1103.g44156 ⟨a44155, a44151, a44127, trivial, trivial, a44126, trivial⟩

theorem a44157 : GoodAt (mkPar 12 5) tab12 [6, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1103.g44157 ⟨a44156, trivial⟩

theorem a44158 : GoodAt (mkPar 12 5) tab12 [0, 6, 0, 7, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1103.g44158 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a44159 : GoodAt (mkPar 12 5) tab12 [6, 0, 7, 7, 7, 6, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1103.g44159 ⟨a44158, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
